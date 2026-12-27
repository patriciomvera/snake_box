import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s2510261 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228276263) (lf 8389369933) (lf 17249050865)) (node (lf 1187857) (lf 55531042021381) (lf 486445941139456068) (lf 3342675)) (node (lf 270233571573268492) (lf 7315497029) (lf 62129856897103) (lf 126455917625396)) (node (lf 1925307) (lf 51132995510293) (lf 16980549861) (lf 136354877866086))) (node (node (lf 1409359877) (lf 12685107355) (lf 53332690001999) (lf 3227913)) (node (lf 1220629) (lf 12027664488512300269574) (lf 468430992672604198) (lf 10939924496)) (node (lf 303139) (lf 7449731143) (lf 140203773452495) (lf 15436636262)) (node (lf 1433647) (lf 51682885648454) (lf 8389615675) (lf 139654889193596))) (node (node (lf 1105927) (lf 16980091053) (lf 140202699612375) (lf 3244331)) (node (lf 117110136283283) (lf 14564237449) (lf 876643) (lf 1597603)) (node (lf 125906229469349) (lf 53331750395921) (lf 141303419347153) (lf 15772319828)) (node (lf 1450033) (lf 16711885015) (lf 9445872513900345131196) (lf 1450033))) (node (node (lf 1122313) (lf 2105533) (lf 123709890961617) (lf 3162439)) (node (lf 2214780949) (lf 1695949) (lf 110016824868412175078228012) (lf 14362673238)) (node (lf 92919941079177) (lf 16174948497) (lf 2056437) (lf 15033262176)) (node (lf 16174686353) (lf 16846119067) (lf 9445881521099733975230) (lf 16174686353)))) (node (node (node (lf 9518817198302440767492) (lf 3355754518) (lf 123709890928845) (lf 17249018081)) (node (lf 7674566190327676371080) (lf 15369609413) (lf 1099008066820260036) (lf 3162467)) (node (lf 999887088542466190) (lf 14832771277) (lf 69826438291535) (lf 136351522422836)) (node (lf 7315267629) (lf 50583239688212) (lf 16443547829) (lf 16108052592))) (node (node (lf 4630683653) (lf 1548349) (lf 69825364418639) (lf 3244315)) (node (lf 3556941843) (lf 13893165191) (lf 1108016365720846502) (lf 116557896908816)) (node (lf 1351843) (lf 14966989007) (lf 9372026984762366017710) (lf 16107724912)) (node (lf 4228243495) (lf 119311441748119) (lf 16980599003) (lf 4228243495))) (node (node (lf 2617434119) (lf 1432213954964701230) (lf 14967038159) (lf 3211569)) (node (lf 116560313360516) (lf 114362498449544) (lf 1925347) (lf 15302156388)) (node (lf 6641602578041397330052) (lf 15101206735) (lf 1085498367919390896) (lf 139652204838996)) (node (lf 1369155862660497452) (lf 1794139) (lf 9445872510601273245884) (lf 1369155862660497452))) (node (node (lf 9731907717) (lf 1153025970829394080) (lf 9445746397716005191840) (lf 3342663)) (node (lf 2147663880) (lf 1695939) (lf 139104396091597) (lf 1376363)) (node (lf 11342749833) (lf 6107603027) (lf 2023651) (lf 138553498501216)) (node (lf 417811) (lf 68725987057755) (lf 141304359002353) (lf 417811)))) (node (node (node (lf 1597573) (lf 16711590057) (lf 1008927827197329612) (lf 3195139)) (node (lf 1204243) (lf 15369543813) (lf 9003074083391570215076) (lf 3342701)) (node (lf 1318945) (lf 15906611405) (lf 110621361578709332567638062) (lf 14228676692)) (node (lf 11879686309) (lf 8117540287063797563540) (lf 16712130775) (lf 16913358972))) (node (node (lf 11074084997) (lf 4094074925) (lf 140202833862875) (lf 3326245)) (node (lf 696341) (lf 127008023109831) (lf 9076870067985174806694) (lf 136349106503696)) (node (lf 1351717) (lf 13893165199) (lf 1974385) (lf 16913031292)) (node (lf 7449600047) (lf 9076770979996205891734) (lf 2072701) (lf 7449600047))) (node (node (lf 10134560903) (lf 17114325167) (lf 53332690051153) (lf 3211583)) (node (lf 188423) (lf 647245) (lf 62129722662989) (lf 16107462768)) (node (lf 3154436103) (lf 123709085573265) (lf 1007715) (lf 14362173526)) (node (lf 11879702673) (lf 6376087635) (lf 69826438225983) (lf 11879702673))) (node (node (lf 5167521805) (lf 680003) (lf 1859683) (lf 3260747)) (node (lf 12550627475) (lf 1925339) (lf 139104127590573) (lf 16912810108)) (node (lf 483375) (lf 102157552558725185994768402) (lf 2056403) (lf 15772450916)) (node (lf 1482805) (lf 53332555767885) (lf 141304358969569) (lf 1482805)))) (node (node (node (lf 1335443) (lf 4094124083) (lf 1135030266232471756) (lf 3326211)) (node (lf 10403094675) (lf 8412670172895966150788) (lf 56631493189671) (lf 3342703)) (node (lf 6509830161) (lf 5436465223) (lf 132507192058031) (lf 15033983072)) (node (lf 15906218149) (lf 9003002018649834291348) (lf 1153058410315284696) (lf 138554572243056))) (node (node (lf 11074183301) (lf 12685107381) (lf 15101321431) (lf 3260711)) (node (lf 3556941829) (lf 14564253893) (lf 66528037642341) (lf 1376419)) (node (lf 10773348923200854310916) (lf 1712209) (lf 508967238012370992) (lf 123159530176596)) (node (lf 12819226791) (lf 14564384981) (lf 68727664771132) (lf 12819226791))) (node (node (lf 13355835527) (lf 1564849) (lf 53332622934096) (lf 3178821)) (node (lf 5838659591) (lf 647235) (lf 62129722466349) (lf 12080971828)) (node (lf 127005338443943) (lf 132506252353741) (lf 811059) (lf 138552827412566)) (node (lf 16174686381) (lf 16846135515) (lf 69826371108926) (lf 16174686381))) (node (node (lf 11745239183) (lf 1728707) (lf 8634112179769926238370) (lf 3342673)) (node (lf 4093911067) (lf 6241787981) (lf 9298240007368015970476) (lf 116560312827956)) (node (lf 1417379) (lf 14698602707) (lf 9224480056518695862450) (lf 139653278580836)) (node (lf 29140413874196) (lf 6510321741) (lf 17249067233) (lf 29140413874196))))) (node (node (node (node (lf 155653) (lf 4228177943) (lf 123709890978005) (lf 17249050849)) (node (lf 44531361882121) (lf 11953868503918561476612) (lf 486445941139456036) (lf 3211615)) (node (lf 414348759649124364) (lf 5167947789) (lf 62129856897071) (lf 12080472116)) (node (lf 1053944579064430754) (lf 50583239802948) (lf 16980549845) (lf 138553901154406))) (node (node (lf 2483101701) (lf 12550824091) (lf 69825498701911) (lf 3293449)) (node (lf 172051) (lf 12027736546106338197510) (lf 495453140528185382) (lf 11275468816)) (node (lf 319523) (lf 5302181903) (lf 140203773452463) (lf 1925187)) (node (lf 3288719399) (lf 51682885648406) (lf 8523833435) (lf 3288719399))) (node (node (lf 1543577607) (lf 1564735) (lf 14967070935) (lf 3260715)) (node (lf 117110136283269) (lf 14564335753) (lf 1007723) (lf 14228414548)) (node (lf 125905424130181) (lf 62128917192721) (lf 132507057660081) (lf 131955623329876)) (node (lf 62125695688721) (lf 15101272277) (lf 9445872513900345000124) (lf 62125695688721))) (node (node (lf 1188959098322862084) (lf 2105521) (lf 141302345474209) (lf 3211591)) (node (lf 2214780937) (lf 1679555) (lf 139104396091621) (lf 15033761888)) (node (lf 11879653543) (lf 8855446076609906966672) (lf 2007267) (lf 15772418144)) (node (lf 434227) (lf 9224371956933029675162) (lf 9445881521099197104318) (lf 434227)))) (node (node (node (lf 1106053) (lf 4161060886) (lf 139103322218709) (lf 17248952545)) (node (lf 7674638256168252850316) (lf 13758931077) (lf 1099008066820260004) (lf 3195235)) (node (lf 999903581619568782) (lf 15906513101) (lf 69826438291503) (lf 138550545711156)) (node (lf 4094009381) (lf 121510599237781) (lf 16443416757) (lf 16643981419))) (node (node (lf 4630814725) (lf 4094124085) (lf 12913153249393756520526) (lf 3178789)) (node (lf 46732801122323) (lf 15503909063) (lf 1071983720075411622) (lf 117657408552976)) (node (lf 1368227) (lf 16040730831) (lf 8855513644349823500462) (lf 16643981379)) (node (lf 3154436111) (lf 9076798002144061571270) (lf 16980598971) (lf 3154436111))) (node (node (lf 4764917767) (lf 1564859) (lf 17114587351) (lf 3244337)) (node (lf 1237015) (lf 118760544960648) (lf 2056427) (lf 15436374118)) (node (lf 8412490009117514285188) (lf 16174948559) (lf 9445818464107209818288) (lf 123159664394326)) (node (lf 11879702697) (lf 6376104027) (lf 2089087) (lf 11879702697))) (node (node (lf 11342520453) (lf 1597507) (lf 9445746397716005126304) (lf 3162443)) (node (lf 2147647496) (lf 1794255) (lf 139104396091565) (lf 1925288)) (node (lf 11879653513) (lf 5704933395) (lf 2023635) (lf 139653010145376)) (node (lf 12148170899) (lf 6510321755) (lf 141304359002337) (lf 12148170899)))) (node (node (node (lf 1204359) (lf 2039977) (lf 1135030266232520916) (lf 3227907)) (node (lf 5570207763) (lf 125908377247941) (lf 1099008066820014244) (lf 3162479)) (node (lf 270353) (lf 14832738445) (lf 110621361574202983892762670) (lf 14362001475)) (node (lf 11879686285) (lf 9003002018649834406036) (lf 17114783975) (lf 17046683755))) (node (node (lf 13221568645) (lf 68723570810925) (lf 15101321435) (lf 3162407)) (node (lf 3556941829) (lf 127008023044231) (lf 62129454243941) (lf 138548129792016)) (node (lf 55528894341157) (lf 16040845519) (lf 508967238281003088) (lf 17046683715)) (node (lf 4058562945784431820814) (lf 9076798002144061472918) (lf 68727731888189) (lf 4058562945784431820814))) (node (node (lf 11208302727) (lf 2089151) (lf 53332690051105) (lf 3244351)) (node (lf 5838659591) (lf 630851) (lf 62129722662957) (lf 16644333688)) (node (lf 6912598055) (lf 15101206733) (lf 1007699) (lf 15772336214)) (node (lf 16174686383) (lf 8255168603) (lf 69827176546398) (lf 16174686383))) (node (node (lf 9887797121270329483268) (lf 811075) (lf 6913040483) (lf 3293515)) (node (lf 14698111123) (lf 1053962173398220994) (lf 130307497500845) (lf 17047027838)) (node (lf 876591) (lf 14430150867) (lf 2056371) (lf 131956697071716)) (node (lf 33538661720085) (lf 68725987057749) (lf 17249067257) (lf 33538661720085)))) (node (node (node (lf 1597587) (lf 8254890043) (lf 1826911) (lf 3350935)) (node (lf 10403111059) (lf 1630279) (lf 61029808136231) (lf 3252619)) (node (lf 1319057) (lf 6376005711) (lf 140203907735759) (lf 15301640259)) (node (lf 12684992653) (lf 1761367) (lf 2056315) (lf 139654083887216))) (node (node (lf 13221666949) (lf 16980091067) (lf 140202833862863) (lf 3309863)) (node (lf 5704425477) (lf 14027382921) (lf 1925227) (lf 12080021539)) (node (lf 99517413531813) (lf 62128917192783) (lf 508966138500743216) (lf 125358553464916)) (node (lf 16040452263) (lf 136903762043093) (lf 68726725247036) (lf 16040452263))) (node (node (lf 11208417415) (lf 2105535) (lf 53332622934048) (lf 3227973)) (node (lf 14429642899) (lf 745551) (lf 68726792429645) (lf 1376323)) (node (lf 127004935774343) (lf 123709085556881) (lf 679987) (lf 139652339056726)) (node (lf 11879653521) (lf 14832853147) (lf 572024230268092478) (lf 11879653521))) (node (node (lf 13892722831) (lf 1859779) (lf 1876069) (lf 3162451)) (node (lf 4093911061) (lf 7315529805) (lf 9298226494919463764140) (lf 117659824472116)) (node (lf 1925293) (lf 14430134419) (lf 16980582645) (lf 15435915366)) (node (lf 32988905898004) (lf 8389402717) (lf 141304224751857) (lf 32988905898004))))) (node (node (node (node (lf 548869) (lf 4161159206) (lf 139103322218715) (lf 141303956250849)) (node (lf 26940249612297) (lf 11953940561512599404548) (lf 468429893160960036) (lf 3293535)) (node (lf 10805797015) (lf 7315628109) (lf 69826572574799) (lf 15772057652)) (node (lf 3288703013) (lf 50583239802900) (lf 16980549813) (lf 139653412798566))) (node (node (lf 4630585349) (lf 16845856923) (lf 69825498701903) (lf 3244301)) (node (lf 3556941843) (lf 14430101703) (lf 131407143297191) (lf 98965710602256)) (node (lf 417827) (lf 7449862223) (lf 140203773255855) (lf 1597547)) (node (lf 4228259887) (lf 47834259308566) (lf 8523833403) (lf 4228259887))) (node (node (lf 2617319431) (lf 8523341883) (lf 17114587355) (lf 3309867)) (node (lf 98966046916740) (lf 118761216065732) (lf 1941739) (lf 14362632278)) (node (lf 125906229502117) (lf 12396644407632502292496) (lf 1153054011731837136) (lf 136353669906516)) (node (lf 62125695672337) (lf 16711885013) (lf 9445872513899808129212) (lf 62125695672337))) (node (node (lf 9731907719) (lf 2105505) (lf 9445746397716005191888) (lf 3227975)) (node (lf 2147663892) (lf 1794253) (lf 132507057823949) (lf 15302197348)) (node (lf 11879653541) (lf 1728595) (lf 2007251) (lf 131956428636256)) (node (lf 3959857203) (lf 1810525) (lf 9445881518900173848766) (lf 3959857203)))) (node (node (node (lf 1204357) (lf 1482921) (lf 139103322218701) (lf 3162371)) (node (lf 7674638256168252850312) (lf 15369674949) (lf 1062975421309026468) (lf 3342691)) (node (lf 999903581619536014) (lf 14832738501) (lf 69826438094895) (lf 139650057355316)) (node (lf 7315234853) (lf 121510330671253) (lf 17114800375) (lf 16644923512))) (node (node (lf 9463472261) (lf 68723570860085) (lf 12913288357382577635406) (lf 3227941)) (node (lf 172037) (lf 14430036103) (lf 1108012517094375590) (lf 123154966773776)) (node (lf 1466531) (lf 14966972615) (lf 9372026984762365821102) (lf 16644595832)) (node (lf 7449468967) (lf 8191327264458147414166) (lf 17114816731) (lf 7449468967))) (node (node (lf 4765048839) (lf 17114325179) (lf 17114587343) (lf 3309873)) (node (lf 188435) (lf 118761216065672) (lf 1941613) (lf 1335403)) (node (lf 8412526040113556504708) (lf 14027448465) (lf 1153054011731607728) (lf 125358687682646)) (node (lf 97318524493969) (lf 6241869907) (lf 69827243663423) (lf 97318524493969))) (node (node (lf 11342585993) (lf 565315) (lf 9445746397715736690848) (lf 3195211)) (node (lf 1269787) (lf 1925327) (lf 132507057627309) (lf 16107503728)) (node (lf 792726454291169416) (lf 6107619411) (lf 2023603) (lf 126459138850916)) (node (lf 12550824083) (lf 68725718605909) (lf 17249067261) (lf 12550824083)))) (node (node (node (lf 1335431) (lf 16644473000) (lf 1135030266232520908) (lf 3252619)) (node (lf 3025491222364862709779) (lf 117111747289221) (lf 1892455) (lf 3211631)) (node (lf 794657) (lf 15906480269) (lf 140203907735783) (lf 14362894422)) (node (lf 15906250925) (lf 9002984002601856041108) (lf 17114783959) (lf 17047576702))) (node (node (lf 10000375941) (lf 8389107765) (lf 123710025162959) (lf 3211559)) (node (lf 5704425477) (lf 8486466157489704943750) (lf 66527500755045) (lf 139647641436176)) (node (lf 55528894275589) (lf 16040714383) (lf 508967238281003056) (lf 17047249022)) (node (lf 11879702695) (lf 9076798001593970114710) (lf 68727664902236) (lf 11879702695))) (node (node (lf 13355786375) (lf 17114325179) (lf 53332689952801) (lf 3277119)) (node (lf 712727) (lf 745549) (lf 68727060930637) (lf 16912769148)) (node (lf 6912532487) (lf 16174948557) (lf 1007667) (lf 131955757547606)) (node (lf 132503030833321) (lf 4501428942933745877018) (lf 69827176546366) (lf 132503030833321))) (node (node (lf 112161729912964) (lf 1614019) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 14698373275) (lf 1679437) (lf 139104127393965) (lf 12080144436)) (node (lf 10994736881380318609442) (lf 14698586323) (lf 1859795) (lf 136354743648356)) (node (lf 32988906012708) (lf 6510321749) (lf 141304358904033) (lf 32988906012708)))) (node (node (node (lf 873787397950718084) (lf 8254906427) (lf 53332690034775) (lf 3178761)) (node (lf 12013723795) (lf 56630687948871) (lf 495453140528414790) (lf 3187075)) (node (lf 1843361) (lf 7449747535) (lf 140203907735727) (lf 15302418532)) (node (lf 15906349229) (lf 52232641470535) (lf 8523849851) (lf 138555109113976))) (node (node (lf 13221798021) (lf 12685058221) (lf 15101321423) (lf 3162411)) (node (lf 5704687637) (lf 14564335813) (lf 893035) (lf 12080930868)) (node (lf 125905692598437) (lf 62127843434513) (lf 141303419363565) (lf 126458065109076)) (node (lf 16040583343) (lf 15101272279) (lf 139104127525053) (lf 16040583343))) (node (node (lf 13355901063) (lf 1548465) (lf 53332622835744) (lf 3293509)) (node (lf 14429642887) (lf 876623) (lf 68726792429613) (lf 1597608)) (node (lf 783718705347707014) (lf 16175079633) (lf 67076786634802) (lf 125359358771296)) (node (lf 16174686377) (lf 14967070875) (lf 9445881521099734106334) (lf 16174686377))) (node (node (lf 113811198713999) (lf 1613893) (lf 57731139018789) (lf 3277139)) (node (lf 6241394709) (lf 5436448781) (lf 1957999) (lf 123157382692916)) (node (lf 1433763) (lf 14698569875) (lf 16712114405) (lf 15772467302)) (node (lf 12148056213) (lf 68725718556749) (lf 17249050873) (lf 12148056213))))) (node (node (node (node (lf 548871) (lf 4161159190) (lf 139103053766869) (lf 17249018097)) (node (lf 2951695242168969052168) (lf 14295867589) (lf 486445941139210276) (lf 3318163)) (node (lf 12819112087) (lf 14027432133) (lf 69826572574767) (lf 131953475846196)) (node (lf 4094042157) (lf 46734747664404) (lf 16443547861) (lf 16107044971))) (node (node (lf 2483200005) (lf 9224227824150620029082) (lf 69825364451415) (lf 3326221)) (node (lf 5704425491) (lf 15503843527) (lf 1108016365720846534) (lf 13087408144)) (node (lf 811043) (lf 14027448519) (lf 9372026984762366017742) (lf 16107044931)) (node (lf 7449485359) (lf 51682885550102) (lf 17114833147) (lf 7449485359))) (node (node (lf 4764803079) (lf 8523341871) (lf 140202699579599) (lf 3326251)) (node (lf 116560313360530) (lf 972891882010476680) (lf 1958123) (lf 15033720928)) (node (lf 125906229436549) (lf 12396716465226540220432) (lf 1153054011731837104) (lf 138552693194836)) (node (lf 1369121227842879504) (lf 16711950553) (lf 9335178535360133824700) (lf 1369121227842879504))) (node (node (lf 11342520455) (lf 17248428193) (lf 8302034753247350751392) (lf 3293511)) (node (lf 1476558856) (lf 1925325) (lf 132507057823917) (lf 15436415078)) (node (lf 97318121808009) (lf 5839167571) (lf 2056439) (lf 136354475212896)) (node (lf 483379) (lf 53332555817045) (lf 9408965512754617893054) (lf 483379)))) (node (node (node (lf 1335429) (lf 2039989) (lf 139103053717709) (lf 3187075)) (node (lf 7674638256168252833928) (lf 14295801989) (lf 1099004218327990436) (lf 3309933)) (node (lf 999903581216882830) (lf 15906480325) (lf 110620845065368920025317422) (lf 14227767363)) (node (lf 7315365933) (lf 9003002018649834406084) (lf 16712130791) (lf 16912449643))) (node (node (lf 10000343173) (lf 8389107771) (lf 123710025195735) (lf 3309861)) (node (lf 434197) (lf 15503777927) (lf 1108016365720617126) (lf 15771762704)) (node (lf 1859747) (lf 16040714439) (lf 9372022478413690945710) (lf 16912449603)) (node (lf 4228243471) (lf 9076798002144061571222) (lf 17114816699) (lf 4228243471))) (node (node (lf 9597689991) (lf 1564847) (lf 1843297) (lf 3326257)) (node (lf 5838659603) (lf 118761216049288) (lf 68727060930661) (lf 1925283)) (node (lf 1368103) (lf 132506252353743) (lf 1153054011597390000) (lf 126458199326806)) (node (lf 132503030849705) (lf 8255152219) (lf 69827243532351) (lf 132503030849705))) (node (node (lf 756683911430455428) (lf 581699) (lf 9445746396616225063072) (lf 3244363)) (node (lf 1270064576834265106) (lf 1794243) (lf 139104127590605) (lf 16644374648)) (node (lf 876589) (lf 5839151123) (lf 2056419) (lf 15301697636)) (node (lf 837768498751226002) (lf 8389369947) (lf 141304358969585) (lf 837768498751226002)))) (node (node (node (lf 1597575) (lf 4228358203) (lf 1135028616763703500) (lf 3293443)) (node (lf 10134659219) (lf 125908377182341) (lf 57731273252903) (lf 3285391)) (node (lf 6509830161) (lf 1695823) (lf 132507192058063) (lf 15033172035)) (node (lf 11611185293) (lf 9003002017000365523092) (lf 16577781975) (lf 136355548954736))) (node (node (lf 11074117765) (lf 8389107757) (lf 140202833862871) (lf 3227943)) (node (lf 5704687637) (lf 14027382981) (lf 66528037642343) (lf 1376291)) (node (lf 10773132750418740527108) (lf 8781650092566125265038) (lf 4169459615997977296944) (lf 117661971955796)) (node (lf 16040468655) (lf 123709622509781) (lf 68727664902204) (lf 16040468655))) (node (node (lf 11208351879) (lf 17114325167) (lf 53332555735073) (lf 3350935)) (node (lf 5838659603) (lf 876621) (lf 68727060930605) (lf 17046986878)) (node (lf 10847144907794593103878) (lf 14027432081) (lf 811091) (lf 136353804124246)) (node (lf 11879686289) (lf 14967087323) (lf 69827176415294) (lf 11879686289))) (node (node (lf 9731956871) (lf 1630403) (lf 15504023779) (lf 3211601)) (node (lf 119859250946194) (lf 5436448837) (lf 8855504637150434525356) (lf 13087703092)) (node (lf 1433773) (lf 14295916691) (lf 1859763) (lf 138553766936676)) (node (lf 32988906012692) (lf 68725987057741) (lf 17249067249) (lf 32988906012692)))) (node (node (node (lf 1089541) (lf 12819341499) (lf 69825498701915) (lf 3211529)) (node (lf 7748434236364146507923) (lf 56630687883271) (lf 495453140528414758) (lf 3219847)) (node (lf 15100813457) (lf 6375989319) (lf 132507191861423) (lf 15435874371)) (node (lf 15906218125) (lf 52232641372183) (lf 8389615707) (lf 139654620758136))) (node (node (lf 7231862348606289805445) (lf 16980091061) (lf 17114603743) (lf 3195179)) (node (lf 46732801122309) (lf 14027366537) (lf 909419) (lf 1335363)) (node (lf 99517145063557) (lf 62128917192781) (lf 132507192107217) (lf 14227955796)) (node (lf 16040452239) (lf 136904298930391) (lf 9445872513900345131228) (lf 16040452239))) (node (node (lf 13356032135) (lf 1548449) (lf 53332488618016) (lf 3342661)) (node (lf 117657878806662) (lf 12175328519692063703106) (lf 110016382146554406048989228) (lf 14228455508)) (node (lf 1035923583015338118) (lf 15101206673) (lf 2023669) (lf 126458870415456)) (node (lf 132503030800529) (lf 14698569883) (lf 9445881521099734106302) (lf 132503030800529))) (node (node (lf 927837190414786694) (lf 55531042086981) (lf 59930162274341) (lf 3293523)) (node (lf 6241624097) (lf 6241755205) (lf 69826572574823) (lf 125356405981236)) (node (lf 1925295) (lf 1744981) (lf 16712114389) (lf 131956831289446)) (node (lf 9002857884217955877012) (lf 8389369941) (lf 141304224686305) (lf 9002857884217955877012))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8e14e84210741 0xe8a3d2c59d0bad 0x154c1c147a786ce 0x9440c147a98b6a) (w 0x154c2eb47ab849a 0x1ebe2fc846e8f5b 0x17162e485610b89 0x78c2e4c0b703ed)) (q (w 0x165422383aa8f63 0x12842ac82088f67 0x1ede05b80e48f6b 0x123624685630925) (w 0x1834307862b0271 0x35407244938012 0x15ac2b885dc8f73 0x1ef62aa82068f77))) (q (q (w 0x1efe21e843305e5 0xe423e0c55b0745 0x81a1c8c3990aca 0x169c2df439983c6) (w 0xd9c1c247c38b06 0x1f1e2ca83ae8f8b 0xeb61d6856b0765 0xe521d9c435054a)) (q (w 0x1f2e06187c9851e 0x18e23e6c0af03ed 0x4743b446398d2e 0x92c12781828f9f) (w 0x1f4e239849c8fa3 0x1f562d385ed0b85 0x1e823ebc11d0ecd 0x19b23ecc5f30bfa)))) (q (q (q (w 0x169c2e147db8d3e 0x8fc2c287d48fbb 0x1f862bd85988fbf 0x47421f85f908d1) (w 0x1f9625b85388fc7 0x43a3f3c2530bc1 0xaac256410f84a6 0x1fae15583b08fd3)) (q (w 0xeba3f6c59d0ba5 0x154c2e947ef8872 0x1fce143838e8fe3 0x17523fac367070d) (w 0x169c2e047f78b3a 0x5043b881828ff3 0xeb209dc1290276 0x17ac3ee47fb855a))) (q (q (w 0x1ff60f181f88fbb 0x6ae0d781ab0409 0x8120d7c2870721 0x160c3a247ff829e) (w 0x160c37c48018af6 0x1a1c33948038b0a 0x20160ba82df0c8a 0x904263851d0305)) (q (w 0xab400e48078476 0x202e2c185c29013 0x170a406c23f0b85 0x40c08083e50452) (w 0x5d430d86468203 0x203e2d581828c8f 0xb32408c4ff0bb1 0x72409c2cb060e))))) (q (q (q (q (w 0xec2396c6d30e5a 0x9dc4044815855a 0x205e2d185d69013 0xe1a40cc5a907c5) (w 0x19140ba481b8ab6 0x160c20587dc8c8b 0x207e1ed8468903b 0x1512410c32f0a5d)) (q (w 0xc341794823861e 0x11b4237832d07ae 0xfec11a85b8904b 0x20a626785ba904f) (w 0x15e2415c1e303ed 0x184167482d87b2 0x16742dc482f8672 0x20ce146848e9063))) (q (q (w 0x1a5241ac55b03ed 0x143e28782df0fb6 0x184a34ac5a70bb9 0x66427c48378d36) (w 0x19ba41cc489091e 0x20de16f8009106e 0x19ba41dc1e303e9 0x1544241483d8d36)) (q (w 0x21062778488907f 0x210e0f685ab0af1 0x812422c5590409 0x186c30c484783c6) (w 0x186e13e84888c33 0x16d206fc09b01bd 0x2f41c248498b3a 0x84c370484b87ea)))) (q (q (q (w 0x15340ca8544909b 0x15fc1dd8598909f 0x214e1e2859890a3 0x53c10548558afe) (w 0x151442784fa90af 0x6d40b1815c90b3 0x216e2d7818282c7 0x108c42ec0d5074d)) (q (w 0x2186379829b10bf 0x1172431c3c50dbd 0xce422f48658686 0x1854309800890cf) (w 0x18562be84888c27 0x21a60fc855b0709 0xd9c435c0d50749 0x21be06580e490db))) (q (q (w 0x1ff2438c1590305 0x133c2da4873816e 0x21de10986d890eb 0x16d2320c64102e9) (w 0x120243cc3850aa6 0x19bc16f487b8aa2 0x8e611c81828cdf 0x210a43ec4f30915)) (q (w 0x2dc0fc484386f6 0x2206278848a90ff 0x22441c5550bad 0xe12306c60f0c1a) (w 0xa6c435460f87ea 0xfd422d488586ce 0x222608a845a910f 0x167443a488b87ea)))))) (q (q (q (q (q (w 0x216e265885a911b 0x2132447c4450bcd 0x392442c2ab110a 0x224e06588918142) (w 0x177a44ac0b10c1d 0x4ac0b148978b4e 0x22661b383a482c7 0x1b8244dc1e30411)) (q (w 0x15ec2cc83bb10c2 0x5740dc86df112e 0x17c095858f0426 0x1cda430c885094a) (w 0x17f4430489d8556 0x227e03080e890c3 0x822450c2ab0eb5 0x1bca451c75b01aa))) (q (q (w 0x156c10448a58422 0xa5c24748a7874a 0x22ae06a88a69153 0x22aa456c0b301d5) (w 0x2274457c14f0536 0x217c3ac4885910a 0x22c62ce8826913b 0xa6c43082ab113a)) (q (w 0x22762aa85b890c3 0x21ac45048b383ee 0x1f6414d88270aa6 0xe5a3ecc8610be6) (w 0x108c37948618142 0x37c08648a18dc2 0x22ac37d40df8216 0x83c14d814f0fb2)))) (q (q (q (w 0x22142c782ab10aa 0x22161fa87c48fb3 0x4222e4c2350b91 0xdcc1d748ab8132) (w 0x8941118578916b 0x135c11985b68447 0xb7c3ed8682844b 0x8e2216c42d0fb7)) (q (w 0xf1c3714239847a 0x177c2b08599047b 0x17c095815d0372 0x1f64252858f0426) (w 0x215443687488373 0xa6c2c782ab0eb6 0x10e423341b98372 0x53c15588a2894b))) (q (q (w 0xc3c245486d83c6 0x229438648a3891e 0x78c3e6486d90da 0x6e42f9886c914b) (w 0x8d41ff85b88373 0x1534185854690db 0xe942ab849c916f 0x2c41ff87c49173)) (q (w 0x22f603c808c9177 0x60a45fc4ff0ba5 0x10d41d548c18a46 0xde421783aa9187) (w 0x231e1bd83b0918b 0x232611f87910471 0x127a465c43f0bc1 0x105c23248cd88e6))))) (q (q (q (q (w 0x14242858804882f 0x23462ab84a0919f 0x11ba469c5510939 0x235e20688d586a6) (w 0x1efe37b87050f7d 0x16da46cc43908d9 0xa6c25648db899e 0x23441d248dd829e)) (q (w 0x22d61db88b491a3 0x1cf246fc4e30b81 0x12b2470c74309fe 0x165c25848e380aa) (w 0x239e185846e91cb 0x22474c35d0a99 0x10bc1d646198c32 0x23b621b83ac91d7))) (q (q (w 0xb32477c35d0a9d 0x10dc3e348f1855e 0x23d627f853491e7 0xcda47bc4730941) (w 0x216c2ef433780f6 0x23ee205839291f3 0x23f627282890911 0x23fe120823b0305)) (q (w 0x216a480c477094d 0x240e2f285e10a3a 0xa1416f883d0cb5 0x60c12a85e0907b) (w 0x159c2f2425590b6 0x4b40f745e38bc6 0x14be263852e83df 0xad2293c4c70a4d)))) (q (q (q (w 0x131c29542b584ee 0x14a626385288a57 0xa6223cc27b08f1 0xef41d9429984ea) (w 0x576095815c8767 0x14b20afc12b02bd 0x131427b452d898e 0x13e626284f889ef)) (q (w 0x52a27dc4c509f5 0x4a40a4414b8252 0x536094814c8293 0x21422f2c4c71041) (w 0x12f427048218b22 0x137e25e84de89c3 0xdc2091c12302ad 0x9b4142415784e2))) (q (q (w 0xa8613782a0850b 0x4da151c26f0545 0x12fc28841378242 0xa0e136828286e3) (w 0x11d2288c4bf0a25 0x48409c44758982 0x144e2c388328273 0x22a2419c5811101)) (q (w 0x9d441248518b0e 0x220625f88ce904b 0x22249c1210925 0x184400446178c2e) (w 0x184631e81748013 0x5d231ec63f02e9 0x19ac16f41758c86 0x190e33682de8c7f))))))) (q (q (q (q (q (q (w 0xb7a335c67105bd 0x19d416f466d8ce6 0x19c633f815685bf 0x55a339c67d02ad) (w 0x19ec0ab46758d02 0x19ee346847482af 0x11d233ec68b08e9 0x1a7431944758d12)) (q (w 0x198634e86608c67 0x184233fc69d0d25 0x1a7431f46118d3a 0x55e34e81568c7f) (w 0x2223ac69d08e9 0x1a7c31e40098d3e 0x190e34f86428c7b 0x188233ec69f0cf9))) (q (q (w 0x1a6c31646218d36 0x18de34d86368c5b 0x199232dc69b0cb5 0x1a5c0ba46658d36) (w 0x19ae34b866a82eb 0x1972311c6870c45 0x1a1c333465d8d0e 0x1a0634386848ccf)) (q (w 0x19b230bc6870c2d 0x1a1c338466d8d0e 0x18c632b86308ce3 0x193a313c6570c4d) (w 0xba400e464f8cae 0x9e613c801c85d3 0x7213ac2750039 0x9ac00e46578e4a)))) (q (q (q (w 0x9de13b801c84d7 0x7213dc27b0039 0xbbc00e42e385c6 0x1a1636e801c85df) (w 0x72343c71d0039 0x1cc400e46898e22 0x1a3639a801c8d17 0x72349c7290039)) (q (w 0x1c8400e46978e2a 0x1a7638c801c8d37 0x7234fc6f70039 0x6c179401d8d4e) (w 0x1a9e36082f28037 0xbca008c01105e5 0x1b3c3534017802e 0x11e6097847885e7))) (q (q (w 0x9aa32bc6cd0cad 0x4bc13d426b8d7e 0x19ee093867a84f7 0x19f223ac12708e9) (w 0x1ae43424127824e 0x1a1636486868cfb 0x1a2a343c6c30d11 0x1b5c34646898daa)) (q (w 0x1a3636886928d17 0x1a6a349c6c50d2d 0x1b1c34e46978d96 0x1a7635e869e8d37) (w 0xb3a00ec6a10039 0x1cb234fc35d051a 0x1e3400880170036 0x1a9e0ce85c28d43))))) (q (q (q (q (w 0x13fc38046c189ee 0x12e437f46dd8e0e 0x12e43cd46f78e0e 0x12e43bf47118ef2) (w 0x1b042df4715896a 0x1c661dc83948d83 0x1c7624185510b69 0x1c861b58369106d)) (q (w 0x1c961fa80b10711 0x203a394c81b03ed 0x1cc62e285c3032a 0x60a39ac5a70bc1) (w 0x184a0ebc1d703a2 0x107c40b480f819a 0xcec19f82de902f 0x22a62688532906f))) (q (q (w 0x233e25e84bf0a69 0x2416336868f09c1 0x241e06681e9040d 0x21ba484c32505bd) (w 0x107c22d490b8222 0x1cd2487c3e7121b 0x1cd2488c5950896 0x13343fc49138b2a)) (q (w 0x245e2ad8206922b 0x244a48cc07b0115 0x246e2f6844b04a6 0xe4a486c3eb1219) (w 0x30c135491d8772 0xc442e1491f8182 0x248e15287b29243 0x1a82492c40f0fe5)))) (q (q (q (w 0x1272493c4490886 0x812494c47309fe 0x5c34542058aaa 0x1cd2495c7950022) (w 0x94c134492d8bda 0x24c619f845e925f 0x1fea407c0d1101d 0x133c24047fb81ba)) (q (w 0x9cc38d872f1267 0xfcc22f493584da 0x24e62ce88da926f 0x24ee26783f30e39) (w 0x85c12481750ca9 0x1956121826882eb 0x205249ec4c30b69 0x79c2ae481581ba))) (q (q (w 0x8bc2d085b8927f 0x250e12985e69283 0x1cb23e5c58b0f95 0x17524a2c0db01ba) (w 0xe0a4a3c1a5034e 0x1fe24a4c27104da 0x8144a3494b8bda 0x24ba102c1a50346)) (q (w 0xaac1d5494d8bee 0x186432f494f8b2e 0x254613680290506 0x254e1b983b9075d) (w 0x24f24aac5e90d29 0x46c4a6493d897a 0x12e02584a0929b 0x1c824abc4730905)))))) (q (q (q (q (q (w 0x25241c2838904fe 0xc7c192849c92b3 0x12e024804a92b7 0x12024aec5150a99) (w 0xb541a3495f88e6 0x28c309496185b6 0x180439349638cde 0xdcc48e49658e5e)) (q (w 0x7fc2b985c2923b 0x174a2b9c585047e 0x1e6a4b3c4c3097e 0x25424b4c5ed0c02) (w 0x17dc3d043818702 0x129a4b4c9690f32 0xd84164496b8556 0x117418e85d292db))) (q (q (w 0x61c2db496f884a 0x21ec2db497189ba 0x25ce01e827490f7 0x137626e883f12e1) (w 0x4400d80170d09 0xdcc1dc87ea907f 0x8fc36a88c892e3 0x25ce09489729193)) (q (w 0x25d6065841b0759 0x1cc1a386270cf1 0x16942ea42fd85fa 0xe541868414868f) (w 0x25de13a83948c4f 0x1ea24bcc01b04ed 0x137a3d4c2f705f6 0x19ba4bdc66d0d1e)))) (q (q (q (w 0x1454254497d8cca 0x4400b869292ff 0x179a4c0c7530036 0x249c1d649838ade) (w 0x1eac4814945928a 0x1eac47c49858bee 0x23e62fb81d903a6 0x7844c3c11b04d1)) (q (w 0xee41b9894e9313 0x262e15582cc929f 0x26361a583550d41 0x17024c7c2eb0829) (w 0xc6c22d49918b56 0x146628c84ae9327 0x240a4cac01712e5 0x107c336425784ae))) (q (q (w 0x107c337466d884a 0x6c4954903884a 0x144429a492b8f2a 0x26661f9845a932f) (w 0x60a4cdc34108bd 0x12b20ecc1d903a6 0x25e24cec3b50aea 0x1a324bcc2a5055a)) (q (w 0x267e3c4801b002e 0x1f2a4d0c0c104ed 0x167c2da49a386e6 0xa9422483aa934b) (w 0x204c14c82ca934f 0x129c0dd815c9027 0x132423c49a9895a 0xb3401982c488f3))))) (q (q (q (q (w 0x26ae14c82c48067 0x14aa4d6c0c10729 0x244c34a89af837a 0xa2c1ab82c69227) (w 0xdec13c49b180d2 0x13a420787c29367 0x26de03c808a936b 0x26e62c685ef0b31)) (q (w 0x179a4ddc9490e1d 0x256c22e49bd8896 0x264e4c9845e92b7 0x203c4dfc1550411) (w 0x270632286410c2e 0x270e24e81550541 0x271618e83190939 0xb4045495b92b6))) (q (q (w 0x2d41c449c7811a 0x6e425449c98502 0x6e62c685cb094e 0x104e20c82e50825) (w 0x1d20a5c28d0295 0xb6045808d005a 0x11b220cc075011d 0x273621e89cb8692)) (q (w 0x64c01a831300e9 0xad201ac089011a 0x15fc1ca4313865a 0x27462ff85be939f) (w 0x23e24e9c4e30b7d 0x123247cc5930a2a 0x14c47149d5899a 0x238e272854e80a7)))) (q (q (q (w 0x275e37284b90dd9 0x117a4ecc5ed112d 0xa3c0a549db8686 0x277619c82c88297) (w 0x277e30686590509 0x1b9c4f0c4b70dd9 0x129c3ec84a893c7 0x52e0a583908fb3)) (q (w 0x279606180c10cf9 0x174a4f3c1c10a69 0xdcc1c749e98a0a 0xf0c146838e93d7) (w 0x52e1e1814a93db 0x120a4f7c3390a71 0x116a4f8c4730966 0x11b24f9c3e9083a))) (q (q (w 0x27de1de89f586ba 0x27e61e583d10709 0x27ee138826f10d5 0x24d638d84b91269) (w 0x9b413880b7070d 0x9c4058838693fb 0x167439749ff84da 0x28062fc86030e66)) (q (w 0x280e1c7803b0725 0x84c36d4a058afe 0x282608a80e4940f 0x2522505c11508bd) (w 0x2bc072494987e6 0x1c3a507c115141b 0x78c2ae4a118e4a 0x285613982711427)))))))) (q (q (q (q (q (q (q (w 0x1bd250bc51d0bc5 0x1cca50cc70f13fa 0x1c9c2ae85f70b3a 0x16c41398271126a) (w 0x1c7c25a849c9437 0x1ccc2ee84fd0a2a 0x24d4393855d0b3a 0x16c4139827104de)) (q (w 0xef42324a1d8e36 0xec0624a1f86ba 0xf7c1c9838f0132 0x21ac3894a2187b6) (w 0xebc2af83929447 0x1cbc50d8a1c944b 0x286e2af85830b0e 0x288250ec5950fcd))) (q (q (w 0x1c3c3898a1b0772 0x7c40f189fd13f6 0x281c39583dd07c2 0x167450e873287c3) (w 0x287610686da9437 0xf861f08a218dea 0x9c413783b91445 0x1202513c3931447)) (q (w 0x28a6139826d0972 0x28662c185851431 0x1772515c2a7094d 0x24fa516c5930a2a) (w 0x165c4b54a2f8436 0x28ce21d85e29463 0x28d600d801104d5 0x52251bc28d0729)))) (q (q (q (w 0x165c3f54a398332 0x28ee22685e28fd7 0x20c17e4a3d8a36 0x4cc075810308be) (w 0x1c5c51481150ffa 0x17041f2840b099a 0x1c6c00282d90b86 0x1c7a16cc9fd0e1e)) (q (w 0x39449480cb0fd6 0x1ccc25c81151446 0x180c2f689650e2e 0x1c6c13785b105b2) (w 0x1c3c4fd871306e6 0x8d4397858313fa 0x1c3c057882b0452 0x78c2ae859b13fa))) (q (q (w 0x1bd4076827304e2 0xcc4d542d9943a 0xd741de84e905fb 0x9042e049ab91de) (w 0x28fe27885810b4e 0x17b451f87ab1221 0x289a488c7230d7e 0x170c11080f70132)) (q (w 0x27f438783730b0e 0x157207bc9fb0e26 0x88613982710b36 0x1894520c62d0271) (w 0x117c118808300e6 0x1ff407581f70202 0xf942058717022a 0x3b4169800501ee))))) (q (q (q (q (w 0x161c11080af08f6 0x1ce0f189fd0e1e 0x1c7c27f84b70939 0x288c07280cb0fd6) (w 0x180c4b28717022a 0x9cc13780af00e6 0x244439985b106e6 0x27ec38989fd0e1e)) (q (w 0x20e11a81f680e7 0x40639780f7815e 0x1bd40f182d900e6 0x1c4a039c3e1143a) (w 0x144a169c9fb077a 0x160c47d42d988ee 0x18964ff870e87c3 0x244610380cb0fdd))) (q (q (w 0x1ce0398a070e55 0x290e2c883bb075d 0x1662522c9fd0e1d 0x4543dc4a478b1e) (w 0x292e0f180f69493 0x29361c9830d0729 0x1272313c6270725 0x10e43894a4f89fa)) (q (w 0xeac02e83ae94a3 0x295618784f694a7 0x16441b983bb14a5 0xefc302859894af) (w 0x138c24543bf8b22 0x15f4029881294b3 0xabc2cc85630afe 0x1192409c58f0016)))) (q (q (q (w 0x26bc2f04a5b887a 0x35410349af8bba 0x297e146848894bb 0x1c62530c1df0a99) (w 0x161c51b471986e6 0x24962c18924946f 0x2192531c3730772 0xa1c1624a658232)) (q (w 0xf7c1ed839294cf 0x29a622487fa87bf 0x274a535c3b90759 0x239c2e249d38b02) (w 0x10e41de87fa91cf 0x20e0f1808294db 0x1fda1eec3dd103d 0x10fc235481f89fe))) (q (q (w 0x29c60ee854e94df 0x28d2539c94f0e3d 0x138c4c84a35802e 0x28d63918a349323) (w 0x28da53ac19f09f1 0x11dc2474a7786ee 0x29ee21e846694f3 0x237a406c6031019)) (q (w 0xcac2f148df8b02 0xdd447d4a7d8652 0x7dc53e80a1146a 0x67418582290f56) (w 0x1afc2c187c30fba 0x23ee0f181010e46 0x170c3e6c2290f99 0x1ccc2ce872f0b06)))))) (q (q (q (q (q (w 0x28542cd81e311f6 0x11944fd8a5091f7 0x18941698a0111f6 0xb4e50e86f5142a) (w 0x1894169840b0201 0x40650e86f503c6 0x20ac11482210b8d 0x15c42df422183c6)) (q (w 0xc1c185838f05a7 0x78c2e448fb8b06 0x28760ce84f89403 0x152a528c3e508bd) (w 0x133436d84fd03ba 0x9bc25a8481093a 0x281c395827304da 0x26440ec854e8a97))) (q (q (w 0x1c7c2a5871b09c6 0x116c19c841b129e 0x1afc1f2811508be 0x27ec38985830e46) (w 0x40438b89ff0e1e 0x1c7e1a5854c8a97 0x7640c18a7f8a3e 0x16ac27584e9146a)) (q (w 0x152c2e185c50b52 0x1c3c2c187230d7e 0xcac2a3454b93fe 0x1bd2541c54f1503) (w 0x152c114823f114a 0x152e298872f12ca 0x116c2cd841b1435 0x1c4c1fd81150b72)))) (q (q (q (w 0x152c080871713f6 0x16b4511862692cb 0xdcc2d882530bc2 0x259411a86f50b16) (w 0x116c20d89ff0e1e 0x1ccc2ca811507f6 0x40438b89fb0e26 0x1640874a1b8a96)) (q (w 0x247c07280cb076a 0x1bd420d8a1b0142 0xfec11a811508b6 0x1c3c1b9807312ca) (w 0x1c4c399859513fe 0x152c080871713f6 0x40408a871680e7 0x167450a8a20821f))) (q (q (w 0x1ce2a5807312cb 0x1cc2fb89650e65 0x20bc22f40738a96 0x20be08a854b81d6) (w 0x28dc1c780a107ca 0x288c2c3828d06e6 0x25244fd870f0e26 0x152a4a4c1010e2e)) (q (w 0xe541c780a107ca 0x1894511828d06e6 0x28644fd8713021e 0x40438b89490e5e) (w 0xd0c20d845c821f 0x188c0658063075a 0x45431780e501d6 0x288c48f8137055a))))) (q (q (q (q (w 0xe1c110870f0dea 0x1c00282710142 0x1c4c51484d3099a 0x121449a8a1913f6) (w 0x9b413981010e2e 0x1c6c03987270972 0x16503872b021e 0x27ec3898373144d)) (q (w 0x1c9c08789351432 0x14503872b00e6 0x9b408087171422 0x24a420d8a72800b) (w 0x248c08a873308b6 0x298c1b98407146a 0x141f289bb1446 0x12e44fd89350e26))) (q (q (w 0x1cc393810f0e36 0x1cac080871704de 0xa341624005940e 0x1ce152834b000f) (w 0x151a080c1310919 0xa344f5410f8a3e 0x147e1bc83ae8443 0x12222a5c5750911)) (q (w 0x15942ba848f1472 0x18961ae82ce8c47 0xe3a1b8c1ad06e1 0x1f0a38bc40b0b06) (w 0x177238dc40b0bd6 0x65c0a44733886e 0x3c60788226832f 0x82248fc069058d)))) (q (q (q (w 0x6c34349358f82 0x25263a080170022 0xeb41d782b31365 0x6dc29649658b2e) (w 0xcbc02a82b4836f 0x129a4d9c2c5059e 0xf2c16f49bb8b26 0x165c4b849eb860a)) (q (w 0x14542c984ae92e3 0x914123880493f7 0xcde1a6833693ff 0x5a455c0971155) (w 0x81a503c34906a6 0x60a508c0d50f82 0x170c2df819d043e 0x1e24008899e843f))) (q (q (w 0x9c30c89ea933f 0x7d42dc81f70b6e 0x8862c38220942b 0x1fca50cc2330b71) (w 0x290432047f38812 0x28860c685ba9437 0x6fe0df83350a55 0x14ae1198a2103e9)) (q (w 0x364104804d0749 0x268e1dc89a29443 0x1172511c4cf0e39 0x1fc41d14a278232) (w 0xdcc1dc8a368fe3 0x28d62ba85129453 0x290628a8593112d 0x1c924b5c47712d5))))))) (q (q (q (q (q (q (w 0x108c2e94a7384fa 0x164c2f04a858b3a 0x14660ac8518950f 0x3aa35bc20d0d6d) (w 0xa341cb4a898226 0x146c38f4a8b8b0e 0x56c15784ac8e3f 0x16342f98598951b)) (q (w 0x2a3e2bf83c50be7 0x6e2548c30b0911 0xfc449841b98a2a 0x48409281f89263) (w 0xb12090c6b70d76 0x2840fd41258672 0x23fa54ac2291527 0x73445e4a978a3a))) (q (q (w 0x22f6194846e839b 0x1adc35d80af0241 0xd741e1846e8243 0x106c19c845c8d6f) (w 0x153c195852e8d77 0x10344734a998a8e 0x1986330865891cf 0x19ea54dc5870725)) (q (w 0x9cc23a467b84e6 0x49e139812688eb 0x290a139c31514e9 0x17b451f4a4386e6) (w 0x29062f48a40947f 0x1a7a110c3b90441 0x12d447b469f8786 0x29d625a88cc91ef)))) (q (q (q (w 0x1f620f0c1e11299 0x161c4f647d98b1e 0x23ee18488fa929b 0x20324c8c5811321) (w 0xee4039480d8b0a 0x27ae25e89ea80e7 0x255a494c4b31251 0x12f44824957896a)) (q (w 0x244e2ca8912920b 0x1372499c4b91265 0xb844c744dd830a 0x26ae2ff89aa931f) (w 0x36063800d0191 0x31e2558569095d 0x1ac2064c3fd0f51 0x231a255c6ef00da))) (q (q (w 0xfc416f44af812e 0x6c4ca43e787ce 0x231e09a81f88f53 0x1a524cac12113bd) (w 0x3543d349df8bd6 0x2a7618785c493db 0x270254fc35f08dd 0x8241038153042e)) (q (w 0x211424f4aa18242 0x39a0d2c1a7034a 0x17b4543484581aa 0x1dc441f4a878b4e) (w 0xd741e18464907f 0x2a9606783a29547 0x18fc306841d06da 0x18fe09082830cb2))))) (q (q (q (q (w 0xe4a32cc0c31341 0xae632c83970572 0x23024d0c4cf13e1 0x23062c984b1098e) (w 0x5c008801b0039 0x22f42344aa78d5e 0xf341e88458917b 0x68c0d685389553)) (q (w 0x27a62a989e89557 0x11aa556c3b70e2d 0x232a557c3490876 0xf4433948cb84a6) (w 0x14402a83ac87a3 0x165c15588c49563 0x247e147891e9567 0x2ad62d184270ba5))) (q (q (w 0x20123dec7bd0ba9 0x2ade09084270852 0x2ae62b18575072d 0x2aee22e82f908b5) (w 0x1f862c885fb0fc1 0x1832440c1211101 0x484004460d8242 0x1c8609087208013)) (q (w 0x184a30cc1210c31 0x48430b46138242 0x191609086448c2f 0x1902323c1210c8d) (w 0x48430846418242 0x18f6090863c8c23 0x20124acc12112b1 0x4841c048058242)))) (q (q (q (w 0x258e09089628703 0x5d24a8c12112a1 0x48440741758242 0x270609089c0901f) (w 0x28524ffc12113fd 0x48450d4a158242 0x185c31d81228243 0x2af630b86449437)) (q (w 0x6460cc81910a91 0x2afe031860d0c39 0x1a6a317c6170c5d 0x1d8c00d8011002e) (w 0x2b0e30c82de9583 0x2b161048559093d 0x2b1e0a98247108d 0xd74564c4e30a9d))) (q (q (w 0x2a761868a9c9597 0x21c254bca9713b1 0x9c24948718256 0x9a2566c1f503ee) (w 0x211a567c19d032a 0x27fc40287f7035a 0x8cc11683fd07da 0x174c18d853287fb)) (q (w 0xacc2564ad18a0a 0x19ba159c59702b6 0xb1a569c421083a 0x2b561478391005e) (w 0x1baa52ec1e314b9 0x151256bc78903ba 0x2b6626284c706ba 0x131426585810b81)))))) (q (q (q (q (q (w 0x13142c38a5e95b7 0x160c2e04a5f8992 0x244256ec4c50996 0x15942af824303c6) (w 0x2b7e14d80c69223 0x2b8633786650545 0x131426585850b81 0x2b9644085d495c7)) (q (w 0x117a56bc4b715ad 0x2ba608b8ae787ea 0xe22575c0b701cd 0x2012576c48d04fa) (w 0x17441054aef89ae 0x1d4c05b87f495e3 0x2b741de827d0e82 0xa6c3c882cd0592))) (q (q (w 0xe2256ec929099e 0x1e443d880b707fa 0x144c56d827d0e82 0x1d8c56e8771091a) (w 0x1f9419c833d0686 0x131425d84ff11ea 0x14d219ec7230992 0x133c49a83a70936)) (q (w 0x1d4c3c8883f01aa 0x165420d85c10916 0x1e542ef85e30abe 0x1c143c68ad7067a) (w 0x83412e816b0426 0x132c0e0826302ca 0x96426484c5098e 0xbc417681db154e)))) (q (q (q (w 0x1bac0ee878905ce 0x23242f68ae282cb 0x1d020b5c17f0f22 0x26f212ec7a714be) (w 0x131c265833d8b2a 0x26f608c845e87fb 0x131c40981630951 0x5943be858f0992)) (q (w 0x1f643b18609078e 0x5943be84c9098e 0x17444f7846c8fb3 0x106c25c8207023a) (w 0x21ac1d3883f0ab6 0xb9c44c874114be 0x27be06a82f105da 0x37a56bc5930bbd))) (q (q (w 0x5fc0ae81db00fe 0x4320aec25905da 0x4740ae805700b6 0x53c49a80578836) (w 0x3544f7829b018e 0x132451887530382 0x5943be8ad70f2a 0x1e2426584c704b2)) (q (w 0x1f663ec878d15b2 0x24d41d3814f15bd 0x1f64560842301aa 0xbc42648a310ea6) (w 0x2b5c3ca82e705da 0x131c12c81650efa 0x35449a47d98996 0x165c3a9842313df))))) (q (q (q (q (w 0x131c06384a7029e 0xf0c3b14ad98992 0xe9c44c84230e82 0xa6c518875301aa) (w 0x96456b87950992 0x5943be84cb098e 0x24d402b876295b7 0x165c3a980d515b2)) (q (w 0x2b6c06384a7029e 0x2b5c3ca84c90fb2 0x131c12c81650efa 0x22bc25340578996) (w 0x132451887530952 0x106c0ae47d9898e 0x99c0a7815b126a 0x1d4c02b86eb01aa))) (q (q (w 0x1df426384c91462 0x106c06f415b82ca 0xa6c15783a700fe 0x99c0bf815b018e) (w 0x96437580d503b6 0x1324518875300ae 0xbb40b2877d098e 0x5fc4648ae280af)) (q (w 0x173c2ae407f8f22 0x56e2c989d881bf 0x180c2c284110b8d 0xb9c265879100fe) (w 0x9da0aec4c505e2 0x2b0a01dc03b0132 0x160c2df41658636 0x122a12cc4c50996)))) (q (q (q (w 0x6040bf87710276 0x21aa09dc4c9098a 0x2ab2133c0d5122e 0xdcc50142ed86e6) (w 0x179a178c40b0b06 0x161626384cb086e 0x4ee3b885890275 0x131c26585950e65)) (q (w 0xa7c06c88d08e67 0x23463238698915f 0x1baa48bc5031009 0x16742db49d98426) (w 0x18fe015863e955b 0x2b0e26984d11009 0x15c26284c70a8d 0x203c3204ad78f12))) (q (q (w 0x4641fd845e95b3 0x152419c83610d5e 0x1d8c26284c700ae 0x1e2430087910c16) (w 0x34406684928f13 0x2b760f281f495b7 0x2b8e21285090ba5 0x119a3c4c78915ad)) (q (w 0x247256bc439076e 0x2dc394491d8b06 0x2bce0d686468e53 0x1d4a252c3bd0949) (w 0x16542c24af593da 0x1e9c07087c48b0b 0x33c069861895ef 0x168411685b695f3))))))))) (q (q (q (q (q (q (q (q (w 0x27b64f6874095f7 0x27b412cc40b04b1 0x27b63c887630c06 0x1ec4114811d04d1) (w 0x1fc12c87050e82 0x1e4402b82430c06 0xf9411485c495fb 0x1eb4441838503ee)) (q (w 0x1e543828741016e 0x180c399807f04b2 0x13144f6875315fa 0x22fa441c7910ec6) (w 0x31c3be49ed8b3a 0x53c3c484c7117e 0xac5504afd8aa6 0x24cc2418535030e))) (q (q (w 0x126c3b884cf11b6 0x23043be84b704ba 0x155c1b78afd0f2a 0x1f040a7829b0aa6) (w 0x35449a83a70746 0x12ec0c086cf02f6 0x1e2444187230992 0x1f62550c9d90f1a)) (q (w 0x2c063be8aff8b2e 0x1d4c581c59d117e 0x1e5444187891542 0x1d4c3b182430b0a) (w 0x17e439945859542 0x1d8c3d287338f2a 0x161455087531106 0x12dc518877c8b0b)))) (q (q (q (w 0x27643c684c9098e 0x2a860c485329107 0x120424e804d0c7d 0x12ec4ab8473119a) (w 0x18fe4ec878d0e46 0xdb419d802112c5 0x117455d80e501d2 0x4541d383a3009a)) (q (w 0x1e2439184bb126a 0x21ca582c0d50b0a 0x122c38287410262 0x1dc409d858114be) (w 0x1bac26484c50972 0x2c1e4ec878d0f12 0x3944ad80b512c5 0x45439184bb1576))) (q (q (w 0x127c24e8203009a 0x13fc45f85510b46 0x1d4c57f877d0f12 0x1e442c28b07160a) (w 0x16542f685de960f 0x1d2584c4c70996 0x46c1dc808f1406 0xf9419c86af00da)) (q (w 0xdcc22d845d10ca 0x2c1c3a08583022a 0x2c143a98b090f2a 0x15c173817b0486) (w 0x1e442c287890dd6 0x2c165828752811f 0x2c063c488111601 0x2c1e3ca82531611))))) (q (q (q (q (w 0x23c3c88b051602 0x1df457f8752811f 0xfcc57b899895ff 0x16d41fb863e95ef) (w 0x126c14e8771099e 0x1e54460877d04ba 0x53c14d855315fa 0x35449a83a70746)) (q (w 0x604367817b15ee 0x1e242c2808f0992 0x1e24581808e8303 0x1e5212ec1810ea6) (w 0x132c121825d067a 0x9760c08753098e 0x1e943ca825307f9 0x23c0c0875304ba))) (q (q (w 0x220c57a8740811f 0x1e3425c877114be 0x22220c0c78913b2 0x604047425d87f6) (w 0x18840898062811f 0x11c17f81818cde 0x1fd43e2831f004a 0x22644fc87b9108a)) (q (w 0x23c39184bb0162 0x180c12c433d81aa 0x1d8c3c8833d0e82 0x17041de891084b3) (w 0x1c140f187cd04d2 0x132c301811d00fe 0x9643a98057098a 0x184a03fc7630f22)))) (q (q (q (w 0x3a405380b5008e 0x2b4c06a87b910d6 0x23c39184bb06ce 0x27fc407820684b3) (w 0x109439184bb1206 0x45403f433d811e 0x5fc464815c87fb 0x8c19e8b0682bb)) (q (w 0x78c4fc80eb0316 0x1c1405b87b10ffa 0x24c412c875302ba 0x1e44047837f07fa) (w 0x229a0aec78900fe 0x35412cc047008a 0x16161fc845e87fb 0x5ac3ca45c1867e))) (q (q (w 0x5ae03f808f0846 0x1b43e5811b0831 0xce41a186af0772 0x23242e383e508be) (w 0x5ec0b5875306e6 0x1314173817f0996 0x160c3c486eb00ae 0x1e440ae8741022a)) (q (w 0x8c19e405780fe 0x3ac3fe833f0462 0x2bc20f845f1056 0x252c2e3879507ca) (w 0x15c38281e30f9a 0x5743a08583022a 0x1e2426284cb00fe 0x18d202bc791011e)))))) (q (q (q (q (q (w 0x834375407f8c7a 0x1bac106870482bb 0x16d417c853282d7 0x8944ff417b89aa) (w 0x10a421385d102f6 0x23c39184bb0b3a 0x5fe52e878900ae 0x90c3ca85f90bc5)) (q (w 0x1d4c0b58a5d02fe 0x1d8c047841b098e 0x1fe03f812282d7 0x1dc41f280a11535) (w 0x15c46d85b903ee 0x21b4382417f8f12 0xb9e02b859d02ba 0xdcc0f1823502fd))) (q (q (w 0x16741738741076e 0x1c140b5876300ae 0x1d8c0b5873302ba 0x1d4c2ca894282d7) (w 0xb9e458805682ff 0x5d441580a51429 0x108439184bb044a 0x78c10481550352)) (q (w 0x1df42ca875301aa 0x106c12185e70b26 0x1e5426384cb011e 0x15c0ae870505ce) (w 0x14aa17cc16b0f12 0x1944321863d07ee 0x6a417c85a10492 0x354210841d0412)))) (q (q (q (w 0x179c2ca875303c6 0x132c12182e70f2a 0x106c39184bb098e 0x1c1402b816b011e) (w 0x207c57f42e782ba 0x15c173808f0846 0x5fa02bc16b0f12 0xb9c02b879514ba)) (q (w 0x131c265815d0e0a 0x186a02bc08f0836 0x2dc3ec87f50abe 0x220c52f87530e82) (w 0x1df43b8813b0e0a 0x131402b84b70972 0x1e343c486eb0992 0x154424f405793b2))) (q (q (w 0x4ee27f88bf011f 0x22ba0aec3f71335 0x6c424f416b82aa 0xce4163417f8352) (w 0x16602c810885cf 0x5b217cc14f108d 0xc6c29c433d829a 0x17ac39a4419864a)) (q (w 0x186414f83a4884f 0xf3c2ae44bb95f2 0x131619087ec879f 0x602263c6510491) (w 0x27e417f828107fa 0xe141c387b9108a 0x1e9c1b3886b063e 0x94c543418181aa))))) (q (q (q (q (w 0x132e29987868993 0x265230dc2ff1329 0x9441e4621804a 0x27e41d280e7063e) (w 0xe141c382ff0f4e 0x194606a863f86ce 0x117a357c49b0415 0xd7416246cf85ee)) (q (w 0x130c260855c8dd7 0xc6419085328e0b 0x169410b85d68e47 0x1d06271848c8e67) (w 0xe1a3a9c22d15b9 0x232a30dc3850c36 0x16d23b1c5f90b26 0x16a449547718aaa))) (q (q (w 0xde01b81968efb 0x25fa06bc0d70129 0x1c1a0cbc59308ee 0x12223c4c6fd0bfe) (w 0x15a4244478d8ade 0x1e5623b84888f23 0x60a3d5c0570f55 0x15c412418380ae)) (q (w 0x1f3602b87d08f8b 0x8e23e8c0571071 0x15c42c423980ae 0x1fd602b88fe8fb3) (w 0x4212ac05704a9 0x15c398401180ae 0x75e02b81d68e63 0x6a00bc057002d)))) (q (q (q (w 0x15c4c2401b80ae 0x76602b81d8904b 0x25e241cc05711f1 0x15c10f485980ae) (w 0x21ae02b8a06843f 0x21c23d4c0570f51 0x15c54b486d80ae 0x1c34264870080af)) (q (w 0x806100855c8993 0x24fa438c93d0f1d 0x4434e45a18b42 0x226603682c69107) (w 0x220a453c1e31441 0x1232441c01b002e 0x19f2273c13d09ce 0x7d2457c0110036))) (q (q (w 0x23e62dc88c18aaa 0x178a47fc4730909 0x1ffc0b6491189fa 0x2c40c0863e8fff) (w 0x7540c1463f81aa 0x60432841cf839e 0x117403082e68303 0xcbc2ee41d581d6)) (q (w 0xf52173c2b5065a 0x5c45743d58b3e 0x22be0d481228ca3 0x2aec57c831905bd) (w 0x38405a845d121e 0x120a49fc26f0846 0x23a24a1c131099a 0x18fa474c1dd1366))))))) (q (q (q (q (q (q (w 0x2d430c463f800a 0x27542db494b814e 0x25fe28385d492f3 0x1e324c2c5070a69) (w 0x266e4e984e30b02 0x1c0a4d9c18b0271 0x18fc37489d5841a 0x130c1b38a1293b3)) (q (w 0x18fe4ec863f0982 0xd9c3d3893f0741 0x24fe0df810a8743 0x1a82419c13d1065) (w 0x108c3d349d9887a 0x234e27f88d2940f 0x14d250ac9471309 0x27fc5724a5f830a))) (q (q (w 0x281e06a8a06950f 0x140c54bc153093d 0x2b7626a8aee9537 0x175202cc05d00b1) (w 0x11455f405d835a 0x14ec18e853495cb 0x2bd60228a1a95df 0x16362c685f10b31)) (q (w 0x277a12ac25704a9 0x123212bc5210b26 0x1f32272c4e50512 0x103444145f189d6) (w 0xc9c15a4af7880a 0x31a57ec2cb059e 0xa442464aff89fa 0x15a42474b018286)))) (q (q (q (w 0xac1c34b038abe 0x2c1e0d48174960b 0x4644ed4b098412 0x24fe2c9893e93b7) (w 0x153a585c35908dd 0x24fc4654b0d86aa 0x29f435085ad07ba 0x474234846d0612)) (q (w 0xf76129843f0bc6 0x39249fc3c713e9 0x8cc58349f58222 0x2c460aa8abc961f) (w 0x186a589c29b15fd 0x60a30dc1f9160a 0x1e342df4b0580f2 0x1e362c084ef0512))) (q (q (w 0x291a58ac56d013d 0x8a43ee4b17878e 0x4a452c86d09633 0x28fe51f87aa94b3) (w 0x169c2ef83330e69 0x252e4a583e68e6b 0x1eaa58dc4050ca1 0x1b40e64b1d89d6)) (q (w 0x2c7e28b854c839b 0x14545208b1d0a8d 0x51c2474a419072 0x16c2564b1d8522) (w 0xa2454187a89643 0x122c24485a903b2 0x160446f89910ade 0x148c0ad47a989c6))))) (q (q (q (q (w 0xa440a18a7882b7 0x1c2410686ee9507 0x9043d5815a9647 0x16043ba415b8fea) (w 0x2c9e10686ec964b 0x1952594c4b50dcd 0x26cc3d846558222 0x284c38149b390e6)) (q (w 0x1ae2509c4c30982 0x12dc3b64b2b841a 0x26440ec47738ee6 0x2106144884083b3) (w 0x60a4c8c34b163d 0x145c51544eb89d6 0x2c4e0a78b129457 0x296a58dc8d71635))) (q (q (w 0x235c3df4b1f8692 0x1efe4e68af708d2 0x2cb62df830b0d81 0x2aca280c501122d) (w 0x165c4b54917877a 0xbc61db82f092d7 0x232a17fc2ff0701 0x4bc52c43818bf2)) (q (w 0x24fe302893e9197 0x2b2a52cc5891639 0x9c43904ab38bfe 0x1c8625b88f484e3) (w 0x267247ac26d1329 0x9bc31049958b2e 0x35e0f480d68c43 0xae24cec5f71481)))) (q (q (q (w 0x9b441e42b98b16 0x9be1378ae084db 0x2b0a41ec4bd15b9 0x17e41ee4a41897a) (w 0x140625f850087bb 0x6924d5cab31355 0x160446541a582a6 0x11e02386209197)) (q (w 0x119206bc36f01ad 0xe22310c433080a 0x16ac2754ac381fe 0x1bca275c5c30b8a) (w 0x10cc4ec458d8b1a 0x2b2e0c7853493b3 0x2b761a983490021 0x1442490c9210ff1))) (q (q (w 0x184164451191a2 0xd840e648d181d2 0x2b8659486e4839b 0x2c76202843308d1) (w 0x23d253dc34914f5 0x12d43c24b2985ee 0x12d43804b2f8ef2 0x12d43654b318dfe)) (q (w 0x4413d4b338d92 0x1dca59ac0170036 0x158c2e147738e2a 0x12dc3804b378ade) (w 0xc841374b398e0e 0x33e06780e484df 0x1942190c5a90d81 0x132259dc407081e)))))) (q (q (q (q (q (w 0x1f5259ec41b0846 0xe41c84b3f82b6 0x2d0e14b88511683 0x1f5c46b89d908d1) (w 0x102c1e187670c06 0x1a9c3e147d78ece 0x1842353c5830b4e 0xf0c54f4b458362)) (q (w 0x1efe1e187be953f 0x2d1e203840f0d41 0x11dc428c14310a1 0x8ac11886449693) (w 0x24942b889d09697 0x2b7c13349d189d2 0x215c06a87bd09fa 0xdbc50d485781aa))) (q (q (w 0xdbc382863c95bf 0x85c0918a1b0c6a 0x6a401183fd0316 0x297410488451056) (w 0x35400281e30ffa 0x1efe30187be969b 0x217c49a8b130fe1 0x1efc37e8b3d1627)) (q (w 0x35424a80e50222 0x31259ec63f0df2 0x102c4a6839106ee 0x2cf25a7c28d0786) (w 0x1cd259ec495169a 0x101c207888304a6 0x1c342f68593167e 0x1be435e8803167a)))) (q (q (q (w 0x2cf624a863f169a 0x24d41d1824715bd 0x2b7e06a80051422 0x2c4e21180d51625) (w 0xe9a2c7c58f10a5 0x3641048853809a 0x5c00d827481b3 0xa4e14b829305e6)) (q (w 0x2cf214bc2fb0a69 0x214c56f4b3d815e 0x1efa429c0d5126a 0x1efe31f86f9023a) (w 0x2cf43df8b130df9 0x141fe8abe8f7f 0x1efc59f870c95bf 0x2cf431f86bd1006))) (q (q (w 0x220c22684c896a3 0x12545a88407081e 0x18fc37c87bf0e1a 0x103c44144c9967a) (w 0xdb41d147bf880e 0xdbe1b78aa486db 0xc1e183832b002d 0x138c146854b146d)) (q (w 0x2e4463454b8b06 0x2d4620386c0954b 0x160c2038375071d 0x2d56118817496a7) (w 0x4545abc0af0f71 0x1f5440385e296b3 0x160c3288b3b088a 0x201e1298a3d136a))))) (q (q (q (q (w 0x25de13c80c512ed 0x1c1a15ec2bd0a99 0xaf41c94b27964e 0x1eac02b42bd872e) (w 0x3141cb40578482 0x6c008801704f2 0x160c277829305e6 0x2d7605780ea96b7)) (q (w 0x274c4cd85a90525 0x274e2d489d29337 0xe425afc5a9133d 0x160c3e186c1061e) (w 0x4444484b618b4e 0x13ae3fa84ea9123 0xb040dd828f0679 0x5dc1c98397057a))) (q (q (w 0xb0611488a4857b 0x77415e85710b86 0x1bf42c186c709d6 0x44c0e686ac857b) (w 0x13ac06a80e50222 0x160c15e80a10d8e 0x94c51e41cd841a 0x297432a80e4857b)) (q (w 0x103c560433d81aa 0x266e4cd8655880e 0x20cc0e7810f0305 0x43e271856f0b56) (w 0x8220e7c2511465 0x12042ac84731436 0x28c1fe839704fa 0x39407480a1015a)))) (q (q (q (w 0xf0c58f4a3d81aa 0xb043ee4b1f8816 0x1f7c36c840b0b06 0x2d7c36047dd8816) (w 0x1df63be86c096bf 0x25420e7c525039d 0x18fc415816b0152 0x2d82240c4730902)) (q (w 0x3541e188d71122 0x160c2d3840b0d82 0x2d861a484649123 0x296a5b1c0970189) (w 0xb4c38b4a5b869e 0x102c2c1829316b6 0x1c5e179827885a7 0xd3e1a7843d08d9))) (q (q (w 0x201212bc43b04ad 0x201c3794b5b835a 0x126c50d48078d72 0x1fc40268247015a) (w 0x45450880e5126a 0x108c1b780d510be 0x201e37186db100e 0xb25b2c3e51111)) (q (w 0x1b9a0cdc08b0336 0x1bcc36c8b3f0902 0x8a42c186e50d72 0x13dc17a84cd13ae) (w 0x75c4db4481833a 0x8ec3fa81170d46 0x22a4dbc1110d72 0x1a8c0eb80790236)))))))) (q (q (q (q (q (q (q (w 0x1bb4432823b0fea 0xc5418584230d72 0x26dc240819d09ee 0x67427b830b062a) (w 0x22fc26486e68117 0x166c37984230dda 0x160c04587c30b7e 0x28ea045c807047e)) (q (w 0xb20cec2510a4a 0x1a8c03ec1d700fa 0x116408881170672 0x1fd40ce88a108b6) (w 0x1ae459d823b0482 0x67620783e50736 0x90411d807d0fe9 0x22e0ce808a80fb))) (q (q (w 0x2462128c111125d 0xce41a186a30236 0x6540cf825108be 0xc441f28b3b09ee) (w 0x1bb42c187f90faa 0x6c408a8a3c833f 0x15c42cd85d70ba6 0x160c2e285c3099a)) (q (w 0x1bcc4eb86e50db6 0x2d941cd819f1142 0x22c1cd819f1142 0x2184415408b900e) (w 0x67e2c188970ad6 0xdd40c28a93072d 0x149429a8651038e 0xa34327819f09fa)))) (q (q (q (w 0x11741f58343106e 0x1ba436d858308b6 0x13340d086b9147e 0x2b320cfc7c309de) (w 0x13f40fa80a914be 0x178c0f1882b02d6 0x1f0c266819f0836 0x1b6437389e1033a)) (q (w 0x1fd411f8a3f02b6 0x1b6c35c86ed0de6 0x22c403822908f6 0x279c134415b822a) (w 0x1a8c2f1811b09fa 0x117c22d83430836 0x14d42268910833b 0x27840ce82510382))) (q (q (w 0x2cec39a85930dce 0x1fe43ea84cd07ca 0x1ae437686f3147e 0x22c403815b0b06) (w 0x21940108ade8117 0x108c0748a4906de 0x201c0adc6ed01aa 0xb2a045c1150116)) (q (w 0x22c371419d8552 0x1bcc08a815a8117 0x113c04586010bda 0x13fc06a87f08117) (w 0x67e2ba849082b7 0x94614d839f11a1 0x3f607f80fd1055 0x117422d83eb106d))))) (q (q (q (q (w 0xdbe3008a70862b 0xe7e25e84bf0995 0xe9c18c83eb12c5 0xc6622e845b1576) (w 0x2b4c1f5c3410b09 0x2430f80630632 0x275401080a30c26 0x1407280e907fa)) (q (w 0x22c5ac811501aa 0xc660518abe8117 0x1272240c28d0591 0x2d32265c557073a) (w 0x125c1d34525815e 0x4413c4497926a 0x2ae454a85c68b0b 0x144a30fc56f0b06))) (q (q (w 0x13223fcc129025e 0x1b8a403c2d90282 0x160c4e848618116 0x194244bc3c30816) (w 0x225c2ff8a5b0c42 0x218420583c306ba 0x188608e84688bff 0x1f74379815b0836)) (q (w 0x1b8c301840b0dda 0x22c37183c30116 0x15416247dd8bfe 0x1f743734897859e) (w 0x1ade08e86b68fbb 0xd2c2a785bd0679 0x195410686fd015e 0x18043ee81dd039a)))) (q (q (q (w 0x180435b41cd8116 0x20aa0e6c1cd0816 0x1d842e580af16aa 0x37a19eca5d0116) (w 0x56c49480df873a 0x78c52e833d0ed6 0xe762398a9b0116 0x1bf2100c5cf0401)) (q (w 0x22c1ce88d1841a 0x22c3ae87650fba 0x1ef21cec1cd0ee6 0x44c35642018402) (w 0x106c0ad877c9223 0x235c23488bd16be 0x22442058583023a 0x7341ce86030786))) (q (q (w 0x7360c2872082b7 0xe761a583550021 0xa7e069829f074d 0x1df645c82030945) (w 0x266a448ca351299 0x18040ee836f1502 0x126406f491989c6 0x1dac27f877d0fe2)) (q (w 0x78c1048153067a 0x1d9404580d514ba 0x22c468808b1232 0x12dc48c876481bf) (w 0x2242045c08b01be 0xe9a06fcb4f0286 0x99c45c833d8ba2 0x83406f489181aa)))))) (q (q (q (q (q (w 0x1f740ad808b0816 0x37e0b482ce8117 0x1f74292820d0e01 0x834264408b8116) (w 0x5a6045886102b7 0x2a323eec4c90115 0xe5a430c5750ad6 0x6642b884f7153a)) (q (w 0x8fc2b9880d0b8a 0xe5e20585830c06 0x44c46b8a9f154d 0x102c3018a7b163a) (w 0x2843dc81110786 0x1f742ff8169072e 0xe5c10687dc872f 0x15ce0fe816c872f))) (q (q (w 0x9e443582af0589 0x52c4a68b530182 0x51c0b4840b0786 0x122440384f10fba) (w 0x11dc16c828d0252 0x22e2c1808b072e 0x52e2d282450bad 0x5a621b83bd0755)) (q (w 0xeaa1cbc3f30b71 0x24022ebc373076e 0x15941d545ff8a2e 0x201e41a83848fbb) (w 0xb841aa852f0321 0x15a43e8483582ee 0x17ac48948b98abe 0x1886202862091a3)))) (q (q (q (w 0xe02480c58109ed 0x4bc2bc49198b2a 0x9042e2412d825a 0x180c1de86208483) (w 0x18fc37d499b885e 0x18fc40049b78df2 0x22c36f49d18eae 0x278631f868693ab)) (q (w 0x5436289e78116 0xeaa51ac019001e 0x3141f04a3b854a 0xbc61b983b705e2) (w 0x1b8251ec43516c1 0xef451d4a5b8c7e 0x10d44e54a3b886a 0x216437549cb877a))) (q (q (w 0x6c008899f04ea 0x1b7a52fc3bd002e 0x18fc4a44a7194b6 0x16544ef4a7b9302) (w 0x2a06217862093bf 0x5a23eec55f0fb9 0x44c50641698b2a 0xeb41af80cb154e)) (q (w 0x2a0421c811d11b2 0x1942546c603077a 0x2a04546869d041a 0xba4546c603077a) (w 0x180c1de8a8110b2 0x4744e54a9394da 0x2a0454982f3152b 0x235a549c603077a))))) (q (q (q (q (w 0xef43018a93023a 0x2a7600d80111527 0x242e4e5890b0765 0xef43018a811539) (w 0x2a563018a94953b 0xac44dd4a9d953a 0x133c56649bb8a42 0x840724a9f89ae)) (q (w 0x233c3c3402181d2 0x165421b8426919f 0x3ac0218958884f 0x3c24e4c9c901ca) (w 0xe3a078c5ab0476 0x9c211dc2930812 0xe241c28043004a 0xeaa138c0e501d6))) (q (q (w 0x19f2553c27704f2 0x1a442704adf8426 0xcfc4544b4f8c8e 0x2d7e20d87ec9153) (w 0x2d8631f808b0e71 0xaac095812f0959 0x220a5b3c6c50b2e 0x26da5b4c4470882)) (q (w 0x18525b5c6fb0116 0x123e2be848f1472 0x61415086650c81 0x28e64f887210e46) (w 0x2396097812b11c9 0x5400780190cf9 0xdcc2c1812c96db 0x1f6c215412d8b4e)))) (q (q (q (w 0x277e21b89de8fb7 0x16ea472c2ab11c9 0x9f423f839107ca 0x2dc622482f296df) (w 0x237a096c5950259 0xe125b9c5a70bd2 0x2ae0558b7586d6 0x23525b8c44316e1)) (q (w 0x4a445148d58812 0x5e424584f9025e 0x71a451c12f0252 0x2de631e8b778c92) (w 0x14ec2998b7b834e 0xd1a5bec4cf045a 0xccc4a74b7f848a 0x13444b148e591ca))) (q (q (w 0x11742998685083e 0x4643fc80e50042 0x2b1400e81550686 0x2dc41d680cb066e) (w 0x1a5c29484b709fe 0x14c418b82a511ca 0x298c36686bf02fa 0x1a4c09686d70772)) (q (w 0x5400c800f13ce 0x2324415869c8a53 0x28427b85c70452 0x101c2d4891d0442) (w 0x298c2c1852905e6 0x16c40be81790a62 0x3c39689e70d26 0x9c227bc0150032))))))) (q (q (q (q (q (q (w 0x1704443845f0636 0x1b3408a80b107ea 0x23264be82a08a53 0x1b0a472c9c3093d) (w 0x1af227bc4f70a52 0x2b4c1d145299656 0x196c3628af912fb 0xe4414183b90cbe)) (q (w 0xf941fb827d0aae 0x1afc38e84870906 0x6400786870d9a 0x34c4be4487802a) (w 0xee414186c50cb6 0x2dbc2a983f705fe 0x7cc43d88db0b76 0x2cc0528687090e))) (q (q (w 0x12e42678529016e 0x13dc36a86cd0d7e 0x5400c800f0e5a 0xfa44d240d38142) (w 0xd943d184bb05be 0x13e417a83111516 0x1b1434b8491099a 0x28a416c8587051a)) (q (w 0x2dc05980a50d0e 0x54007801902f2 0x1b3435f812f0252 0x228a097c0a10daa) (w 0x1b2409786bd0b12 0x34e27b853101a6 0x4be2aa85b303ed 0x21e4266812915d9)))) (q (q (q (w 0x1b243fc86c307e6 0x121e27b86d501a6 0x74248c1db02d9 0x3c09581290977) (w 0x1845b680150032 0x14a408c80e48a53 0x33407380d3019a 0x18425d45b381a6)) (q (w 0x6407280e70232 0x4ac0948015001e 0x14cc1f489088977 0xd0c0ae89db08ba) (w 0x10c07186190a52 0x16cc25d86cd0d7e 0x13dc36a84cf16da 0x1cb406984870972))) (q (q (w 0x38e00a8019001e 0x46400e806d0921 0x4ac09480e301d6 0x5400c800f01a6) (w 0x78c46340e396da 0x2db4071820d0d3a 0x3c00c80d3090e 0x6433e8213002a)) (q (w 0x1662069c015001e 0x6456f40e38b22 0x2362243c015001e 0x83433e4491823a) (w 0x13de20184688977 0x544f38a4b0da9 0x2cac34e800f0032 0x6400784870e5a))))) (q (q (q (q (w 0x100c1794487802a 0x11407345298812 0x2cac525869c8b33 0x16ce00a8019001e) (w 0x1b1c2d98a930da9 0x3c243869301a6 0x1a5a069c0150032 0x13f427f814f0962)) (q (w 0xed406587bd0416 0x34c13c827704f6 0x16ce2cb8696890f 0x34c13c827702d1) (w 0xeac35d82c68cbf 0x1afe2c487d08d77 0x2262364c3b90d0d 0x25d43de46cd86be))) (q (q (w 0xe0a43dc4ff1022 0x226618088e50aae 0x62432289ff0cce 0x91c12285330fca) (w 0x9c2451c4ff096e 0xcfc22a89098162 0xe6c13586571146 0x1a1c212841f0d2e)) (q (w 0x164439685970772 0x1f940c4880492fb 0x25f422883f10a66 0x107c21283b90d0e) (w 0x91c122826b0cae 0x165c34b84b709fe 0x185a1f8c5910e5a 0x2b02053c0a7016a)))) (q (q (q (w 0xbbc17483f1077a 0xb2a05ac0d305c6 0xfc6069827704ea 0x1b407481130039) (w 0x32c33e83f100c2 0x106c0698277075a 0x4645bb40b5816a 0xcec4ad863d0fca)) (q (w 0x12243428a4109a6 0x9ac32b827b099a 0xfc625b80d304ea 0x14cc391833f1191) (w 0x2a4c24e8ac107e2 0x55434485510b46 0x195c09d89ed117e 0x9142af839b04d6))) (q (q (w 0x164439684b7048e 0x2d42cb869709fe 0x34c17182e905de 0x129c0dd852c816b) (w 0x172c05a88c9895a 0x9ec069827705d2 0x2d7c1d5497d8a62 0x269654683bd0d12)) (q (w 0xc14212818913fd 0x219429987e50796 0x46427f84b713b6 0x107c4ff43058686) (w 0x1fb40bd8ae30797 0x9ac32b859d044a 0x12dc25d869d09fe 0x2392432c97d0d2e)))))) (q (q (q (q (q (w 0x2b8c48189c38cca 0xe6c1358657117e 0x29064be869709fe 0x7e41c3847f1471) (w 0x29042aa8553043a 0x22a405b817f009a 0x1a1c2398a751252 0x1a242c085830d0a)) (q (w 0xe6c32b84b710ca 0x1a744be869709fe 0x270c337417f8976 0x16741f9887488ff) (w 0x15f434486870d0a 0x5fc350857b0afe 0x34c17182e905de 0x5fc4d28ac082ff))) (q (q (w 0xbbc174827904ee 0x13fc05a80d305c6 0x26920bfc97d0d2e 0xb8c174827904ee) (w 0x1a5c27f80b501a6 0x114c451486592fa 0xee434387b708aa 0x9ac32b841f084a)) (q (w 0x1a5c25d869d0736 0xba44328ac112fa 0xed406582ef05c6 0x2d4553827904ee) (w 0x115c1c248a381a6 0x1a1c05785330f6e 0x5fc27f83b907e2 0xb8c17488651582)))) (q (q (q (w 0x9dc1da80cb05de 0x34c05a8aa704f2 0x154c2a8813b0352 0x228c45f85a3043a) (w 0x1a5c25b84bb0d3a 0x277429940b592fa 0x7433e806d07e2 0x154410e85a3060a)) (q (w 0x106c09d88bf0352 0x12dc4328ac1016a 0x9d4177826b0cae 0x34c17182e904ee) (w 0x5fc4be869709fe 0x2d410986a0816b 0x34c17182ef05d2 0x162c1c740b58cfa))) (q (q (w 0x12e43e8883e82ff 0x162441f43058a62 0x1a5a182c4b9060a 0x14c425b85899192) (w 0x34c174827704f6 0x1cb42e584b70b66 0x32c53545b395be 0x17542aa820710cb)) (q (w 0x13fc408841b04ee 0x2d42cb869701a6 0x186c1f88a389147 0x9ac32b8907016e) (w 0x154c1a3855f0736 0x154424e8a9b0b46 0x12ec34e884702aa 0x16cc27f85d50aaa))))) (q (q (q (q (w 0x1cb405a85970d2e 0xd1e451868715be 0x1a241a38a931581 0x165c34b84ff0fee) (w 0x34c17182ef05d2 0xbe42584347816a 0x176434e869709fa 0x9ec20d84bb1022)) (q (w 0x34c05a834704ee 0xd1e05a8347090e 0x32c07480610d75 0x112c34543f18762) (w 0x14ac5844487868e 0x12c60f187b10732 0xfcc25886bf0d39 0x9d432b827b0a62))) (q (q (w 0xb8c48d86890196 0x9e413b8487076a 0xd1c345859501a6 0x9dc24383ab0d92) (w 0x1a2c2ca80d304f2 0x246c3e844b1868e 0x12c456083810ac2 0xba413a827b0a62)) (q (w 0x165406982e305de 0x1a2a258c3470d16 0x1a722d9c3470cbe 0x21e42dd81f30976) (w 0xee434383f31276 0x2b0448d8689099e 0xb8c17782e90b66 0x9e413b84870756)))) (q (q (q (w 0xd1c345859501a6 0x1cb425886850972 0x279c396434795be 0x161c1c787d1078a) (w 0x184075448784f6 0x741b181190592 0x14ec26e8b7a86c7 0x1b416483390a66)) (q (w 0x195c29883630102 0x2b0433e827704ea 0x1a2426784b915f6 0xba41a3898113ce) (w 0x1cb406982ef05c6 0xd8e21088048103 0x11741f481c3038a 0xd0c4ed815d0a76))) (q (q (w 0xfa41b144b18232 0x117c22e81a707ee 0x27720d3c5330a76 0x74036827704ea) (w 0x1a242678afb0962 0xd1c4c084b913ce 0xba4177865704d6 0xd8e33e80d305c6)) (q (w 0xd8c29d84dd034d 0x12e457d826b0cae 0x26044f38689099e 0xbbc17182e9068e) (w 0x4cc46041a781a6 0x7d2112c2250466 0x120c22b855916fa 0xd8e11284cf0e3a)))))))))) (q (q (q (q (w 0x4bc22980e10745 0x133c46d85bb0aa6 0x3840f9808081c3 0x2bec25881a706c6) (w 0x279c25c8689099e 0xf141e1872d1582 0xd1c4c0826b0cae 0x34c17182e905de)) (q (w 0x9dc13a812481c3 0x13fc2c4412581a6 0xe0434581250a66 0x9dc174827b0a62) (w 0x12e4267808101a6 0x160c34480a10e5a 0xe442af85610afe 0x121c34280e1071e))) (q (q (w 0x260413c82750a62 0xb8c17482ef068e 0x8d42dd408181a6 0x1a1434484cf07ca) (w 0x20604085870b06 0x34c04081f112ed 0x20fc4f387d0824b 0x4941e280e10e5a)) (q (w 0x9d413d85310102 0xba417783471302 0xd1c53d80d305c6 0x34c17482e305de) (w 0x204108869c8103 0x14cc5a2862a81c3 0x35419c8137040e 0x154449982c90056)))) (q (q (w 0x21d43b8821b0316 0x1a14267871d0b76 0x162c13b85310fa2 0xfec4ed801d00da) (w 0x18fc34383c31582 0x20434e83050cae 0x279c344827b04ea 0x38439683471302)) (w 0x34c17182e905de 0x24b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,1031443076219535558),(4,1769950938648330244),(6,14228553877),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,2147663877),(22,62871669684270893737582734),(25,118761216065669),(26,66800826099900788803485832),(27,98967322140813),(29,7342691439533838475398),(35,3689691127350883926025),(37,468430992672219143),(41,1108012517093875847),(43,9408979023553701060770),(44,999908529421893767),(46,572024227046481959),(57,1085493418707820751),(62,626460531658893264570501300369),(63,32040297616812779986280454),(64,657599221734449205),(65,8389042196),(69,139102516093015),(71,554003234286264358),(83,1824004582758588422),(85,50583239565331),(90,64985149857110767688359999),(99,130857387475110),(100,68725181653069),(103,47830903455763),(105,1335409),(107,47830500802579),(108,51682885386247),(111,972891881876037797),(112,9187239737317724815473),(113,1153058410180837591),(120,1139515171880190099),(123,8389042226),(126,6241558561),(128,129757741613093),(135,633901773933556344464017268898),(144,32040223829836485148057604),(145,1324114368627269638),(146,8006648116600313512049),(147,216060880781411),(150,1148557007630540963),(156,1315106069726666756),(157,4685981958661636603942),(164,810742502202318980),(165,8523595835),(166,1026919682631049348),(171,14351972260597132320786),(173,139103724445783),(174,563003284902903825),(175,126455515504774),(177,11879637126),(178,2150170653798360943369593620054020),(180,1148541614467727558),(181,57181517570055),(186,4649056922774018572332),(189,4612235519711716900941),(191,8117540287063797563573),(192,477429394961874964),(193,102266259734690),(200,1085498366040055973),(203,1148550411634647206),(205,62871669742819887916654734),(206,972891332119953543),(207,9003074083390563582116),(210,57181517258799),(213,3355828239),(215,990910679573176468),(219,1144046262788145329),(220,1148554810352263394),(223,131957436235919),(230,38387859393796452441759781),(231,1153061707440578735),(234,65289300052602024003633172),(235,102266460979345),(236,77380587593330981109899426),(240,140203907317905),(247,102266662445202),(256,38387453497865688186150934),(258,8523227183),(271,633901773896676362166604251298),(272,125908847091925),(273,9076897086833086128283),(274,563012082606710829),(284,103915996954786),(285,4949474987839121394242693149343949),(286,136903761657952),(288,1153060608667254957),(296,7674728292422779461664),(298,77380661402831873436385442),(299,1148557008704381135),(300,47830232276999),(302,8389402718),(307,5839044670),(309,80273342496835),(310,32040223973969267557703684),(311,33551602663466231138934790),(312,32039928803546090067722260),(313,138554573168781),(314,887298196832829572),(315,896305396087570564),(316,950348591616016516),(317,124804368744580),(321,1459212463857246212),(322,1459221259950268420),(329,1031444175731146949),(331,4169459613797410512944),(332,1026937276964839556),(335,56631157776391),(336,1468220762757849094),(337,1468229558850871302),(345,1040455773166313607),(346,1035945575865442438),(348,66498779337645340180627590),(350,140754603090127),(352,1548341),(361,5192923325414011220623765154676916),(364,127008962683044),(367,15053020595190753755202),(369,923326993851793540),(371,633902378359595182179548192902),(372,932334193106534532),(374,1139534415213011140),(375,986377388634980484),(376,9335065929424987127954),(377,119860593524899),(380,11207688245),(382,8412688191693260423366),(383,418872699906048006),(387,1076480171736342663),(393,1035950524204638342),(394,123314603042287727302688800),(396,2435064802118532644868),(400,633901773675297423283573186764),(411,1071978770998018193),(414,4685972942114318180374),(419,968354193227153521),(423,9445818456959042052256),(438,51683154124822),(439,1139543212715278505),(440,13503584177088541343783),(448,140204511772897),(456,990910679573102740),(459,563017030140862524),(460,4161183766),(462,132505782591621),(463,131948576833616),(464,38387305919408949462474773),(470,999917878962077846),(473,123709488226454),(479,1121530463808921815),(485,2576128492272047002810898635546668),(487,441403896880578610),(488,14757823148216879308818),(490,4612109407376003186714),(494,9408956502255955804280),(495,9002997515050206584980),(496,9335065929974743187604),(499,123314344747336099095494722),(501,53331481591825),(504,609131789255712101707463532576),(510,5838544903),(521,138553499295956),(523,5192920848324896149784143857320140),(524,508963938873499696),(531,1148557008301646014),(534,311992929939422362203222278210),(570,213861857525859),(572,15436906723),(575,18279035134983241956673669065528148034),(576,1031441426616467592),(582,129757741613220),(583,75264081897717705106325636),(584,1153045214162247888),(585,30225580658762184805892100),(587,472934592031678486),(594,1013430876867526816),(597,136348636741648),(599,9076770979995400183955),(610,572025878461669447),(611,1765480327390117934),(612,139103724535895),(613,4058752127208572772435),(623,13429734148748914294828),(624,13429788191944442740780),(626,132506520756388),(627,1085493417432424617),(629,77380587606848379209236642),(635,77379554490088964776173728),(636,1135039063399170220),(637,1135037413527748780),(640,279808000370424893023302664236),(647,2271904730338006202848682145497134),(648,311994441502579288907440308268),(649,125909249728676),(652,9076883578782177681577),(655,9076798003793396162710),(658,6845816885),(659,1144046262788341966),(660,1013431426489106595),(661,563000534513369133),(662,1144046262788145326),(663,1144045712428351662),(677,9335137994715808047252),(697,6678514081137148731528),(706,65894242622850079749456006),(710,9187577550725990121598),(711,1153058410180960469),(716,21441953300487),(720,68726054076475),(736,62128917159968),(738,1153060608667254972),(740,68725181423666),(747,9076811516241478590662),(753,1153061708313116862),(754,1144045712428294318),(760,1139543212782248098),(761,140204444647640),(767,9076883578784258318534),(774,1751936540138848260),(775,53332018872340),(776,1751958533056086060),(777,1787965337157812228),(778,1121526064957112516),(779,1823994134176776196),(780,1842008532686258180),(783,626468994877572400713564594212),(784,9445872500154973249752),(785,8449559153044570308740),(786,1085491219751534728),(787,623995532539951399431013286036),(790,3252517),(791,1319590975911280644),(792,3350821),(793,3186983),(795,3252519),(796,3285287),(798,1769972931565568044),(799,712789),(800,1783483730447679532),(801,14499618272979467206722),(802,1819512527466643500),(803,1842030525603495980),(807,3350833),(808,119860593524904),(810,9335061429123894853728),(811,80273342496875),(812,7859209291242790887558),(813,3252549),(814,3318085),(816,2679109),(818,3252551),(819,3318087),(821,14794766178158820032578),(822,122408425186410819356295234),(823,14610298737421724516418),(824,14942268070955837972498),(825,14757800630218742456338),(826,15052948535398095282194),(829,224307217989731),(830,92368775725188),(831,3187055),(832,3318111),(834,1026900988382969956),(835,954843394345042004),(836,1134987379439861884),(837,1143994578694602878),(838,1080944183911415920),(841,963850593599782998),(842,9445881522749001547998),(843,1035908187637710950),(845,1008886589873487968),(846,810728206269186100),(847,1085493419378909320),(848,1117012568181407864),(851,9445881522747256512685),(855,499956188252192790),(859,1153054010859290837),(864,633901773896676373164203933900),(870,8302007719553616126097),(871,436899746557763616),(878,8855473082259450224692),(885,1085491219751551172),(891,8855464075059792781364),(898,7181320242),(904,9372026978707803414633),(906,1080990362527146085),(907,65894242622850078675615876),(908,1098996520874180756),(909,1148557009039925461),(911,1153061708514320560),(912,4686017992406793510960),(913,508966138500735047),(914,6510256196),(916,46733808074805),(918,1116972980930379896),(920,633901773675207329297907171490),(921,69825297096763),(922,9445881522749001294014),(928,1139543212245418148),(937,68723436593188),(945,140204511650017),(953,1080990369707925609),(958,4058752127208035762239),(964,9482765963555997745204),(966,1153060608197492941),(968,1112523264218669252),(970,1099008066954502340),(977,463924093772251215),(978,69827377741886),(979,51682885672982),(980,9445872508951535780002),(981,140200551743650),(982,69825297276990),(983,9408852908468805959840),(984,5704745013),(985,9408812373322977894598),(986,468430990793293846),(987,46732801212438),(988,5838733332),(989,1153061708313116883),(990,69826370846742),(991,9335047913926496256052),(992,51682885394454),(993,9445881522748330311893),(994,77379554463061318557016224),(995,9408839395470833500310),(996,9002984002601855647877),(997,972894631594729605),(998,12819202210),(999,138549270642784),(1000,76171329727819428086251716),(1001,495453140528439366),(1002,1148557009576755388),(1003,1139547059461750880),(1004,77380550699847784177729740),(1005,262472306053458114634320543810),(1006,1103503968993730758),(1007,140204712886453),(1008,1139547611097399511),(1009,140202833838296),(1010,4464621033075656753200),(1011,1153061709118619870),(1012,1108012517094514854),(1013,1040450275608510614),(1014,69827377872990),(1015,9076811512942943682710),(1016,572017632124526614),(1017,9003024536647971258573),(1018,139100905914530),(1019,69827377872958),(1020,15369674915),(1021,122060287959175),(1022,3557064724),(1023,6494015112451868573746),(1024,139104663568468),(1025,139104663273524),(1026,262470492037476332793191841836),(1027,414377898989232148),(1028,968383332164452484),(1029,9445872513898734330044),(1030,1139548159779504309),(1031,218257487486980),(1033,1153058409308422279),(1034,1108004270019068039),(1035,69825498669118),(1036,9335052421375286984858),(1037,46733808001044),(1038,1148557008301629628),(1039,572025879736934462),(1040,140754200223957),(1041,9445818464105330745541),(1042,9408947495606255190178),(1043,68727664812085),(1044,563012082607030332),(1045,4026966036),(1046,74357940935342691024781490),(1047,972885278161862676),(1048,69827377725500),(1049,1139536614974136489),(1050,9372031483412244439205),(1051,123314603042287727034376258),(1052,1148550411634221218),(1053,4026966052),(1054,309519165997544756919495245870),(1056,1139544861513105613),(1057,76473634987712128721838227),(1058,5838635016),(1059,4161183782),(1060,69827377856604),(1061,53332018872373),(1062,16711860310),(1063,1153054011731607725),(1064,1031448573777354885),(1065,572013234078015492),(1066,140754200477909),(1067,127002116546622),(1068,8043748802220791185540),(1069,1148555905367113890),(1070,6308945990),(1071,69825498636358),(1072,127007754363015),(1073,136903761657940),(1074,999917329072046103),(1075,114905475416096),(1076,414377898519330836),(1077,123709689569415),(1078,1040433780048076967),(1079,10133700628),(1080,16912310364),(1081,5704687652),(1082,563017031214735452),(1083,16711581748),(1084,563009333223923732),(1085,65289927250924223333195838),(1086,9003042556543501705380),(1087,46732801359908),(1088,314470321470415540720478142508),(1089,981897982156111924),(1090,53332153114644),(1091,53332622876704),(1092,6510329948),(1093,6510329941),(1094,572025879736918108),(1095,9408965512754617868478),(1096,572014334193623110),(1097,10134659104),(1098,6510256210),(1099,118761216049287),(1100,54168272163194087940543309825207550029),(1101,3557081110),(1102,68725651243059),(1103,9194176534),(1104,1144031964371361887),(1106,491573),(1107,47834259169287),(1108,4169459613798752854093),(1109,999887088206897294),(1110,29139205685253),(1111,1324114369768120326),(1112,69827377766453),(1113,563000534983155732),(1114,9076811516241478590614),(1115,1153054011731583152),(1116,9298271534214339461316),(1117,8389320789),(1118,9445746396616225054880),(1119,572024230469492830),(1121,74357239914028594649227462),(1122,9076811514592278274246),(1123,454892702778163205),(1124,76775866424604137023455430),(1125,139103590178928),(1126,495453140528439334),(1127,131948576833584),(1128,631425893449107672498691563726),(1129,4686026999605779816518),(1130,9445746394417000456352),(1131,9445872500154570481824),(1132,9445746394417134698656),(1133,563017031214735420),(1134,1108012517093335079),(1135,9445872513900143747260),(1136,8855473099851636269140),(1137,9445818459157528420528),(1138,98531513050719486512644174),(1139,77380587521266241387331744),(1140,5192893615155299817392525767377065),(1141,8302021240249378193558),(1142,9408852906269715513494),(1143,1153054011597529264),(1144,1040450275138142343),(1145,9408852906269715611798),(1146,3689691126247949647876),(1147,544992186539229222),(1148,563000534983155748),(1149,9445872495206566863053),(1150,1099010815599329485),(1151,468430992873914404),(1152,9335156015163040694444),(1153,119688342092277903713206338),(1154,307042076661112988414421516332),(1155,507923),(1156,3911124121526622322720),(1157,1153045214095073300),(1158,69825498669088),(1159,572010485097603104),(1160,123154966773793),(1161,633902378470248625024578281678),(1162,9445881522748866920557),(1163,127008694296791),(1164,140204511600855),(1165,17114833111),(1166,1139531666433941652),(1167,7969952820925654245509),(1168,77380661434362020106969276),(1169,1148536666665402575),(1170,1139529467276443853),(1171,1117015317564457080),(1172,572019281996062790),(1173,1144034165945630846),(1174,1148557009710989502),(1175,1153061704957296800),(1176,508960089911697440),(1178,51682885287958),(1179,563003285440167968),(1180,572025879736918076),(1182,8389484636),(1183,1121528813467713696),(1184,8389361723),(1185,1067443828376248418),(1186,74961370777932934717407352),(1187,69827176046639),(1188,981901280825409620),(1189,262472608211103519599786893318),(1190,1031448024491663570),(1191,127008492937429),(1192,3099395315889445421062),(1193,1108007568553975958),(1194,9408979023553701462238),(1195,544994935452770340),(1196,262473817100029646078455365636),(1197,3837386691975785865248),(1198,9445881516150924902576),(1199,486445941273698372),(1200,1513271053555212304),(1201,262470492037476332790708486148),(1202,69823657410009289765077124),(1203,8523702366),(1204,141295700902000),(1205,130857387729111),(1206,1085476375001964680),(1207,572024229395554336),(1208,127008023158934),(1209,108312969494662),(1210,972895730300346391),(1212,8449491581454282342460),(1213,2271899778577775274351287710793772),(1215,572024230469156911),(1216,981902380337037398),(1217,9408947493957323702462),(1218,4685981960860726591535),(1219,1153025970829394065),(1220,1153054008510218385),(1221,1040450275608494216),(1222,1117025213370474616),(1223,138553499295951),(1224,1153054011261837488),(1225,53332488609824),(1226,8523395679381877997718),(1227,7423673909982550660257605573017646),(1228,563003286044188704),(1229,139103322202327),(1230,1148557009375518882),(1231,1080983771162443888),(1232,563012082741321764),(1233,118211795656837),(1235,1108004270019068111),(1236,9076838540037124849798),(1237,76473450434696951191093424),(1238,73752444949314404689027219),(1239,633902378359595187678180262094),(1240,972890232742617221),(1241,1315106072478261252),(1242,9445881522748665798861),(1243,117661972725812),(1244,1148554810553671896),(1245,1148544913740849359),(1246,53332488618001),(1247,56628204453895),(1248,2150190453584585924434242635448324),(1249,119989946348879154363678798),(1250,468430992672694351),(1251,7674638256168252850309),(1252,32040260876468462656159764),(1253,1153045214095073440),(1254,1153045214162182304),(1255,9187451443338951557268),(1256,1139547061610004600),(1257,9445872508951536042203),(1258,1139503072822354004),(1259,1080989266169765993),(1260,1117016417612955768),(1261,62128917282833),(1263,1148557009174143191),(1264,954843394345042007),(1265,1080990365681393769),(1266,959366237707739270),(1267,9334710100518767632471),(1268,572019281391935567),(1269,15053034108739421585474),(1270,572025879736934494),(1271,6308945958),(1272,508966138433806372),(1273,563003285842878496),(1274,10804707348),(1275,9445818456959444770976),(1276,52232909922324),(1277,1148550411634393254),(1278,5704802357),(1279,314468809833471633322033012780),(1280,8389304373),(1281,9003002018649834406021),(1282,9187469459386929922181),(1283,69825498636373),(1284,6509740052),(1285,6510313552),(1286,3557031958),(1287,6509994006),(1288,6308945982),(1289,12080472146),(1290,4686022496006420889647),(1291,9445881516150320775343),(1292,563017029805056045),(1293,30830043577577798159613956),(1294,1135039063399170237),(1295,9445818456959444811991),(1296,47834259144711),(1297,4612194982366664163364),(1298,549711876332749477534313398420),(1299,53332622835729),(1300,125908511531156),(1301,1108018014988288207),(1302,9445881521099398504670),(1303,53881573187643),(1304,130857387704535),(1305,9445881514501254799550),(1306,139102583545977),(1307,1031443076219551892),(1309,1108009217821393103),(1310,9445746396616225120463),(1311,1148557008569884834),(1313,1121518367436087446),(1314,14227628085),(1315,1153058410180960472),(1316,6510272532),(1317,1024053),(1318,9002984002601856114836),(1319,1076417492459208774),(1320,121502545084448),(1321,9076798002144061571207),(1322,1080994217999245484),(1323,1121518367436087431),(1324,125909249466501),(1325,14362673237),(1326,5838979125),(1327,68010121102126211715580016),(1328,9445818464105330450577),(1329,139102651064525),(1330,62128917299217),(1331,972894631460708550),(1332,118761685901447),(1334,15101255815),(1335,9445881507354093682848),(1336,14363033768),(1337,13221240917),(1338,544996034964398118),(1339,1031443076219043987),(1340,1099005318040944804),(1341,981902380739707084),(1342,1153061706366836926),(1343,1153054009650970799),(1344,9445872500154771898583),(1345,1099005318040723589),(1346,572025879535558743),(1347,21103969149531606475260609450996088876),(1348,1342316552),(1349,1031445275242807444),(1351,17114800341),(1352,9003042556543770403012),(1354,139103322169551),(1355,495453140528414767),(1356,77380624486822979638263982),(1357,508963939410526255),(1358,139103322169548),(1359,2535581007851001123897026340339718),(1360,4169459613797343174701),(1361,9445818456959444811989),(1362,55528894382085),(1363,609133602681357510002217107588),(1364,53332421533776),(1365,508963937866604583),(1366,69827377856572),(1367,9445881507354093674656),(1368,999917878961578119),(1369,1139543212245655728),(1370,69826371084375),(1371,2576128491667288936085707345477676),(1372,1022438075987951764),(1373,53332622811168),(1374,262463237744553761983627837444),(1375,2435051291319650533380),(1376,1008926177124515936),(1377,382843355815747604),(1378,495453140527923222),(1379,69825901010991),(1380,9445872508951535943856),(1381,4169459613796068098093),(1382,247607957346947703477347958790),(1383,1153051809486839968),(1384,4686022496006420889679),(1386,8117540287063663362181),(1387,8302025743299115614368),(1388,32038969451239472898433028),(1389,3689646076509055803396),(1390,123709689569413),(1392,1035953269896061033),(1393,572024229798355023),(1394,2435145868011806728196),(1395,53332018855968),(1396,53332018855953),(1397,46732801130504),(1399,508966138500735024),(1400,572018181947047958),(1401,15089936610131060293671),(1402,30830043577577798159638532),(1403,9335065932723052249140),(1405,68726724976693),(1406,8486475169086804394118),(1407,127006881923183),(1408,129757741392005),(1409,135805055565988),(1410,837764099563724943),(1411,4649056922774018555943),(1412,38085074311364760412979222),(1413,77380144799410672119685280),(1414,1153054011597365424),(1415,38085775481295445602770983),(1416,2150190453584585906418744278794244),(1417,127002116628567),(1418,9113637413006729183379),(1419,1153058410180960481),(1420,9408979022453115945021),(1421,633901772974235573491680477344),(1422,9445872500154771898528),(1423,1153060607929000143),(1424,9076838540037124710535),(1425,16643981364),(1426,1139547061609234532),(1427,16107044916),(1428,3689713644246086500356),(1430,633901773896676373164203933905),(1431,9371981942711529709673),(1432,8486529193585601749044),(1433,1035953269560516713),(1434,124809201172684),(1435,1153060608063275196),(1436,8855473082259047522356),(1437,1139532216055480488),(1438,1139537711398051893),(1439,9408979022453518598306),(1440,8117540287062857785477),(1441,8449626720235536687237),(1443,9335169515514951745656),(1444,1040457422299537541),(1445,1819512527668027438),(1446,56080931921940),(1447,307042076882518952194490089516),(1448,5192923331761572848961158559473868),(1449,1139531116745236676),(1450,4649056922774018629678),(1451,5838905376),(1452,6510272565),(1453,2251609936497372893390938084573223),(1454,3557031944),(1456,1139533859148005463),(1457,98966181159044),(1458,14831853662),(1459,15503482966),(1460,9408843898519966613556),(1461,1139528365549494324),(1465,1148557009375502524),(1466,50583239294995),(1468,3910970979345934680080),(1471,8523726907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510261,get4 s2510261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3400e81130f71 0xe3c1ca80a1082a 0x18fc343858b024a 0x9d4070872d13ce) (w 0xd1c4c0827904ee 0x34c17182e905de 0x20633e80810d3a 0x2012070c0af1165)) (q (w 0xfbc1178237142a 0x10d452941258802 0x4de2178a52825f 0x18820d3c5530749) (w 0x2a443e842118bd6 0x8dc2db421b858a 0x236a182c647107a 0x16744248ad1024a))) (q (q (w 0x2940044125899e 0x267c00880808013 0xd4c435801b068f 0xe9615885fe86c7) (w 0x2d021f7c11d1399 0xa343114401807a 0x84c3794457946e 0x37434544878f3e)) (q (w 0x24ac1d984b181b6 0xee41b987f30806 0x7544ba80e48977 0x2843fe41d5822a) (w 0x156615681d489bb 0x137438680c10d16 0x161c09884bb0ed6 0x284110828d0772)))) (q (q (q (w 0x12ee3a48a290072 0x137619783330759 0x230a2c4cb211351 0x2892158c5970562) (w 0x16ce1b9842f0806 0x1a2a2ffc55f0fdd 0xebc156856d013e 0x27e1eb83db075a)) (q (w 0x1fac3c28b2f11fd 0x9f43bc83730262 0x12ec1dc803d0962 0x2ae201ec4870e92) (w 0x1a2c3f483d7012e 0xc402881611256 0xb14165834b06aa 0x165c4b882ab129e))) (q (q (w 0x5863888b2f0772 0x32c050809f0721 0x1dac08c80e901d6 0xd2c1ae83551256) (w 0x64204fc373058a 0x26b20bbc1770bca 0x5dc0a684b18b16 0x1a2c04f82ab0576)) (q (w 0xc403680670d6a 0x117a04fc37300c2 0x4643fe815505fe 0x1a2c04884b10e1a) (w 0x5363b587850262 0xf9432e8b4b11f1 0x4fc20082830e1a 0xc040d6814d003e))))) (q (q (q (q (w 0x121424184a10fa6 0x24ac2398b530f42 0xd841aa87850d6a 0xa9415582ad0672) (w 0xb2c16786250536 0xdcc0988793013e 0x1bcc01e81610ef2 0x27e3a484870976)) (q (w 0xf942c18a230f41 0xe4200813f872a 0x5363cd83730262 0x1a2c2b184af0729) (w 0xb2c19480671192 0x165c155894f058a 0x4fc1c8417786e6 0x26843d0413f8f36))) (q (q (w 0x21640ea42ff8f36 0xbb45a989250ed6 0x1e1409f80a105fe 0x1b5c04f814d02ee) (w 0x5843bc83730262 0x121c25d86f3007a 0x1024585403d8e92 0x1d241dc803c813f)) (q (w 0x2bc11a81fa807b 0x5361808950827f 0x20ea0b0c3770961 0x1e4c52e8209161e) (w 0x22c3d081e301aa 0x1d24106870d0262 0xf6243803d0eb6 0x5de11b84d70b75)))) (q (q (q (w 0x81a01ec03d0de5 0x10bc28f41d59612 0xbb615586ea83f7 0x162c1bb80c10725) (w 0x2642b383e285ff 0xdcc2d981fb085e 0x12161e087e08803 0x2572257c57b1649)) (q (w 0x100406244b18bea 0xedc1c98a0316c6 0x10061bc85870806 0x3261f980c908bd) (w 0x4225dc4ed1619 0x21b2276c859054a 0x20cc3f4869d1086 0x11dc54182b30b2e))) (q (q (w 0x1bdc36c8b390b02 0x14c44a78b388b67 0xca418488828c37 0x23741d3462187ae) (w 0x220a32ec0d513de 0xd44441465f8806 0x10e437d435186b6 0x1374083846c86b7)) (q (w 0x240c2d188be820f 0x137633186650c86 0x11fe498895b08fd 0x2a9a332c9c30c81) (w 0x1aee4b280dd01b6 0x6e235fc00b0189 0x8020dcca470ac6 0x74c29742018932)))))) (q (q (q (q (q (w 0x28f444144998a8a 0x1c840c289f08d93 0x24a4380418589a6 0x1c22269c29b0556) (w 0x15fc2c746cd90ee 0x126624c854e8b1f 0x1a9236bc4dd11c9 0x108c3d246eb8232)) (q (w 0x1c7627e87ec8e23 0x129c254805f02c5 0x129e1aa88e282c7 0x74e0e987f503b1) (w 0xbb448b82871105 0x197a0ecc3730562 0x161c11080730fe6 0xedc1b981d91662))) (q (q (w 0x161c11d888283b3 0xe962cb83a48477 0x253c15586210589 0x45c52882208c43) (w 0x197e19c83610d4a 0x1a943b8c11901d5 0x197c167806100da 0x1b641468a290142)) (q (w 0xa3411086211672 0x197e08c80e88c43 0x262c030806d0d4a 0x1f861b987eb0196) (w 0xd5419484431105 0x2cc436c894f0fc2 0xca61dc86210dee 0x186c158842f0475)))) (q (q (q (w 0x7643838b390dee 0xdcc19486fd076e 0xca61ae8b3883b3 0x294230dc2bf0721) (w 0xd3437e86a50232 0x1a92310c3390692 0x1bf23f0c361137a 0x188457b87ef9416)) (q (w 0x104c310c3e50672 0x1c2c45d86fa8827 0x220a408c6f90c42 0x2044419c349122e) (w 0xca618484130652 0xc2420183491105 0x11dc3e848118652 0x20f637b828d0b0e))) (q (q (w 0xce41f283090fc2 0xca440886fd0c42 0xca43f08b388653 0x204437e83e50672) (w 0x220c1a484148653 0x1fba408c6210612 0xf9419c88110806 0x1bec41984128fdf)) (q (w 0xc243f786f90c7e 0x1fbe2fb8a2c8827 0x282a3f0c3390fc1 0x3aa408c3e50672) (w 0x1354280849d008e 0x155c1b585b510ea 0x44c1c283890aa6 0x1be4058894102ee))))) (q (q (q (q (w 0x220c35283c90806 0x204437e834906be 0xc241f286f50e0e 0x1c0419486210e16) (w 0x26f437e40478826 0x11c1b0835d0d4a 0x1eca023c3e50672 0x11c36641778f76)) (q (w 0xcac1938176808f 0xeec1b983aa82ef 0x12c4df43298b22 0x18043fa87a88097) (w 0x1be419c8ae68777 0x21dc3848b6b03b2 0x171c29e85c28827 0x1ac18682c88a03))) (q (q (w 0x28c434e88830a02 0xdec1bc88611456 0x16cc2b885650aea 0x2cc415585970db2) (w 0x140643b870916d6 0x1886058811510dd 0x13a44418443076a 0x1af43fa836f0a02)) (q (w 0x18044c885970a32 0x7744d586fd0df2 0xaac0ec85b30db2 0x21dc3848b3116d6) (w 0xd84375841289d3 0x7744d586fd09d2 0xaac36c81d90b66 0x21dc3848b3116d6)))) (q (q (q (w 0x11c4e988828827 0xeec253854f14fe 0x138c35e860103a6 0x2dac2d984130777) (w 0x220a209c8770e12 0x2a02253c4430892 0x2dac37e8789077a 0x1a72274c8770e12)) (q (w 0x18040e9450181b6 0x9b6014826c83a7 0x1bf428cc3f51415 0xce42d485bf0c06) (w 0x2ba437e45b3808e 0xd341a485bf8d4a 0x88437c83391106 0x21dc3848b6b008e))) (q (q (w 0xd4c1ab85be8f77 0xce42c085b30f76 0x2dac02382210df2 0x1b722d9c8770e12) (w 0x1be22dfc4fd12d6 0x1c245b582210a32 0x266c37e451990ee 0x16cc18587bb0a32)) (q (w 0x1c245b58339008e 0x1e34364451990ee 0x2dac1de86031502 0x1cd22d9c8770e12) (w 0x261a364c595147e 0x16ac2ea81d70486 0x75e35e85c30b36 0x1af40eb811b00f9))))))) (q (q (q (q (q (q (w 0x243c0e2890483af 0x46429c85331262 0x75c35281c58686 0x1bd4364870d0b7e) (w 0x1c1c28c847b0d7a 0x1be42d986fd0776 0x1c245b582210826 0xc5c2c085b110ee)) (q (w 0x104c37a81c483af 0xeec2df870708f6 0x16c443b870916d6 0x36c06e8972838b) (w 0x15c41da84890916 0x16042e385670ade 0x234065889e8b57 0x14d43e681c1021a))) (q (q (w 0x1f42d584cd09e2 0x1af4253811b00f6 0x16fc43b870916d6 0x17b438681c50d4a) (w 0xeec383831703ae 0x1be42d986fd0826 0x21dc3848b6b0442 0x37405a47bb8a32)) (q (w 0x4342ec89c701b6 0x14d43e684550382 0x16ac26684f10a66 0x44403e84a700f6) (w 0x16fc0e286a50f76 0xc5c0eb85ed0e1a 0x146435e888309da 0x16cc37e83bb0e0e)))) (q (q (q (w 0x2dac11084130df2 0x171a03ec8770e12 0x21043c6856f04c2 0x66a05ac58109de) (w 0x1fd40e8811b00f2 0x3d4582419b8d7a 0x129c08d8819005a 0x13c42df85350382)) (q (w 0x1f542e3870d099a 0xeec38386bd0336 0x2dac1bc85810826 0xb62d488770e12) (w 0xb4352834315d1 0x16cc37e80b500fa 0x1c245b582210df2 0x14641dd870710ee))) (q (q (w 0xb41f28a0a805b 0x183c136838280fb 0xaac23b88c8816b 0x239438080f58b2e) (w 0xe6c48d842d0b7e 0x104c43b870916d6 0x190c33182eb0776 0x221c37a87030792)) (q (w 0xcec05a81150aae 0x101c37c807d067e 0xf9423d87030792 0x1f61dd8707005a) (w 0x11c423b86d70e01 0x1bd41bf84111082 0x1604209839b0e06 0x1c245b585bf089e))))) (q (q (q (q (w 0x1c1c19d833f10ee 0x13b416240b58776 0x66e1dc8a63051a 0x1be41f280b51415) (w 0x1c2435e8b6b0336 0x246c38640b590ee 0x2dac03e80b5038b 0xb428c88770e12)) (q (w 0xef43018490805b 0x2dac28c802d0dfa 0x1b22016c8770e12 0xa6c24e407d8bda) (w 0x2d61b285570756 0xaac23b81bb0959 0x6ee293852d0b2e 0xb437f84d316d5))) (q (q (w 0x75e21b88d083a3 0x2cb2130c3651129 0x98437c426d808e 0x21dc3848b6b06e6) (w 0x180c136849084c3 0x159413086fd077a 0x1c240168b6b0ae2 0x1242130c53110ee)) (q (w 0x2dac1de860306a6 0x2dac54e88770e12 0x11fa136c8770e12 0x22a41e543bb921e) (w 0xf9443d818508b6 0x165c36087010dba 0x129c4d387dd0ace 0x1bfc20987030dea)))) (q (q (q (w 0x9b437e8531005a 0x1c3418b86bd09da 0x9845b588831246 0x1be21e5c8770e12) (w 0x45437e442d910e 0xf2c256c26d08ff 0x1be44018b508797 0x2da44d745198b52)) (q (w 0xaac269870d0b2a 0x18841d645278a62 0x21dc3848b6b094e 0xf2c28c826d0dfa) (w 0x16a4293802d0a62 0x1c245b583cb05d6 0xf2e01686ff10ee 0xb437f84d30389))) (q (q (w 0x134e43b870916d6 0xcec21283f508b1 0x246c38686dd0dae 0x1c0c37a870108e6) (w 0x104c17a85310736 0x298c37c802d0dfe 0x9b437e8b6b0796 0xfc228cc8770e12)) (q (w 0xa2e14589b10dd6 0x134c40a80db0102 0x165c13686fd0796 0x2dac13085190fd6) (w 0x1c321e5c8770e12 0x1c241e585ed03a2 0x154c44a41d190ee 0x1fac20d8701117e)))))) (q (q (q (q (q (w 0x7441308b6b075a 0x17b4386826d0dfa 0xfc643b87090796 0x1b7423981150775) (w 0xe6c38186f50e02 0x104c13686fd0a62 0x17b4386802d0dfe 0x21dc3848b6b0796)) (q (w 0xeac14584a689a7 0x36c04084d30b2e 0x9845b583f101ba 0x1c2413686fd03a2) (w 0x1efc501428b90ee 0x1b5c040831707e3 0x1b7406d84731152 0x253c1d687fb0e02))) (q (q (w 0x1be44018a63094e 0x17b438681d10516 0xe6c38186f50796 0xb437f841316d6) (w 0x9b437e82610a62 0x2de20e8c8770e12 0x46429c8aab0b4a 0x1b5c1dd833b15c6)) (q (w 0x1b740c2849f1152 0x1c0c37a891b0e1a 0xee437c85310736 0x1bf4380847316d6) (w 0xb437f841304da 0x6160e888770e12 0x74420d83b90859 0x1c245b5826d0dfa)))) (q (q (q (w 0x9b437e811510ee 0x12b405880e484db 0x98413683b50196 0x165c0e883b90df2) (w 0x21dc3848b6b030a 0x1c245b581850556 0x16544aa418590ee 0xef457b846483a3)) (q (w 0x2dac37e878906ba 0x61438388770e12 0x9b601d881884c3 0xa94130811707d5) (w 0xa2e43b870916d6 0x298c1c7826d09d9 0x1af437c880306e6 0x21dc3848b6b055a))) (q (q (w 0x9b41bf800c84db 0x1be41fa8908801b 0x1c0c006891d0777 0x1c245b582a504c2) (w 0x242437c400d90ee 0xf2e38183e50f7e 0xf2c00683b90775 0x98408b87030516)) (q (w 0x1c0428482a50836 0x21dc3848b6b0556 0x340e8870c801b 0x21dc3848b6b09fa) (w 0x1f4c20d81850e0e 0xa6c01686ff0826 0x1c245b582ab0e02 0x9b448e400d90ee))))) (q (q (q (q (w 0x116c37c83e50772 0xa941308117110e 0x9b643b870916d6 0x1bf437c8117110d) (w 0x9b4253843914c6 0x21dc3848b6b001a 0xd84530400d8d4a 0x15244a1816c84db)) (q (w 0x53c36c81df00da 0x104c3e984a109fa 0xaac38084730536 0x1bfc43b870916d6) (w 0x1c1c0068361005a 0x10e4130400d830a 0x1c245b586fd05c2 0x102c17e41df90ee))) (q (q (w 0xb40ef8883147a 0x1e241ae84e9001a 0x1bf41de81850e0e 0x77e43b870916d6) (w 0x21dc384891b16d5 0x1fec28042618e1a 0xeee20d828b875a 0x77a1e5c4430515)) (q (w 0xdcc1f843eb9116 0x2dac1f586f91006 0x1be21f5c8770e12 0xf2c4418a631116) (w 0x77c0068b6b07d6 0x221a1e5c8770e12 0xf2c1dc86f9095a 0x21dc38481df16d6)))) (q (q (q (w 0x247450180c48797 0x1be440180f30772 0x106c1f283f51032 0x21dc3848b6b06f2) (w 0xeea079c1df0796 0x2c44e443bb8066 0xce41dd83b90df2 0x1bfc38180f308be)) (q (w 0xf2c2568425005a 0x2dac00681df04c2 0x2722079c8770e12 0x1be405883eb87ea) (w 0x12b4079888314c6 0x1c0c13083cb084a 0x1c2401686ff16d6 0xfaa079c1df10ee))) (q (q (w 0x98638180b1022a 0x2dac1dd83b90df2 0xd2c18b800d0dfe 0x77c0c2870701e6) (w 0xeee43b8709005a 0xa2a1e5c51b03a1 0x98437c83b915aa 0x1a9408c845b07ca)) (q (w 0xc5c00686ff066e 0x1c1c079802d0696 0x21dc3848b6b030a 0x45455d400d83be) (w 0x168c47286630c86 0x145c2e987010aa2 0x1c0c37a800d09fa 0x1c3418b84130736)))))))) (q (q (q (q (q (q (q (w 0x61438380f30796 0x77c43b870916d6 0x1c245b584490776 0x742006c0f310ee) (w 0x11a2016c51b088e 0x14ba079c46d008e 0x6162a4854f0bee 0x74603382a90901)) (q (w 0x157c25380c51499 0x2c00983b1075a 0x3741b983b9055a 0x10dc2fc80f283bf) (w 0x986006870a81e7 0x9da19bc6bd09d9 0xca452b8a43012e 0xec620d8b648653))) (q (q (w 0x10d41ddc4091105 0xec61eb83b10dfa 0x129a06ec0dd0a01 0x2c521d8c3b1035e) (w 0x37427683af07b6 0x77c147869d0516 0x77e1d883730d7a 0x157c1d7828f01b9)) (q (w 0xec41b981df0726 0x82c0f38b5a83bf 0x107c4ff87f7040e 0x222421281e79112) (w 0x2124065818f09b6 0xebc38586ff1062 0x157c2c1858707ca 0x1bf40ef83950722)))) (q (q (q (w 0xec41b987030dea 0x21d451486fe83bf 0x47446c860b0e0e 0xdcc1f0870b0b3a) (w 0x77e0ef83e5008e 0xa3c1f1809b05dd 0xebc529837309da 0xe442af85610fba)) (q (w 0xdcc35e81df0726 0xa5406e41df8762 0xec42af83af0722 0x82e1b981df149a) (w 0x20c4212823703cd 0xf9420486fd16ca 0xebc38580cb0416 0xbd4526855f0b06))) (q (q (w 0x1c0c37a83b103be 0x32c0f341df86e6 0x1c02105c7030dea 0x82c1d78597150e) (w 0x116c4b7890d0836 0x454418822f046e 0x103c37e870b0b3a 0x1c0c37a83e50812)) (q (w 0x1682105c2f506e6 0x13fc44084df08e6 0x165c3fb86730e02 0x19ac4ff868f019a) (w 0x107c33681e7075e 0x2124444818f0836 0xdfc1cd87030dea 0x79e1fd883106e6))))) (q (q (q (q (w 0x25ba145c6fd05ea 0x1bf42ce828b022a 0x17fc3f9428b84c2 0x27a145c3730516) (w 0xd6456b409f8c16 0x1c0c37a81250e0e 0x1c2c37f820b03b2 0xdcc170823b05e2)) (q (w 0x77c145809705ca 0x2844fa88770e12 0x82e0ef828b0196 0x32c1058a090df9) (w 0x82e0ef80a10516 0x79a145c0130d7d 0x1c2c212884905f6 0xf943df845b1416))) (q (q (w 0x32c1d6833705d6 0x4540ef80a101ca 0xec1f141e78416 0xcdc0f3803b871e) (w 0xeb41d7855f0ace 0x32c10583730d7a 0xa2c050811501ca 0x79e10584a703be)) (q (w 0xa5621784351105 0xd4403d803515ad 0x44408980610d4a 0xbd605080e501ce) (w 0x220c17a80cb0765 0x82c0f386fd03be 0xeb456a8b6285eb 0x1c044948706866f)))) (q (q (q (w 0x119419b829b0c16 0x100c105829503be 0xbd448b84010dfe 0x1c1a0efc1e70dfa) (w 0x1c2c0ef835d024a 0x76438186f5001a 0x1bf417a84010dfe 0x77e43b870903ce)) (q (w 0x77a0f3c56107c5 0xfec13041df8772 0xa562d689ae8417 0xd4c419835d1106) (w 0x17e42eb8465064e 0x1c342ca83b7086e 0x82c37e42f583be 0x26d2105c3e505ea))) (q (q (w 0x6f434a42f58bd2 0x6f62d385e1043e 0xeea10fc5830bd2 0x2cc00443278806) (w 0x15440258a9e8013 0x20ac05485b90b76 0xcde11a81e3096e 0x22b405980230ff9)) (q (w 0xd6605786fa86a3 0xec61c3855b03f1 0x1a321bec37d1059 0x34c36843b78102) (w 0x1bc41ff85b48777 0xf8614984888797 0x1cdc37d85c90eb1 0x1b7c2e486f087d7)))))) (q (q (q (q (q (w 0xf862c383e087e3 0x10063a2863f0ead 0x104e1ba828b0729 0xf561b483ed07a9) (w 0xfb620184090ca1 0x18fc216c20d0dbd 0x2a2224fc4c90116 0x13d412044a1815e)) (q (w 0x34e06988ca8483 0xdc647b83710fa5 0x129e10388af0411 0x166c2a88a4f0bcd) (w 0x13261bd869c895b 0x134e3d281b10fd9 0x137e20184090d41 0xaf2274c57b13a1))) (q (q (w 0x102c32a42bd8bee 0x73e2fc81ce89eb 0x8420dcc5ef0371 0x160442042118862) (w 0x14261e187f28a03 0x3c228bc3bd1479 0xde409b40f18496 0x1e1e28006826f)) (q (w 0x5da125c3bd05d9 0x18043d44177888e 0x43e069810e85db 0x2d3a1bcc60109d5) (w 0x165c35d44eb897a 0x149e1a988328a33 0x492296c2f314bd 0x12d43bb41258972)))) (q (q (q (w 0x12dc3c1452f8f06 0x208c3ec455b8f32 0x216c0da84a88acb 0x20ea0dac5930ade) (w 0x8ce1198aad031a 0xc1616f859d0609 0x14b211bc2371559 0x92c1d289170512)) (q (w 0x2b7428c43a58a62 0x245c1de84910872 0x168631f873a8953 0x86610c8217040d) (w 0x16ae2cb84770fd1 0x16ce31f808b0e79 0x1fb2262c31f0989 0x1bc22e4c31d0636))) (q (q (w 0x10cc27b45e993aa 0x17be10986f089ef 0xbf6162830d05f9 0xc361ba84031299) (w 0x1fc22ffc1190d65 0x224421186218936 0x11142f0465581aa 0x17dc4ae44458b5a)) (q (w 0x19ce25a895e8cd7 0x134a346c1151211 0x224c51444d38846 0x2bcc34c468f92a6) (w 0x1f4c47b818f0432 0x21d42dc85b506e2 0x94c34784ad0dfe 0x254c065820b0e06))))) (q (q (q (q (w 0xdcc1dc83ab0536 0x1c040ef870d0b2a 0xc6c36681d9129e 0x82c225845b08be) (w 0x98408a81df0e1a 0x82e2be83be83b3 0xb3a1b8c0a70c89 0x144a148c29100d6)) (q (w 0xefe2ba86230062 0x282a256c60b0d6d 0xbec2da468f87f6 0x1bfa34cc3f708b2) (w 0x1b424046a591b6 0x3ec1c4448186c2 0xa16014828481f7 0x1bf40ef8b130df5))) (q (q (w 0x125c32a89348d6f 0x108c35b870101aa 0x1ade37e81df0df6 0x1bf435b8a070df1) (w 0x201407c83d48d77 0x1e9422c831d048e 0x116c34c814b0fda 0x21240c786f50e06)) (q (w 0xf562ce839707e6 0x27fc064830101f5 0x21240c786f50e06 0x107c2ce839707e6) (w 0x152207dc3d5084a 0x1b6437e81dd0fc2 0x22342df86fe8603 0xe5e006870b0a62)))) (q (q (q (w 0x13341cb83010e0d 0x3ec3fb84fd1092 0x1be41f986bb0df6 0x1bf4006870b0d6e) (w 0x11dc10c86a481f7 0x194c383865d0492 0x1c0431b89fb0b26 0xa6c14e8553094e)) (q (w 0x1f040a781a9009a 0x28444f783a70746 0x3ec386842101aa 0x1c241cd8b6b0e16) (w 0xc62124c6fd10ee 0xff401080e50dea 0x258a14ec0d501d2 0x841fe829d0682))) (q (q (w 0x1c0c4f980e901ca 0x1bf406a82490dea 0x1c241cd8b6b0e16 0x282c37e811510ee) (w 0x2dac38583fb0dfa 0x1bf443b87090736 0x1bec07d81c48493 0x4544cc40fb8492)) (q (w 0x76437c80fb0e16 0x71612486fb0dfa 0x32449b831b0d19 0x1be438583f308fe) (w 0x1bf438181d901f6 0x3260e282490df6 0x1be207dc5ad1231 0x716064863f095a))))))) (q (q (q (q (q (q (w 0x1bea0ecc0c906b6 0x182c0ec81c5143e 0xfbc19341c58192 0x182c31f86f90786) (w 0x12420ecc1c50192 0x182c0ec86fb077a 0x7160e280470192 0x11c0ecc7e30191)) (q (w 0x10ec08e846c808f 0x11c2fc81d9064e 0x32437d863f0df2 0x1bec31f86f90786) (w 0xa52023c70d0192 0xef407941d985d6 0x11e064870d008e 0x11e023811d0191))) (q (q (w 0x14cc29c818916f1 0x1c1c1ff839681e7 0x77c37c8261038a 0xf0c5334249808e) (w 0x27ba14ac0c906a6 0x2bfc0a7829d95e2 0x11c12486fb01aa 0xa7606a829c8493)) (q (w 0x9842d882951079 0xa560e288770e12 0x232414884c91475 0x165c15983bd0a4e) (w 0xa5437c863f0df6 0x1c2436c86f708ee 0x172c0e280c910ee 0xcc28c4295808e)))) (q (q (q (w 0x32435e83bd0a4e 0xc0605889f88567 0x106c1bf82b3136d 0x92413080470fda) (w 0x2adc26b82368567 0x8de37c81df0df6 0x91412387ed0566 0x92414a87f702f6)) (q (w 0x71438386f50e06 0x92602382610b3a 0x8de37a8703046d 0x91c122859d02f6) (w 0x1c1c59c87ed0fee 0x1c2402381c50dba 0x214072429590ee 0x192405381c701ce))) (q (q (w 0x80c0aa863d0c8a 0x2b4420c84a309ae 0x18fc18087db098a 0x91412387ed052a) (w 0x1b7459c87f702f6 0x1bd438182490e02 0x71438380c9089e 0x9842ce88770e12)) (q (w 0x215c0234085808e 0x29e04282ab0df6 0xa6c155885d0df5 0x11c05385d1010a) (w 0x8ec1bb869c814f 0x1be41e18b49061a 0xa9c15786fb0c7e 0x1c2436c86f70556))))) (q (q (q (q (w 0x2140e280c910ee 0x1c1c11b87ec8477 0x26da11bc047038a 0x91c11b837f0556) (w 0x29c3fb817b048a 0x71438380470b3a 0x29e130823b010a 0x22e427680dd03f5)) (q (w 0xef41a982b71602 0x17543be86fb001a 0x14cc37f8551099a 0x1af436c8929093a) (w 0x21414d87070192 0x2ce402386dd0e02 0x21dc38481c5014e 0x2ec47a40dd8672))) (q (q (w 0x5ec0488383070a 0x1294385869d07ca 0x341de829114da 0x24a437f86d901ba) (w 0x4742ab84a302aa 0x1bec0ef86f90192 0x12742a885d50efa 0x1c0436e80850536)) (q (w 0x71438380a71672 0x3602388770e12 0x27fa023c2f309d9 0x1eb42e98231063a) (w 0x154c1b482f71056 0x116405e884b0712 0x2c744c0408587ea 0x74c55940a791ae)))) (q (q (q (w 0xc2c10889808177 0x1c6c1e1846f117a 0xbdc32140c98816 0x70447285370cc6) (w 0x1d442f1826909fa 0x157c48a40dd8e26 0xda4129873501ba 0x2c41c483850aae)) (q (w 0xf943fa874f096e 0x2abc21d81cf04ae 0x32439b86c5062e 0x7dc2af8b1881bb) (w 0x1014218849503b2 0x7143b1874e838b 0x1f7c00681e3016e 0x1d5406e8981080a))) (q (q (w 0x32606487370b4e 0x324206835314dd 0x17c42e240c98e96 0xb040ee82690d8a) (w 0x3444ac40dd8dc2 0x1d4443481350732 0x237a0e2c317016e 0x29ec0e2874d021e)) (q (w 0x3741f28405081a 0x77413482430e6e 0xde206ec6e10582 0x3742c1840b049e) (w 0xb0437081dd04d2 0x83437040dd8d8a 0x834006410f801a 0x74e1ae88e8838b)))))) (q (q (q (q (q (w 0x77e202840d1301 0xb04106c23f0019 0x341ac882a846f 0x8ee11486c50472) (w 0xb2a11fc5530709 0x4bc00b424980be 0x16b42f0412f826e 0xfd43a341378b26)) (q (w 0x98604585a0849f 0xa463d689e913fd 0x1bb214ac8d3117d 0x18fc3a342a78426) (w 0x83c00642b38eb2 0xaac2b189a8856f 0x18241098813162e 0x762180c591078e))) (q (q (w 0x84c538430b8882 0x144c01c848e8633 0xc761e2828d146e 0xc9e0f180af03f1) (w 0x33c073811900c5 0x18444e0861d014a 0x9141938133026a 0x78c3748a5d048e)) (q (w 0x1b94373829f01aa 0x2a3c37980050846 0x15a42b5831d0b1e 0x84c18c860710aa) (w 0x1b8415b81f1054e 0x78c1f840638426 0x84c03184851042 0x18e1538607056e)))) (q (q (q (w 0x33e36f88210dc1 0x1f1418980550c49 0x15f42c6429f86ba 0xa7c0dc86f28633) (w 0x11bc18c82fd127e 0x10dc37941b986ba 0x181c371893f0372 0x6e6109823d0426)) (q (w 0x6e41098a8f0de5 0x19420dcc2a700c6 0xb1400385650666 0xf5c2c7840b053e) (w 0x24fc1e3835d08de 0x1e9c4e68948800f 0xd7423783d70836 0x35449f83c70c0e))) (q (q (w 0x1e1098607000e 0x8f646b80f70bdd 0xf1c30381e3000e 0xf1c303823c800f) (w 0x8f44e68980847b 0x11bc1eb81e3000e 0x24fc1e3860706ba 0x12641888046800f)) (q (w 0x82c180882105fa 0x11bc1eb80071396 0x181c1e3835d127e 0x18c10986e30b96) (w 0x1e0dc82b7054e 0x33a023c48514b5 0x181c088804716ae 0x11c52586f0808f))))) (q (q (q (q (w 0x1e15b8213000e 0x29b41db4047854e 0x298c28b899e80c7 0x33e3018a810816) (w 0x27ba0dcca4b0f31 0x6ca105c4230caa 0x6ac2858153034a 0x18fc3a141a5848e)) (q (w 0x1e5c14fc08b047b 0xbf61a8880e854f 0x267a180c115141e 0x2a0408e88d71216) (w 0x190218cc3bd0c06 0xc643b2822b0602 0x62c0f982a70eaa 0x1e1c0d28327114a))) (q (q (w 0xa9e3bf81e30e4e 0x4541a88adb01c9 0x6ca18cc1f30316 0x142c0a981b3840a) (w 0x229218ec2470356 0xc6639383270632 0x2a044e588e7133d 0xd06301811d077a)) (q (w 0x1d0c1acc2290f61 0x1d541de80cf0682 0x1c5418c8765053e 0x1e5c3cd81b9054e) (w 0x246c3aa42a7808e 0x1e6214fc29f0633 0xa7c0dc434181ee 0xa7e0238797054e)))) (q (q (q (w 0x7c40dc8b3d0631 0x33c3aa41b9853e 0x78c1a081f1167a 0x18fc2548754819f) (w 0x33e1dd80cf0e86 0xef41e1823d0ea9 0x180c1a040cf819e 0x212067c1e3019e)) (q (w 0x212c1b283b50836 0x282406589710e86 0x1d540f985970556 0x1e1c59e8327114a) (w 0x1e62042c1f10e4e 0x33c3b280851162 0x21614f81b90f36 0xe6410481a91621))) (q (q (w 0x10240d740cf83c6 0x6e606d83b2835f 0x86a0f9c2a90589 0x275c4f1828d08ee) (w 0x2160428b268437 0x9417b80d102c9 0x117c075836b06d2 0x183c392888701ca)) (q (w 0x9608a83f50162 0x19ba0b2c9931391 0x216c113415d82ba 0x2272113c18304a6) (w 0x8f607b823507f6 0xef41ae860b0921 0xa9e11a8aac853f 0x1d22154c63f0dbd))))))))) (q (q (q (q (q (q (q (q (w 0xb1217bc75b0c7e 0x7ec179431984ea 0x6be1e181ae83f7 0xba21a0c4ed0769) (w 0x16cc3a7435b805e 0xf565b0874a872f 0x1d2a130c2610e99 0x3040ff43ef8c7e)) (q (w 0x10741b643f183d6 0x31c18382cc86db 0x53c4ca40c78596 0xc1e1f78738859b) (w 0x23c220ec5211465 0x2b74019447f80a6 0xd244358584890b 0x4438b448f86a6))) (q (q (w 0x14402d80c68933 0x2240c9807480b7 0x5c1a34075811a 0x241c30940c78036) (w 0xd1e00b84988327 0x2cf41e0c3c10dc1 0x126610982b703e2 0x59608a83f502c9)) (q (w 0x12642bd85fd148d 0x101c20780c68933 0x132607b87588953 0x2b0223fc47f1351) (w 0x292c15b44d78886 0xf8c04c8274856f 0x17ba285c38f1406 0x39215bc2b70932)))) (q (q (q (w 0x8d42db4499814a 0x148629880468a33 0x75c4ef8177020d 0xcac20b4107886e) (w 0x7644d785dd05c2 0x105e525800c83af 0x25341678377091d 0x1392247c28d061a)) (q (w 0x37e1aa828901be 0x11a41a9842f0ca1 0x149e4e583bd08de 0xe4a0ecc59503b1) (w 0x16a420385830076 0x154659d880a8a6f 0x158e2e289010b85 0x19422b2c8270019))) (q (q (w 0x47427b809f069e 0xfb4149838e813f 0x83c500800c869f 0x16602c82b48afb) (w 0x11a458d857d0de1 0x182408e83c7139a 0x10e453845858dbe 0x235432845858b0a)) (q (w 0xf1c4e6858509ee 0x2b5227bc609023a 0xb9419042e785ce 0xf0431f886285cb) (w 0xf0608a86e28643 0x15fc2f9458589ee 0x15fe190857d0dbe 0x36c04089a30ac9))))) (q (q (q (q (w 0x290c2c8837314a6 0xfec22d841b1142 0x1614379859d0dc6 0x148437684f70afe) (w 0x1486190857d0dbe 0x17f42bd832101c5 0xb92071c5210de2 0x2d6437142e5880e)) (q (w 0x1b84107800d09ee 0xcbc34a40e381c6 0x83e2ca84470f66 0x15c220829314a9) (w 0x1f0c0de86a7071e 0xdcc1078b3b0aa2 0x22c2c186e10b2a 0x1bbc35c85ed0b4e))) (q (q (w 0x112c379405781c6 0xa4e11e800c837b 0x178400682430731 0x1bc2190c5610b16) (w 0xf643f344f7847a 0x344f286270726 0x15c227832109ee 0x16541d780cb14a6)) (q (w 0x6fc046432186e6 0x117c3518339129e 0x454074806113b6 0x1bb41fd826304ca) (w 0xe4c1ec825b0bce 0x1bc422789e50c4e 0xebc0658a5300ae 0xc842fb83730b2a)))) (q (q (q (w 0x6fe02b86f10526 0x3437282351051 0x1bb40df858b0b0e 0xfec0de83210bee) (w 0x6f637980570de2 0x184c56684db0cdd 0x167c05480b91442 0x16e441585bb0aa6)) (q (w 0x2a60f182350a56 0x2afa05cc0a11491 0x276c05180ad04b2 0xfec06a811501d2) (w 0x15c37886db0dda 0x16e42a987a2815b 0x2a61fd82350152 0x5143728ae111fd))) (q (q (w 0x8e40ff82270262 0xf7c13e80a9001a 0x15ac2b68627072a 0x28b450b85e10dce) (w 0x1ba436d80ad0bee 0x15c378844f0d72 0x2a605080e30dde 0x2a42b885ad0c4d)) (q (w 0x15c129844f0142 0x2b404140a99492 0x162c2f0800d0bee 0x94c054855f0ac2) (w 0x972054c0570de2 0x6f437080a90836 0x15e37980570de2 0x2a637486db0049)))))) (q (q (q (q (q (w 0x15e02b80ad8dbe 0x1084309815d157d 0x27cc01080a307fa 0x45452480e904ba) (w 0x17a437486db01aa 0x1b8405480e30dde 0x15c05486df0772 0x15e2958b068043)) (q (w 0x17e421b83bd08d9 0x28e37980210dc6 0x84371843f0de5 0x5141e1846c828b) (w 0x18fc36f86f30bf2 0x8437180a30dc2 0x5dc07d86508147 0x28c2fc84610612))) (q (q (w 0x84371863f0dc2 0x18fc37085270de6 0x1bcc01086e30bf2 0x841e186e281f7) (w 0x1f8a0a2c0fb0dbe 0x17e41298a7d07da 0x51405180210dc6 0x28e37980fb0dbe)) (q (w 0xd4c1a4830d0ca1 0x28a07dc6ef13ae 0x8601086e3023a 0x28e0a9815506e1) (w 0x18fc36f83c3013d 0x27e14f860b0dc2 0x1c941fa86cf04e1 0x1b7c18b86e90162)))) (q (q (q (w 0xf020a2c09f0dc6 0x253c570415d813e 0x5740a2417780e6 0x51607186ef02ee) (w 0x17a20aec3a11109 0x22840aec15d04ba 0x172c37481450dc2 0x38c377809f0dc6)) (q (w 0x5de22481458042 0x51420d86e902b9 0x1b8c01081770dc2 0x51607186ef013e) (w 0x1ba436d820b0a1d 0x2a14211859d0d32 0x1bbc31f85e909a6 0xdb20aec02101c6))) (q (q (w 0x19f20aec15d01aa 0x1fec0bbc3ad01b6 0x1b7a0dec3b91346 0x1ba436d81bd004a) (w 0x5743708449054a 0x27c3718317028a 0x219436f41bd8a62 0x6f40068025141e)) (q (w 0x112415286e90db6 0xc5c0a2815d0dc2 0x516298809f0dc6 0x2a604f80a90dc5) (w 0x134c34c87331009 0x1ba436d86e11142 0x16d42dc818f0b96 0x1e920aec0210b3a))))) (q (q (q (q (w 0x8bc44041bd93fe 0x1b9c570847311ca 0x198c0de841b129e 0x1b6c4bd864308f6) (w 0x38c37785310dd2 0x1b7c1cd818f0042 0x2d8c4a941bd8152 0x12344f285690072)) (q (w 0x161c1468a290912 0x136c20d86e50ff6 0x5741dc81bd0d32 0x13342dc80a90dbe) (w 0x167404f86e30b6a 0x45c4b0415d8042 0x1ccc0d8863d0cee 0x205c3f6845b08b2))) (q (q (w 0x63c29886e9083e 0x27c37185b50b72 0x116208bc0210b3a 0x45c0ae85c9084a) (w 0xfec010809f0dc6 0x142a04fc09f0dc6 0x19442d484430ff6 0xdcc1dc8a63123a)) (q (w 0x17a459d85830dc2 0x45e36f86b90de2 0x1bbc0a280a9013e 0x15644f2409f81c6) (w 0xa3451482150142 0x27c376888d0dca 0x5161fd80e30042 0x1a641b6804d04dd)))) (q (q (q (w 0x27bc42f8a8513da 0x1ba437088a101aa 0x167404f86ed0b96 0xee40a2415d8042) (w 0x494372414582ba 0x8437686e90db6 0xeca0aec0e30dde 0x28a41a7816116c6)) (q (w 0x5741868587051a 0x1b8c1e1809f0cfa 0x105a0aec373028a 0x1b8a0aec15d1346) (w 0x5760ae814514da 0x224426582011589 0x6f606a84ff117e 0x5ec21482470609))) (q (q (w 0x2ad43f687f716fe 0xcf413341bf8b3a 0x48c31d86670546 0x6fc2838505053a) (w 0x80606a859d037a 0x278c2c382af0435 0x1b6c020820113ae 0x8407186ef0dd2)) (q (w 0xf0c2d8809f0dda 0x57437081450dc6 0x19f417f81488417 0x1f4401884f30812) (w 0xb6423b82cf0912 0x278c07d8587051a 0x3ee1e186ef13ae 0x13442985d104cd))))))) (q (q (q (q (q (q (w 0x6fc100829d0002 0x1b8410580fb037a 0x16740a286e302ba 0x38c37486db0b62) (w 0x3ee04f86ed0042 0x180c28b8a810ca1 0x1b8453183b90816 0xdfc07186ef0bd2)) (q (w 0x45a0a2c0fb0de2 0x38c377837f01f6 0x1b841dc8a68822f 0x38c37780fb0bd2) (w 0xc04337415d86fe 0x3408a85c1121a 0x45c18b815d13ca 0x1bb437486db123a))) (q (q (w 0x1b843788021013e 0x38c37780fb0bd2 0x45e0a286e306fe 0x116c48f841b02ed) (w 0x117c19c83430d46 0xee404f86ed022a 0xa941f281450dc6 0x1bbc2f486e11676)) (q (w 0x1bc408b837f01c6 0x45c59d815d01f6 0xe1a07dc0fb0de2 0xb2413e83831296) (w 0x10402986e306ca 0x16244d483b30682 0x1b7c35c86e90db6 0x11dc2cb82ab01f6)))) (q (q (q (w 0xbac170832b0666 0x278c4b581bb062e 0x27c07186ef13ae 0x9c2020c0210b96) (w 0x112c12a4053816e 0x3861fd80e0822f 0x116a0a2c1eb0019 0x251c29c415d87d2)) (q (w 0x22c39f41778a0e 0x1abc44841bb8f1e 0x26243a482430f7a 0x35408986a903c2) (w 0xe5a0dfc63f0c02 0x8dc1cd81bf093e 0x786216800c837f 0x6fe31f81bf16ae))) (q (q (w 0x1ef43f885cf0379 0x3540df874311c2 0x125a0dec63f0e7a 0x98405d83070846) (w 0x6f425b84b50e86 0x18fc361839b0e7a 0x56c36f40bb81aa 0x7ba05dc0bb0c7e)) (q (w 0x7fc006415b83e2 0x3160f880c4837b 0x32060c0c10019 0x7f400640c38186) (w 0x7ae2c5800c837f 0x320a0c1410019 0x7c40a44147828e 0x7be3e5800c8293))))) (q (q (q (q (w 0x320fec7df0019 0x7c431141ff901a 0x82e4d1800c8403 0x3210ac2b90019) (w 0x2964006421b8cb2 0x8be0f88b3c844f 0x2d8a11cc1f105a5 0x7c4178425583e2)) (q (w 0x96e17f800c84b3 0x320bfc17f0019 0x7c401b416182c2 0x9760f88a12806f) (w 0x104a131c1f107d5 0x7c4145426583e2 0x9be0f883be84cf 0x115a145c3f10019))) (q (q (w 0x15cc00641f183e2 0xa0440d88c6801b 0x9fc3ed82908503 0x3743aa8a7904c2) (w 0x1d44227825705ee 0x77c18b86030e26 0x1ec4434818b0262 0xe141b4838904fa)) (q (w 0x1cdc1f2810f017a 0xbdc15e80c884af 0x95c3a789c1158e 0x180c3898751089e) (w 0xac0c581e303be 0x1ec4115838910d2 0x43c05e838506d6 0x81a12bc73707ca)))) (q (q (q (w 0x9fc4ac89ff01a2 0x16041c0826105ee 0xda412b855f0ac2 0xe241c2818b0056) (w 0x78c05e88690f62 0xf940ef8317021e 0x2f639b87130ea2 0x77e1a4843d08d5)) (q (w 0x1cc43a7855f02c5 0x7040e581b70e42 0x9043e686e104d2 0x2cdc3aa85cb0d8a) (w 0x58e30185c5099a 0xb0c37082430ffd 0x158c2358acf032a 0x58c53d85a90866))) (q (q (w 0x8a409885c5014e 0x77c0f187b110e6 0x180c06e8737017a 0x1b840ee892e814f) (w 0x29c17b80c9046e 0x4740878603089e 0x29c0f18262814f 0x1322053c6e1038a)) (q (w 0x78c3aa860b01ba 0x2f608e86e1038a 0x109c2f583bd020d 0x3761a483628193) (w 0x762083c3bd1315 0x11b44fb80dd122e 0x8843a2410f886e 0x16e43ba83e507fe)))))) (q (q (q (q (q (w 0x67a0b1c59d1272 0xfc1ca819f84e6 0x58439681470186 0x51e09989a0807f) (w 0x7e40a980230241 0x248a090c1e30412 0x31a0dbc3730772 0x2a8a0e0c52d0a62)) (q (w 0x7620e5c42f0c16 0x133c15387850bf2 0x14dc3c181cb0efe 0xef409788c5042a) (w 0x1b2c110876d06e6 0x142a0e5c917085e 0x157c2b3839314da 0x245c21786cb0396))) (q (q (w 0x1a5a0e5c373077a 0x157c1c9809714da 0xac451d82a515aa 0xdcc1de83b30692) (w 0xd4c08e8ad683b3 0x7640e581c083bf 0x20c3d041cb83be 0x27b43cf4083852a)) (q (w 0x1dcc04141d98f3a 0x42041c49503b2 0x9540828a0303ce 0xdcc1de8a3b116a) (w 0xec00d410583be 0x3141d983ad0032 0x157c2b38a0304aa 0xee0ef8373077a)))) (q (q (q (w 0x8d40b183dd0f3d 0x58e1de879d0f2e 0x174406780b50129 0x1ff410c818b160e) (w 0x78c41587b50732 0x58c3b9839f0836 0xd742b083e301da 0x281450180110672)) (q (w 0x9542338259003e 0x41414d80cb012e 0xec51d85d7116a 0x141108373077a) (w 0x2840ef81cb092a 0xeda00fca6d0836 0x82c12d8095895a 0x7e1de8a6d003e))) (q (q (w 0xef41d988eb002d 0xec28f40b5855a 0x25c1d9801b085e 0x77c1de801304b6) (w 0x157c50180948027 0x4c5368373077a 0x29b410580948077 0xe040418084812b)) (q (w 0x280c233856106ba 0x31412c8105140a 0xec2eb829b012a 0xef400f80130872) (w 0x2840e5822106e6 0x247452586888027 0x4bc0f58391051e 0xdcc00983930abe))))) (q (q (q (q (w 0xf8a00fc3bd03be 0x6c217851f0136 0x157c2b08a3b003e 0xef40ef80130726) (w 0x774477401386e6 0x6e400d401f8c16 0xee00984090806 0xe341638ab106b5)) (q (w 0xe5414780628107 0x13b421a87dd0106 0xef41dd80c701ba 0x4c204840306e6) (w 0x1f2417440638076 0xa943ee83730106 0x13ec00f86b88107 0x20c204840b02f2))) (q (q (w 0xec1ae843514da 0x18c03983bd0026 0x4413b83188107 0xd7404180170a52) (w 0x100c204803b00c6 0x1772009c3bd0026 0xee2ca85ad0882 0x273c01c81990291)) (q (w 0x15a42b58b030c2a 0x20e0a0848c80c7 0x211a04ac39d059d 0x2b6204dc1ad0362) (w 0x532067c22b0462 0x120c3fe88ff014a 0x78c23984b510fe 0xc8c089808681db)))) (q (q (q (w 0x19a40e488e5138a 0x24430b86190c9a 0x1b403386ab0d26 0x4d40b6806100d6) (w 0x71407681310266 0x1f4c0a7815302aa 0x1c4c25a847314ea 0x14543a784fd03ba)) (q (w 0x2dcc26440878eaa 0x7140f187550476 0x1d5428e80870e9a 0x1aac19c8a26810f) (w 0x178c20d826d0a9a 0x21c05e874b04a6 0x1b843aa85f703ba 0x21c0038756810f))) (q (q (w 0xc2420a40078eaa 0x117c0888058810f 0x138c1f040598dc6 0x1aca048c415166a) (w 0x128435640bd8942 0x18411e80bc820b 0xd2c0488407020a 0x184184835d06c2)) (q (w 0x2f614682cb058a 0xa345318b530121 0x2bc417407380e6 0xf52082c3e5051a) (w 0x4c409f412f8816 0x263c15a82d9029b 0x41409780bd0ed2 0x54e2318108825f)))))))) (q (q (q (q (q (q (w 0xcb4198832f0a9a 0x52404c801b02ce 0xc40cc80c504aa 0x15ac5818489146e) (w 0xd7414685870ad2 0x58e34f8409061a 0x1ba0ccc60b03a5 0x9bc08f8a37005e)) (q (w 0xa34189819908da 0x1be305869f06ba 0x28ac018801b04ed 0x47e3fc847705b2) (w 0x54c236811101d5 0x25c050806106ba 0x1fe413b8a770132 0x47c15a83310626))) (q (q (w 0x1a7c186840902c6 0x28da04cc0bd025e 0xa34035802f04de 0x4bc34f8099023f) (w 0x167426685188133 0x1f1c2b4876b0912 0xdcc146858712a6 0x59c0a4412f8026)) (q (w 0x10540a684e482a7 0x954097816387ae 0x1cc3b48a29023e 0x47e08280990026) (w 0x25e5148097025d 0x150401d82a70ed5 0xe424684cd0a7e 0x21c1eb809705de)))) (q (q (q (w 0x1cc3b4811f059e 0x41404c8a290026 0x1e7a04bc28d0ff2 0x208401d879d054e) (w 0x1234266853f0a82 0xbc01c8095059e 0x1e7a017ca29051a 0x1f1c3ce87671162)) (q (w 0x1fe401782550652 0xbe1b980131452 0x256009807302c5 0x26e441a80df0291) (w 0x2543ce409989ca 0x139416780310132 0xbc1eb8415010e 0x161c00982ab00e6))) (q (q (w 0xbe04b80bd051a 0xc604b814d0f39 0x2bf40c881530a91 0x8bc4c68039065e) (w 0x2d4c2a584e3168e 0x1d5c05e828d0062 0x263a018c02f012e 0xb643a082b500de)) (q (w 0xbc05e828d0062 0x181403188548063 0x151201cc28d0426 0xe44c784e30bf6) (w 0x2bf415a82bb065e 0x2f40178031056e 0x1a7c20a402f851a 0x7c42ba806711fa))))) (q (q (q (q (w 0x99c1328a370a96 0xa342c3802f0016 0xddc5a180c4805f 0xbc1c783910aea) (w 0x742017c28d0b0e 0xd1c10082790696 0xc614687f906ee 0xe600b834b03e5)) (q (w 0xb140bf835d0121 0x9dc17182e904f2 0xa3401781610ff2 0xe41aa889680c7) (w 0x89c2ba81ee8073 0xa3401c806280df 0x16201cc02f00de 0xf9418682eb0672))) (q (q (w 0x294c23b889707b6 0x1fe403782ef0ad2 0xbc0bf83d702c2 0x16601c8375051a) (w 0x16404185430019 0xbbc44b805500be 0x28dc0b087f900de 0xa34017803906ea)) (q (w 0x3ac088810880ab 0xb2c0308051009e 0xf5c51b80a100aa 0xbbc1ba817f07b6) (w 0x5843fc806f0072 0x144a027c28d005e 0xdd451b804f037e 0x1e42017c02f0072)))) (q (q (q (w 0x17dc2f188250a7e 0x117c08c86b48073 0xce4347404f9092 0x22c08c86aa80a3) (w 0x4c430f40558bfe 0x138c3a080830912 0xe202cc28d0b0e 0x1d6421187a10f56)) (q (w 0x11741f2841b00b2 0xce42c387f908be 0x15414680fb09ce 0xbc1dc836100a2) (w 0x62c11681208073 0x2d3441587fd108a 0x1d8423d80af01aa 0xe43a583d50ed2))) (q (q (w 0x71401783c30772 0xf0c01c86e280a3 0x25e201cc051005e 0x3dc09f85550262) (w 0xf543b4828d046a 0x71401783c30772 0x111429e888e80a3 0xf0c02886e280ab)) (q (w 0x5142bc4051805e 0x131424d850e80b3 0x27bc42f89670fe2 0x212412383f707d2) (w 0x35421180050e22 0x1d641fd884880bf 0x1334028802f0772 0x14c402f406389c6)))))) (q (q (q (w 0x17e0288063099a 0x217c3f8849b0f05 0x17c06a8b1313de 0x14427180630846) (w 0x217c310885280bf 0x18e21180d513de 0x18a037c36f0eb1 0x2702037c06f0166)) (q (w 0x2cc031874f158e 0x157404981e3000a 0x16741198753127a 0x28454583e500de) (w 0xee404181e30ffa 0x1e540288039005e 0x161c24484710aea 0xa3402f848d0262))) (q (q (w 0x15a44c1405f81f6 0x1d6a031c51b089a 0xee4298806f800e 0x1eaa039c05f005e) (w 0xa3407d84e70ff2 0x15459a406380c6 0x15a4272848d00c6 0x3ec27387ab0ade)) (w 0x2ac7f9051a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,140202094755926),(4,1769950940997263366),(6,6494015113552253222964),(8,119860593524869),(9,15101255893),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(15,132506990682281),(16,1376382),(18,58280626528322),(22,1148557009375387855),(23,132506520846549),(24,596756317982466028891792244789),(25,118761216065669),(26,66800826099900788803485832),(27,92370050850869),(28,1085493418573570169),(29,1153061708313092311),(30,139649050722388),(31,2810231495669166303575894540591240124929343540),(32,14429782121),(35,2039920),(37,468430992672440327),(39,76772102770831514504233040),(40,1085493418572849248),(41,32039928803546090067894304),(42,9408924971011384451236),(43,2555893127109860522943629316472871),(44,75566940623001156504936500),(45,8523377665533124206727),(46,572024227046481959),(47,1085493418572898425),(55,117656200806486),(57,1085493418572849238),(58,62871669612198455084646532),(62,9408979014206107541666),(63,32040297616812779986280454),(64,80273342496881),(65,1062975419295539252),(66,1966192),(67,1135030266232520913),(69,139102516093015),(71,554003234286264358),(77,7449518127),(79,1974440),(81,262474421304599456974683562005),(83,1013427578130604118),(84,16174612565),(85,50583239565331),(86,14228455521),(90,1013428127349784711),(92,10000015447),(93,1139527262481096791),(96,117107988783156),(97,117107988668468),(98,81923415244853),(99,131956026753228),(100,9408979020254428274903),(103,32038969464754120205459460),(105,16980418723),(107,47830500802579),(108,51682885386247),(110,131956496613585),(112,68725986787381),(113,2039976),(118,4464575992128224919558),(120,139100771729555),(121,279807698249713506401535770640),(122,9372026980363983839438),(123,8389042226),(125,1745064),(126,6241558561),(128,129757741613093),(131,1040455223410819208),(135,9445881507353825304736),(139,77380661402831872966623394),(145,1324114368627269638),(146,38388007003780588117991490),(147,216060880781411),(150,1148557007630540963),(155,9445881510652762874046),(156,1315106069726666756),(157,4685981958661636603942),(160,125905424130100),(162,12013690932),(163,4612194981816908029997),(165,8523595835),(171,14351972260597132320786),(173,102266595065909),(174,563003286044237856),(175,126455515504774),(176,972894630654926900),(178,477437092348731412),(180,1148541614467727558),(181,57181517570055),(186,4649056922774018572332),(187,4686022496006152257583),(189,4612235519711716900941),(191,8117540287063797563444),(192,477429394961874964),(193,102266259734690),(194,72846488530926476014780590),(201,1787965340110602244),(203,1148550411634647206),(205,76473007681313984837451938),(206,972891332119953543),(207,623995533130296746635699716237),(210,572014334193319983),(211,67625804152854),(213,3355828239),(215,123709353992340),(217,4685968424769251753998),(218,77078282337941328869294242),(219,140202162692303),(221,558512881428783188),(222,9002857882567748780084),(224,1013429777355882700),(226,1384500),(230,38387859393796452441759781),(231,140202833731759),(234,4649056921673768730646),(235,348491517981192895277601423239033053184212),(240,14227767348),(245,16443416628),(253,609134509375722245167246499990),(254,140204712886324),(255,1139548159779504180),(258,8523227183),(261,118211795263540),(262,16980090932),(263,77380661434343326463181007),(264,1148557008301678808),(266,66498779337645338905329716),(269,7859209280796557885492),(271,631425893670518139329705582754),(272,125908847091925),(273,9076897086833086128283),(274,563012082606710829),(279,139103723774005),(284,5192923325414011220623765154676789),(286,8389402677),(287,67626139820052),(292,972885282859843719),(293,1085494518890553540),(295,1135023662652203101),(296,7674728292422779461664),(298,83023128199221),(302,7181320245),(307,10000326709),(309,80273342496835),(312,32039928803546090067722260),(314,887298196832829572),(316,950348591616016516),(317,124804368744580),(320,454910295165534213),(321,1459212463857246212),(322,1459221259950268437),(325,9002970478055991173172),(330,4685981958661636603974),(331,4169459613797410512944),(332,1026937276964839556),(335,16175079639),(336,1468220762757849094),(340,14228455511),(345,138552828133500),(350,17114734799),(352,1548341),(358,8523395679381877866535),(367,15053020595190753755202),(369,923326993851793540),(370,77380587606847829990662357),(371,2854842514969544029909340881477890666855972997),(372,932334193106534532),(374,1139543212245352610),(375,986377388634980484),(377,119860593524899),(378,1148557009375371469),(379,139652339761278),(380,11207688245),(382,1787965339506835479),(389,77380661402831324217827543),(390,125909182669013),(394,123314603042287727302688800),(398,69825900986415),(403,434212),(411,37783396483986388337311797),(424,3557031941),(428,12684271669),(444,9335151512112028041378),(446,74357940935342691024519315),(456,990910679573102740),(460,4161183766),(463,131948576833616),(466,1085494519159070935),(470,999917878962077846),(472,382843355278901268),(473,123709488226454),(475,131951194325124),(477,1966243),(485,1134999473262264405),(487,441403896880578610),(488,14757823148216879308818),(490,1139533865389334624),(499,123314344747336099095494722),(503,123159664394325),(510,5838544903),(512,136353804877944),(524,508963938873499696),(526,9445881510652964102334),(546,1153061708849963198),(570,213861857525859),(572,15436906723),(575,74357461319994025059074216),(576,8892362084953949020305),(578,1013429777422925957),(579,17046683768),(582,129757741613220),(583,69219305198681369122979976),(584,1153045214162247888),(585,30225580658762184805892100),(588,29139205799955),(594,1013430876867526816),(595,1324114368895565830),(596,1139542661952872654),(597,136348636741648),(598,132506252443861),(599,139104663568484),(600,9408924972110761820336),(605,1153054009516753069),(611,1765480327390117934),(619,8265145765950108827744),(622,6632662411320140293001569326694466),(623,9150598491986426708088),(624,13429788191944442740780),(628,139104664338552),(629,37480722248663321169739820),(630,981902929958592674),(634,1139532216055480416),(636,1135039063399170220),(637,1135037413527748780),(640,139103590695117),(644,1099002018432434381),(648,311994441502579288907440308268),(649,125909249728676),(658,6845816885),(663,9298194966416557285481),(667,5131999341297973902823682334802054),(685,9298240003512342618217),(708,9076838540037124849815),(716,21441953300487),(725,127008962699430),(736,62128917159968),(753,1153061708313116862),(754,1144045712428294318),(774,1751936540138848260),(777,1787965337157812228),(779,1823994134176776196),(780,1842008532686258180),(781,8117540287063730061449),(787,623995532539951399431013286036),(790,3252517),(791,1319590975911280644),(792,3350821),(793,3186983),(796,3285287),(798,1769972931565568044),(799,712789),(800,1783483730447679532),(802,1819512527466643500),(803,1842030525603495980),(807,3350833),(808,119860593524904),(811,80273342496875),(813,3252549),(815,53327790481416),(816,2679109),(818,18279035134983241956655650267629731884),(821,1148550411634475184),(822,122408425186410819356295234),(824,14942268070955837972498),(825,544994935452770372),(826,15052948535398095282194),(829,224307217989731),(831,3187055),(832,3318111),(834,1026900988382969956),(835,954843394345042004),(836,1134987379439861884),(837,1143994578694602878),(841,963850593599782998),(842,9445881522749001547998),(843,1035908187637710950),(845,1008886589873487968),(848,1117012568181407864),(875,1416251146015577968656245512340924377781076034),(898,7181320242),(908,1098996520874180756),(910,131400163369054),(911,1153061708514320560),(912,4686017992406793510960),(913,508966138500735047),(914,6510256196),(916,46733808074805),(918,1116972980930379896),(922,9445881522749001294014),(952,53327656263688),(953,1080990369707925609),(981,140200551743650),(983,9408852908468805959840),(984,5704745013),(987,46732801212438),(988,5838733332),(998,12819202210),(999,138549270642784),(1001,495453140528439366),(1002,1148557009576755388),(1003,1139547059461750880),(1005,262472306053458114634320543810),(1006,1103503968993730758),(1010,4464621033075656753200),(1013,1040450275608510614),(1015,1148555360108077278),(1018,139100905914530),(1020,15369674915),(1021,122060287959175),(1022,3557064724),(1024,139104663568468),(1027,414377898989232148),(1028,968383332164452484),(1031,218257487486980),(1038,1148557008301629628),(1039,572025879736934462),(1040,140754200223957),(1045,4026966036),(1048,69827377725500),(1051,123314603042287727034376258),(1052,1148550411634221218),(1053,4026966052),(1058,5838635016),(1059,4161183782),(1060,69827377856604),(1061,53332018872373),(1062,16711860310),(1063,1153054011731607725),(1064,1031448573777354885),(1075,114905475416096),(1076,414377898519330836),(1079,10133700628),(1080,16912310364),(1081,5704687652),(1084,563009333223923732),(1086,9003042556543501705380),(1091,53332622876704),(1092,6510329948),(1100,54168272163194087940543309825207550029),(1101,3557081110),(1106,491573),(1107,47834259169287),(1108,4169459613798752854093),(1109,999887088206897294),(1112,69827377766453),(1115,1153054011731583152),(1119,572024230469492830),(1123,454892702778163205),(1124,76775866424604137023455430),(1126,495453140528439334),(1127,131948576833584),(1130,9445746394417000456352),(1138,98531513050719486512644174),(1142,9408852906269715513494),(1145,9408852906269715611798),(1149,9445872495206566863053),(1150,1099010815599329485),(1151,468430992873914404),(1153,119688342092277903713206338),(1154,307042076661112988414421516332),(1155,507923),(1160,123154966773793),(1161,633902378470248625024578281678),(1163,127008694296791),(1165,17114833111),(1168,77380661434362020106969276),(1171,1117015317564457080),(1174,1148557009710989502),(1186,74961370777932934717407352),(1187,69827176046639),(1191,127008492937429),(1193,1108007568553975958),(1195,544994935452770340),(1199,486445941273698372),(1203,8523702366),(1204,141295700902000),(1205,130857387729111),(1206,1085476375001964680),(1208,127008023158934),(1209,108312969494662),(1215,572024230469156911),(1218,4685981960860726591535),(1221,1040450275608494216),(1222,1117025213370474616),(1224,1153054011261837488),(1227,7423673909982550660257605573017646),(1230,1148557009375518882),(1235,1108004270019068111),(1236,9076838540037124849798),(1241,1315106072478261252),(1245,1148544913740849359),(1248,2150190453584585924434242635448324),(1251,7674638256168252850309),(1260,1117016417612955768),(1261,62128917282833),(1264,954843394345042007),(1269,15053034108739421585474),(1270,572025879736934494),(1278,5704802357),(1280,8389304373),(1281,9003002018649834406021),(1286,3557031958),(1287,6509994006),(1292,563017029805056045),(1293,30830043577577798159613956),(1294,1135039063399170237),(1300,125908511531156),(1303,53881573187643),(1306,139102583545977),(1307,1031443076219551892),(1311,1148557008569884834),(1314,14227628085),(1317,1024053),(1321,9076798002144061571207),(1325,14362673237),(1326,5838979125),(1329,139102651064525),(1330,62128917299217),(1336,14363033768),(1337,13221240917),(1339,1031443076219043987),(1341,981902380739707084),(1342,1153061706366836926),(1344,9445872500154771898583),(1349,1031445275242807444),(1354,139103322169551),(1355,495453140528414767),(1356,77380624486822979638263982),(1357,508963939410526255),(1360,4169459613797343174701),(1362,55528894382085),(1364,53332421533776),(1365,508963937866604583),(1372,1022438075987951764),(1374,262463237744553761983627837444),(1375,2435051291319650533380),(1376,1008926177124515936),(1377,382843355815747604),(1380,9445872508951535943856),(1381,4169459613796068098093),(1394,2435145868011806728196),(1397,46732801130504),(1399,508966138500735024),(1402,30830043577577798159638532),(1405,68726724976693),(1411,4649056922774018555943),(1423,1153060607929000143),(1425,16643981364),(1428,3689713644246086500356),(1431,9371981942711529709673),(1433,1035953269560516713),(1439,9408979022453518598306),(1441,8449626720235536687237),(1443,9335169515514951745656),(1445,1819512527668027438),(1446,56080931921940),(1449,1139531116745236676),(1450,4649056922774018629678),(1451,5838905376),(1452,6510272565),(1454,3557031944),(1459,15503482966),(1466,50583239294995),(1471,8523726907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x78c098805703e9 0x4c419340578282 0x15607d80550282 0x94422a8481009d) (w 0x154c0d383a30536 0x35402880390b6a 0xdfc01e848d099a 0x22c02f87a1051a)) (q (w 0x1e841fd80fb00e6 0x22c02f805100aa 0xdd4018403980e6 0x55400484c68063) (w 0xf9443880570f06 0x85c0a781971516 0x297444d81f50352 0x22c00287fd0142))) (q (q (w 0xdfc02f803d0262 0x144c0a0803103c6 0xe447e80fb10a2 0x2603980d50b0e) (w 0x2c8a018c7710039 0xe601783c50012 0xf0c01ecb590ecd 0x2401c83b90eae)) (q (w 0x2c8a004c02f078a 0x15d41bb8b43018a 0xa342c3838f0722 0x67a017c7670786) (w 0x2240ed8a37006e 0x1a44e3803f006a 0x44414685870016 0xc3406e83c30fae)))) (q (q (q (w 0xbc26f807b0012 0x2e08986b10ece 0x1941db88ab14ed 0x276403d800b00ea) (w 0x1ac4017840909be 0xf0c18680dd0226 0x45408880090ece 0xbe0308b5d0017)) (q (w 0xbe01781c501f5 0x28a410580c1076d 0x92439640358012 0xa2c00680c30716) (w 0x13e450e8195037a 0x674396400d8622 0x6f414580c30716 0x15dc00685bd168e))) (q (q (w 0x161c0a080830a26 0x1bbc0178009051a 0x88405c8756801b 0x5042894037801a) (w 0xa3401b8ab90dde 0xf0c2474037801a 0x1fe400680370ece 0x374167400d805e)) (q (w 0xa343b383c3061a 0x3201bc02f0012 0x8d43ce803701c2 0xb2a01bc00d0f3a) (w 0x2d5c0064039854a 0xe45a3400b8016 0xbc14682210772 0x2c3ab400d806e))))) (q (q (q (q (w 0x107c0ae400b801a 0xbe07186ee801b 0x180c0ff83590b85 0xa8201bc0fb0dbe) (w 0x14cc391833f09ba 0x83201cc4b709fe 0xe426685c71096 0x154c02680370dc6)) (q (w 0x4ec45f82950b36 0x1ba407186ef096e 0x160407d86df0db6 0x1b7c4f6863f0de2) (w 0x2a4376403781f6 0x8407d86df006e 0x2d401286e2806f 0x165c15589a90b12))) (q (q (w 0x1b6c3748a710a02 0xe607d86df08ee 0x1bc4010871d12d5 0x3ec36f8a5b0072) (w 0x11fa01bc0370dce 0x245c1de83a501ba 0xe6155859708ee 0x1b8c01fc0fb0159)) (q (w 0x4c41d8404f8072 0x2dc244848b04fa 0x5dc555808e80a3 0xffc36f405589fe) (w 0x28c1c2405781f6 0xc7c251849d0aae 0x129406e83c90856 0x1b7c1cd86db023a)))) (q (q (q (w 0x18f4341853101f6 0x191433686e30dd2 0x5ec40f8217048e 0x63c36d86e909fe) (w 0x17e424859d0b72 0x17c031c09f0dd9 0x13c373803700ae 0x251c0d1808e80af)) (q (w 0x198c4f5889880bf 0x19631e864709d6 0x1b8c034c11d0949 0x71c19c834300e7) (w 0x19432487210a66 0x13fc36d8b7f0c7a 0x1ba41cd80fb0dbe 0x14cc5bf84ea80cb))) (q (q (w 0x13fc03282d10636 0xc6c550841880cb 0xe0c142838480eb 0x240c36b865b0aae) (w 0x1cc03dc4ff08a2 0x13640c487e50672 0x1d41cd86db0dd2 0x1ce07d86df09fe)) (q (w 0x1a4371833f00f5 0x1d403985330672 0x1b7c1cd86db0dd2 0x1752034c4ff01f6) (w 0xbec48283d3048e 0x15402f831b0e42 0x1b6c27f806900ca 0x1b9c01b847b00c6)))))) (q (q (q (q (q (w 0xbc0208057009e 0x3ec36f8a5b0042 0x91c0a88846805f 0x211c0248398806f) (w 0x13e07d82a88093 0x19440278a950dc1 0xfc371840d080a 0x13541e54055805e)) (q (w 0xc7c02a87db0de2 0x1bb427f88bf093a 0x1ba405480210082 0xda42ab85530db6) (w 0x1b8401c86e7070a 0xf9401f86e3009e 0x2c407d86df005e 0xa02017c0fb0dbe))) (q (q (w 0x3742484039817e 0x180c1de8a81007f 0x1bc405881650dc6 0x27c3768021024a) (w 0x13c37080e30dde 0x3ec36f802f0dca 0x38a010c6e90db6 0xa7c01f402f8426)) (q (w 0xfe30183bd1502 0x18fc3a4808b090d 0x1eba020c03f0eb6 0x1b7c205881d04be) (w 0xf1c298821101ba 0x9e2027c213008e 0x99c2b5837705ce 0x1a8447d81af0a12)))) (q (q (q (w 0x2cfc3fa8211039e 0x102c40e83c303fa 0x169c30184010da6 0x18fc426405589d2) (w 0x29a027c055009e 0x15e1bf80558c7e 0x102c40e82c103f9 0x6a45aa405f814e)) (q (w 0x2bc1cc889b1056 0x3542d881bb03c2 0x13c02f80570116 0x29a027c03f0082) (w 0x13e01f804f0176 0xfc027802f0801 0x13e0e28020807f 0x15e3018b1f007d))) (q (q (w 0x17e1e1830d0471 0xb9406e811d08dd 0xf0c2c1840b0c06 0x180c02b805f095a) (w 0xfe027803f0816 0x45a02bc0491435 0x174423405f8b2a 0x4f4010405d848e)) (q (w 0x1961f9887880c7 0x1a606680d10c19 0x226c5758045094d 0x26cc315863300d2) (w 0x1ce1fd824e808b 0x5a203ac23d0e8d 0x78c022407b8556 0xb8417584108107))))) (q (q (q (q (w 0x23e0ac80208113 0x1fba048c00b0ee9 0x24e22389bb0ade 0x22dc3358a7d1581) (w 0x177c2d686c71072 0x17dc28a859304a6 0x25e22484d6812b 0xdcc531853709d9)) (q (w 0x34455f4099855a 0x27e07280eb019a 0x2482051c24712fd 0x111c06340a98b4e) (w 0x10d417940ad8882 0xecc0fd40b5885e 0xc3c00f40b9877a 0x841db80130532))) (q (q (w 0x444058886e817b 0x16542fa810f0172 0x17943ee40b9877a 0x2124266848b0a8a) (w 0x1a2c305846507ca 0xa2434480b50172 0xd7434380bd01a6 0xedc5b38013077a)) (q (w 0x9d40be897304f6 0x5b401040b58736 0x2f63fc82748173 0x2f427d801f0041) (w 0x9d40bc83b7007e 0x2d434989e1050e 0x7c539869a803f 0x7741db40b58d0e)))) (q (q (q (w 0x13340be83b71532 0x9f413a86970ce6 0x1b541db86010d0a 0x2d4096802104ea) (w 0x2d9c13a86d50d26 0x2d9c59940bd84ea 0x3065b38274817f 0xb7c06680270c31)) (q (w 0x1a2c00680e901d6 0x61408c85f7062e 0xafc025801d0a9e 0x5b40f1806100da) (w 0x9ac32b81c503ba 0x1a5c0be812b12e6 0x9d41db801f0d36 0x257c01084cd09b6))) (q (q (w 0x30434b847311fe 0x9d413e80bd017e 0x181c410400d8d0a 0x3436980b5076e) (w 0x72006c2750d26 0x18403680d50cbe 0x25cc1db81dd02da 0x3401082750256)) (q (w 0x2d2006c01f0d36 0x3613a800d0ff2 0x2c436185830e31 0x1b4018401f8142) (w 0x340b68061003e 0x28d40ee812b0252 0x1a6c1db82130e5a 0x7e0108689007e))))))) (q (q (q (q (q (q (w 0x13c00680c50e31 0x1a2404586930b06 0xc402386a08063 0xb8c17782e90102) (w 0x9434d4031803e 0x1a1c13586570382 0xb8c174803114f6 0x37200fc01f05de)) (q (w 0x7b4078403186ba 0x20621c8096808f 0xc2a04bc0d305d9 0xf0c46a40a18b2a) (w 0x2f61de810e816b 0x144205dc08b0175 0x1fe40cd40bf897e 0x30e0ed80208183))) (q (q (w 0x82069c1dd0041 0x19c010406d80da 0x3760a1802080cf 0x592010c06b0041) (w 0x33424c406b8162 0xef401882c481bf 0x38e500801e81c3 0x2a5a078c06d12d9)) (q (w 0x8f400f40fb8136 0x414009869a820b 0x1a2a084c0e30d0e 0x7c11a8831087e) (w 0x34062839107ca 0x11b41af801c801b 0x2bc3dc81110226 0x1a4c1db860b001a)))) (q (q (q (w 0x1a6a006c3c30212 0x1a1a006c00d020a 0x13c006c00d01c6 0x39c01181f8803b) (w 0x2dc403401f8166 0x240c28685da818b 0x184c392830300a6 0x38e30b8b4b048e)) (q (w 0x3bc16d82d500a5 0x18a405b80e30206 0x203c05b823f0456 0x2a92029c0cd01a2) (w 0x14c06240e383c6 0x2c407180e5022a 0x9c09c4053822a 0x1f5410784f48163))) (q (q (w 0x8d43b485830bda 0x2bc41583730452 0x38e5018254818b 0xa601580290ff9) (w 0x2bec073c63d098d 0x14ba082c4cf044a 0x213c0da41098012 0x21f2087c5150962)) (q (w 0x31c291818300c6 0x4dc2f185610b5e 0x45e23b83bb0bc2 0x6c00b80110039) (w 0x3c00a800c8023 0x100c018400d8032 0x5e1e1846d08d2 0x5c21d84310021))))) (q (q (q (q (w 0x18c2454017816a 0x1f4a00dc58109e2 0xf341e740b5863e 0x47e48d8768823b) (w 0x1d1c3878073066d 0xc9405a81388243 0x276c532862b07ce 0x33404f80690c32)) (q (w 0x3ac07283510086 0x21cc0c580b7000a 0xbf407240698f62 0x1dec01240b5800a) (w 0x4a63c78024824b 0x4ae38987510049 0x5400e412d8c7e 0x42007c019001e))) (q (q (w 0x1f42c080a10152 0x18ba00ac3bb0bda 0xa42ab81390096 0x1cc1c4838516ea) (w 0x1ff4114818b002a 0x21425b81e31056 0x49405b847b000a 0x543b44019800a)) (q (w 0x644158a010452 0xd0c1cf4019816e 0x2dc0348351013e 0x1dcc0028085022a) (w 0x47a034c005024a 0x6403480739402 0x641f7812d0033 0x15c443788f28033)))) (q (q (q (w 0x2f408880b703ae 0x16540648437077a 0x642fc863f014e 0x40441d4019809e) (w 0x31c114828909de 0x17b403e80150142 0x1cf439c81210776 0x1cda00ac0850032)) (q (w 0x1ce400a806996b2 0x292c3a340158032 0x6400a809f807e 0x2bec48389c0802b) (w 0x2860f184cf020a 0x2843a3891b00d1 0x12c0768133026a 0x1cfc2e581e31536))) (q (q (w 0x5439d84730e1e 0x1cf404284b70e72 0x2a6c05040a78032 0x172c0a386730052) (w 0x11cc25b870f0e7e 0xfc3a384cf0e7a 0x6400a873b014e 0x4542e04015810a)) (q (w 0x5600a804e8033 0x17c22284bb0021 0x16542fb871f04a6 0x36006801501a6) (w 0x1c1b3825d0301 0x14c400280b7001a 0x340344007802a 0x1c04f80070e72)))))) (q (q (q (q (q (w 0x16c13c4007809e 0x1ec476848506f6 0x361de89170556 0x43c42787ab0bbd) (w 0x17d428a859306ba 0x1448d8128802b 0x133c014804480b7 0xfcc05b80650712)) (q (w 0x21424a805b03c6 0x1160398007000a 0x11431f812b0e95 0xec0498010808b) (w 0x1fba01dc5150bee 0x16d422c859b0836 0x133401d82b307e6 0x151c45b899d0672))) (q (q (w 0x17dc28a80950cd6 0x1c007804501a6 0x36007800c8077 0x13c003803b00aa) (w 0x1ce448d80748077 0x286458340458076 0x3a42a984530b72 0x286c1fe88a701b2)) (q (w 0x2cc052889b0352 0x2d3406a8a5d0e8e 0x78c0228737045e 0x1cfc00384950b96) (w 0x11601d87390e1e 0x112006c007001a 0x107408b4055807e 0x106c08285f90e76)))) (q (q (q (w 0x6a450d804d074e 0x90c05980a51136 0x1cdc52e8b4d01aa 0x172c02a8747001a) (w 0x1cfc0038593092a 0xec3a180450e1e 0x3c0038045002a 0x11dc2804007809e)) (q (w 0x565778344801b 0xee0f4836b0ab9 0x298c05680990755 0xee41dd83730b2a) (w 0xedc03382c6808b 0x5fc0b080871012 0xee41dd83730416 0x42026c0c7050e))) (q (q (w 0xb410f8055880e 0x244a016c59505ea 0x2740ad405b8bda 0x9341978579076a) (w 0x17b4496869508f2 0x16542d3807d0b06 0x312032c00f06e6 0x254c06583b9141e)) (q (w 0x1a600380130b2a 0x20242d6847900b1 0x7ac105804d006a 0x11452983ab00d2) (w 0x165400983b9036e 0x253c007800706e6 0x203c44d4035800e 0x5141be8626808b))))) (q (q (q (q (w 0x11e4404821b042a 0x241058a530756 0xb41b985950772 0x1c01a800f03d6) (w 0x4c003894f00d2 0x19402d402d800e 0xb6225802c806b 0x8418482550c35)) (q (w 0xaac4b882cb058a 0x1762026c2870772 0x251202cc2470136 0x298c50189270132) (w 0x3c02dc3730772 0x242032c7451002 0x1e72034c7810966 0x138c028407387f6))) (q (q (w 0x4c3a2405188ee 0x38c1c9407587fe 0x1f60e1853880f7 0x16e007858300b5) (w 0x1d12043c02f07ca 0xbc3b3808707ea 0x24648d879e810f 0xbc3b3808700e5)) (q (w 0xfc03a879c80e7 0x1ac2039c02f00e6 0x1d6039811b13b6 0x20041b9807b0fd5) (w 0x1d43cb40878e8a 0x6ac55581b280eb 0xee40434093848e 0xea411140878e8a)))) (q (q (q (w 0x1f340c1810d0216 0x2324493808f066a 0x342d5896b0036 0x165c3ba84af08ee) (w 0x262a006c00f0556 0x117c358833900da 0x21c029800d13b6 0x1cc04885cb00ea)) (q (w 0x4543cb872b0f16 0x3dc3ce400d8ece 0x72006c1e3001a 0x18c06e8183008e) (w 0x1e403b815f0172 0xce408d80c3011a 0x117c3ba86b10956 0x1e2c039805313b6))) (q (q (w 0x24400781150e56 0x1d9c3cb80650037 0x292c3ce400d801a 0xd2006c00d008f) (w 0x2a6c3324035888e 0x2bc0fb82310456 0x1dd423984ff03c6 0xe6c01a879f0016)) (q (w 0x1e5c03487810f16 0x1d12005c4a9062e 0x1e5c3b3800b0036 0xee44d3400b801a) (w 0x6e25483730b2e 0x172c02980f50ee9 0x244395878b00e6 0x2c00d87450112)))))))) (q (q (q (q (q (q (q (w 0x2e023800d0ece 0x2644c680331289 0x298c02d8927080e 0x2b22006c00f0772) (w 0x14c22f87750672 0x1cc3c5872b022a 0x1804069800d0e8a 0x12ec350400d8122)) (q (w 0x94c15e805f088a 0x22c43cf85950bee 0x3c069800d0f3a 0x1d12005c00b0ece) (w 0xfc3ce80131402 0x3c4ce400b8016 0x6e0078a3e801b 0xde2019c00f167d))) (q (q (w 0x3c04c4035801e 0x2e017800a801f 0x1d5c3ce803f0079 0x2e0178a4b0016) (w 0x72017c34d0021 0x1de2010c02100ce 0x1fc022403d8012 0x1f6a022c0050c82)) (q (w 0xf4c20c898509a2 0x1140518059040a 0x11e0c580050456 0x14e0f1809b0125) (w 0x2944e0818d0399 0x78c41d81f7004e 0x2b2a013c0050016 0x2aa40ab405b830e)))) (q (q (q (w 0x4e431584750aba 0x71c327866880bf 0x2bc561872880c7 0x19e01f878e80cb) (w 0x1d62034c03f0e8d 0xb43a7406d807e 0x160402840738f0a 0x1d62028c7690eba)) (q (w 0x1e4a03ac7a1005a 0x1ff203bc751005a 0x15203cc82b0316 0x2c44154055881e) (w 0x47444440879076 0x71c29d883703c6 0x1914275866d14ca 0x18f432486470cf6))) (q (q (w 0x19c451740898032 0x18ec22981270712 0xd4401480b30c6a 0x211c0248a1b0246) (w 0x914452841f120e 0x14ea044c0890296 0x3ca00ac4eb002a 0x19d42ae85cd052e)) (q (w 0x1fc423801505aa 0x401481c70712 0x4e408980fd0006 0x78c05787fd016a) (w 0x1924323867b0cf2 0x224320862d0c7a 0x10ac1b483d08003 0x18e409386810aba))))) (q (q (q (q (w 0x12409186350c76 0x2dfc1928907108e 0x16940f2814b048a 0x2412000c0890002) (w 0x168c2128535067e 0x17402c820500a6 0x1f6a001c0010a0e 0x14c29a841905f6)) (q (w 0x168c2ec8507040a 0xc00ac0a3048e 0x20aa000c0010a0e 0x2bc5078aa5019e) (w 0x15c423400383c6 0x79411581f68093 0x1914336831480a7 0x45400c80530c8e))) (q (q (w 0xc0004057815e 0x3442cc889a80ff 0x2a943fe882b008e 0x3aa023c1e3015e) (w 0x10e0578a0d0086 0x1ce2036c06d0e95 0x1fc023408980d2 0x64c48140478002)) (q (w 0x1641238037118e 0xd0c03e407f83c6 0x141c454807e80fb 0x11c2838015015e) (w 0xc9418a40018002 0x4540298647017e 0x19241a181c6802b 0x13ac31e85330a6a)))) (q (q (q (w 0x5600a801900a6 0x192c0e384e1132d 0xcec19f867f0d22 0x18ac318862d0686) (w 0x874043883b00be 0x29402480e702ea 0x78c00a80b70166 0x1043b540158006)) (q (w 0x1d4036802d0083 0x3ac1a88abe808f 0x34406681150093 0x26c415807d03aa) (w 0x2c023801503c6 0x1d32000c001015e 0x1cf200ac779005a 0x37c249405f804a))) (q (q (w 0x454001804306a2 0x1c4081407f8ffa 0x18a448180ef07f2 0x241c08a80b50092) (w 0x16412380370b46 0x2bc03f817100ba 0x106c166884680e3 0x2ac0158b2880ff)) (q (w 0x1c94021886908be 0x2dc08a806b07ea 0x1ae14f875e8057 0x21e4a78a630101) (w 0x9f412580f10d59 0x236155811300ca 0x32c123807f00b1 0x23405a80e50c82)))))) (q (q (q (q (q (w 0x2bc02980870112 0x1da202cc06b0556 0x1c40368059053e 0x1ea02cc001010a) (w 0xdcc4b883b900aa 0xac3a4406b8b06 0x34c023899100d6 0x1bc4b48075005a)) (q (w 0x2c042805900e6 0x7c57a40018002 0x32c01d889b15d6 0x106c4a783b50e7e) (w 0x165c2ae83650ba6 0x1d4403b81e30556 0x5cc25f84c10ef6 0x600580010986))) (q (q (w 0x101c08a88670181 0x9c2015c22107ca 0x641fa8887084a 0xac39e80b7022a) (w 0x1d7c00585310ee6 0x91c17c4019807e 0x4c4320802b8172 0x3943fe880f00c2)) (q (w 0x2bc0298aa501d6 0x1d7c004876d022a 0x17c0f180d3007e 0xfc3af8019010a) (w 0x663c180050002 0xd4406f80370925 0x2bc08a80570ffa 0x1400584b9006f)))) (q (q (q (w 0x114069802a80b3 0x3ac068813100c2 0x14c50787fd06a2 0x42015c0af022a) (w 0x253c2248443009a 0x16401580848023 0xd42015c0050002 0x1ec404180291586)) (q (w 0x12e40438089016e 0x142026c00b000a 0x344022403f807e 0x17402980ff01ca) (w 0x11f41c383890aa6 0x1ec4439803f0072 0x2140438089016e 0x32c3f54039809a))) (q (q (w 0xe1c030836515d6 0xc405b827d020e 0x4c48b808901c2 0xaac01c8769077a) (w 0x1400080190056 0x7c08c8ae48033 0x32c3db8aeb1136 0xd9439f83b50076)) (q (w 0x106c3b08705129e 0x19c2cb81e30556 0x130c260877b12ce 0x1d2200cc0050032) (w 0x14008801f804a 0x64039802d00ee 0x6403a80410016 0x212008c00b005a))))) (q (q (q (q (w 0x1423d8009006e 0x68402240198ea2 0x2a9402a80d1006a 0x2bc4c88053141e) (w 0x12e4042860101a6 0x1d440f180190e9a 0x662c1800b0e9e 0x400c80250e6d)) (q (w 0x443ac8751000a 0x1cd200cc01100da 0x12e425480150036 0x1bc00685ed0066) (w 0x1d6c00385830b26 0x1d3c3ac80190016 0x149400280010022 0x405780788003))) (q (q (w 0x361ab802e8003 0x2dfc013805b00ad 0x460f181a509fe 0x2afc320850300f9) (w 0x3ac05a80cd06a2 0x454021805300f2 0x12dc00280af141e 0xd0c03140158016)) (q (w 0x13041cf88cf11ca 0xb740b78173097e 0x2c29884b7002a 0x3341a88abc8033) (w 0x454029807901a2 0xc7400280af141e 0x3ec001401b83c6 0x6c597803d08e6)))) (q (q (q (w 0xe002800b092a 0x4d4141866111c9 0x1dbc4ab8673096a 0xb7416b84bf0982) (w 0x2140048003097a 0xdfc005802d0032 0x115402440038002 0xec02580b70686)) (q (w 0x13044b3873f073e 0x14c425b80110986 0x160f1800b148a 0x2332004c01b0001) (w 0x1dbc3db84b50406 0x8a413480970222 0x1ec430080d30486 0x130c25f873f0baa))) (q (q (w 0x2c00280850012 0x7a002c0030002 0x2914016800500ee 0x6a001c00b0006) (w 0x5403740058ea2 0xc0008751000a 0x1c05d82f68007 0x2c001839b0116)) (q (w 0x344888a0c8007 0x7414782c716a6 0xeb406580db0042 0xee4040800f0ff6) (w 0x2702002c01314c6 0x19407f80290156 0x19043d881e3016a 0x1e418e80b700a6))))))) (q (q (q (w 0x224004c0b703c6 0x19c3b0400d800a 0x22c034400d801a 0x3e1ea806d0c7e) (w 0x1400689fd0111 0xe6c023800b001e 0x4001800b001e 0x43c7801a8007)) (q (w 0x35c55f40058006 0x5ac07c81130046 0x1ff441587b9108a 0x156a006c72f015e) (w 0x343ac400f8212 0x125400787690026 0x1400087470016 0x1cbc00440058006))) (q (w 0xc00080050f1e 0x2c5ac80748003 0x5a002c0030002 0x2c00385f90f9e) (w 0x43d080050ed2 0x278a4b0006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h12 h14 h20 h27 h28 h44 h58 h59 h64 h78 h79 h92 h96 h100 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510261 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u27 Z1352 27),(R u14 Z2349 14),(R u96 Z3305 96)⟩,⟨Z353,Z1732,(R (R Z2562 u58 58) u178 178),Z3706⟩,⟨(R (R u14 Z692 14) u142 142),(R u37 Z1911 37),Z2812,Z4043⟩,⟨(R u85 Z1073 85),Z2135,(R u121 Z2977 121),Z4151⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1481 85),Z2387,Z3353⟩,⟨Z459,(R Z1787 u36 36),(R (R Z2618 u59 59) u179 179),Z3899⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1970 37),Z2849,Z4090⟩,⟨Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3112 57),Z4167⟩⟩,⟨⟨Z88,(R u96 Z1541 96),Z2420,Z3521⟩,⟨Z495,(R u100 Z1859 100),(R u37 (R u21 Z2719 21) 37),Z3992⟩,⟨Z924,Z2026,Z2899,Z4119⟩,⟨Z1182,(R u100 Z2257 100),Z3206,Z1182⟩⟩,⟨⟨Z141,(R u96 (R u92 Z1645 92) 96),Z2472,Z3642⟩,⟨(R u12 Z566 12),(R u101 Z1889 101),Z2778,(R Z4024 u20 20)⟩,⟨Z1018,(R u100 Z2056 100),(R u121 Z2931 121),Z4135⟩,⟨(R u96 Z1228 96),(R u101 Z2322 101),Z3260,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2366,(R u96 Z3309 96)⟩,⟨Z401,(R u100 Z1750 100),(R Z2588 u116 116),Z3765⟩,⟨(R u79 Z772 79),(R u101 Z1933 101),Z2823,Z4047⟩,⟨(R u21 Z1080 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2981 121),Z4155⟩⟩,⟨⟨(R u1 Z44 1),Z1500,Z2399,Z3445⟩,⟨(R u14 Z465 14),(R u100 Z1798 100),(R Z2642 u116 116),Z3907⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1986 101),Z2854,Z4096⟩,⟨(R u21 Z1140 21),Z2200,(R u121 Z3137 121),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1577 u15 15) u32 32),(R u79 Z2426 79),Z3546⟩,⟨(R (R Z511 u76 76) u78 78),(R (R u100 Z1867 100) u116 116),(R u101 (R u85 Z2745 85) 101),Z4002⟩,⟨Z930,(R u100 Z2042 100),(R Z2908 u116 116),Z4123⟩,⟨(R (R Z1204 u20 20) u32 32),Z2276,Z3210,(R (R Z1204 u20 20) u32 32)⟩⟩,⟨⟨(R u100 Z180 100),(R u96 Z1656 96),Z2484,Z3651⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 Z1894 101),Z2793,(R Z4028 u20 20)⟩,⟨(R u92 Z1029 92),(R u57 Z2070 57),(R u121 Z2936 121),Z4139⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2332,Z3292,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1435 92),(R Z2377 u78 78),Z3319⟩,⟨Z406,(R u100 Z1754 100),Z2592,Z3817⟩,⟨Z777,(R u101 Z1939 101),Z2830,Z4082⟩,⟨(R u85 Z1103 85),Z2165,(R u121 Z3028 121),Z4159⟩⟩,⟨⟨(R u65 Z64 65),(R u14 Z1517 14),Z2411,Z3496⟩,⟨(R u14 (R u12 Z472 12) 14),Z1808,Z2646,Z3915⟩,⟨Z883,(R u101 Z1997 101),Z2859,Z4100⟩,⟨(R u21 Z1144 21),Z2220,Z3158,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1588 96),Z2437,Z3608⟩,⟨(R u27 (R u12 Z520 12) 27),(R u37 Z1873 37),Z2765,Z4010⟩,⟨(R u27 Z953 27),Z2046,(R u57 Z2923 57),Z4127⟩,⟨(R u96 Z1216 96),(R u37 Z2287 37),Z3231,(R u96 Z1216 96)⟩⟩,⟨⟨(R u14 Z262 14),(R u37 (R u1 Z1677 1) 37),Z2488,Z3666⟩,⟨(R u79 Z656 79),(R u101 Z1901 101),Z2797,(R Z4032 u20 20)⟩,⟨(R u21 Z1050 21),Z2086,(R u121 Z2940 121),Z4143⟩,⟨Z1288,Z2340,Z3296,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1452 21),(R Z2381 u78 78),Z3327⟩,⟨(R u65 Z437 65),Z1763,Z2610,Z3825⟩,⟨(R u12 Z795 12),(R u37 Z1959 37),Z2839,Z4086⟩,⟨(R u85 Z1109 85),Z2169,(R Z3099 u116 116),Z4163⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1527 96),(R u79 Z2415 79),Z3503⟩,⟨(R u14 Z476 14),(R u100 Z1846 100),Z2658,(R Z3982 u20 20)⟩,⟨(R Z906 u20 20),Z2011,(R (R Z2884 u64 64) u184 184),Z4115⟩,⟨(R u85 Z1166 85),(R u100 Z2251 100),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u92 Z1637 92) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u27 Z532 27),(R u37 Z1878 37),Z2769,(R Z4017 u20 20)⟩,⟨Z969,Z2051,(R u57 Z2927 57),Z4131⟩,⟨(R u96 Z1223 96),(R u101 Z2310 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u96 Z1223 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u101 (R u65 Z1703 65) 101),Z2537,Z3696⟩,⟨(R u14 Z674 14),(R u37 Z1907 37),Z2803,Z4039⟩,⟨(R u85 Z1061 85),(R u121 Z2102 121),(R u121 Z2945 121),Z4147⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2344 14),(R u96 Z3300 96),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u27 Z1358 27),Z2356,(R u96 Z3306 96)⟩,⟨Z366,(R Z1734 u36 36),(R (R Z2563 u58 58) u178 178),Z3752⟩,⟨(R (R u14 Z693 14) u142 142),(R u37 Z1912 37),Z2813,Z4044⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2978 121),Z4152⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1490 85),Z2388,Z3357⟩,⟨(R u14 (R u12 Z460 12) 14),(R Z1788 u36 36),(R (R Z2619 u59 59) u179 179),(R Z3900 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1971 37),Z2850,Z4092⟩,⟨(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1553,(R u79 Z2421 79),Z3522⟩,⟨Z505,(R u100 Z1862 100),(R u37 (R u21 Z2720 21) 37),Z3996⟩,⟨Z925,Z2031,Z2901,Z4120⟩,⟨Z1192,(R u100 Z2260 100),Z3207,Z1192⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u96 (R u92 Z1650 92) 96),Z2477,Z3644⟩,⟨(R u12 Z570 12),(R u101 Z1890 101),Z2790,(R Z4025 u20 20)⟩,⟨(R u92 Z1020 92),Z2061,(R u121 Z2932 121),Z4136⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2325,Z3261,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2367,(R u96 Z3310 96)⟩,⟨Z403,(R u100 Z1751 100),(R Z2589 u116 116),Z3767⟩,⟨(R u79 Z774 79),(R u101 Z1934 101),Z2824,Z4048⟩,⟨(R u21 Z1081 21),Z2156,(R u121 Z2982 121),Z4156⟩⟩,⟨⟨(R u1 Z45 1),(R u14 Z1506 14),(R Z2404 u15 15),Z3488⟩,⟨Z469,(R u100 Z1799 100),(R Z2643 u116 116),Z3908⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1987 101),Z2855,Z4097⟩,⟨(R u21 Z1141 21),Z2217,(R u121 Z3138 121),(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R u79 Z1582 79) 96),(R u79 Z2427 79),Z3547⟩,⟨Z512,(R (R u100 Z1868 100) u116 116),(R u101 (R u85 Z2746 85) 101),Z4004⟩,⟨Z932,(R u100 Z2043 100),Z2909,Z4124⟩,⟨(R u96 Z1213 96),(R u37 Z2278 37),Z3211,(R u96 Z1213 96)⟩⟩,⟨⟨(R u100 Z183 100),Z1659,Z2485,Z3661⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 Z1895 101),Z2794,(R Z4029 u20 20)⟩,⟨(R u92 Z1032 92),(R u57 Z2074 57),(R u121 Z2937 121),Z4140⟩,⟨(R u121 Z1271 121),(R u14 Z2333 14),Z3293,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 (R u92 Z1438 92) 96),(R Z2378 u78 78),Z3321⟩,⟨(R u1 Z415 1),Z1755,(R Z2593 u116 116),Z3818⟩,⟨(R u14 (R u12 Z788 12) 14),(R u101 Z1940 101),Z2832,Z4083⟩,⟨(R u85 Z1105 85),Z2166,(R u121 Z3036 121),Z4160⟩⟩,⟨⟨(R u65 Z65 65),Z1518,(R u79 Z2412 79),Z3498⟩,⟨(R u12 Z473 12),Z1811,Z2648,Z3916⟩,⟨Z901,(R u101 Z1998 101),(R (R Z2880 u64 64) u184 184),Z4101⟩,⟨(R Z1154 u151 151),Z2221,Z3168,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 (R u79 Z1589 79) 96),Z2439,Z3609⟩,⟨(R u12 Z521 12),(R u37 Z1874 37),Z2766,Z4012⟩,⟨(R u27 Z954 27),(R u100 Z2048 100),(R u57 Z2924 57),Z4128⟩,⟨(R u96 Z1217 96),(R u37 Z2290 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u96 Z1217 96)⟩⟩,⟨⟨(R Z270 u5 5),(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3668⟩,⟨(R u79 Z657 79),(R u101 (R Z1904 u69 69) 101),Z2798,(R Z4033 u20 20)⟩,⟨(R u21 Z1052 21),(R u121 Z2093 121),(R u121 Z2941 121),Z4144⟩,⟨Z1305,Z2341,(R u96 Z3297 96),Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1456 21),Z2382,Z3328⟩,⟨(R u65 Z443 65),Z1765,Z2613,Z3854⟩,⟨(R u96 (R u79 Z811 79) 96),(R u37 Z1960 37),Z2840,Z4087⟩,⟨(R u85 Z1110 85),Z2170,Z3105,Z4164⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1530 96),Z2416,Z3505⟩,⟨(R u14 Z477 14),(R u100 Z1851 100),Z2700,Z3983⟩,⟨Z920,Z2019,(R (R Z2885 u64 64) u184 184),Z4116⟩,⟨(R u85 Z1168 85),Z2252,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u92 Z1639 92) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u79 Z551 79),(R u37 Z1879 37),Z2770,(R Z4020 u20 20)⟩,⟨Z972,Z2052,(R u57 Z2928 57),Z4132⟩,⟨(R u96 Z1225 96),(R u101 Z2311 101),(R (R Z3237 u59 59) u191 191),(R u96 Z1225 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 (R u65 Z1704 65) 101),Z2541,Z3697⟩,⟨(R u14 Z683 14),(R u37 Z1908 37),Z2804,Z4040⟩,⟨(R u85 Z1064 85),(R u121 Z2106 121),(R u121 Z2973 121),Z4148⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u14 Z2345 14),Z3301,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2358,Z3307⟩,⟨Z370,(R Z1735 u36 36),(R (R Z2565 u58 58) u178 178),Z3755⟩,⟨(R u79 Z751 79),(R u37 Z1913 37),Z2814,Z4045⟩,⟨(R u21 Z1077 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2979 121),Z4153⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1493 85),Z2390,Z3375⟩,⟨(R u12 Z462 12),(R u100 Z1796 100),Z2639,Z3901⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1972 37),Z2852,Z4093⟩,⟨(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3118 57),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u27 Z1566 27),(R u79 Z2424 79),Z3524⟩,⟨(R (R Z506 u76 76) u78 78),(R (R u100 Z1865 100) u116 116),(R u101 (R u85 Z2736 85) 101),Z3998⟩,⟨Z927,(R Z2033 u36 36),(R Z2906 u116 116),Z4121⟩,⟨Z1198,(R u100 Z2263 100),Z3208,Z1198⟩⟩,⟨⟨(R u100 Z174 100),(R u96 (R u92 Z1651 92) 96),Z2482,Z3645⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 Z1891 101),Z2791,(R Z4026 u20 20)⟩,⟨(R u92 Z1026 92),Z2064,(R u121 Z2933 121),Z4137⟩,⟨(R u57 Z1242 57),Z2329,Z3262,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 (R u92 Z1431 92) 96),Z2369,Z3317⟩,⟨Z404,(R u100 Z1752 100),(R Z2590 u116 116),Z3774⟩,⟨(R u79 Z775 79),(R u101 Z1936 101),Z2826,Z4049⟩,⟨(R u21 Z1083 21),Z2161,(R u121 Z3026 121),Z4157⟩⟩,⟨⟨(R u65 Z62 65),Z1507,(R Z2408 u15 15),Z3491⟩,⟨(R u14 (R u12 Z470 12) 14),(R u100 Z1800 100),(R Z2644 u116 116),Z3909⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1995 101),Z2856,Z4098⟩,⟨(R u21 Z1142 21),Z2218,(R u121 Z3143 121),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1583 96),(R u79 Z2428 79),Z3550⟩,⟨(R u27 (R u12 Z515 12) 27),(R (R u100 Z1869 100) u116 116),Z2753,Z4007⟩,⟨Z934,(R u100 Z2044 100),(R Z2910 u116 116),Z4125⟩,⟨Z1214,(R u37 Z2281 37),Z3226,Z1214⟩⟩,⟨⟨(R u100 Z186 100),(R u37 (R u1 Z1666 1) 37),Z2486,Z3663⟩,⟨Z618,(R u101 Z1896 101),Z2795,(R Z4030 u20 20)⟩,⟨(R Z1038 u116 116),(R u57 Z2076 57),(R u121 Z2938 121),Z4141⟩,⟨(R u121 Z1280 121),Z2335,(R u96 Z3294 96),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 (R (R Z1444 u76 76) u91 91) 92),(R Z2379 u78 78),Z3322⟩,⟨(R Z429 u137 137),Z1756,Z2594,Z3820⟩,⟨(R u14 (R u12 Z790 12) 14),(R u101 Z1941 101),Z2837,Z4084⟩,⟨(R u85 Z1106 85),Z2167,(R u121 Z3037 121),Z4161⟩⟩,⟨⟨(R u65 Z66 65),(R u14 Z1519 14),Z2413,Z3500⟩,⟨(R u12 Z474 12),Z1817,Z2649,Z3917⟩,⟨Z903,(R u101 Z2000 101),(R (R Z2881 u64 64) u184 184),Z4102⟩,⟨(R u85 Z1156 85),Z2222,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u79 Z1595 79),Z2444,Z3610⟩,⟨(R u27 (R u12 Z522 12) 27),(R u37 Z1875 37),Z2767,Z4014⟩,⟨(R u27 Z956 27),(R u100 Z2049 100),(R u57 Z2925 57),Z4129⟩,⟨Z1221,(R Z2299 u173 173),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1221⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u101 (R u65 Z1692 65) 101),Z2511,Z3670⟩,⟨(R u79 Z660 79),Z1905,Z2799,Z4036⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2096 121),(R u121 Z2942 121),Z4145⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u14 Z2342 14),Z3298,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1462 21),Z2383,Z3351⟩,⟨(R u65 Z446 65),Z1782,(R (R Z2615 u59 59) u179 179),Z3866⟩,⟨(R u96 (R u79 Z813 79) 96),(R u37 Z1961 37),Z2841,Z4088⟩,⟨(R u85 Z1111 85),Z2181,(R u57 Z3106 57),Z4165⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1537 96),(R u79 Z2417 79),Z3517⟩,⟨(R u14 Z478 14),(R u100 Z1855 100),(R u37 (R u21 Z2710 21) 37),Z3984⟩,⟨Z922,Z2021,Z2887,Z4117⟩,⟨(R u85 Z1170 85),(R u100 Z2254 100),Z3204,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u92 Z1643 92) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩,⟨(R u79 Z556 79),(R u37 Z1880 37),Z2771,(R Z4021 u20 20)⟩,⟨(R Z983 u91 91),(R u100 Z2054 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩,⟨(R u96 Z1226 96),(R u101 Z2317 101),Z3258,(R u96 Z1226 96)⟩⟩,⟨⟨Z336,Z1712,Z2557,Z3703⟩,⟨(R u14 Z684 14),(R u37 Z1909 37),Z2806,Z4041⟩,⟨(R u85 Z1065 85),(R u121 Z2109 121),(R u121 Z2974 121),Z4149⟩,⟨(R u92 Z1328 92),Z2346,(R u96 Z3303 96),(R u92 Z1328 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2361,(R u96 Z3308 96)⟩,⟨(R Z378 u136 136),(R u100 Z1749 100),(R (R Z2567 u58 58) u178 178),Z3756⟩,⟨(R u79 Z756 79),(R u101 Z1932 101),Z2815,Z4046⟩,⟨(R u21 Z1078 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2980 121),Z4154⟩⟩,⟨⟨(R u1 Z43 1),Z1496,Z2394,Z3380⟩,⟨(R u12 Z463 12),(R u100 Z1797 100),(R Z2641 u116 116),Z3905⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1985 101),Z2853,Z4095⟩,⟨(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u27 Z1571 27),Z2425,Z3525⟩,⟨(R (R Z508 u76 76) u78 78),(R u100 Z1866 100),(R u101 (R u85 Z2742 85) 101),Z4000⟩,⟨Z929,(R Z2034 u36 36),(R Z2907 u116 116),Z4122⟩,⟨(R (R Z1203 u20 20) u32 32),(R u100 Z2266 100),Z3209,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u100 Z177 100),(R u96 Z1652 96),Z2483,Z3649⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1892 101),Z2792,(R Z4027 u20 20)⟩,⟨Z1027,(R u57 Z2067 57),(R u121 Z2935 121),Z4138⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2330,Z3263,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 (R u92 Z1433 92) 96),Z2372,Z3318⟩,⟨Z405,(R u100 Z1753 100),(R Z2591 u116 116),Z3816⟩,⟨(R u79 Z776 79),(R u101 Z1937 101),Z2829,Z4081⟩,⟨(R u21 Z1085 21),Z2164,(R u121 Z3027 121),Z4158⟩⟩,⟨⟨(R u65 Z63 65),(R u14 Z1510 14),Z2409,Z3495⟩,⟨(R u14 (R u12 Z471 12) 14),(R u100 Z1801 100),(R Z2645 u116 116),Z3913⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1996 101),Z2858,Z4099⟩,⟨(R u21 Z1143 21),Z2219,(R u121 Z3144 121),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u96 (R u79 Z1587 79) 96),Z2435,Z3551⟩,⟨(R u12 Z516 12),(R (R u100 Z1870 100) u116 116),Z2764,Z4008⟩,⟨Z936,Z2045,(R Z2911 u116 116),Z4126⟩,⟨Z1215,(R u37 Z2284 37),Z3227,Z1215⟩⟩,⟨⟨(R Z188 u76 76),(R u37 (R u1 Z1672 1) 37),Z2487,Z3665⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1898 101),Z2796,(R Z4031 u20 20)⟩,⟨(R u21 Z1048 21),(R u57 Z2080 57),(R u121 Z2939 121),Z4142⟩,⟨(R Z1282 u91 91),(R u14 Z2339 14),Z3295,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1449 21),(R Z2380 u78 78),Z3325⟩,⟨(R u65 Z434 65),Z1758,Z2604,Z3823⟩,⟨(R u14 Z792 14),Z1958,Z2838,Z4085⟩,⟨(R u85 Z1108 85),Z2168,(R u121 Z3039 121),Z4162⟩⟩,⟨⟨(R u65 Z67 65),(R u14 Z1520 14),Z2414,Z3501⟩,⟨(R u12 Z475 12),(R u100 Z1845 100),Z2652,(R Z3981 u20 20)⟩,⟨(R Z904 u20 20),Z2009,(R Z2882 u184 184),Z4114⟩,⟨(R u85 Z1159 85),Z2250,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u79 Z1599 79),Z2450,Z3613⟩,⟨(R u27 Z528 27),(R u37 Z1876 37),Z2768,Z4016⟩,⟨(R Z959 u20 20),(R u100 Z2050 100),(R u57 Z2926 57),Z4130⟩,⟨(R u96 Z1222 96),(R u101 Z2304 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u96 Z1222 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3690⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1906 37),Z2802,Z4037⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),(R u121 Z2943 121),Z4146⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2343,(R u96 Z3299 96),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1475 85),Z2385,Z3352⟩,⟨Z455,Z1785,(R (R Z2616 u59 59) u179 179),Z3868⟩,⟨(R u96 Z823 96),(R u37 Z1969 37),Z2842,Z4089⟩,⟨(R u85 Z1112 85),Z2188,(R u57 Z3111 57),Z4166⟩⟩,⟨⟨Z87,(R u96 Z1539 96),(R u79 Z2418 79),Z3519⟩,⟨Z479,(R u100 Z1857 100),(R u37 (R u21 Z2716 21) 37),Z3991⟩,⟨Z923,Z2025,Z2888,Z4118⟩,⟨(R u85 Z1171 85),Z2255,Z3205,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u92 Z1644 92) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3641⟩,⟨(R (R Z562 u76 76) u91 91),(R u37 (R Z1888 u5 5) 37),Z2776,(R Z4023 u20 20)⟩,⟨(R Z988 u91 91),(R u100 Z2055 100),(R u121 Z2930 121),Z4134⟩,⟨Z1227,(R u101 Z2320 101),Z3259,Z1227⟩⟩,⟨⟨(R Z349 u69 69),Z1729,Z2560,Z3704⟩,⟨(R u14 Z687 14),(R u37 Z1910 37),Z2811,Z4042⟩,⟨(R u85 Z1068 85),Z2117,(R u121 Z2975 121),Z4150⟩,⟨Z1339,(R u14 Z2348 14),Z3304,Z1339⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
