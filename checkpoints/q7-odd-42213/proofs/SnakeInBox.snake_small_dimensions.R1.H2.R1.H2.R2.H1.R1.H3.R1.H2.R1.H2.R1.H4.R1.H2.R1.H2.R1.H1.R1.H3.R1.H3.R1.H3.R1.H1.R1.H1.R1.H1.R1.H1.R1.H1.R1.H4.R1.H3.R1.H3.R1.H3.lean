import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2289411 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 62126769446929) (lf 1892455) (lf 141838207991812)) (node (lf 7674638256168252850316) (lf 8523358271) (lf 8523833403) (lf 7674638256168252850316)) (node (lf 972865490711117960) (lf 14027432077) (lf 3309867) (lf 972865490711117960)) (node (lf 123708011454617) (lf 8255152219) (lf 3408241) (lf 123708011454617))) (node (node (lf 1543626759) (lf 132504104607889) (lf 7584194637) (lf 1543626759)) (node (lf 86321931657363) (lf 1441187619047702576) (lf 1153061708313116862) (lf 86321931657363)) (node (lf 33537050976269) (lf 16040730831) (lf 3391803) (lf 33537050976269)) (node (lf 12282290311) (lf 14832853149) (lf 3539325) (lf 12282290311))) (node (node (lf 1677860873) (lf 105015642742935) (lf 13503584177088541343790) (lf 1677860873)) (node (lf 47830433718279) (lf 13758931077) (lf 3326211) (lf 47830433718279)) (node (lf 10551960966120767406094) (lf 62128917192721) (lf 3359063) (lf 10551960966120767406094)) (node (lf 1417261) (lf 8523604059) (lf 1835104) (lf 1417261))) (node (node (lf 112711552868493) (lf 4362575901) (lf 141303419314385) (lf 112711552868493)) (node (lf 819738705199775878) (lf 180325276221448) (lf 3473689) (lf 819738705199775878)) (node (lf 18143888220177) (lf 1540282755446358038) (lf 3539297) (lf 18143888220177)) (node (lf 3154436111) (lf 12986944728738600452128) (lf 3154436111) (lf 3154436111)))) (node (node (node (lf 9798992004) (lf 12953460911) (lf 1612349146650951718) (lf 9798992004)) (node (lf 1543675923) (lf 69823216672815) (lf 208915397312572) (lf 1543675923)) (node (lf 6107144219) (lf 1695823) (lf 3375413) (lf 6107144219)) (node (lf 1008911880453030032) (lf 122060556427418) (lf 3539313) (lf 1008911880453030032))) (node (node (lf 10134560903) (lf 3422855189) (lf 132507057627309) (lf 10134560903)) (node (lf 10537345173) (lf 1441187618913386528) (lf 141304358772929) (lf 10537345173)) (node (lf 103914386186381) (lf 13893165199) (lf 3506497) (lf 103914386186381)) (node (lf 1035927981531652230) (lf 14832738461) (lf 3441023) (lf 1035927981531652230))) (node (node (lf 84122371432581) (lf 12282282134) (lf 140203907735759) (lf 84122371432581)) (node (lf 47832446984211) (lf 6912860231) (lf 3449251) (lf 47832446984211)) (node (lf 10551960982613441822734) (lf 123709085556881) (lf 3490135) (lf 10551960982613441822734)) (node (lf 4094009381) (lf 8523604047) (lf 4094009381) (lf 4094009381))) (node (node (lf 1171471) (lf 4094009373) (lf 9445818464106941382832) (lf 1171471)) (node (lf 10330320810210796666888) (lf 1794255) (lf 3277083) (lf 10330320810210796666888)) (node (lf 53330676293661) (lf 122609976533143) (lf 3457381) (lf 53330676293661)) (node (lf 11879702695) (lf 1585320401323032608) (lf 11879702695) (lf 11879702695)))) (node (node (node (lf 1409392645) (lf 12953460909) (lf 127558852591782) (lf 1409392645)) (node (lf 84672462880915) (lf 106115691372719) (lf 1720444884832075870) (lf 84672462880915)) (node (lf 120409073885339) (lf 6375989319) (lf 3506485) (lf 120409073885339)) (node (lf 11611185285) (lf 6241869853) (lf 3187075) (lf 11611185285))) (node (node (lf 13355835527) (lf 1387141673934684180) (lf 69826572574823) (lf 13355835527)) (node (lf 1237015) (lf 1153027620231151792) (lf 141303352131776) (lf 1237015)) (node (lf 8117414157133615939732) (lf 6510223439) (lf 3424585) (lf 8117414157133615939732)) (node (lf 127555161342088) (lf 53332690001999) (lf 85771570872336) (lf 127555161342088))) (node (node (lf 684626317392527492) (lf 12685107355) (lf 1974385) (lf 684626317392527492)) (node (lf 47832446984199) (lf 127008023109831) (lf 3244301) (lf 47832446984199)) (node (lf 4362346525) (lf 1080978823360118928) (lf 3342685) (lf 4362346525)) (node (lf 15906218149) (lf 140202833862871) (lf 15906218149) (lf 15906218149))) (node (node (lf 113261375774854) (lf 106115557073053) (lf 1007667) (lf 113261375774854)) (node (lf 1261025489527685128) (lf 7315529805) (lf 3490079) (lf 1261025489527685128)) (node (lf 88521223381137) (lf 118761685827734) (lf 3424615) (lf 88521223381137)) (node (lf 12819226767) (lf 9445746397716005126304) (lf 12819226767) (lf 12819226767)))) (node (node (node (lf 11074084997) (lf 132504104607917) (lf 16108036326) (lf 11074084997)) (node (lf 1946361877) (lf 140200551833775) (lf 14093884496544365527102) (lf 1946361877)) (node (lf 1286173) (lf 7449731087) (lf 3424567) (lf 1286173)) (node (lf 56628540137479) (lf 6241755165) (lf 3416479) (lf 56628540137479))) (node (node (lf 1122313) (lf 1396149973036711958) (lf 69826572574767) (lf 1122313)) (node (lf 1677910023) (lf 1153027620096835744) (lf 3227907) (lf 1677910023)) (node (lf 6375563287) (lf 7583965261) (lf 3244363) (lf 6375563287)) (node (lf 1433773) (lf 6510338127) (lf 1490998) (lf 1433773))) (node (node (lf 95117487743109) (lf 4362575931) (lf 1657386792661942320) (lf 95117487743109)) (node (lf 118207768879239) (lf 5436399685) (lf 3178773) (lf 118207768879239)) (node (lf 6509830169) (lf 1777813) (lf 3440993) (lf 6509830169)) (node (lf 3288719399) (lf 1843297) (lf 3288719399) (lf 3288719399))) (node (node (lf 82209907429036952849072136) (lf 4362592315) (lf 1666398938913718322) (lf 82209907429036952849072136)) (node (lf 7969714099905612644488) (lf 7315496973) (lf 3162411) (lf 7969714099905612644488)) (node (lf 123705863938193) (lf 123709622509721) (lf 3244399) (lf 123705863938193)) (node (lf 35737416622097) (lf 7315431461) (lf 35737416622097) (lf 35737416622097))))) (node (node (node (node (lf 1106053) (lf 11215908654132681342992) (lf 1612349146651181126) (lf 1106053)) (node (lf 7674638256168252850312) (lf 4228341815) (lf 7315628093) (lf 7674638256168252850312)) (node (lf 1269787) (lf 15906480325) (lf 3326251) (lf 1269787)) (node (lf 123708011454609) (lf 6376087635) (lf 3441009) (lf 123708011454609))) (node (node (lf 2617434119) (lf 450611) (lf 7584194605) (lf 2617434119)) (node (lf 10268876947) (lf 1441187619047702560) (lf 140203706269886) (lf 10268876947)) (node (lf 85837127663781805736280084) (lf 14027448463) (lf 3375425) (lf 85837127663781805736280084)) (node (lf 15503646887) (lf 15101305037) (lf 3359103) (lf 15503646887))) (node (node (lf 84122371432583) (lf 104465886920854) (lf 13503584176538181550126) (lf 84122371432583)) (node (lf 47832447000599) (lf 13691822212) (lf 3350935) (lf 47832447000599)) (node (lf 10551960982613844508694) (lf 132506252353743) (lf 3408215) (lf 10551960982613844508694)) (node (lf 3288703013) (lf 69825364418639) (lf 1884262) (lf 3288703013))) (node (node (lf 95118293049477) (lf 532541) (lf 9445818464107210014896) (lf 95118293049477)) (node (lf 963870385950048390) (lf 647245) (lf 3490073) (lf 963870385950048390)) (node (lf 35736342732825) (lf 1540278906820018198) (lf 3375461) (lf 35736342732825)) (node (lf 7449468967) (lf 1585320401457348640) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 16174686383) (lf 130857454854342) (lf 1089541)) (node (lf 82814444134824463330082835) (lf 8523341879) (lf 1711434935858593852) (lf 82814444134824463330082835)) (node (lf 10404369013426366930962) (lf 5436465223) (lf 3391797) (lf 10404369013426366930962)) (node (lf 1351717) (lf 1810525) (lf 3391859) (lf 1351717))) (node (node (lf 11208302727) (lf 169328817618980) (lf 16108069068) (lf 11208302727)) (node (lf 10268876933) (lf 141300197744829) (lf 141303419248833) (lf 10268876933)) (node (lf 121508719730829) (lf 14966972559) (lf 3522881) (lf 121508719730829)) (node (lf 96768164659336) (lf 1826911) (lf 3473791) (lf 96768164659336))) (node (node (lf 9731907717) (lf 104465886920854) (lf 140203907735727) (lf 9731907717)) (node (lf 3691175943) (lf 6912925767) (lf 3514795) (lf 3691175943)) (node (lf 1318945) (lf 132505178579089) (lf 3539287) (lf 1318945)) (node (lf 7315234853) (lf 123710025195735) (lf 7315234853) (lf 7315234853))) (node (node (lf 3154255887) (lf 499757) (lf 9445818463007429755056) (lf 3154255887)) (node (lf 10330320810210796666888) (lf 14631420108) (lf 3490077) (lf 10330320810210796666888)) (node (lf 35736342700049) (lf 122060287959238) (lf 3539301) (lf 35736342700049)) (node (lf 11879702671) (lf 9445746397716005191888) (lf 11879702671) (lf 11879702671)))) (node (node (node (lf 2483200005) (lf 11879686289) (lf 1071984270166769830) (lf 2483200005)) (node (lf 1220629) (lf 140200686117047) (lf 1720444884832075838) (lf 1220629)) (node (lf 102265051635858) (lf 7449731143) (lf 3522869) (lf 102265051635858)) (node (lf 11544076420) (lf 6510321741) (lf 3219847) (lf 11544076420))) (node (node (lf 11208417415) (lf 169328817504276) (lf 62129856897103) (lf 11208417415)) (node (lf 1677910035) (lf 1153027620231151776) (lf 3162371) (lf 1677910035)) (node (lf 8117414155484147122316) (lf 7583965263) (lf 3457353) (lf 8117414155484147122316)) (node (lf 127555161325704) (lf 69825498701911) (lf 1179664) (lf 127555161325704))) (node (node (lf 15944059559941) (lf 12819325083) (lf 1657386792662171728) (lf 15944059559941)) (node (lf 100615582834835) (lf 118211393151111) (lf 3457297) (lf 100615582834835)) (node (lf 6509830173) (lf 6107619411) (lf 3318163) (lf 6509830173)) (node (lf 12684992653) (lf 140202833862863) (lf 12684992653) (lf 12684992653))) (node (node (lf 1187857) (lf 105565801365676) (lf 811091) (lf 1187857)) (node (lf 1261025489527668744) (lf 5436448781) (lf 3522847) (lf 1261025489527668744)) (node (lf 106113677893785) (lf 122060220711062) (lf 3457383) (lf 106113677893785)) (node (lf 16040583343) (lf 9445746397715736690848) (lf 16040583343) (lf 16040583343)))) (node (node (node (lf 13221601413) (lf 12953460881) (lf 1941613) (lf 13221601413)) (node (lf 1677893637) (lf 864796144299327662) (lf 140754603065566) (lf 1677893637)) (node (lf 51129237069845) (lf 100949364644900102929432590) (lf 3473719) (lf 51129237069845)) (node (lf 1324114368627269638) (lf 12839366271999406604316) (lf 3441021) (lf 1324114368627269638))) (node (node (lf 1677795335) (lf 1396146124410372118) (lf 69826438291535) (lf 1677795335)) (node (lf 3691192343) (lf 1613893) (lf 3252619) (lf 3691192343)) (node (lf 6375858199) (lf 7584096337) (lf 3293515) (lf 6375858199)) (node (lf 1532077) (lf 8523620447) (lf 1572928) (lf 1532077))) (node (node (lf 112709673787525) (lf 4094124061) (lf 1657386792527724592) (lf 112709673787525)) (node (lf 118209782161559) (lf 180325276237892) (lf 3375385) (lf 118209782161559)) (node (lf 4362346513) (lf 120960776175764) (lf 3473761) (lf 4362346513)) (node (lf 4228259887) (lf 53332690051153) (lf 4228259887) (lf 4228259887))) (node (node (lf 6493974569610265067656) (lf 4362592311) (lf 1040507) (lf 6493974569610265067656)) (node (lf 972865490711134356) (lf 14027432133) (lf 3195179) (lf 972865490711134356)) (node (lf 123708011454621) (lf 15101272217) (lf 3285391) (lf 123708011454621)) (node (lf 62126769446959) (lf 195720318304324) (lf 62126769446959) (lf 62126769446959))))) (node (node (node (node (lf 1204357) (lf 11216124835161333678124) (lf 1612349146651181094) (lf 1204357)) (node (lf 7674638256168252833928) (lf 8523341883) (lf 208915397443676) (lf 7674638256168252833928)) (node (lf 1946378259) (lf 13758931085) (lf 3178801) (lf 1946378259)) (node (lf 1008894837687255184) (lf 14832853147) (lf 3457393) (lf 1008894837687255184))) (node (node (lf 4765048839) (lf 483379) (lf 893005) (lf 4765048839)) (node (lf 10537312403) (lf 11806208975238779502624) (lf 141304358904033) (lf 10537312403)) (node (lf 85837127663781805736230924) (lf 14966972615) (lf 3408193) (lf 85837127663781805736230924)) (node (lf 15503515783) (lf 15101304989) (lf 3383707) (lf 15503515783))) (node (node (lf 9731907719) (lf 12752183462) (lf 140203907735783) (lf 9731907719)) (node (lf 3691175955) (lf 1630279) (lf 3391749) (lf 3691175955)) (node (lf 10551960982613844508686) (lf 123709085573265) (lf 3424599) (lf 10551960982613844508686)) (node (lf 4094042157) (lf 6376054863) (lf 1966192) (lf 4094042157))) (node (node (lf 112710479093893) (lf 4362575917) (lf 8892402629997261095088) (lf 112710479093893)) (node (lf 1253401) (lf 181425459019852) (lf 3522841) (lf 1253401)) (node (lf 53328528777241) (lf 1540282755446259734) (lf 3391845) (lf 53328528777241)) (node (lf 7449600047) (lf 12986944728738600452128) (lf 7449600047) (lf 7449600047)))) (node (node (node (lf 2483101701) (lf 106114751783057) (lf 130857454854310) (lf 2483101701)) (node (lf 10134659219) (lf 106115691405495) (lf 208914457788476) (lf 10134659219)) (node (lf 102814874558611) (lf 6376005711) (lf 3424565) (lf 102814874558611)) (node (lf 368677) (lf 6510321755) (lf 3252619) (lf 368677))) (node (node (lf 13355786375) (lf 169328817618964) (lf 15906472108) (lf 13355786375)) (node (lf 10537312389) (lf 141300197744801) (lf 141304291786976) (lf 10537312389)) (node (lf 6936696433977169445004) (lf 16040714383) (lf 3547567) (lf 6936696433977169445004)) (node (lf 127555161342116) (lf 53332690034775) (lf 3506559) (lf 127555161342116))) (node (node (lf 10268778629) (lf 94905178124558541550665754) (lf 140203773452495) (lf 10268778629)) (node (lf 5838659591) (lf 5839052807) (lf 3547567) (lf 5838659591)) (node (lf 2214830105) (lf 132506252353681) (lf 3178845) (lf 2214830105)) (node (lf 7315365933) (lf 140202833862875) (lf 7315365933) (lf 7315365933))) (node (node (lf 5301739535) (lf 499741) (lf 1007715) (lf 5301739535)) (node (lf 1261025489527685140) (lf 1679437) (lf 3522845) (lf 1261025489527685140)) (node (lf 53328528744465) (lf 999917878962077846) (lf 3359079) (lf 53328528744465)) (node (lf 11745419407) (lf 8302034753247350751392) (lf 11745419407) (lf 11745419407)))) (node (node (node (lf 78582687194285503361908741) (lf 16174686381) (lf 130857387475110) (lf 78582687194285503361908741)) (node (lf 1677893651) (lf 140200686117039) (lf 1720444884831944766) (lf 1677893651)) (node (lf 119859250954395) (lf 5302181903) (lf 3359031) (lf 119859250954395)) (node (lf 1368103) (lf 53332555702301) (lf 3375485) (lf 1368103))) (node (node (lf 13355901063) (lf 1499191) (lf 62129856897071) (lf 13355901063)) (node (lf 30238247673875) (lf 9445602264933595480224) (lf 3187075) (lf 30238247673875)) (node (lf 8117414157133615890572) (lf 62128917192783) (lf 3162443) (lf 8117414157133615890572)) (node (lf 483375) (lf 6510338135) (lf 1245208) (lf 483375))) (node (node (lf 9887797121271134789636) (lf 1548349) (lf 1657386792662171696) (lf 9887797121271134789636)) (node (lf 118207768879251) (lf 127008023044231) (lf 3522833) (lf 118207768879251)) (node (lf 2214797329) (lf 5839151123) (lf 3375457) (lf 2214797329)) (node (lf 15906349229) (lf 140202699612375) (lf 15906349229) (lf 15906349229))) (node (node (lf 26940249612297) (lf 103916332482716) (lf 811059) (lf 26940249612297)) (node (lf 88520954929301) (lf 6241755205) (lf 3211559) (lf 88520954929301)) (node (lf 123705863938201) (lf 15101272279) (lf 3539303) (lf 123705863938201)) (node (lf 16040452239) (lf 9445746396616225063072) (lf 16040452239) (lf 16040452239)))) (node (node (node (lf 7231862348606289805445) (lf 16174817457) (lf 925805) (lf 7231862348606289805445)) (node (lf 1946329093) (lf 1144019321196298414) (lf 140754603065534) (lf 1946329093)) (node (lf 51131384569883) (lf 14027448519) (lf 3506487) (lf 51131384569883)) (node (lf 12282355879) (lf 15101305051) (lf 3473789) (lf 12282355879))) (node (node (lf 1140924421) (lf 1396149973036613654) (lf 69826438291503) (lf 1140924421)) (node (lf 5838675991) (lf 630853) (lf 3260675) (lf 5838675991)) (node (lf 6375858191) (lf 6510223377) (lf 3342667) (lf 6375858191)) (node (lf 1532079) (lf 69825364451415) (lf 1753174) (lf 1532079))) (node (node (lf 95118293082253) (lf 499771) (lf 141303419363565) (lf 95118293082253)) (node (lf 118209782145171) (lf 1477224662940811272) (lf 3408153) (lf 118209782145171)) (node (lf 6509830161) (lf 1761367) (lf 3490145) (lf 6509830161)) (node (lf 7449485359) (lf 53332690051105) (lf 7449485359) (lf 7449485359))) (node (node (lf 7674566190327676371080) (lf 69823350956087) (lf 1007707) (lf 7674566190327676371080)) (node (lf 972861642219094152) (lf 14832771277) (lf 3244331) (lf 972861642219094152)) (node (lf 106113677861009) (lf 123159866687640) (lf 3309935) (lf 106113677861009)) (node (lf 35737416605713) (lf 195720318304292) (lf 35737416605713) (lf 35737416605713))))) (node (node (node (node (lf 1204359) (lf 11216124826914795126800) (lf 1612345298024710182) (lf 1204359)) (node (lf 1204243) (lf 4228309039) (lf 208915397443644) (lf 1204243)) (node (lf 3959660571) (lf 8707854109071898083468) (lf 3211569) (lf 3959660571)) (node (lf 1008911880453062800) (lf 14967070875) (lf 3482023) (lf 1008911880453062800))) (node (node (lf 9597689991) (lf 417811) (lf 892973) (lf 9597689991)) (node (lf 86321931657349) (lf 1441187619047604256) (lf 141304358904001) (lf 86321931657349)) (node (lf 103914654638235) (lf 16040714439) (lf 3440961) (lf 103914654638235)) (node (lf 127005875364007) (lf 123709890863261) (lf 3408255) (lf 127005875364007))) (node (node (lf 10268778631) (lf 12752183446) (lf 132507192058031) (lf 10268778631)) (node (lf 5838659603) (lf 5839118407) (lf 3416479) (lf 5838659603)) (node (lf 10551960982613844475918) (lf 132506252353741) (lf 3473751) (lf 10551960982613844475918)) (node (lf 7315267629) (lf 8523604055) (lf 2080894) (lf 7315267629))) (node (node (lf 112711552966797) (lf 4362575901) (lf 9445818464107209818288) (lf 112711552966797)) (node (lf 18143619751945) (lf 1794253) (lf 3244315) (lf 18143619751945)) (node (lf 35736342732817) (lf 122610110881943) (lf 3424613) (lf 35736342732817)) (node (lf 7449468943) (lf 1585320401457250336) (lf 7449468943) (lf 7449468943)))) (node (node (node (lf 4630585349) (lf 132504104607919) (lf 1071984270166769830) (lf 4630585349)) (node (lf 10403111059) (lf 140200686117051) (lf 2089087) (lf 10403111059)) (node (lf 120407060603027) (lf 5436465167) (lf 3473717) (lf 120407060603027)) (node (lf 303109) (lf 53332555816989) (lf 3449251) (lf 303109))) (node (node (lf 10134610055) (lf 169328146415636) (lf 1957999) (lf 10134610055)) (node (lf 702645114753925252) (lf 869299194305052832) (lf 141304291786944) (lf 702645114753925252)) (node (lf 8117288054694580748428) (lf 1712209) (lf 3375433) (lf 8117288054694580748428)) (node (lf 127554490237064) (lf 6510338139) (lf 3539327) (lf 127554490237064))) (node (node (lf 10268844169) (lf 12819341499) (lf 1144045712428351662) (lf 10268844169)) (node (lf 5838921751) (lf 6912794631) (lf 3383707) (lf 5838921751)) (node (lf 2214830097) (lf 1080987069898670284) (lf 3277149) (lf 2214830097)) (node (lf 12684992677) (lf 123710025162959) (lf 12684992677) (lf 12684992677))) (node (node (lf 113809185431687) (lf 106115557187741) (lf 1007699) (lf 113809185431687)) (node (lf 1261021641035644936) (lf 6241787981) (lf 3359007) (lf 1261021641035644936)) (node (lf 53330676293657) (lf 122060287959190) (lf 3408231) (lf 53330676293657)) (node (lf 16040452263) (lf 9445746397716005191840) (lf 16040452263) (lf 16040452263)))) (node (node (node (lf 10000343173) (lf 106114751766673) (lf 16175145191) (lf 10000343173)) (node (lf 1946329107) (lf 140200551866551) (lf 1720444884026638398) (lf 1946329107)) (node (lf 119859250946194) (lf 7449862223) (lf 3408183) (lf 119859250946194)) (node (lf 56628540203047) (lf 6510321693) (lf 3391869) (lf 56628540203047))) (node (node (lf 13356032135) (lf 1396149973036711974) (lf 69826572574799) (lf 13356032135)) (node (lf 47830433718291) (lf 1153027620231053472) (lf 3195139) (lf 47830433718291)) (node (lf 4228079639) (lf 6510223437) (lf 3195211) (lf 4228079639)) (node (lf 163831125229612) (lf 69825498701903) (lf 1277980) (lf 163831125229612))) (node (node (lf 86321394720901) (lf 4362575931) (lf 13577312605488510795824) (lf 86321394720901)) (node (lf 100615582834823) (lf 126457663250566) (lf 3358995) (lf 100615582834823)) (node (lf 4362346521) (lf 1777861) (lf 3408225) (lf 4362346521)) (node (lf 8707709976289488437388) (lf 140202699579599) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 82209907356971112272592904) (lf 1564735) (lf 679987) (lf 82209907356971112272592904)) (node (lf 720660063086346376) (lf 7315628109) (lf 3309863) (lf 720660063086346376)) (node (lf 106113677893777) (lf 14564384921) (lf 3211631) (lf 106113677893777)) (node (lf 1450033) (lf 843875) (lf 1450033) (lf 1450033)))) (node (node (node (lf 1543577607) (lf 16174686353) (lf 7584194637) (lf 1543577607)) (node (lf 10182728842672787832836) (lf 1581121) (lf 140754602934462) (lf 10182728842672787832836)) (node (lf 51131384602653) (lf 14966989007) (lf 3522871) (lf 51131384602653)) (node (lf 15503581351) (lf 123709890977949) (lf 3506557) (lf 15503581351))) (node (node (lf 1677795333) (lf 11437260579116744491030) (lf 13503521126143398363182) (lf 1677795333)) (node (lf 30238247673863) (lf 565253) (lf 3293443) (lf 30238247673863)) (node (lf 10551816850932691550222) (lf 7583965201) (lf 3359055) (lf 10551816850932691550222)) (node (lf 12483674284) (lf 6376087639) (lf 139652339056726) (lf 12483674284))) (node (node (lf 112710479126669) (lf 4362575917) (lf 141303419363537) (lf 112710479126669)) (node (lf 118209782145159) (lf 180325276237832) (lf 3424537) (lf 118209782145159)) (node (lf 6510092321) (lf 1540282755446358086) (lf 3514795) (lf 6510092321)) (node (lf 4228243495) (lf 1585320401457348688) (lf 4228243495) (lf 4228243495))) (node (node (lf 7674638247921714299016) (lf 4362592303) (lf 1007675) (lf 7674638247921714299016)) (node (lf 972865490711134344) (lf 15906513101) (lf 3260715) (lf 972865490711134344)) (node (lf 123705863905425) (lf 6376104027) (lf 3375473) (lf 123705863905425)) (node (lf 62126769446957) (lf 195719646969892) (lf 62126769446957) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17260a8827b0545 0x15622e5c2cb06bd 0x12522e6c4df0b1e 0x174614585cf88f6) (w 0xa3e1478295037d 0x15922e9c46f0929 0x15041b245658b32 0x175607884db099e)) (q (w 0xdaa2ebc3b506c9 0x16942a045d987ae 0xd94297c52f0bb7 0x177e2d285148bbb) (w 0x88c076823909b6 0x178e1dd85d08bc3 0x155c2f2c5990b2d 0x17a61f184850bcf))) (q (q (w 0x45a2f5c4310925 0x17b6097813504a2 0x17be1b085db09b5 0x8e22f8c04101e2) (w 0x16a428e849508e2 0x15142a484c90996 0x17ce23b83608993 0x17d606782230471)) (q (w 0x16542fbc5a50b45 0x11ec1e38489092a 0x17ee2f285808bf3 0x175a2fec0990459) (w 0xfdc20145d7817a 0x18062cc85248bff 0x1552301c5930a6d 0x181e2d186058b4a)))) (q (q (q (w 0x12a41f7460987ce 0x14362c7850c8c17 0x18362b985870a8d 0x1272307c5df0a11) (w 0x18142a04611888a 0x1572309c35f0c0b 0x1804285455d8abe 0x185e2ae83e48c2b)) (q (w 0x124230cc47b0921 0x18761af861b88de 0x187e23d827d0929 0x148a310c5a50a45) (w 0x8440df46238bbe 0x189e2d2857e8c4b 0x14ea265c4cb09d5 0x6dc17285010aa6))) (q (q (w 0x18a622581be89d7 0xc5618a83190c39 0x140e0db84c30a05 0x125a30ec293048d) (w 0x1664285462b8862 0x18be2af85108c5b 0x168a318c297037d 0x5d407c46218c42)) (q (w 0x15b62d2856c8c67 0x168a280c501036d 0x43c1c446278c4e 0x18d62e98360821f) (w 0x150626785410b46 0xa8a0e8c1d108c5 0x145411d45a38c46 0x14342cd44cf899e))))) (q (q (q (q (w 0x14562c7859a8a1b 0x122231bc50d0911 0x168c11b4639872e 0x18042cb45a384fa) (w 0x15da31dc2a30c03 0x180e21f82e50c06 0x16a42a2c58f0a89 0x14c231fc35f0c7b)) (q (w 0xb7c2ac86418b1e 0x163c28c464387ce 0x163425c45198b52 0x12222c6c00109fa) (w 0x1222322c4c70b2e 0x19261f486478bce 0xff2325c2230455 0xecc1af464d88da))) (q (q (w 0x8de11182368c9f 0x1302328c6070929 0x176c2ca44c18986 0x15262af85488987) (w 0x11ec24446538a3a 0x195e2f383e88cab 0xf8a32cc28d0565 0x95415a46138c26)) (q (w 0x197631d84888cb7 0x8b430ac6150545 0x198619d83e88cbf 0x118c18e842905d5) (w 0x191c1f1466388d2 0x199e32983648ccb 0xaa4334c601090d 0x194c11d466b84c6)))) (q (q (q (w 0x30c11183650ca7 0x139626684e48cdb 0xf9a337c41b08c5 0x12e400046718682) (w 0xbfc21644b98976 0x147a216c46308d2 0x133428944bb899a 0x16362c681b68a3f)) (q (w 0x6da339c33b05b5 0x11b41fd44fd89fa 0x14e629c82e48ceb 0x1612300c6010919) (w 0x19de2ad85858b0e 0x137233cc0bb01d9 0x162233dc50b0b32 0x1336295845b099a))) (q (q (w 0x1384299c5870a65 0x19fe02b81348cfb 0x2340c4710929 0xd8a259c4b50966) (w 0x2c41b244b58ca6 0x137e2c784de8ca7 0x1a1607686838a4e 0xd8a2dfc3b50b7d)) (q (w 0x9f432e468788ee 0x26c079468988f6 0x1a3602e80808d17 0x1222347c3b507cd) (w 0x165c348c22d08e2 0x8b2263c4c70a16 0x142e07684e30c5e 0xf9a317c5570cc1)))))) (q (q (q (q (q (w 0x3c2349c3650c0a 0x11c4116467d8cfa 0x167c28886908d2b 0x1a5e19d86928d23) (w 0x20c03d8301069d 0x8de13d82368d33 0x155c34dc33b07bd 0x8aa2cbc5970b32)) (q (w 0x54c33246158c2a 0x1074242469d84da 0x108c13584868d3f 0x1a8e19b83de8d43) (w 0xa92352c60507bd 0x57c1f146a78402 0x11ec1cb869c8d53 0x183e307822c8d3b))) (q (q (w 0xaa2342c6850551 0x1252355c26702c6 0xff2356c3c70502 0x144c2b3822f08ea) (w 0x16842cd852d0b1e 0x11a417f84628a27 0xb2c1e3836485ff 0xd8c239840288c7)) (q (w 0xae410b828e8d5f 0xcfc16f46b18566 0x1ad621884908d67 0x41e083810909d5) (w 0x4d235bc58f0b51 0x14542b346b980ba 0xf3c1b54515890e 0x1af606e80088d77)))) (q (q (q (w 0x1afe14983d1093d 0x1b061378271037d 0x922361c4e501d5 0x13aa362c035006e) (w 0x101a21dc43b087a 0x163c2c1443d88e6 0x1b1e01580fe8b07 0x1b02364c3c70ba1)) (q (w 0x1b2e15b82b90522 0x83c0df86c10cb1 0x159a10cc6cb0432 0x1adc2b845678b1e) (w 0x15ce2c385728cb3 0xfca35bc34307e5 0xfba366c343079e 0x41a1cfc3cb073e))) (q (q (w 0x1074243410780d6 0x15a62c385688d9f 0x5e07f801701f5 0x14c2368c38b06b5) (w 0x69c12245318b06 0x160e14681be834f 0xdba369c2930489 0x12a435f46d586ea)) (q (w 0x1b5e01684108d7f 0x17ee24285fb08b5 0x236cc33f05c1 0x11ec2fd44c18982) (w 0x1b6e14085f88bf7 0x91214cc2990c61 0xf441b741ef83de 0x1400180e28c63))))) (q (q (q (q (w 0x65413b824281c7 0x14ae296852a8dbb 0x912152c5af054a 0x7a412146df84ee) (w 0x1b8619f845a83d3 0x101a371c34d0109 0x15c2372c2cb07ee 0x6f413a45718b1e)) (q (w 0x7a415b458f8372 0x14bc16f41e98522 0x11ec15286ac8dcf 0x14b427942a58502) (w 0x1ab623d86ac89e7 0xc52231c0bd08c5 0x12fc00043158786 0x12de25b8000897f))) (q (q (w 0x52000c4bd0001 0x135c0454015898a 0x12f627c81b68117 0x6da262c4fb036d) (w 0x148412641b789fe 0x135e29a82e4849b 0xb9227cc53705c9 0x14f417244fb8a76)) (q (w 0xc6e29f831a85cb 0x13ba23cc58b08f1 0x169404544ef8b4a 0xc6e2d2831a8117) (w 0x93200ac5990029 0x166423c424d8b32 0x134e2c384d288f3 0x13c2271c55f09c5)))) (q (q (q (w 0x14b427644f18abe 0x135629684d489db 0x135a25ec5910979 0x164c25b44d78b22) (w 0x13162c984c4896f 0x227cc59309f1 0x15ec0db40018af6 0x12fe2a984be836f)) (q (w 0x163227dc55309f5 0x2227fc227044a 0x8e2290c0d701a6 0x8e2296c27b019e) (w 0x91a29ac5af0976 0x107437045378532 0xb3425c453b8402 0x14f61b0836506aa))) (q (q (w 0x14fe1e283bf09f5 0xfaa2a9c2230a59 0x15ee1e9855f8686 0x22e11381050115) (w 0x1b40a18107028d 0x183c2fa4107828e 0xa5415b45878446 0x83410b85828b17)) (q (w 0x19822c8c2b90566 0xcbc042459382de 0x85c10681be8b33 0x2d605a84b88b4b) (w 0x16ca370c3af07c5 0x181c1f146e98b4a 0x1bb61ea82ea8dd7 0x1bbe1fb84310805))))))) (q (q (q (q (q (q (w 0x1252378c05d00f5 0x2e40784285850a 0x2d605f80b48de7 0x50a37ac0bb0471) (w 0x1b3a37bc5af09e6 0x6c16146f988f6 0x11fc244401b860a 0x1af606f86bc860b)) (q (w 0x1bee0ed81dd0925 0x1bf60ed81d90479 0xc1237fc1c50919 0x1114234470184b2) (w 0x109c0e2848688d3 0x19d633a8486838b 0xa8a381c33105bd 0xb8212cc25904f2))) (q (q (w 0x19340e24705867a 0x71c37f41c5884e 0x128c22284b0838f 0x9fc15346ff893e) (w 0x1c2635e836e8e0f 0x1c2e26f85270545 0x127a341c68301e5 0x1c3e253870d851e)) (q (w 0xb86270853305c1 0xdb2388c5f70929 0x14642f14713858a 0x18ee31d86548e2b) (w 0x1992375c6eb0b9d 0x1c661dd871788f6 0x19722bac4bb0ae9 0xa8a32ec39704ce)))) (q (q (q (w 0x107422d46698cd2 0x1c7626f80e88e37 0x1c7e29185df0471 0x99421186010551) (w 0xf8c30384908c03 0x1c8602f81348c0f 0x1c12225c44b0939 0x7e4383449d8082)) (q (w 0xaf421283fa8e0b 0x2d40cc823a884b 0x2d628084fd097e 0xf9a220c5770881) (w 0xf541b545778772 0x1c8e09d83e28e0f 0x45a392c263090d 0xcf41f34727811e))) (q (q (w 0x2c4121472982da 0xcac01780708e57 0x1cb606d80fa8657 0xd82015c02b0dad) (w 0xf9236bc5550bb6 0x11bc1b0472f8bce 0x1b5e36b83e28e63 0x169a34ec3bb0d39)) (q (w 0x9b42e7847b0c8a 0x36c1b84733872e 0x1cde1a0845a8e6b 0xcec1da82cb0d25) (w 0xc9619282d68e73 0x100a39dc37106de 0x1b5a39ec4330592 0x123239fc66508de))))) (q (q (q (q (w 0x10f42e546578cae 0x1a3e0af868e887b 0xd920f7c1f303dd 0x19441f141f38596) (w 0x2dc06084c08ca3 0x1d0629c82e50a7a 0x10dc16383150635 0x100a18ac5f70bb6)) (q (w 0x1834203431b8c1a 0x189e31384528c1b 0x1aba36cc0410db1 0xdc2357c5db0ada) (w 0xfdc1fe474381be 0xeb41a986d68e8b 0x179c24646d7871a 0x179e1c984210cc2))) (q (q (w 0x71e13281c70551 0x8b2132c0c306c5 0x26407647478446 0x19c60ae86708e93) (w 0x126a3a5c34d07e1 0x1942f6474d888a 0x1d461e984a08e9f 0x1bd23a9c34507e5)) (q (w 0x11e42a146f58446 0x1d5616885d888f3 0x98c38fc71f0545 0x1d660ac83e28eaf) (w 0x12ec3adc28b0de9 0x1d7e0bd83f08ebb 0xd61b5803506dd 0xdb21c3c387022d)))) (q (q (q (w 0x13c428e42d385a6 0x1d86019837086db 0x1ad23b1c04101e1 0xdb411c476588f6) (w 0x55c151436d8286 0x1da61e883ea8ecf 0xe22169c0d905a5 0xc84250476b879a)) (q (w 0x6041f9431f863e 0x1dbe30484968edb 0xd2c3b8c05f0109 0x1dd60af82a28ee7) (w 0x90a3bbc2630545 0xb439a47798526 0x1dee2f9823a8e6b 0x104a104c2090c49))) (q (q (w 0x17cc11c4413888a 0x18962ed85df0186 0x8b23a4c14d0e91 0x9b431c44ff89fe) (w 0x5741f3463988f6 0x72c246477d867a 0x1794316826b0456 0x6e40de82728397)) (q (w 0x15617c8054837b 0xbe61cb82670cc9 0xa8a385c70b01d9 0x186c1b0477f82a2) (w 0x1e0639a80fe8c37 0x12423c1c181056d 0x190a3c2c47b0766 0x5641f34787867a)))))) (q (q (q (q (q (w 0x1e2e0be82b68f13 0xf9a3c6c2810545 0x6c1ad478f865e 0xe4321401b826a) (w 0x196632c86b48f23 0x22a2bdc4a50af5 0x56c382408b812e 0x19760b4865c8e0b)) (q (w 0x18020e2c1c30389 0xf0c18a460183fe 0x63c11743158666 0x1d2e252874a8f27) (w 0x1dee2ef85db0ef5 0x1e5619d841d0cad 0xfdc201c2cb0805 0x1e6605b83608f2f))) (q (q (w 0xfea3cdc2cb06c5 0x107e23982bd083e 0x1e761bd81810201 0xd922dfc3bb0b7d) (w 0xa2c31a46058c0a 0x1b3a3cfc0cf078e 0x5742d847a18c9a 0x78c22c45b182a6)) (q (w 0x182435a47a383b2 0x2f41df83608c13 0x2f40ab80f08f4b 0xf9c17783e28f4f) (w 0x1eae19884ea8f53 0x16f23b3c2810ecd 0xfea3d6c5b506ee 0x221fdc4eb057a)))) (q (q (q (w 0x66a3d7c0a1014e 0x51227bc4bf09ee 0x173a010c1430042 0x101a0a1c2810776) (w 0x15941fb83ff05b2 0xb662d485710b4e 0x1ec62d7852b0545 0x50e0af82810286)) (q (w 0x1162099c1170265 0x130417247b38676 0x1ede0bb82b48f6b 0xe6a3dcc0db06dd) (w 0x1ea26bc4d70a9a 0x169602485a500b2 0xeb61d883ad0a71 0x17223ddc2990945))) (q (q (w 0x188e13d82390c46 0x1ef611180c30471 0x1efe1e380bd06c1 0x4023e0c0db0491) (w 0x4023e1c0ff011a 0x11ec2f547c58156 0x1f1e0aa80f08bd7 0x13aa389c7130811)) (q (w 0x2ac3ce47c98846 0x1f2e05480f68f3b 0x1e7e2ed85f70f3d 0x194a3e6c0c30ef5) (w 0xd82329c24b058a 0xcc36340c98192 0x35405180fc8d8f 0x1f4606d80fe8f9f))))) (q (q (q (q (w 0xa823e9c3a507e1 0xff2150c1f704c6 0x10f20e4c1c9039a 0x9dc395443d8596) (w 0x1d8601b87608e57 0x10f62ed856d0879 0x13aa01bc03705ad 0x177c11b4435886a)) (q (w 0x98c0a142378a46 0x11ec13186ce8fab 0x9f42f585a70bca 0x1f662ed879a8faf) (w 0x100a3edc38d0875 0x15142b885cb08e6 0x1e161d987850b52 0x1f7619d83b307bd))) (q (q (w 0xaa23efc0a901f5 0x17cc29a46838d06 0x18fe31f86b48a6b 0x100a3f0c33908b5) (w 0x18fc2d484730ae2 0x100e16584310d6a 0x1b42021c04301fd 0xb5a2b8c0930576)) (q (w 0x2543da463f8062 0xec25b85068da3 0x121a103c207007e 0x17423f1c47f04ba) (w 0x5bc3bb47e58bee 0x936112824c8fcf 0x1fa60cd84c509e9 0x10123f5c34d08cd)))) (q (q (q (w 0x10c435a87ed88da 0x1dd613187748d6b 0xed406785f30a59 0x79422c452d8bb6) (w 0x77c0f284048fdf 0x1fc60b987de880b 0x1fce12f818d0465 0x18ae35a86dd0c55)) (q (w 0xc2e185831308a5 0x13f2142c4810509 0x1302240c27904fe 0xa4c24f46dd844e) (w 0xae4108828e8feb 0x82415b47f78566 0x98c2464209851e 0x1fee238822a8ff3))) (q (q (w 0x95e12b825f0a01 0x12823fec3f707fd 0x13c08047ff885e 0x200e04781309003) (w 0x1fdc13782710411 0x126a104c17b0952 0x98c1164327864e 0x77c0cd47f78446)) (q (w 0x160e14885828337 0x862402c4390925 0x10e422a42198956 0xb6e17782da88ab) (w 0x1552403c3b50b81 0x111c206443d887a 0xd141a482ea888f 0x99630682649013)))))))) (q (q (q (q (q (q (q (w 0xaba306c0410b65 0x14ac2c4480b82ee 0x1e162188784901b 0x1f2222ac6fb08a9) (w 0x203415346fb8842 0x203e27287a68f93 0x1b9a170c2e101e1 0xf4c17546e78076)) (q (w 0x55c0764811879a 0x205616586ee9027 0x1aa22f9c5f30459 0x10f434746a9876a) (w 0x172a40bc195076a 0xc6a352c33b0d4a 0x100c16585cb08da 0x172e25c84808637))) (q (q (w 0x16ca40cc34707e9 0x1b0415c481b82aa 0x14c4229481d82e6 0x20860ff82a8903f) (w 0x196a39bc2010e6d 0x1554347465b84ee 0x52608581489047 0x3b218dc4310635)) (q (w 0x2f4409482589b6 0x114c33b83e69027 0x209e36f86808cef 0x13aa414c67b01dd) (w 0x17dc35a482b8872 0x4441c446b58ada 0x1a063108680905b 0x10d2417c1fb04ad)))) (q (q (q (w 0x29c33f44358866 0x1a06340865e8cff 0x1ee2418c3d506e5 0xddc3e747b986ee) (w 0x1e961a987a48f9f 0x19c210cc17b0431 0x53c08348338776 0x53e0be85a4820f)) (q (w 0x101a2d2c1570b69 0x133c26d44078aea 0x15d634082a2899f 0x30c13284750969) (w 0x7fc0fd850284cb 0x193c162841088eb 0x17bc07644118bb6 0x13fa05bc355016e))) (q (q (w 0x17be3f98233031e 0xa9a2e6c5cd01d9 0x4d2327c2a3105e 0x16ea340c057015a) (w 0xa042ba47f39026 0x10bc329840e9027 0x11bc2e9849104ee 0x17dc2ed83b30822)) (q (w 0x96c1348500881f 0xd4c20f85388823 0xb0a2e9c3610a7a 0x3c1ff465385f6) (w 0xb142178414801f 0x176c2fb83650c36 0x8cc0e182a887ff 0xb342ea423384be))))) (q (q (q (q (w 0x1202060c0c10076 0x43c175425f83fe 0xef41a98360882b 0x12cc26c809e877b) (w 0x12e4066853c813f 0x3261aa80c88967 0x1366076867b0e8d 0x136c31685db0be5)) (q (w 0x17d22f9c0ed09ba 0x199e14580cf0cce 0xa72296c5df0a59 0x209214ec1b90376) (w 0x19f416f477b8ef6 0x8ec23984068cfb 0x9961328477096a 0x1362203c3cd0e99))) (q (q (w 0xf1c33344738186 0x9960618264896b 0x1ef2057c08d015d 0x14d431a460f8c1e) (w 0x132614580cf0992 0xc6e201846f0635 0x100e29e80c70965 0x124624881e5087d)) (q (w 0x1102259c2c70ba5 0x1e5c37284f903c6 0x26c04a84c08883 0x1a2c0c7800e89f3) (w 0x14d62ae878e801f 0x1dfa264c3c70991 0xd543cc45d384c2 0x12ce259836486ab)))) (q (q (q (w 0x50a044c089013d 0xf400a463584c2 0x63c15f809d00a6 0xf61ba836a802b) (w 0xdbc13b83ab092d 0x14ac3b340538486 0x1c9413186678b42 0x14e41c8809e8eff)) (q (w 0xe5c3ca478f8972 0x122e337848a8f2f 0x23c12881270225 0x9464068456824f) (w 0x1d4a22bc03505ad 0xc070466f879e 0x1134168840a8ea7 0x203606e80908f33))) (q (q (w 0x1a5a388c7110a45 0xe0c22046978596 0x176c2b684250f36 0x137426d830d0aca) (w 0xfdc2ea80f10cfa 0x1b0415943838596 0x1106111860e884b 0xb6a307c37907e5)) (q (w 0xe2c24642db85ea 0xc941b8479b86b6 0xc961bb80db0f72 0xfe615d83f90f35) (w 0xdca188c31109d5 0xc7416b479b85ae 0x17ac39586ae904b 0xf7a395c5f70862)))))) (q (q (q (q (q (w 0xf44307482f8772 0x1f243d9460f8952 0x1f2616383648f67 0x131626285070405) (w 0xd6a41ac0e106e5 0xf4436a4837874a 0xf2c1ce83ee9073 0x8040b582a89077)) (q (w 0x1d5e111875682d7 0x158241ec73d09d5 0x6343fd46c38d86 0x13aa3fdc6a104d6) (w 0xdec41b483f88aa 0x21061e58034906f 0x1d32305c1810c15 0x11bc1b1474d894a))) (q (q (w 0x132626485c686c7 0xfa225bc095096d 0x1ea19bc3370726 0x5dc421c0850646) (w 0x83610686c0908b 0x144230ac2630c29 0xd8c24246178c2e 0xec4198869286c7)) (q (w 0x66426780f0908f 0x11c436744cf8076 0x15a428f859d0456 0x15ae20e87450ad6) (w 0x13da39cc1590e71 0xec3794745850e 0xea41d082ea8de7 0xb4616886ba8743)))) (q (q (q (w 0x4b235dc3a31031 0x45a046c08d011e 0x16fc1f14117870a 0x206605488368b7f) (w 0x88c0b180990cbd 0x187c18b8492906f 0x25c01185f70f1e 0x1c7c1cc85230026)) (q (w 0x1a2415186150cbe 0x20dc23d82230b46 0x1c5a011c26704fa 0xe9c3a743178766) (w 0x7d403845a385ce 0x187e140863a83eb 0xb8231dc33308a5 0x64a38bc33f02aa))) (q (q (w 0x654395474f8422 0x191c1ef44098812 0x5cc2c5881c8c8f 0x1b2c10685908b17) (w 0x17362e683e8841b 0x7d2383c4570e0d 0xec25c41f5865a 0x194c1ad432d807e)) (q (w 0xc7618e85d88e57 0xc1a2ecc3bb0f11 0x8843db478980ca 0x124624884948f6f) (w 0x6be0d8874f035d 0x92216ac2d506e1 0x12ac3f5474f81ba 0x5cc08047eb8442))))) (q (q (q (q (w 0xebc275481d8156 0x5f41108084906f 0x18ce05486329093 0x1d8a3acc3bb0eb1) (w 0x5e41f6416d82da 0x212e19885768ec7 0x1c2314c6290f75 0x179433a47bb83e2)) (q (w 0x114c2c086758aca 0x29c2d1484d883a 0x12da2d1c175000a 0x5a417c44b78136) (w 0x2cc05c85ca85f3 0x2cc05c84b88b97 0xaa412f82a2909f 0xbc42754851865a))) (q (q (w 0xaa4151848d03b6 0x1d2a380c1c70e02 0xe343d5474b82f2 0x1eae3d483e307ce) (w 0x66e11c819b0475 0x7962e781e50c31 0x214e1ce83a305d5 0x19fa0a7c1bb029d)) (q (w 0x604307467f82e2 0x18ce1bd86328c1f 0x211a3c0c0d70f01 0x30c3bd4847858e) (w 0x1c5e02087168ef7 0x1c205fc0bf099d 0x1f6042807d03d6 0x127a0f5c4a5080d)))) (q (q (q (w 0x12a43af44078532 0x11f41bf8488899f 0x1ab431087668ebf 0x19c21483068c43) (w 0x1c06e879a80cf 0xc1e23d869e800f 0xd22fec26d0bf9 0xf3c1f6479b87a2)) (q (w 0x1c443c64345868a 0x115e22b836a8e23 0x197a3c6c17f1001 0x129c23448018446) (w 0xde406a863088d3 0x1c0e16387028c63 0x177c2ed86870471 0xb06160835a8d0f))) (q (q (w 0x99e0b482670f2d 0x18161da86050d51 0x19162ab846f0c89 0xd92302c2c50c09) (w 0xbc424246a9817a 0x1d8a178c39307be 0xca431f4797874a 0x18fe1e986b68653)) (q (w 0x20ea35bc3cd0c15 0x176c259483b86ea 0x32c04f48558aca 0x197c38f8013018a) (w 0x9ec11186158c2a 0x484008805490af 0x15c03f4011839a 0x4861eb86ec80ab))))))) (q (q (q (q (q (q (w 0xb020e6c2d50011 0x36416a46ed8746 0xeec145873285ab 0x2b405280088e67) (w 0x1c5638a875a90b3 0x216e0bd83a507dd 0x14663ad85190ba1 0x1f6a107c20f0561)) (q (w 0x94415447db8726 0x1b4604d86d084a3 0x127a42ec4710e49 0x11ec3bf485f879a) (w 0x218628687248eff 0x218e131816f0f29 0x8b2432c34907e9 0x98c23b846f10c2))) (q (q (w 0x217642e822c90c3 0x7320d3c291034d 0x17943d041cd8d7a 0x4b2148c41d0aca) (w 0x143432a4117822e 0x55e0ab8812825b 0x15fa0e8c1d10859 0x1d02216c58110aa)) (q (w 0xe84160450d8f92 0x14b441142c185d6 0x34416683648a5b 0xe3423e864681a3) (w 0x14b619d852c8c8f 0x1d4a3d0c27b0e3d 0x3640044753800a 0x113622687508f93)))) (q (q (q (w 0xdba0e4c1c907f5 0x3541b743fb8f92 0x54c32843fb87f6 0xa42328c3bb0516) (w 0x179420e867507f2 0xfe632687248523 0xbaa326c17910c9 0x5e4326839f0cde)) (q (w 0x19361a48762873f 0x1c0a337c4370edd 0xec61d882c70bba 0x7660ec81e30f65) (w 0xfc345867b0f25 0x138c33c41e38136 0xfe22eec5fd0a22 0x143c28f85690b42))) (q (q (w 0xcb2115c2630456 0x1d5a1fcc0f1012a 0x189c402456984f6 0x3c221cc2890872) (w 0x20a42fe4627865a 0x53426c46798132 0xdac19384568cf7 0x12ec2d785ea864f)) (q (w 0x1d5a1b5c75b0516 0x9b426c427d84fa 0x161a22bc14d0132 0xeec303458784ee) (w 0x1dc2303c43108f6 0x1ea110c1770442 0x1bf43f7470383ea 0xfc04d80ee8dfb))))) (q (q (q (q (w 0x1ec01688248e4b 0xca6194805d0d1a 0x8a346c75f0e01 0xcb4345470182a2) (w 0xba41ea87068d17 0x11f41c686648e0f 0xdec05586ec8ccb 0xc7618e860e8ddb)) (q (w 0x15a23a8c3790e0d 0x7a42124569819e 0x1096148852483d3 0x4522c3c0990b0d) (w 0x179437c4385870a 0x1d8e2e7875f8b4e 0x1cbe1cb872f0c71 0x217217cc46f05f1))) (q (q (w 0xcb23b8c62d0bca 0x20e405880e90116 0x7fc24087f30b7a 0x1aac26e8861053e) (w 0x2643b885250546 0x11ec2e3850902c6 0x168424683970b82 0x11c413085fd0a3e)) (q (w 0x171425286108117 0x149415182770116 0x17040b180990ee2 0x147c2d0848d072e) (w 0x171c13084710bfa 0x1fcc2de408b88f6 0x1846252849f07a2 0x18442e281ff1079)))) (q (q (q (w 0x137414f808b0b86 0x1aac0ed82770ade 0x2643b885250546 0x11fc23e846d02c6) (w 0x170423d85c70732 0x147c2d0848d072e 0x22e23882610bfa 0x76e2e381570b69)) (q (w 0xab624d82ad0945 0x3da2b7c3d50935 0x1ba437846118f5e 0x4d2355c1bb0b66) (w 0x45e0dd8271022e 0xf4430782fd0c15 0x88c130871e85fb 0x83e253820e8dd3))) (q (q (w 0x1722378c33d0e5d 0xd3c03e4237846e 0x15c2f682e905ce 0x5c40028003014e) (w 0x9b41cb84c680fb 0xd3e1dd872e814f 0x112a38fc13701d1 0xed42de444b894e)) (q (w 0x204425483f28e5f 0x176c1d9861a87e7 0xf2426b461b8bee 0xeec14243c18782) (w 0x1ece05886228f27 0x1ba2390c3a90e41 0x1ec2374c27b019e 0x1fb23d8c6ad0502)))))) (q (q (q (q (q (w 0x98c34647a38f46 0x95426c430d861a 0x1fb626485bc8d1b 0xbaa0f9c1f30b79) (w 0x1e342d947ef8796 0x544374478d8402 0x196632c86ee8dd3 0x22141c2830be9)) (q (w 0x1ec022c04b008a 0x212c41b45f583ee 0xf443a646ef8f56 0xf2403681448f57) (w 0x1bde37b849480db 0x10a3e4c0d50f91 0xe5c328404382fa 0x194623d85b90b6e))) (q (q (w 0x1baa204c56d0811 0xc8c03846eb84ee 0x6e410b814f010a 0x1232024c04902fa) (w 0x16e20a7c26d072e 0x2406c87610ef2 0x16cc37885c08373 0x171c01a83ab0b6e)) (q (w 0x6043f880430372 0x2406c80ff0296 0x185c11841b98f9e 0x106410e81ab0316) (w 0x9b41cb833d035e 0xeac2db85b30b82 0x6e411180350ec2 0x52c02187f105aa)))) (q (q (q (w 0x3f404980ff0302 0x1ccc2e3404381b2 0x6be1bc831c81b3 0x16d2009c0130111) (w 0xa72044c5b702c6 0x6e61ce837b0d6e 0x1eea10bc4a50ed1 0x2b4160402f805e)) (q (w 0xc761d3864c8583 0xbf2110c34b0441 0xa5410742fd86f2 0xc8e14a844a841f) (w 0x122106c1770419 0x98c3b840498006 0x7660ef81d8873b 0x6c20efc38d0dc1))) (q (q (w 0x93c13a43a7843a 0x19360c981b28897 0x90a344c2630d11 0x87415b46e18346) (w 0x87c0bc86e28de3 0x1c9427b46e380ae 0x8ba012c0250596 0x1da604d80ef001a)) (q (w 0x1dc610a820b037d 0x1eee2de82cb0d51 0x1fba0edc26303b5 0x68c36947ef879e) (w 0x16cc30686b28da7 0xeac05e85d48d67 0x10ce219863a8fe3 0x18ee2ca85db0f49))))) (q (q (q (q (w 0x9e04280270101 0xe6c10184210fc1 0x140c25e85510a0a 0x16f426485b88a07) (w 0x28c07d44c98952 0x1e76026879c8fc3 0x1f0c07f80d70011 0x1f8606987e08f87)) (q (w 0x1e743e180470011 0x2c412447e18fc2 0x221ffc1a307fe 0x5c3c080a18142) (w 0x1d8439d40178e5a 0x1d8606d872d8486 0x90a3c0c0470085 0x3fa06fc1a101be))) (q (q (w 0x1cd40504805809e 0x28606d80ff01f6 0x125207fc0a30011 0x48c23881370272) (w 0xa4c15b4137845a 0x43608680908273 0x105c086877108c9 0xb5622282d50012)) (q (w 0x1a52232c27b1001 0x179414886cf0126 0x12561a5807e88e3 0x35e06b81a10ef1) (w 0x14c1d581950e25 0x10c42b685f70c56 0xc39a804280a7 0x18ae00187808087)))) (q (q (q (w 0x1dca34ac7c50f85 0xb41b84713843e 0x105c0d840298052 0x12239ac1a3005b) (w 0x34c30e404980b2 0x1864202831080b3 0xfdc21d84930bfe 0x6341fe431188f6)) (q (w 0x109c28a83fd884e 0xd9c160440584d6 0xa4c10e82b08877 0x37e14980de8927) (w 0x83a28ac19d0489 0x67c223420f8b1e 0xf3c2af4447882e 0xc02587028abf))) (q (q (w 0xd44024870c8b1f 0xde430782fd07f6 0xd922ffc3d1035e 0xae2012c355004a) (w 0x217c17542b98302 0x1d44175460f889a 0xbaa0d7c2fd035e 0x93c13a81b90c7e)) (q (w 0x162c15c87830d76 0x6e610e837b0302 0x11a417f834305d5 0x11140f58417043a) (w 0x9d61bd876c849f 0x1f8217ec6bb05d5 0xbf21a1c37b0302 0xbf61ba86cd1076))))))))) (q (q (q (q (q (q (q (q (w 0x11e023804d0011 0x18762e584bf0c9d 0xb9231fc2c505b5 0xcc4417447588ea) (w 0x17c03782ea8d77 0x1be40480270106 0xb9c16b84151069 0xfc2e5408385d2)) (q (w 0x15c2cc42d783fe 0x124c28a86c08b33 0x10bc25145158526 0xcd619a85768d9b) (w 0x51c09f83af0215 0x51e10d880a827f 0xa5c02387710e69 0x68c124824501a6))) (q (q (w 0xebe0b982ae852f 0xbaa2bbc6cd08a5 0x1114253856f0f32 0x12a412785fe8adf) (w 0x82c0cf81b08bff 0xbfc2b7420b882e 0x8742538445082e 0x34406484f685ff)) (q (w 0xed433840c9850e 0x15be149878a89ef 0x1dd2182c25d0609 0x18fc29c467184f6) (w 0x18fe058884f06e6 0x1872103c041040d 0xcc1b9461d8166 0x5dc34c4033806e)))) (q (q (q (w 0x1ee109807a806f 0xc9a09cc4a70271 0x84e1ba87ab094a 0x2234cc4a910b5) (w 0x1f3c08086cd8156 0xddc0a585b1009e 0x1c0e3a781cc8b63 0x1c361ad8367048d)) (q (w 0x1c323b6c6bd048d 0x102a386c3a110b2 0xbec18182d506d2 0xea416080a906b6) (w 0xddc1eb83d505d6 0x104a16ac445082e 0x68c3e043038346 0x20ac1db866e86d3))) (q (q (w 0x147c11943778ede 0x1540c442338a56 0x1a0a02ac00300e2 0x89c112832d08ea) (w 0x9e423a42258a72 0x215a113c70b0d0a 0x1b143a143a984c6 0x16d41d485b9064a)) (q (w 0xb021d4c35d0f5a 0xdbc14d87c9105a 0x1bfc3aa8297088e 0xd742da87ad05aa) (w 0xf6414f815f0752 0x2ec3d0429b8b6e 0x5bc13185b90446 0xb561c583970536))))) (q (q (q (q (w 0x1540f681f10495 0x87c1a5804b00fe 0x1403285ed0312 0x19c29a852880ab) (w 0x5bc13b82990fce 0x96438284ea80cb 0x1584321852b0592 0xd2c1f385b30c1a)) (q (w 0x6fc0e08067065e 0x6740d08009021a 0xd5c02a80650496 0x3941ec829f06b2) (w 0xf5409083ab02de 0x1562e1836707ae 0x18fc032c3f90e15 0x1574007884b0a72))) (q (q (w 0x14a42b2864109be 0x98c3f385250a4e 0x3e0b7838d0726 0xcc416483b90f21) (w 0x18c0c884eb003a 0xbac41686290382 0xcc125401d8f12 0x1c00e86bd0012)) (q (w 0x128c224845d08be 0x9dc13f8279093e 0xd641ab83f7001e 0xb5402a85c302de) (w 0xe341cb85b70536 0x213a003c38b0726 0x14e403280b30d16 0x14a426f855d1096)))) (q (q (q (w 0x5bc13187e70a4e 0xb0435e872c801f 0x128a00ec70707ae 0x7438482c10892) (w 0x1c007870704ee 0x16dc1c6839305aa 0xe2c1cb85c70536 0x16e40d1840c800f)) (q (w 0x111420b800f04f6 0xe2c2e3829b000e 0x1f541cb838d0726 0x1f4433885b8800f) (w 0x1cdc2d9804f02e2 0x107414885250b02 0xd742da87ad0152 0x10ca00ec5c504c6))) (q (q (w 0x16141548475083a 0x9e42b0855b0a56 0xeac3ff82508067 0xcd41f386fb08ea) (w 0xce01985c280ab 0xf54125843b0d79 0xc2401981a3093e 0x158429582a908ea)) (q (w 0x9fc13c85b900aa 0x3c2e3827704f6 0x171419d82630286 0x1c258801d02de) (w 0xe5c1c9838d0b6e 0xf02003c3d9053e 0xa043bf871105ee 0x11ec13185b50b4a)))))) (q (q (q (q (q (w 0x17d200ec0070232 0x15c0de803380e2 0x194c00d810f08b6 0x5e41a28809065e) (w 0x16040b585b30f2e 0xd6c20e82910a4a 0x1e6c10988590b8a 0x98c00e85c707a2)) (q (w 0x170414f838b06ea 0x2200ec5b5000e 0x5e4421806f00ae 0xbaa032c04500ab) (w 0x2024032808500be 0x3ca022c04502f2 0xa8c15480ed05ae 0x1c4202fc52509ba))) (q (q (w 0x13c032c5b302b6 0xf2c16087c90c66 0x11ec1bc83ab079e 0x56c13e40678502) (w 0xd342dc80b10b66 0x19c1f687b90daa 0xbf425282630b8e 0x1c4a033c17506f2)) (q (w 0x11ec1408065009e 0xeac1e887ef0b8e 0x72032c26302ea 0xe2c00385c100ce) (w 0x5d41bc880480cf 0x17043f785a30f92 0x148a037c01d000e 0x2842dc82a70fca)))) (q (q (q (w 0x1bc2d9815b0402 0x1fbc2e385a30502 0x5d41bc83ab07a2 0x171400385c1003a) (w 0x36c00b406f80ce 0xa7c24784ae802f 0xe2c03783ef00ce 0x1c2e0837902ea)) (q (w 0x1c403d4067803a 0x19fc02b81bd04e6 0x1dac420811107f6 0x5d41f683451012) (w 0x1c6318804706f2 0x24c07c80b10ead 0x1c42d9815b08ca 0x171c318804704c6))) (q (q (w 0x5c2dc806704f6 0x741bc817500de 0x1c2e0829f0716 0xf440ab85c6803b) (w 0x16d404c82610756 0x2c438e40678b6e 0x9843b3836f0a4e 0x19c2da80990112)) (q (w 0x742db80070b82 0x197c36e82e480df 0xec0ed82810792 0x171c037c06f007e) (w 0x9841c883990426 0x16dc2da80990112 0x1c2e0801d00ce 0x19e00385c106ea))))) (q (q (q (q (w 0x9841c8839900dd 0x16dc2da80990112 0x17041ba848f003a 0xec27f406f800e) (w 0x7ec074851f001a 0x13742d0851303fe 0x22c1ce84870cd6 0x171c41c80b1083a)) (q (w 0x26403385c500de 0x1c2e085b50112 0x3600e85b704c2 0x1e3a033c17f1009) (w 0x51401084970632 0x46c29184ef0bee 0x15d42e98097013a 0x9841d581510502))) (q (q (w 0x16dc1cc800d01ca 0xd342d94021803a 0x8c0a5816707da 0xe2c01087b90b72) (w 0x1c2e0800d06f2 0x1d8a010c01d0b6e 0x171413083ab0502 0x16e40a5802280df)) (q (w 0x12bc03787b907de 0xa7c1c5848f0042 0x341bc801d0b6e 0x1c1a010c0070b82) (w 0x15ec1a382eb03d6 0x10943bb406f842e 0x16e4055815104f6 0x171441c87b90f92)))) (q (q (q (w 0x842e383d100de 0x16dc130800d06f2 0xe2c00385c1003a 0xb2416786d0800f) (w 0x18b408e822c801b 0x2ec145851706da 0x7604c82230eb6 0x6540d186b50b85)) (q (w 0x1f8c36f83768043 0x17940d186a1083a 0x20cc30485570b86 0x8342d981590682) (w 0x16ec1dd87150b72 0x16dc1c68393000e 0x12b42e2847b072e 0x1c624785c10b6a))) (q (q (w 0x1ee2d9860d0f0d 0x1ec394800d0d85 0xe9a006c5b30c1a 0x1b04042819d08c2) (w 0x83434080570096 0xc42042c21d02ee 0x11ec1fb8285080a 0x6b204bc5f70ada)) (q (w 0x105c0d187350032 0x1ca42aa80970b86 0x28610e80850b66 0x24059c1a10491) (w 0x1c542dc80a10d7a 0x63c16c40a18b82 0x176418782e50982 0x2e4279855d028a))))))) (q (q (q (q (q (q (w 0x173c37b85af0b5a 0x68c08182770b86 0x1d3c4068247032a 0x28404380a501ba) (w 0x11ec38a85b902b2 0x16ec1c583bb0b82 0x16dc1c68393000e 0x4ba043c5c1072e)) (q (w 0x1a0402b826f070e 0x286056800502ee 0x1c62da808700e1 0x13e40bb868d0d01) (w 0xb1433e803b0c1a 0x16d42dc875306e6 0x13842c28576810f 0x163c25140b982da))) (q (q (w 0x16cc0bb821b00ae 0x16d404382930172 0x14e442785c5083a 0x2c1d583b905ca) (w 0x16d40ac85c50676 0x80c039807a80af 0x12f427585050616 0x1f8c38d81dd038a)) (q (w 0x156c2b285e50b0a 0x15c33b83e70aae 0x16d400385bb02b2 0x1c42e3838d0726) (w 0x16dc2e2833b083a 0x15e1c585c1072e 0x1bba03dc2930ed9 0x1f8c38d845303ba)))) (q (q (q (w 0x17942c285610ff6 0x137427084e50c5a 0x42a05cc41d0676 0x13cc2f281410fc6) (w 0xdc2b0855700d2 0x13a418483b9066a 0x86c27c800105ca 0x16cc01c803b012a)) (q (w 0x2e40b680f101da 0x17142db841d03c6 0x2ec11185c102b2 0x1ec2dc838d0726) (w 0x1c42e380570b6a 0x1c2dd85c1072e 0x213c24980868003 0x1c3c172853904e2))) (q (q (w 0xe4c1d583db0772 0x16d40ac84a7071a 0xe2c2e083970b6e 0x16ec03885c70002) (w 0x4ca02bc00b000e 0x9c403184930106 0x129c17f870f0376 0x32001c003000a)) (q (w 0x1b0424985b90176 0x15c00180a10646 0x129c1c68393015a 0xe5c2db85b502b2) (w 0xbfc2e1838b0b82 0x16ec03885c70002 0xa1c2754003800e 0x13e426c85e104ba))))) (q (q (q (q (w 0x20c2002c0bb05ca 0x1edc35582eb005e 0x18340bb82210652 0xb2433e80390082) (w 0x2fc00283090662 0x124c2dc82230176 0x87425381c104e2 0x360ac82ff0b86)) (q (w 0x1427c826b09b1 0x1832002c0bb05ca 0x19f2017c0390442 0x2fc00282c90662) (w 0x1060ac82230176 0x1042dc86bd0a6d 0x343878121005e 0x16d41c683930006))) (q (q (w 0x170c2e083970b6e 0x1c42e3800105fe 0x1d22000c0070b76 0x2c436785a109ca) (w 0x9b423d85b50daa 0x17f2001c0010b6e 0x147c2fb8021104e 0x16e436785a10b2a)) (q (w 0x11ec1d5814d003a 0x16dc2da800304da 0x1f8c0db40038b8a 0x160428f85e50ff6) (w 0x10dc2a784530b12 0x3620e84d70736 0x209400d81a70d81 0x1c2401e8035015a)))) (q (q (q (w 0xf60bd837507da 0x1fec3f180730a05 0x17942c282ed06a2 0x146c00682d10c5a) (w 0x1d6c1bf85c30a2e 0x16e421c851906d6 0xfb4197841d007a 0x171423d83d90716)) (q (w 0x1c2dd817b0232 0x68c381400d86ea 0xdc416286590b86 0xb0428c85b90d7a) (w 0x341d583cf0796 0xc2e2847b06ea 0xe00085c70b6a 0xfac3a980af0e55))) (q (q (w 0xe2c1ba88390d7e 0x1c2dd84a907a2 0xdd41f7400d8002 0xf44254800d02f6) (w 0x1c2dd838b0006 0xa3415840038002 0x23c089812701c2 0xbac36a80350712)) (q (w 0xbf41f5855f068e 0x4255838b06ea 0xc00385bb043a 0xd60bd82fc801b) (w 0x16ec00084ab001a 0x113a006c003000e 0x121c20d846703de 0x9b423d80970b2a)))))) (q (q (q (q (q (w 0x874255801d0b72 0xd1c17683cf0756 0x16d42db814d0722 0x343f785c30b8e) (w 0x1c2dd80030002 0x68c2c182448083 0x15c00e85b880af 0x10420b846b0852)) (q (w 0x12ac2da85b7029a 0x171c00385bb043a 0x343f783470756 0x16e200ec0010006) (w 0xeac00e82190a32 0xc2da85c7001a 0x3600080070b76 0x3400ec3d10425))) (q (q (w 0x160a000c0030002 0x1f22001c6cb0422 0x408080fb009a 0x1eb40548173001b) (w 0xd742e083970b6e 0x1c2dd800101ca 0x18ac3ce80fe8083 0x6041bc800d06f2)) (q (w 0x1c2dd80010082 0x4053862e8003 0x2642e081650b8a 0x13aa003c5b50b6e) (w 0x161439e84350f46 0x11f423f84230ada 0x195c2aa855b08da 0xcec33085e70c92)))) (q (q (q (w 0x2c41628372801b 0x106039816d0d66 0xa1c11e81e1027d 0xc1419684e709fa) (w 0x13cc2f281cb01e2 0x155c04a84bb09ca 0xcec33085cd0ac2 0x171400080bb0446)) (q (w 0x16d40ac85b50232 0x1c3202bc5c1000e 0x127415d804107ae 0x51c27286410b66) (w 0x198412a85610ab2 0x171c14980df001a 0x17140ac85c30c0e 0x10742f4400d8002))) (q (q (w 0x17142e3847b0776 0x340ac80010da6 0x16d400380570b72 0x5942ee40078b82) (w 0x3611185b70132 0xcac1a5805b00fd 0x12c3fa80418242 0x83c0c282470d7a)) (q (w 0x171c25381390526 0x342dc821d0d3a 0x1c2da85b70b82 0x12e31b8746801b) (w 0x15e12e826b09f9 0xcf403c813d07c1 0x16e2d981590c1a 0x1edc25e8505040a))))) (q (q (q (q (w 0x9dc14384d30ac2 0x97413584e109ca 0x136407685e104aa 0x564228829f0002) (w 0x1c542e384a70176 0x70c02b864a80c7 0x1bd402d8287040a 0x18b42ef84d30ac2)) (q (w 0x137426d84e109ca 0x16e05d85b302da 0x1a60bb84a70de1 0x45c090808d06e5) (w 0x9c402e83290e42 0x16c0bb8069051e 0x2fc25b84b90a0e 0x18c049809b012a))) (q (q (w 0x874228829f0002 0xbfc2e181590446 0x17042da87150b8e 0x91a02dc00d000e) (w 0x139407580b10dd6 0x5641dd83e70ac2 0x1a6253851480c7 0x16cc306833d00c5)) (q (w 0x51a031c0690b8e 0x1a42e383bb0dd6 0x1c6412a806300e3 0x40ac80690b8e) (w 0x44035807680c7 0x5b442784d100ae 0x16cc0ac860d067a 0x135403880630136)))) (q (q (q (w 0x17a412a856109ca 0x56400087190eb2 0x1a42e3847b0776 0x1c006805b0b72) (w 0x1872003c5c10b6a 0x8cc079801f007e 0x14ac272816f0b9a 0x171419d85930ac2)) (q (w 0x3600085c10b76 0x9fc24082571041 0x1bcc25f84b90c9e 0x5bc006809b012a) (w 0x164c2b0852b09ca 0x42e085bb0b8a 0xfa2006c5b5000e 0x14a42b083e3061a))) (q (q (w 0x137427184e50bca 0x155c39187e68023 0x98c26380ed0a4a 0x7e000816f0022) (w 0x3c29c813b0c4d 0xf8c19b86bb03be 0x3c2007c16f0022 0x71c13f82070b96)) (q (w 0x14ac2f287e70552 0x25400785610aae 0x98c008801f0136 0x17042dd816f0002) (w 0x16d4003800d08a2 0x3609b8748800f 0x13b428f84e50132 0x12342ca85f70b42)))))))) (q (q (q (q (q (q (q (w 0x10742da814d04da 0x171a007c0010b8a 0x1d1c2dc800f0d7e 0x107424685a10a3e) (w 0x16d404c85c50002 0x3e00385b704da 0x16d4183875d0b41 0x170a008c0010b8a)) (q (w 0x1d94160874f039a 0xeac1e783cb0042 0xe941ba85c5007a 0x442dc401f8bee) (w 0x41838595003e 0x4600780070b8a 0x442e383d10d31 0x16ec007800706ea))) (q (q (w 0x4600e85c6801f 0x264136804b08f6 0x3c00380010b6e 0x1c25580350b6a) (w 0x3200ec5bb001e 0x13942da8099029a 0x17dc2d084ed0a3e 0x423d84890b2a)) (q (w 0x864006c5b704da 0x16ec007801d0b72 0x7d43f5401d800e 0x74c0ea80270102) (w 0x60c2c882b70b06 0x4200fc4ab069a 0x3e0078007003a 0x147c2f7803b0e3d)))) (q (q (q (w 0x19a42d081fb0246 0x1fe433584e30996 0x98420e86910116 0x42db80890132) (w 0x762e285b5001e 0x116c0de81290065 0xcbc00d84150ed6 0xc743cb885905d6)) (q (w 0xd1425783d10f36 0x5ac2d98179073e 0x16842ce852b0b0a 0xdd41d2841d0ff2) (w 0x42e2801d04c6 0x16d4007829f000e 0x1c00680108037 0x199c32a400d8036))) (q (q (w 0xdd41d2806f0b8e 0x98c2da80070002 0x1e00d800d001e 0x11c05582ad0201) (w 0xeac1b780d50f92 0x157422983e5085e 0x53c2ce859f0b0a 0x16c41a785c7083a)) (q (w 0x41ae87ad0c56 0xcec2db800701ca 0x362dd85c50b82 0x1eb2007c0530afd) (w 0x6e00380e506ba 0x31404e847f0b19 0x119432e819903b2 0x5a413d82370c46))))) (q (q (q (q (w 0x4300822304c2 0x762e185b702d2 0x16e406d80b30649 0x17140068007003a) (w 0x24c148401d8b82 0x6c2e484650a4a 0x342db826102d2 0x922006c5c10b8a)) (q (w 0xda42dc40218346 0x74003800d004f 0x1d8414585b8801b 0x16542fb85eb04ee) (w 0x6bc2e3847b0912 0x1c1bc80010b86 0xeac3ce83fa803b 0x16542fb83790ba2))) (q (q (w 0x17fc2e3847b0912 0xce003826d0002 0x7401983430b71 0x1c2dd826d0b8a) (w 0xce3eb85c4803b 0x98401ac7b31071 0xcc2e3801d0446 0x170c2db800d003a)) (q (w 0x10c400784588067 0x3c41c85c6801f 0xcfc00e82010b86 0xde406d80670b66) (w 0xcc2dc85c5000e 0x1a22007c5b7001a 0xce2dc800102a2 0x98401980350b8d)))) (q (q (q (w 0xda400e85b90446 0x16dc0068007001e 0x170439985b6801b 0x185c325400f8b72) (w 0x6ac2d9818b067a 0x1f241d580470082 0x1cec0d4832701aa 0x410e862b041e)) (q (w 0x1eb42dd84a70b72 0x34136835d01ca 0x3c2e3800702a6 0x362007c5b70b82) (w 0x16ec00685b705fe 0x3e2dc800f0b82 0xd743d680430649 0x3c1b4800701ca))) (q (q (w 0x112a007c5bb000e 0x87415b82b9053a 0xbf200ec4ab0302 0x16ec00781810956) (w 0x1632007c00d000e 0x149404e847f0396 0x197406580c5032e 0x188c11b85c908ca)) (q (w 0x88c130800104f6 0xce00785b702d2 0x342db87010021 0x170c01985c1001e) (w 0x3c31a85b68023 0x85403084948067 0x36c3e88537030e 0xc401985c70242)))))) (q (q (q (q (q (w 0xc943dc83710052 0x34072835d0f5a 0x16e406d800f053e 0xa62e080070022) (w 0x441c861f0b8d 0x16cc0b3800701b6 0x16dc007826100ce 0xde400885b901b6)) (q (w 0x1032008c0070052 0x11141308237032a 0x17040b480230b8e 0xa4007800d0b6e) (w 0x340038417004e 0x1c042db40238052 0x1c1b485b9001e 0x8c00887ab0b8e))) (q (q (w 0x11c40e400d801a 0x3e3ef80d50f92 0x342dd81730036 0x3941d44011800e) (w 0x57c0068119000e 0x340b9800e8037 0x129c2c5400f800e 0x170400d80108047)) (q (w 0x3e00785ba8037 0xde400b85b90fae 0x34003801b02ea 0x16ca013c5c30b8a) (w 0xb4c175815b063a 0x3c04987af08ca 0x5d41bc80170b72 0x152014c00d000e)))) (q (q (q (w 0xbac2d985230542 0x8e42d1815b0bbe 0x3e405887c90eae 0x11c131827b0052) (w 0x171c3a8863107a2 0x16e40078223004e 0x6c0ba8379002e 0x1fda013c00d000e)) (q (w 0x3e40498263025a 0x340ba83790002 0x13c37187c9000e 0x4344815b0b66) (w 0x5d400780170b72 0xa6006800706f2 0x19401482130b8d 0x6c1bc800f004e))) (q (q (w 0x171a007c007001a 0x9ec30a401b8052 0x464072826302be 0x17040088223001a) (w 0x3c00383690b72 0x32c00987f6804f 0x145c2d082390a3e 0x88c13d848d0456)) (q (w 0x5c2dc841d0522 0x39400080a904c6 0x340ba83790232 0x4400380270b8a) (w 0x3c3d5801a8003 0x1fb4000c0270002 0xb2c2188408800f 0x1f8c22a81c8801b))))) (q (q (q (q (w 0x158c2bf85ab0d9e 0xdfc1e185730b2a 0xc6c40a83f7001a 0x173a006c41d08f6) (w 0x12cc2a485ad0dbe 0xffc26d85630e4a 0x42de80bd078e 0x68c2e285c70b6a)) (q (w 0x18340b080ea801f 0x3c2e140118b66 0x171400385b9001a 0x1e00085bd0b8e) (w 0xbdc177881f05b5 0x26411285fc801b 0x1c92007c26302c6 0x13941e38741017a))) (q (q (w 0x165418a85db0b42 0x171c23d80070912 0x171400085bd0b6a 0x4c20f87be8027) (w 0x159c2ca85db0b6a 0x171c23d84890b36 0x42de85c5000e 0xc542c2883e8027)) (q (w 0x1a7c2ca859d0bee 0x171400385bd083a 0x97400085c708f6 0x131200bc01304d6) (w 0xaf42fd84550db2 0x16742fb86410b0a 0xce424285950b36 0x171400380170842)))) (q (q (q (w 0x9742da85c708f6 0x16f2009c01304d6 0x16d418380010c76 0x4c2e385c5000e) (w 0x4c13186da8027 0x42de85c7000e 0xcb4166867c800f 0x11cc172809509f2)) (q (w 0xcec1ee8847075a 0x12a424f40138186 0x16f400985c4802f 0x5c2e040138002) (w 0x16e43de82770026 0x4e1d580010b7a 0xeb200dc3c509ad 0x25400d83dd0c4e))) (q (q (w 0x18b427187470bfa 0x88c00985170a3a 0x42de85b90186 0x16cc30687c68027) (w 0x24c09a84e300ba 0x1ef422082710a3a 0x5ec013c277051e 0xe642e085b7002e)) (q (w 0xe2c1d580130726 0x42de85b90186 0x138c37e80248027 0x177c2ed87cd0b0a) (w 0x1104284850f0a22 0x19ca012c0c30e8e 0xa616680d10a5e 0xb9442380e70761))))))) (q (q (q (q (q (q (w 0xd6c15d802909f2 0xcec06180250126 0xe2c2e283d906fa 0x42de85b50b72) (w 0xc604c867a8053 0x42de85b90186 0x9437384f88067 0xb1c199855106ca)) (q (w 0x30c01984d70736 0x9600085bd0b72 0xa62da85c50052 0x147424385490e61) (w 0x9dc31287bd0b2a 0xe4c2e084a90c1e 0x4c01482ed05ee 0x30c2e185bb000e))) (q (q (w 0x42de85b50b72 0x116c0ee85028027 0x1614014c71708a6 0xbd413b87bd0a36) (w 0x30c2e2801b093e 0x1f4c19780010b7a 0x16ec2e084a902f6 0x16f41da83ab0b6e)) (q (w 0x42dc85b5000e 0x9b4241826b04ba 0x1da4286401b8026 0x147431684e30a92) (w 0x3043f440338a2e 0x8ec3de828702b2 0x30c11183930066 0x12f201ac26b04ba)))) (q (q (q (w 0xcc2a687bd050e 0xce06182230736 0x9dc312857f0051 0xbb417a82ef0c1e) (w 0xd42e084a90066 0x97413584830036 0x16e4061801304da 0x16ec00385c50b7a)) (q (w 0x4e2e185b50002 0x1a00dc0010e5d 0x170c00985bb0da6 0x170410485b68027) (w 0x16ec009838d0722 0x217c4044013800e 0x18340a5827707e2 0x26433c84d90882))) (q (q (w 0x42de80c30446 0x16f406180268067 0x5ec00b80278002 0x1cfa019c0330b6e) (w 0x4c2e0801b02b2 0x16f42da85b90186 0x161c2db40358002 0x16f442983a5089a)) (q (w 0x150c398403d8002 0x10606184c70096 0x166c2ed85670965 0x107424680438b2a) (w 0xcc1d580410136 0x171401a84a9007a 0x4c2e185bb000e 0x16f42da85b90186))))) (q (q (q (q (w 0x201c2de40338002 0x10ac0eb40358002 0x8bc1a4805d0316 0x145c0aa862d0b66) (w 0xa3c3de85e10422 0x30c111801704ee 0x133c00085bd0b72 0x138c3e3403d874a)) (q (w 0x17428e85b30c1a 0x183c13b828f0f7a 0xf404981350602 0x12a41d2817b099e) (w 0x16ec00383ab006a 0x16f42da85b90186 0x9b42db82550002 0x1f3439280c8806b))) (q (q (w 0x155427285db0c4a 0x12020c0c30ac2 0x3043f88353058e 0x16cc30681550be2) (w 0x42de85b90186 0x112025c81105da 0x12c39080a50436 0x1c2da83cd1022)) (q (w 0x206c1b6404582f6 0x183c13b828f00ba 0x4c409a81030602 0x11401e84cf0126) (w 0x170425483a502f6 0x171401a80410d36 0x4c2e185bb000e 0x16d42dc80c30446)))) (q (q (q (w 0x16dc12a80010b7a 0x170a009c03304da 0x16ec00980070da6 0xce2a483628027) (w 0x5ec01387ff0019 0x30c01885b709ae 0x170425480010b7a 0x14c4014400d8716)) (q (w 0x135c17a82ef05b6 0x9b412e826b0906 0x16ec1bf83c5001a 0x42de80c30596) (w 0x4c2dc801b0756 0x362da85c5000e 0x165418286fb0919 0x9c250842f0d5e))) (q (q (w 0xc42db83a502f6 0x65c06183bf078a 0x42de82cb04ca 0x6c2e084a90756) (w 0x16d42e280130b72 0x9e00685bb000e 0xc7c15a821b06a1 0x14742ca80328053)) (q (w 0xa413b87bd0d0e 0xf1429f86fb05da 0x14040bd87d3077e 0x9b412e826b0b6e) (w 0x12a4006802704aa 0x1c1d5801b0b82 0x9940cb80c30b76 0x16d400085bd0596)))))) (q (q (q (q (w 0x362dc80130b8a 0x9e06181590d2d 0x121c16d83810049 0xad412a841d091a) (w 0x5dc01385c10952 0x1acc13b85b70436 0x179429987bd0bfa 0x150c2a384bb0a3e)) (q (w 0x1c00681f30a96 0x30c11182cb0b76 0x16d42dc80010b7a 0x1ce2006c5c50026) (w 0x42de85c1017a 0x5a012c5c50b6a 0x4c01285bb0526 0x91200bc00d000e))) (q (q (w 0x151c2b986e5032a 0x16d400b83ab0f76 0xa4c00980010b7a 0x362dd8007001a) (w 0x17ca009c26d0be5 0x30442382e509f2 0xe341da80bd002f 0x17142f380010b7a)) (q (w 0x1714431816f04c6 0x3a012c5b5001a 0x131c1df83c505ee 0x17c2f9862d073a) (w 0xe72007c2630132 0x98c02f82270842 0xcb440785a0804f 0xa626b8539091a)))) (q (q (q (w 0x19d4170852510a1 0x10740148339057a 0xefc1e28027012a 0x98c2d2800f004a) (w 0x16f42da85c5001a 0x130c35440278002 0xb941cd82c7091a 0x7ec15440318aa2)) (q (w 0x19d442685250886 0x10741718339057a 0x19ac12f86688067 0x1074019803108fa) (w 0x12fc27c84b90afa 0x17cc060809b012a 0x16f42d2800f004e 0x16d4003848f0b8a))) (q (q (w 0x3413180250002 0x42da85bd017a 0x136c23b87d8800f 0x98c14f87f30a16) (w 0x9e00085bd017a 0x19a2018c4cd0551 0x7ec24084fd08fe 0x19f4196803103fe)) (w 0x63 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,215),(1,9445602265483015618717),(2,27203708975708465518551046),(3,16107372646),(6,16107372608),(7,34155364430333669558919190),(8,10330825215568286760980),(9,28412966638543743739936788),(10,229250120687621),(11,1967626491485638699719105479647254),(13,794719),(14,76775681889588511843254425),(15,8892344059559316684945),(16,15503646870),(17,9408924951216752140441),(18,16107372641),(19,463906497894752276),(20,147017935071427124678996350769768060624914),(21,127558852092039),(22,1085494515601817736),(23,8892253987565023207433),(24,18777536138790695971023124177763876882),(27,4868332964280801698196205312524424),(33,14056927942607456354308),(35,10268852361),(36,869289846107152517),(44,1148524020133732499),(54,86442881931259165788028945),(62,594278926820155492881434476677),(66,72845898068469183912484997),(68,85772108046369),(79,1033125766064871882756),(89,12282151047),(90,51509674068472335329081600336944316420),(91,3468379716618840866835),(96,423386195876323335),(107,1148524020133732487),(113,117659959222405),(131,708130115032182807599855616017),(156,9408924951217222058144),(163,869299194304897169),(164,47525620721578902731620965680362438670),(205,93702598165046504173256710),(220,77380661380305077260435609),(232,9445818464106941120677),(241,27489938382853),(242,210015244501039),(244,77378373754333264321159318),(245,1148550411634614491),(249,1540348727217864726),(261,132506654728328),(268,1085491218207924381),(294,15385134030717192724506),(295,9445881516150925041857),(307,62128917061661),(314,9445746397715199697049),(321,170430141259831),(327,140200686117036),(328,1878119801802334268),(331,1148550411634270361),(338,4685864843627962171424),(348,9445746381770938777753),(376,14021110830164813267021),(380,436900846472011805),(385,9408924972660920205495),(394,1860056472676393039),(395,4685909894469454888992),(417,123708011634841),(426,1540282755445891091),(443,172882219708903692861479512153239513825312),(449,311994743623286148837083889672),(450,121508518396059),(464,14832746653),(471,7121298999746992775321),(478,1540300897656692758),(505,77077323008157661598851232),(510,23891558445),(511,15238051037011849756759),(513,1788117074863382532),(515,1153061707239055532),(519,1022608598670481767612419940439),(520,222105442828317),(521,9408924972660920205478),(534,13614206084838427115524),(542,1589827299619561510),(555,30238516125718),(561,1540300898461999129),(564,77077913376038258994585776),(568,1878170383900614716),(572,1544801748974714930),(581,7707949547534311202693076124139580),(584,945896811412547764048678862926),(602,69824827408439),(603,216055712751622),(605,3547447),(612,1157548813655220406),(626,3547417),(629,3320765255823988736044),(630,3547421),(632,3514655),(633,3547423),(635,1585329197751656465),(637,222657145061452),(655,3547445),(656,100615582834820),(661,3547457),(662,508960090045816887),(665,3481929),(667,140200014872726),(668,217709342736460),(669,202317723344913),(670,14648255077280829849604),(672,15237582613719651172374),(674,3449175),(676,3514711),(681,170430141308983),(686,3514721),(690,3416421),(692,47833118335008),(693,62129319673892),(695,77380661164109204261380241),(696,118753497489429),(705,106115691372716),(706,3481969),(709,9445881489758954430617),(715,1715933586945458268),(716,53198639728292135961665617),(722,10201079841),(735,12987651859851130929184),(743,210015244501054),(746,28412966809682178847457288),(747,1540284404713701401),(749,3383639),(751,3383607),(752,2287643980713353723924),(753,210015244525623),(754,3416445),(763,3383679),(764,572007736049909820),(769,33854018585810625662386222),(770,7342241041083630362646),(773,77077323035185857238147225),(774,9663881225),(776,5903665252851260653702),(777,29319919527919614859722784),(780,210015244632158),(781,15237582622516415488022),(784,572004985794428953),(786,15237433991081979469849),(790,3416373),(796,208915732897821),(798,3137879),(801,3579091732649788833800),(802,194069976997948),(803,436900847009005628),(804,4501442453731889610784),(805,169328817659940),(806,1044931882117038212),(808,100066028150881),(813,9445602257235134111805),(817,633898146676441616215547707565),(818,436900847008841760),(822,3468379737511575207961),(835,15237402456538739040278),(839,1585320400987488321),(841,29319919505397767626555414),(842,972878135564640392),(843,34155954870293305093259286),(845,1585329197751713884),(846,8523620381),(847,208915397484636),(849,1585320401457348685),(850,34155954870293305429254226),(851,96718234826099057001496593),(854,210015244443713),(856,9445881489759759761553),(859,77077323026178108227592345),(860,66497856833787026402869393),(864,106115557081245),(867,972869339471618183),(868,210015244443703),(870,84122639941766),(871,208915397484604),(873,140203236270263),(875,436899197472735254),(877,572007736049934396),(880,127006345191574),(884,47833118335005),(886,123708816695429),(892,208915733028924),(906,69825498374169),(909,202317723467824),(914,153933305790469),(915,119859250946199),(917,990910679304274052),(920,1540298698834763798),(922,1085494516071661704),(927,29319919527919613383016470),(930,30829932937645752548638724),(931,169328817659924),(933,77077913344508114605678737),(934,1148550411634614494),(941,170432825581593),(943,210565000470588),(945,572019281391763516),(953,72845344589573134576918664),(956,1148524020133838998),(957,28412966742131483441569812),(958,193520556818449),(961,9445746381771072995481),(962,572019281996030039),(966,68010047035894848035495985),(968,5054844777042687868960),(969,210015244525627),(970,508960090381320224),(974,123708011389061),(975,227057674674231),(978,188022595969049),(979,1261055728781828104),(980,1585320401457225760),(984,572004985794428960),(986,3320765255821304053764),(989,1540348727217864729),(997,720662262310944904),(1001,9445746397715199426717),(1002,8523620417),(1005,38387490413872933992087596),(1006,12987079847173117673559),(1007,972865490979594390),(1016,8227639708527095914504),(1018,1153061707239137463),(1022,195719982514212),(1025,66497856775238581576958099),(1028,123709689569425),(1032,140202833862860),(1035,6161676444712762474561),(1036,123708212748441),(1049,1585336895406874641),(1058,62569032400989367489888392),(1059,436896997912608790),(1060,72845455346594921403482248),(1065,15101305038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2289411,get4 s2289411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2289411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x11f41a984790f49 0x8a419c83330052 0xfdc20e856b0062 0xb2c0078027012a) (w 0x42de80bd04c6 0x16d42e280070b4a 0x1d1a003c025001a 0x136c31686870cb6)) (q (w 0x1ed2006c0ef09ba 0x42408282f30662 0xe5c091812507c2 0x3ac01d803f04da) (w 0x16d40ac80bd0132 0x3e00085bd076a 0x2d4135818d0c95 0x3b43928197012a))) (q (q (w 0x2f411182830cda 0xb2c1da85b502b2 0xb72012c0010b7a 0xcf407583e10ae2) (w 0x121a014c5b30c1a 0x1e4c3ed826b084e 0x171c2df861908f6 0x942dc81770272)) (q (w 0x1c10e800f0b6e 0xed42da81590b76 0x16b401480010b7a 0x13b42f285330aaa) (w 0x152425d84e50a3e 0x152c2a185470bb6 0x2f42e182cb0f76 0x16f41da85b502b2)))) (q (q (q (w 0x3e00083d906fa 0x17843bd80b70e89 0x961da8159017a 0xf8416383930009) (w 0x15242ae85d70f4a 0x12dc27a819b0a3a 0x11a419781e3004a 0x88c38a80c10b8e)) (q (w 0x16d40ac80bd0b72 0x42de8401076a 0x1c20b85bb043a 0x18f42484005801e) (w 0x14e404d857d0a7a 0x155417880eb09f6 0x211c36b859509b6 0x171c01c847b081e))) (q (q (w 0x140d186d30e6a 0x1c228821d082e 0x16d40ac80bd0b76 0x16f40078401076a) (w 0x18341c140058002 0x1c1d284510e96 0x16dc16584b50b8e 0x42de80bd08ae)) (q (w 0x3e00285c10b6a 0x3c408802f0fe1 0xb2c25a85c7000e 0x16f405e84570b6e) (w 0x16ec00285c10002 0xa0c05a400f8b6a 0x159404d809507fa 0x65c00683f70976))))) (q (q (q (q (w 0x19b4017854b0a86 0x1f4c1d588110f76 0x12d42e382230956 0x115c2db817b0596) (w 0x16ec00085bd017a 0x3c0aa85b3069a 0x1c00285c10b6a 0x171c1d587f4801b)) (q (w 0x136c2ed846303e6 0x7c2db80990022 0x170c00685b90432 0x16d400085bd017a) (w 0x87400285c10956 0x522006c0070b76 0x15e421f81b503ce 0xd5424c840309ce))) (q (q (w 0x15242d787250f4a 0x147425d84db09e2 0xa2c3ad82c70c4a 0x11ec05e84b508ae) (w 0xac028400f878e 0x1cd400f81ad0032 0x171c00785b90346 0x34200824f082e)) (q (w 0x16d400085bd043a 0x170400384ab08a2 0x4a002c5bb000a 0x3605e8099029a) (w 0x98c36b87a9002d 0xed42eb85db0aaa 0x16f42e182cb017a 0x142e0816f0002)))) (q (q (q (w 0xe4c00b400f8b6a 0x16f42dc80c30e7e 0x14131816f0cca 0x104a008c5b50002) (w 0x5c0d183930c0a 0x1ec433280110b8e 0x105c13180bd076a 0x400385bd001e)) (q (w 0x16d400285c102de 0x171c3a685c2801f 0x22404c87b1004e 0x400385bd0b6e) (w 0x14131800f0b6a 0x11441c140118756 0x7ac33184128027 0x170c20b81a3088a))) (q (q (w 0x16e420382150026 0x1e9c26d85df0aa6 0x1ec42e384a5017a 0x16f400282630b6a) (w 0x4e00780070002 0x18341a681790fa5 0x1ec42e384a50026 0x42de80110b4a)) (q (w 0x98c00785b5000e 0x16e2008c3ab000a 0x170c2a984170606 0x136c16282cb0bbe) (w 0x1ec43d385d50b8e 0x1c2de85a5017a 0x1413185b50002 0x18842de40138022)))))) (q (q (q (q (q (w 0x16d400282630002 0x16f400685b6800b 0x362da80110002 0x5e43b988110fa5) (w 0x142e384a5001a 0xe4306834d043e 0x1c2da800f0026 0x1e29080f6800b)) (q (w 0x1be2006c1730ca1 0x18e2005c00b0086 0x1d8a007c3970b2e 0x42de83b30516) (w 0x148400181e88023 0x16dc00881730b72 0xecc256800b001e 0x42de8005091e))) (q (q (w 0x1932005c5c507b2 0x141d782710832 0xaac35c828e801f 0x4403e800e8023) (w 0x7dc03a858b0b66 0xe5c2db80a90e36 0xb7c1ef80390716 0x176c29985850aaa)) (q (w 0xb2c0f9814b0a8e 0x171c00285c30d2e 0x171419d83d90016 0x1222007c0010b7a) (w 0x15542f285db0e62 0x1b3a008c69b0aae 0x17942ed836108de 0x4e3be85570aaa)))) (q (q (q (w 0x64c0d540178b8a 0x51c3608271033e 0x5c2d940198436 0xe5c2db8019002f) (w 0x42de85c50022 0x4d402e80168033 0x6414a828f0d82 0x2a41c580f701c6)) (q (w 0x441cb85b702e6 0x42de85c50da6 0x4c2d94011800a 0x140078011009e) (w 0x171c00085bd0b8a 0x2e2dd801b0016 0x79418986a30c05 0x15740f98365077a))) (q (q (w 0x167c2ed85f70c36 0xecc1cb86390b2a 0x3e00085bd0b8e 0x105c22281d10365) (w 0xa3a008c4a7043a 0x1ac442482b703a6 0xcbc19e85b302fa 0x7cc2ed855507c2)) (q (w 0x129c10e80110b86 0x105c222848a8023 0x7cc1b085c308de 0x155c2aa85e50bb6) (w 0x13c2d9833d07c2 0x54c00784a70022 0x8742288005072e 0x3e00085bd076a))))) (q (q (q (q (w 0x16cc2dc80850a41 0x15542d6877d0bc6 0x22008c5db0a92 0x38c36081a51006) (w 0x105c39a820b0362 0x87400881f30b86 0x5cc05480f7076a 0x4ac42240098b7a)) (q (w 0x57413b85b3075e 0xe2c1d083170bf2 0x262de821d0012 0x180a008c21d0045) (w 0xb2c2fb861b03ca 0x211c34985550726 0x5743be86470c92 0x4e23d83b5067a))) (q (q (w 0x4c2d9804f0011 0x3c2db80110b8e 0x114400280010b7a 0x1f2a004c5bb0016) (w 0x1914352400b808e 0x2a007c33b07be 0x171c2db805902e6 0x140078785072e)) (q (w 0x1d8a005c0010b7a 0x1b4c37085c704ee 0x2e2e2800b0b86 0x16cc19e815d0c85) (w 0x2a407b8039009e 0x2c434e85b702e6 0x170c1658005076a 0xf82007c0010b7a)))) (q (q (q (w 0x16cc1cb833d087a 0x15bc2db814b032a 0x129c00881390ef2 0x142e1800f0b8e) (w 0x33c2dc83b50162 0x8410e80010b7a 0xed406785b90016 0x2c42dd80010b7a)) (q (w 0x5cc30840098012 0x13ec18a85548017 0x10441ca838f07ce 0x3e19d83b3023e) (w 0xe541c7828906ed 0x96c134800f023e 0xda007c33b0766 0x6fc39381f105d2))) (q (q (w 0x51c02e80f704a6 0x4e0b9804f0436 0x15042d985551065 0x4c41458013019e) (w 0x16dc0b980a9026a 0x16ec002838b001e 0xecc1ec800904aa 0x171c00085bd0b8a)) (q (w 0x1f743cf8554801f 0x42de85c5001e 0x13c016400f8b8e 0x7cc2d981950b86) (w 0x1574067877d047e 0x16a42d684bb0a8a 0xabc13b85cf0b5e 0x88c007821d001a))))))) (q (q (q (q (q (q (w 0x9542dd8005046a 0x16f42e383b30012 0xc159400d8002 0x52c08f85b7095a) (w 0xffc2aa87dd07ce 0x171419d87850b86 0x171c1d983d904aa 0x12400340038b7a)) (q (w 0x1df405485b3009e 0x160c2e785ad0aba 0x16dc0b983af04ee 0x16e4001821d04da) (w 0x9542dd8005001a 0x16f42e383b30012 0x1ac0a040038002 0x211c2b084eb09e6))) (q (q (w 0x4c2d9815d09ee 0x2a409881350206 0xf641c5838d0726 0x361da85c502e6) (w 0x176c1b0846f0d3d 0x1a6c2ab85550bca 0x16ec2dc80cf001a 0x16dc135825d04aa)) (q (w 0xed4002800904da 0x3600085bd0b8a 0x16cc058815d0d2d 0x11c0a3800b0b86) (w 0x16414980d70da6 0x16ec00283b5001a 0x9b42db800304aa 0x42de85c50012)))) (q (q (q (w 0xc13685b70022 0xe00485bb000a 0xa004c0a30d99 0x1712005c5c70faa) (w 0x184a006c00304ce 0xb2c0b4839705f2 0x1400682970b86 0x1ba42dc83b50016)) (q (w 0x3600085bd0006 0x16f4001852d0b71 0x1a007c5c50002 0x2a40b8804f00fa) (w 0x14ec3ca85b30716 0x57c347855b0b0a 0xc002800f04c6 0x16dc1ec80010b7a))) (q (q (w 0x1e2e2833b001a 0xc00085690b79 0x3e001815f0b72 0x1ff2008c8170355) (w 0x62c118809f057e 0x42009c00501ca 0x85423b80130f22 0x15942ed853706be)) (q (w 0x2c406380cd0a3e 0x1a4c2b085570aaa 0xc131833d0efa 0x1c14b85c30596) (w 0x3c00683b50016 0x4600085bd000a 0x2c429085990d25 0x5c4027821f01ee))))) (q (q (q (q (w 0xb2c1da80110b66 0x16f400582970b86 0x2a400780070002 0x57c002800d0b6e) (w 0x1d7c36440038006 0x1e00085bd0b8e 0x2402386c70355 0xc8424d400b8146)) (q (w 0x182c13a8853001b 0x1324003837b0756 0x170413680050002 0x3e2dc85bb0006) (w 0xae400581cf051d 0x2e1bd81810f06 0x116c2c080150859 0xd6c00581f7083a))) (q (q (w 0x204440482fb0b66 0xfd41f786b7065e 0x17140c080010b7a 0xc2e0837b0b76) (w 0x341f9400b800a 0x2c42983a307a6 0x6042648007001e 0xdec2dd826d0b8a)) (q (w 0x1400180cf0b82 0x16dc00085bd0b72 0x1cac26483f4800f 0xdec1d2879d0152) (w 0x2e2e085bb0302 0x140018001000e 0x1704002801d000f 0x12ac0dc85bb0006)))) (q (q (q (w 0xc2e08005000e 0x14000800b0b76 0xbec40840078006 0x11c2005c3ef07ea) (w 0x154c28b862d04c6 0x17142dc85bd06f6 0xc2e08001000e 0x1ba42de400d800a)) (q (w 0x3e2dc80070002 0x1ab42e384a50015 0x20642a984bb0b5e 0x3c2db8175074a) (w 0x1400085bd06f6 0x1c2dc80030b82 0x6841214007801a 0x1a9c00480f504ee))) (q (q (w 0x16242c0852b0522 0x1a540bf85b30a76 0x544130837b0b8a 0x141a185bb0b6e) (w 0x2e00185c1000e 0x4541ad82e70585 0x171c29b81bb070a 0x34c3c68091054a)) (q (w 0x2c023804d0146 0x16f42db826102a2 0x16ec1bd85c50002 0xc2e080070686) (w 0x34c023400b800a 0x2c0ba87df0d2a 0x1c00185c106f6 0xd0c002400b800a)))))) (q (q (q (w 0x3600380030b82 0xdec07e80b30011 0x1400185c1000e 0x7f427981068013) (w 0x1b6c15285af0732 0x3e14086ad078e 0x6440d58241093d 0x12944088407042a)) (q (w 0x1484376800f0b8e 0x16dc13080090162 0x52c0bf81750b66 0x2c00085bd0d2a) (w 0x1c1bd800d0b76 0x2600280030b82 0x13cc036824d09d5 0xe441cc81f903fa))) (q (q (w 0x11ec15285af0b4e 0x56c14086ad0db6 0x1cac1f5400f84c6 0x6ec08a8385079a) (w 0x3c2e384a50a6e 0x3ec08181750b6e 0x28c06985b30122 0x24023804d009e)) (w 0x170400085bd06f6 0x2c00280070006 0xd0b76 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h52 h58 h59 h60 h62 h64 h79 h92 h106 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u84 := (R (R (R Z4031 u20 20) u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u50 := (R (R (R Z4145 u60 60) u114 114) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2289411 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1202,Z2594,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z403,(R u15 Z1563 15),(R u57 Z3118 57),Z403⟩,⟨(R Z617 u92 92),(R u101 Z1935 101),Z3524,(R Z617 u92 92)⟩,⟨Z822,(R u37 Z2284 37),Z3827,Z822⟩⟩,⟨⟨(R u1 Z99 1),Z1228,(R u62 Z2767 62),(R u1 Z99 1)⟩,⟨Z486,(R (R Z1628 u28 28) u64 64),(R Z3261 u125 125),Z486⟩,⟨Z688,(R u101 Z1987 101),Z3591,Z688⟩,⟨(R u84 Z970 84),(R u106 Z2362 106),Z3879,(R u84 Z970 84)⟩⟩,⟨⟨(R u36 Z159 36),Z1384,(R Z2830 u53 53),(R u36 Z159 36)⟩,⟨Z521,(R u106 Z1756 106),Z3327,Z521⟩,⟨(R u15 Z746 15),Z2031,Z3716,(R u15 Z746 15)⟩,⟨Z1076,(R u15 Z2398 15),(R (R Z4138 u60 60) u124 124),Z1076⟩⟩,⟨⟨Z289,(R u26 Z1512 26),Z2902,Z289⟩,⟨(R Z559 u79 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3436,(R Z559 u79 79)⟩,⟨Z788,(R (R Z2193 u44 44) u59 59),Z3764,Z788⟩,⟨(R u21 Z1141 21),(R Z2457 u44 44),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u84 Z1213 84),(R (R Z2619 u52 52) u59 59),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u1 Z408 1),Z1571,(R (R u62 (R Z3181 u58 58) 62) u64 64),(R u1 Z408 1)⟩,⟨(R u15 Z622 15),Z1958,Z3563,(R u15 Z622 15)⟩,⟨(R Z828 u79 79),(R (R Z2325 u105 105) u125 125),Z3832,(R Z828 u79 79)⟩⟩,⟨⟨(R u65 Z116 65),(R u26 Z1296 26),Z2795,(R u65 Z116 65)⟩,⟨(R u106 Z498 106),(R (R Z1632 u28 28) u64 64),Z3300,(R u106 Z498 106)⟩,⟨Z705,(R u101 Z1997 101),Z3618,Z705⟩,⟨(R Z988 u81 81),(R u106 Z2373 106),Z3883,(R Z988 u81 81)⟩⟩,⟨⟨Z178,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2840,Z178⟩,⟨Z528,(R u36 Z1771 36),Z3333,Z528⟩,⟨(R u15 Z750 15),Z2052,Z3722,(R u15 Z750 15)⟩,⟨(R u21 Z1081 21),(R u15 Z2402 15),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨Z300,(R u26 Z1517 26),Z2910,Z300⟩,⟨(R Z586 u28 28),(R u101 Z1895 101),Z3446,(R Z586 u28 28)⟩,⟨Z793,Z2214,Z3780,Z793⟩,⟨(R u85 Z1156 85),(R (R Z2461 u44 44) u64 64),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u84 Z1219 84),(R (R Z2644 u113 113) u123 123),(R u1 Z40 1)⟩,⟨(R (R Z455 u89 89) u105 105),Z1584,(R (R Z3232 u59 59) u64 64),(R (R Z455 u89 89) u105 105)⟩,⟨Z654,(R u37 Z1969 37),Z3569,Z654⟩,⟨(R u84 Z921 84),(R u62 Z2339 62),Z3866,(R u84 Z921 84)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u26 Z1313 26) u58 58),Z2811,(R u65 Z127 65)⟩,⟨Z512,(R Z1654 u92 92),(R (R Z3316 u124 124) u126 126),Z512⟩,⟨Z720,(R u36 Z2016 36),Z3654,Z720⟩,⟨(R (R u84 Z1040 84) u92 92),Z2387,Z3896,(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1481 85),Z2859,(R Z189 u100 100)⟩,⟨Z532,Z1808,Z3375,Z532⟩,⟨(R u15 Z780 15),(R Z2060 u100 100),Z3749,(R u15 Z780 15)⟩,⟨(R u85 Z1109 85),Z2414,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1540,(R u57 Z2925 57),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1908 37),Z3465,(R (R Z590 u28 28) u44 44)⟩,⟨Z814,(R (R Z2220 u105 105) u123 123),Z3787,Z814⟩,⟨(R u85 Z1169 85),Z2485,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1223,(R (R (R Z2694 u100 100) u114 114) u124 124),(R u65 Z64 65)⟩,⟨(R u26 Z471 26),Z1597,(R Z3237 u59 59),(R u26 Z471 26)⟩,⟨Z671,(R u37 Z1974 37),Z3575,Z671⟩,⟨Z956,(R u62 Z2349 62),Z3875,Z956⟩⟩,⟨⟨Z141,(R (R Z1364 u28 28) u59 59),Z2815,Z141⟩,⟨(R u15 Z517 15),(R Z1658 u92 92),Z3321,(R u15 Z517 15)⟩,⟨(R u15 Z737 15),(R u36 Z2023 36),Z3665,(R u15 Z737 15)⟩,⟨(R u85 Z1060 85),(R u15 Z2391 15),(R (R Z4062 u60 60) u124 124),(R u85 Z1060 85)⟩⟩,⟨⟨Z285,(R u62 Z1504 62),(R (R Z2884 u52 52) u64 64),Z285⟩,⟨Z547,(R u36 Z1819 36),Z3412,Z547⟩,⟨(R u15 Z784 15),(R u122 (R u106 Z2159 106) 122),Z3760,(R u15 Z784 15)⟩,⟨(R u21 Z1130 21),Z2435,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z378,(R u15 Z1556 15),(R (R (R u57 Z2929 57) u58 58) u59 59),Z378⟩,⟨Z613,(R u37 Z1915 37),Z3517,Z613⟩,⟨Z818,Z2256,Z3821,Z818⟩,⟨Z1190,(R u50 Z2560 50),Z1190,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1203 u20 20),(R (R Z2615 u52 52) u59 59),(R u65 Z19 65)⟩,⟨Z404,(R u15 Z1565 15),(R u62 Z3178 62),Z404⟩,⟨Z618,(R u101 Z1937 101),Z3525,Z618⟩,⟨Z823,(R u37 Z2287 37),Z3828,Z823⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u26 Z1239 26) 57),(R u62 Z2768 62),(R u1 Z102 1)⟩,⟨(R u106 Z489 106),(R (R Z1629 u28 28) u64 64),(R (R Z3263 u123 123) u125 125),(R u106 Z489 106)⟩,⟨Z694,(R u101 Z1988 101),Z3614,Z694⟩,⟨(R u84 Z971 84),(R u106 Z2366 106),Z3880,(R u84 Z971 84)⟩⟩,⟨⟨Z172,(R (R Z1388 u89 89) u92 92),(R Z2832 u53 53),Z172⟩,⟨Z522,(R (R (R Z1761 u97 97) u100 100) u114 114),Z3328,Z522⟩,⟨(R u15 Z747 15),Z2045,Z3718,(R u15 Z747 15)⟩,⟨(R u21 Z1077 21),Z2399,(R (R Z4151 u60 60) u124 124),(R u21 Z1077 21)⟩⟩,⟨⟨Z290,(R u62 (R u26 Z1513 26) 62),Z2907,Z290⟩,⟨(R Z564 u79 79),(R u37 Z1873 37),Z3437,(R Z564 u79 79)⟩,⟨Z789,(R (R Z2194 u44 44) u59 59),Z3775,Z789⟩,⟨(R u21 Z1142 21),(R (R Z2458 u44 44) u64 64),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1215 84),(R (R Z2641 u113 113) u123 123),Z35⟩,⟨Z429,(R u15 Z1572 15),(R u62 (R Z3183 u58 58) 62),Z429⟩,⟨(R Z643 u5 5),(R u37 Z1959 37),Z3564,(R Z643 u5 5)⟩,⟨Z883,Z2329,Z3835,Z883⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u26 Z1310 26) u28 28) u58 58),(R (R (R Z2800 u114 114) u117 117) u126 126),(R u65 Z117 65)⟩,⟨(R u106 Z500 106),Z1636,Z3310,(R u106 Z500 106)⟩,⟨Z717,(R u101 Z1999 101),Z3619,Z717⟩,⟨(R (R u84 Z1036 84) u92 92),Z2382,Z3884,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1393 u89 89) u123 123),Z2841,(R u84 Z179 84)⟩,⟨(R u15 Z529 15),(R u36 Z1773 36),Z3337,(R u15 Z529 15)⟩,⟨Z777,Z2053,Z3724,Z777⟩,⟨(R u21 Z1083 21),Z2409,(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u15 Z308 15),(R u62 (R u26 Z1518 26) 62),Z2911,(R u15 Z308 15)⟩,⟨(R Z587 u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3456,(R Z587 u44 44)⟩,⟨Z794,(R (R Z2217 u105 105) u123 123),Z3783,Z794⟩,⟨(R u85 Z1158 85),Z2482,(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u84 Z1220 84),(R Z2645 u123 123),(R u1 Z43 1)⟩,⟨Z459,Z1586,(R (R Z3233 u59 59) u64 64),Z459⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1970 37),Z3570,(R (R Z665 u69 69) u79 79)⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u62 Z2343 62),Z3868,(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u26 Z1314 26) u28 28) u58 58),Z2812,(R u65 Z128 65)⟩,⟨(R u15 Z513 15),(R Z1655 u92 92),Z3317,(R u15 Z513 15)⟩,⟨Z722,(R u36 Z2017 36),Z3656,Z722⟩,⟨(R (R u84 Z1041 84) u92 92),Z2388,(R (R Z3915 u60 60) u124 124),(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨Z258,(R u85 Z1487 85),(R (R Z2880 u52 52) u64 64),Z258⟩,⟨Z541,Z1809,Z3395,Z541⟩,⟨(R u15 Z781 15),(R u57 Z2076 57),Z3756,(R u15 Z781 15)⟩,⟨(R u85 Z1110 85),Z2416,(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z353,(R (R Z1548 u90 90) u126 126),(R u57 Z2926 57),Z353⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1909 37),Z3467,(R (R Z591 u28 28) u44 44)⟩,⟨Z815,(R (R Z2222 u105 105) u123 123),Z3789,Z815⟩,⟨(R u85 Z1170 85),Z2486,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u84 Z1225 84),Z2753,(R u65 Z68 65)⟩,⟨(R u26 Z473 26),(R Z1600 u79 79),(R (R Z3258 u123 123) u125 125),(R u26 Z473 26)⟩,⟨Z678,Z1983,Z3577,Z678⟩,⟨(R (R Z959 u17 17) u20 20),(R Z2351 u42 42),Z3876,(R (R Z959 u17 17) u20 20)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1365 u28 28) u59 59),Z2823,(R u36 Z150 36)⟩,⟨(R u15 Z518 15),Z1712,Z3322,(R u15 Z518 15)⟩,⟨(R u15 Z743 15),(R u36 Z2028 36),Z3668,(R u15 Z743 15)⟩,⟨(R u85 Z1062 85),(R u15 Z2392 15),(R (R Z4076 u60 60) u124 124),(R u85 Z1062 85)⟩⟩,⟨⟨Z286,(R u26 Z1506 26),(R (R Z2885 u52 52) u64 64),Z286⟩,⟨Z548,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3432,Z548⟩,⟨(R u15 Z785 15),(R u106 (R Z2165 u105 105) 106),Z3761,(R u15 Z785 15)⟩,⟨(R u21 Z1131 21),Z2437,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z400,(R u15 Z1559 15),(R u62 (R u57 Z3106 57) 62),Z400⟩,⟨(R Z614 u92 92),(R u101 Z1932 101),Z3519,(R Z614 u92 92)⟩,⟨Z819,(R u106 Z2262 106),Z3823,Z819⟩,⟨Z1191,(R (R (R u50 Z2562 50) u52 52) u58 58),Z1191,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1204 u20 20),(R (R Z2616 u52 52) u59 59),(R u65 Z21 65)⟩,⟨Z405,(R u15 Z1569 15),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z405⟩,⟨(R u15 Z619 15),(R u101 Z1938 101),Z3545,(R u15 Z619 15)⟩,⟨(R Z825 u79 79),(R u101 Z2311 101),Z3829,(R Z825 u79 79)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u26 Z1242 26) 57),(R u62 (R u50 Z2770 50) 62),(R u1 Z104 1)⟩,⟨(R u106 Z492 106),(R Z1630 u64 64),Z3298,(R u106 Z492 106)⟩,⟨Z697,(R u101 Z1995 101),Z3615,Z697⟩,⟨(R u84 Z972 84),(R u106 Z2368 106),Z3881,(R u84 Z972 84)⟩⟩,⟨⟨(R u84 Z173 84),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2837,(R u84 Z173 84)⟩,⟨(R u15 Z524 15),Z1765,Z3330,(R u15 Z524 15)⟩,⟨(R u15 Z748 15),Z2046,Z3719,(R u15 Z748 15)⟩,⟨(R u21 Z1078 21),(R u15 Z2400 15),(R (R Z4162 u60 60) u124 124),(R u21 Z1078 21)⟩⟩,⟨⟨Z291,(R u62 Z1515 62),Z2908,Z291⟩,⟨Z565,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3439,Z565⟩,⟨Z790,(R (R Z2195 u44 44) u59 59),Z3776,Z790⟩,⟨(R u21 Z1144 21),(R Z2459 u64 64),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1216,(R (R Z2642 u113 113) u123 123),(R u1 Z38 1)⟩,⟨(R u65 Z434 65),Z1580,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u65 Z434 65)⟩,⟨Z650,(R u37 Z1960 37),Z3566,Z650⟩,⟨(R u50 (R u26 Z901 26) 50),(R u62 Z2332 62),Z3854,(R u50 (R u26 Z901 26) 50)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u26 Z1311 26) u28 28) u58 58),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u65 Z118 65)⟩,⟨(R u106 Z503 106),Z1642,(R (R Z3311 u124 124) u126 126),(R u106 Z503 106)⟩,⟨Z718,(R u101 Z2000 101),Z3620,Z718⟩,⟨(R (R u84 Z1037 84) u92 92),Z2383,Z3885,(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨(R u84 Z181 84),Z1470,Z2849,(R u84 Z181 84)⟩,⟨(R u15 Z530 15),(R u36 Z1774 36),Z3339,(R u15 Z530 15)⟩,⟨(R u15 Z778 15),Z2057,Z3742,(R u15 Z778 15)⟩,⟨(R u21 Z1085 21),Z2411,(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u15 Z309 15),(R u62 (R u26 Z1519 26) 62),(R u57 Z2923 57),(R u15 Z309 15)⟩,⟨(R (R Z588 u28 28) u44 44),Z1905,Z3458,(R (R Z588 u28 28) u44 44)⟩,⟨Z795,(R Z2218 u105 105),Z3784,Z795⟩,⟨(R u85 Z1167 85),Z2483,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨Z61,(R u84 Z1221 84),(R (R Z2646 u113 113) u123 123),Z61⟩,⟨(R u26 Z462 26),Z1588,(R (R Z3234 u59 59) u64 64),(R u26 Z462 26)⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1971 37),Z3572,(R (R Z668 u69 69) u79 79)⟩,⟨Z936,Z2344,Z3873,Z936⟩⟩,⟨⟨(R u65 Z129 65),Z1341,Z2813,(R u65 Z129 65)⟩,⟨Z515,Z1656,Z3318,Z515⟩,⟨Z723,Z2019,Z3661,Z723⟩,⟨(R u21 Z1050 21),(R u15 Z2389 15),(R (R Z3937 u60 60) u124 124),(R u21 Z1050 21)⟩⟩,⟨⟨(R Z272 u5 5),Z1500,(R (R Z2881 u52 52) u64 64),(R Z272 u5 5)⟩,⟨Z542,Z1811,Z3399,Z542⟩,⟨(R u15 Z782 15),(R u57 Z2080 57),Z3758,(R u15 Z782 15)⟩,⟨(R u85 Z1111 85),Z2420,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z370,(R (R Z1551 u90 90) u126 126),(R u57 Z2927 57),Z370⟩,⟨Z592,(R u37 Z1910 37),Z3500,Z592⟩,⟨Z816,(R u106 Z2250 106),Z3792,Z816⟩,⟨(R u85 Z1171 85),Z2487,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨Z87,(R u84 Z1226 84),(R u62 (R u50 Z2764 50) 62),Z87⟩,⟨(R u26 Z476 26),(R Z1605 u79 79),(R (R Z3259 u123 123) u125 125),(R u26 Z476 26)⟩,⟨Z681,(R u101 Z1985 101),Z3578,Z681⟩,⟨(R u84 Z967 84),(R u106 Z2356 106),Z3877,(R u84 Z967 84)⟩⟩,⟨⟨(R u36 Z154 36),(R (R Z1366 u28 28) u59 59),Z2824,(R u36 Z154 36)⟩,⟨(R u15 Z519 15),(R u50 (R u36 Z1724 36) 50),Z3323,(R u15 Z519 15)⟩,⟨(R u15 Z744 15),(R u36 Z2029 36),Z3670,(R u15 Z744 15)⟩,⟨(R u85 Z1066 85),Z2394,(R (R Z4130 u60 60) u124 124),(R u85 Z1066 85)⟩⟩,⟨⟨Z287,(R u62 (R u26 Z1507 26) 62),Z2887,Z287⟩,⟨Z554,(R (R u36 Z1840 36) u44 44),Z3433,Z554⟩,⟨(R u15 Z786 15),Z2170,Z3762,(R u15 Z786 15)⟩,⟨(R u21 Z1133 21),Z2439,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z401,Z1560,(R u62 (R u57 Z3111 57) 62),Z401⟩,⟨(R Z615 u92 92),(R u101 Z1933 101),Z3521,(R Z615 u92 92)⟩,⟨Z820,(R (R Z2274 u100 100) u124 124),Z3824,Z820⟩,⟨Z1196,(R (R (R u50 Z2563 50) u52 52) u58 58),Z1196,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1205 u20 20),(R (R Z2618 u52 52) u59 59),(R u65 Z25 65)⟩,⟨Z406,(R u15 Z1570 15),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z406⟩,⟨(R u15 Z621 15),Z1957,Z3546,(R u15 Z621 15)⟩,⟨(R Z827 u79 79),(R u101 Z2317 101),Z3830,(R Z827 u79 79)⟩⟩,⟨⟨(R u65 Z115 65),(R u57 (R u26 Z1245 26) 57),(R u62 (R u50 Z2771 50) 62),(R u65 Z115 65)⟩,⟨Z496,(R (R Z1631 u28 28) u64 64),Z3299,Z496⟩,⟨Z700,(R u101 Z1996 101),Z3616,Z700⟩,⟨Z980,Z2370,Z3882,Z980⟩⟩,⟨⟨(R u84 Z175 84),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2839,(R u84 Z175 84)⟩,⟨(R u15 Z525 15),(R u36 Z1770 36),Z3331,(R u15 Z525 15)⟩,⟨(R u15 Z749 15),Z2051,Z3721,(R u15 Z749 15)⟩,⟨(R u21 Z1080 21),(R u15 Z2401 15),(R (R Z4166 u60 60) u124 124),(R u21 Z1080 21)⟩⟩,⟨⟨Z293,(R u62 Z1516 62),Z2909,Z293⟩,⟨Z576,(R u101 Z1891 101),Z3445,Z576⟩,⟨Z791,Z2203,Z3778,Z791⟩,⟨(R u21 Z1145 21),(R (R Z2460 u44 44) u64 64),(R u21 Z1145 21),(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1217,(R Z2643 u113 113),(R u1 Z39 1)⟩,⟨(R u65 Z443 65),Z1583,Z3211,(R u65 Z443 65)⟩,⟨Z651,(R u37 Z1962 37),Z3568,Z651⟩,⟨(R u50 (R u26 Z903 26) 50),Z2333,Z3861,(R u50 (R u26 Z903 26) 50)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2806,(R u65 Z125 65)⟩,⟨(R Z506 u90 90),(R Z1653 u92 92),(R (R Z3312 u124 124) u126 126),(R Z506 u90 90)⟩,⟨Z719,Z2011,Z3652,Z719⟩,⟨(R (R u84 Z1039 84) u92 92),(R u15 Z2386 15),Z3886,(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨(R u84 Z184 84),(R u85 Z1475 85),(R Z2858 u117 117),(R u84 Z184 84)⟩,⟨(R u15 Z531 15),(R u36 Z1775 36),Z3341,(R u15 Z531 15)⟩,⟨(R u15 Z779 15),(R Z2058 u100 100),Z3746,(R u15 Z779 15)⟩,⟨(R u85 Z1107 85),Z2413,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z333,Z1529,(R u57 Z2924 57),Z333⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1907 37),Z3460,(R (R Z589 u28 28) u44 44)⟩,⟨Z796,(R (R Z2219 u105 105) u123 123),Z3786,Z796⟩,⟨(R u85 Z1168 85),Z2484,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1222,(R u84 Z2680 84),(R u65 Z63 65)⟩,⟨(R u26 Z465 26),Z1592,(R (R Z3236 u59 59) u64 64),(R u26 Z465 26)⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1972 37),Z3574,(R (R Z670 u69 69) u79 79)⟩,⟨Z954,(R u62 Z2345 62),Z3874,Z954⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1363 u28 28) u59 59),Z2814,(R u65 Z130 65)⟩,⟨Z516,(R Z1657 u92 92),Z3319,Z516⟩,⟨(R u15 Z736 15),(R u36 Z2022 36),Z3663,(R u15 Z736 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2390,(R (R Z3958 u60 60) u124 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z284,(R u26 Z1501 26),(R Z2883 u64 64),Z284⟩,⟨Z546,(R (R Z1814 u97 97) u100 100),Z3401,Z546⟩,⟨(R u15 Z783 15),(R u122 (R u106 Z2157 106) 122),Z3759,(R u15 Z783 15)⟩,⟨Z1128,Z2425,Z1128,Z1128⟩⟩,⟨⟨Z375,Z1553,(R u57 Z2928 57),Z375⟩,⟨(R Z612 u92 92),(R u37 Z1913 37),Z3505,(R Z612 u92 92)⟩,⟨Z817,(R u106 Z2253 106),Z3820,Z817⟩,⟨Z1182,(R u57 (R u50 Z2490 50) 57),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u84 Z1227 84),(R u50 Z2765 50),(R u1 Z90 1)⟩,⟨(R Z481 u42 42),Z1606,(R (R Z3260 u123 123) u125 125),(R Z481 u42 42)⟩,⟨Z687,(R u101 Z1986 101),Z3579,Z687⟩,⟨(R u84 Z969 84),Z2359,Z3878,(R u84 Z969 84)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1367 u59 59),(R Z2829 u53 53),(R u36 Z156 36)⟩,⟨Z520,(R u50 (R u36 Z1728 36) 50),Z3325,Z520⟩,⟨(R u15 Z745 15),(R u36 Z2030 36),Z3680,(R u15 Z745 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u15 Z2395 15),Z4132,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z288,(R u26 Z1511 26),Z2893,Z288⟩,⟨Z558,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3434,Z558⟩,⟨(R u15 Z787 15),(R (R Z2191 u44 44) u59 59),Z3763,(R u15 Z787 15)⟩,⟨(R u21 Z1140 21),(R (R Z2456 u44 44) u64 64),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z402,(R u15 Z1561 15),(R u62 (R u57 Z3112 57) 62),Z402⟩,⟨(R Z616 u92 92),(R u101 Z1934 101),Z3522,(R Z616 u92 92)⟩,⟨Z821,(R u37 Z2278 37),Z3826,Z821⟩,⟨Z1197,(R (R (R u50 Z2565 50) u52 52) u58 58),Z1197,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
