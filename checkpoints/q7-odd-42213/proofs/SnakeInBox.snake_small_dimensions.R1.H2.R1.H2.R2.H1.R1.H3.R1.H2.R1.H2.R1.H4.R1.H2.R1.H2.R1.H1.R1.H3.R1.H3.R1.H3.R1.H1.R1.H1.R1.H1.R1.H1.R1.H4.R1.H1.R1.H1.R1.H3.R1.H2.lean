import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2721055 : Store4 := (node (node (node (node (node (lf 155655) (lf 9076653868811560468630) (lf 69826572574799) (lf 10201096216)) (node (lf 5704458259) (lf 1153027620231151792) (lf 16712130743) (lf 16912810108)) (node (lf 1351717) (lf 1712209) (lf 3416479) (lf 138552827412566)) (node (lf 12819226791) (lf 193520556703776) (lf 3424599) (lf 12819226791))) (node (node (lf 11074084997) (lf 68723839311901) (lf 62129856913489) (lf 12080021532)) (node (lf 47832447000599) (lf 15369674949) (lf 2072701) (lf 123157516910646)) (node (lf 10847144907794593103878) (lf 14295916691) (lf 3178789) (lf 139653412798566)) (node (lf 106114751783057) (lf 9003074083391570215076) (lf 3359079) (lf 106114751783057))) (node (node (lf 1188959098322862084) (lf 69823216705591) (lf 1007715) (lf 1376291)) (node (lf 10268893321) (lf 1613961) (lf 141304358887615) (lf 15772155968)) (node (lf 96768366002312) (lf 1843415) (lf 3375413) (lf 96768366002312)) (node (lf 12550840499) (lf 1108016365720617126) (lf 3449251) (lf 12550840499))) (node (node (lf 11745222791) (lf 17114325175) (lf 1859763) (lf 2031651)) (node (lf 53328528744465) (lf 5167947789) (lf 141304224751809) (lf 123159530176596)) (node (lf 11879686309) (lf 139103053717709) (lf 3211591) (lf 11879686309)) (node (lf 34638307680295) (lf 68727060930605) (lf 83572547584016) (lf 34638307680295)))) (node (node (node (lf 1335429) (lf 4228341811) (lf 140203907735783) (lf 123155503644696)) (node (lf 5704491033) (lf 565315) (lf 17249018101) (lf 13087703092)) (node (lf 125905692598437) (lf 53331750395921) (lf 3383707) (lf 15033262176)) (node (lf 8781505959783715618958) (lf 8634112179769926238370) (lf 3318163) (lf 8781505959783715618958))) (node (node (lf 4764803079) (lf 139100906021045) (lf 13577312605488242360368) (lf 1597468)) (node (lf 10268893331) (lf 56630687948871) (lf 208915598770236) (lf 15772074038)) (node (lf 100616656707719) (lf 1744981) (lf 3227943) (lf 16912449643)) (node (lf 132503030833321) (lf 61029808365639) (lf 3539303) (lf 132503030833321))) (node (node (lf 9731907717) (lf 140200686117051) (lf 811059) (lf 12214255651)) (node (lf 119859250946194) (lf 1695949) (lf 9445881521099197104318) (lf 139650862661696)) (node (lf 1433773) (lf 1843413) (lf 3424567) (lf 1433773)) (node (lf 12550824083) (lf 909419) (lf 3391869) (lf 12550824083))) (node (node (lf 82209907429036952849072136) (lf 35738356260897) (lf 16712114405) (lf 17046986878)) (node (lf 12953329817) (lf 15906611405) (lf 141303956119745) (lf 15772319828)) (node (lf 15906218149) (lf 69825498701915) (lf 3195211) (lf 15906218149)) (node (lf 1396149973036711974) (lf 132507057823949) (lf 116557896908816) (lf 1396149973036711974)))) (node (node (node (lf 1597575) (lf 1548349) (lf 140203907735727) (lf 15771828248)) (node (lf 5704491013) (lf 1728707) (lf 8389615675) (lf 125356405981236)) (node (lf 125906229502117) (lf 16174948557) (lf 3522833) (lf 138553498501216)) (node (lf 35737416605713) (lf 13134568226422340206660) (lf 3490145) (lf 35737416605713))) (node (node (lf 11208302727) (lf 864795044787683500) (lf 141303419363505) (lf 15301640220)) (node (lf 100615582834823) (lf 15503843527) (lf 9445872513900345000124) (lf 139650191573046)) (node (lf 127005875298439) (lf 1540282755446358086) (lf 3244331) (lf 16913465468)) (node (lf 132504104607913) (lf 13208337187768711561254) (lf 3408241) (lf 132504104607913))) (node (node (lf 10268844169) (lf 12953575599) (lf 2056437) (lf 14227767331)) (node (lf 999903581216882830) (lf 1794255) (lf 141304359002353) (lf 14362894422)) (node (lf 1925295) (lf 2040033) (lf 3350935) (lf 1925295)) (node (lf 1387141674136125476) (lf 1958123) (lf 3506557) (lf 1387141674136125476))) (node (node (lf 7674638256168252833928) (lf 11806208975238779502624) (lf 16980549845) (lf 1597608)) (node (lf 303139) (lf 6375989319) (lf 3187075) (lf 139652204838996)) (node (lf 4228259887) (lf 69825364451415) (lf 3178833) (lf 4228259887)) (node (lf 11437260579116744491030) (lf 132507057627309) (lf 16644177936) (lf 11437260579116744491030)))) (node (node (node (lf 73733) (lf 68723570860061) (lf 9372026984762365821102) (lf 139648178307096)) (node (lf 1237015) (lf 55531042021381) (lf 17114816731) (lf 139650057355316)) (node (lf 1368103) (lf 5839167571) (lf 3408153) (lf 16644866148)) (node (lf 11216124826914795126800) (lf 1099008066820260036) (lf 3391845) (lf 11216124826914795126800))) (node (node (lf 13356032135) (lf 69823350956091) (lf 1085498367919390896) (lf 16107044892)) (node (lf 7896026202252887867526) (lf 1630405) (lf 1720444884832075870) (lf 123158187999296)) (node (lf 97318121824421) (lf 14967038151) (lf 3211569) (lf 97318121824421)) (node (lf 3959873587) (lf 1108016365720846534) (lf 3391859) (lf 3959873587))) (node (node (lf 112161729912964) (lf 140200551866551) (lf 2023651) (lf 15033172003)) (node (lf 35736342732817) (lf 1053962173398220994) (lf 141304358969537) (lf 2031683)) (node (lf 3288703013) (lf 14967087323) (lf 3506497) (lf 3288703013)) (node (lf 134152566751396) (lf 68727060930661) (lf 3408255) (lf 134152566751396))) (node (node (lf 14161207443) (lf 141300197744817) (lf 16443416757) (lf 1376363)) (node (lf 1351843) (lf 14966972615) (lf 3293443) (lf 14362173526)) (node (lf 7449600047) (lf 1843297) (lf 3473749) (lf 7449600047)) (node (lf 1107989974220161190) (lf 9298240007368015970476) (lf 11275534360) (lf 1107989974220161190))))) (node (node (node (node (lf 9518817198302440767492) (lf 1531963) (lf 69826438291535) (lf 13087473688)) (node (lf 5704491027) (lf 1153027620231151776) (lf 17114783975) (lf 17047027838)) (node (lf 10773132750418740527108) (lf 62128917192783) (lf 3449251) (lf 139652339056726)) (node (lf 16040452263) (lf 1859683) (lf 3473751) (lf 16040452263))) (node (node (lf 13221798021) (lf 68723570745373) (lf 13577312605488510992464) (lf 12214255644)) (node (lf 47832446984211) (lf 15369543813) (lf 208915598884972) (lf 125356540198966)) (node (lf 100617059377319) (lf 14698602707) (lf 3227941) (lf 16108052592)) (node (lf 132504104607919) (lf 1099008066820014244) (lf 3424615) (lf 132504104607919))) (node (node (lf 1188963496369373188) (lf 69823216672815) (lf 1007699) (lf 1376419)) (node (lf 87971199107208) (lf 1712265) (lf 9445881521099734106334) (lf 131954281152576)) (node (lf 96768365985928) (lf 2040023) (lf 3391797) (lf 96768365985928)) (node (lf 12148170899) (lf 62129454243941) (lf 3187075) (lf 12148170899))) (node (node (lf 927837190414786694) (lf 17114325167) (lf 1728691) (lf 2031779)) (node (lf 53330676293657) (lf 14832771277) (lf 141304224686273) (lf 125358553464916)) (node (lf 12685025453) (lf 1008927827197329612) (lf 3227975) (lf 12685025453)) (node (lf 34638307680279) (lf 68726792429645) (lf 10939924496) (lf 34638307680279)))) (node (node (node (lf 1597573) (lf 12819341499) (lf 132507192058063) (lf 125354526933016)) (node (lf 3556974597) (lf 581699) (lf 140754200477940) (lf 116560312827956)) (node (lf 99517145063557) (lf 62128917192721) (lf 3178761) (lf 15772418144)) (node (lf 1450033) (lf 1876069) (lf 3375457) (lf 1450033))) (node (node (lf 4764917767) (lf 106115557138605) (lf 13577312604388730732592) (lf 14227767324)) (node (lf 100615582834835) (lf 56630687883271) (lf 141304224653501) (lf 131953610063926)) (node (lf 127005875314855) (lf 186922681647172) (lf 3309863) (lf 16913358972)) (node (lf 106114751766673) (lf 61029808136231) (lf 3162479) (lf 106114751766673))) (node (node (lf 92919001325701) (lf 106115691372719) (lf 679987) (lf 12885426211)) (node (lf 4093911069) (lf 1679555) (lf 9445881518900173848766) (lf 14227767363)) (node (lf 1532077) (lf 2040021) (lf 3506487) (lf 1532077)) (node (lf 1482805) (lf 876643) (lf 3416479) (lf 1482805))) (node (node (lf 82209907429036952849055752) (lf 11806208975238779502624) (lf 16712114389) (lf 12080971828)) (node (lf 12953329809) (lf 5436465223) (lf 9482770506746634698944) (lf 131955623329876)) (node (lf 15906349229) (lf 53332690001999) (lf 3244363) (lf 15906349229)) (node (lf 1396149973036711958) (lf 132507057823917) (lf 117657408552976) (lf 1396149973036711958)))) (node (node (node (lf 1335443) (lf 35738222026781) (lf 140203773452495) (lf 131951596797976)) (node (lf 5704687645) (lf 1859779) (lf 8523833435) (lf 15772057652)) (node (lf 125906229436549) (lf 14027432081) (lf 3178773) (lf 139653010145376)) (node (lf 62126769446957) (lf 13134568226422340206628) (lf 3514795) (lf 62126769446957))) (node (node (lf 11208351879) (lf 1135012671898730668) (lf 141303419347121) (lf 15435874332)) (node (lf 12282159251) (lf 15503909063) (lf 9445872513899808129212) (lf 13087801408)) (node (lf 6715398561535624495238) (lf 1540282755446358038) (lf 3309867) (lf 17047683198)) (node (lf 8855301943827497320592) (lf 13208364209916567142438) (lf 3457393) (lf 8855301943827497320592))) (node (node (lf 11342585993) (lf 140200686117039) (lf 2007267) (lf 14228414548)) (node (lf 1318945) (lf 1925327) (lf 141304359002305) (lf 15033983072)) (node (lf 1532067) (lf 1843353) (lf 3375425) (lf 1532067)) (node (lf 103366241173668) (lf 1925347) (lf 3539325) (lf 103366241173668))) (node (node (lf 1204243) (lf 1441187619047604256) (lf 16980549813) (lf 14228455508)) (node (lf 319523) (lf 7449731143) (lf 3195139) (lf 123159664394326)) (node (lf 7449485359) (lf 17114603743) (lf 3375445) (lf 7449485359)) (node (lf 100617327796375) (lf 139104127590573) (lf 10200776728) (lf 100617327796375)))) (node (node (node (lf 303109) (lf 68723839311925) (lf 9372022478413690945710) (lf 286748)) (node (lf 30238247673875) (lf 11953868503918561476612) (lf 17114816699) (lf 105565330604086)) (node (lf 30239724199943) (lf 6107619411) (lf 3424537) (lf 15435915366)) (node (lf 106114751783081) (lf 1099008066820260004) (lf 3424613) (lf 106114751783081))) (node (node (lf 7305658333200028598407) (lf 35738356211759) (lf 9445818464107209818288) (lf 2031644)) (node (lf 1253401) (lf 13356277897) (lf 1720444884832075838) (lf 125357211287616)) (node (lf 792726454291169416) (lf 14430036119) (lf 3326257) (lf 792726454291169416)) (node (lf 3691405331) (lf 1108016365720846502) (lf 3424627) (lf 3691405331))) (node (node (lf 1216014783430647814) (lf 17114325179) (lf 2023603) (lf 15033720928)) (node (lf 53328528777233) (lf 1679437) (lf 141304358904001) (lf 2031811)) (node (lf 4094042157) (lf 14967070931) (lf 3522881) (lf 4094042157)) (node (lf 1098981675319574692) (lf 62129722662989) (lf 3441023) (lf 1098981675319574692))) (node (node (lf 945853788618670227) (lf 141300197728433) (lf 17114800375) (lf 1925288)) (node (lf 1368227) (lf 16040714439) (lf 3318163) (lf 15772336214)) (node (lf 11879702695) (lf 193520556818512) (lf 3490133) (lf 11879702695)) (node (lf 1107989974220161174) (lf 9298226494919463764140) (lf 98966247473176) (lf 1107989974220161174))))) (node (node (node (node (lf 1106053) (lf 4228358203) (lf 69826438291503) (lf 116558433779736)) (node (lf 1946361861) (lf 1153027620231053472) (lf 17114783927) (lf 100067638165556)) (node (lf 99517413531813) (lf 53331750412305) (lf 3514795) (lf 125359358771296)) (node (lf 16040583343) (lf 6913040483) (lf 3490135) (lf 16040583343))) (node (node (lf 1105927) (lf 95507501207548606221221916) (lf 13577312605488510992432) (lf 12885426204)) (node (lf 47832446984199) (lf 8412670172895966150788) (lf 1711436586065690684) (lf 126456051843126)) (node (lf 96218610196615) (lf 14698569875) (lf 3309861) (lf 2031723)) (node (lf 106114751766697) (lf 1892455) (lf 3457383) (lf 106114751766697))) (node (node (lf 92919001325703) (lf 106115691405495) (lf 1007667) (lf 12080021539)) (node (lf 12550627475) (lf 114362498449544) (lf 9445881521099734106302) (lf 16644571200)) (node (lf 385069) (lf 1761433) (lf 3359031) (lf 385069)) (node (lf 12550856883) (lf 1925227) (lf 3219847) (lf 12550856883))) (node (node (lf 44533509398537) (lf 1581121) (lf 9224480056518695862450) (lf 16912449571)) (node (lf 53330676293649) (lf 15906513101) (lf 141304224555201) (lf 126458065109076)) (node (lf 15906250925) (lf 1826911) (lf 3342663) (lf 15906250925)) (node (lf 30239992635415) (lf 68726792429613) (lf 100065222246416) (lf 30239992635415)))) (node (node (node (lf 1204359) (lf 12685107355) (lf 132507192058031) (lf 126454038577176)) (node (lf 5704458245) (lf 1614019) (lf 8523849851) (lf 117659824472116)) (node (lf 125906229469349) (lf 12396716465226540220432) (lf 3211529) (lf 131956428636256)) (node (lf 35737416622097) (lf 59930162520133) (lf 3408225) (lf 35737416622097))) (node (node (lf 4765048839) (lf 139101174472885) (lf 141303419363565) (lf 14362001436)) (node (lf 10268893319) (lf 12027664488512300269574) (lf 9445872513900345131228) (lf 16644489270)) (node (lf 127004935774343) (lf 1761367) (lf 3162411) (lf 17047576702)) (node (lf 132504104607917) (lf 13208364209916567371846) (lf 3342703) (lf 132504104607917))) (node (node (lf 11342520453) (lf 12953575607) (lf 1666398938913718322) (lf 12886237248)) (node (lf 14966595735) (lf 1925325) (lf 9408965512754617893054) (lf 14228676692)) (node (lf 1925293) (lf 1745049) (lf 3522871) (lf 1925293)) (node (lf 4094074931) (lf 1007723) (lf 3441021) (lf 4094074931))) (node (node (lf 6493974569610265067656) (lf 1441187619047702576) (lf 16712114357) (lf 12215189558)) (node (lf 15101075617) (lf 6376005711) (lf 9482761497348356702400) (lf 16644735060)) (node (lf 1433647) (lf 69825498701911) (lf 3293515) (lf 1433647)) (node (lf 1396146124410372118) (lf 139104396091597) (lf 123154966773776) (lf 1396146124410372118)))) (node (node (node (lf 1597587) (lf 68723839311931) (lf 140203773452463) (lf 16644243480)) (node (lf 5704687621) (lf 1613893) (lf 17114833147) (lf 131953475846196)) (node (lf 6641602578041397330052) (lf 16175079633) (lf 3211543) (lf 126459138850916)) (node (lf 62126769446929) (lf 13134550210374361710628) (lf 3539297) (lf 62126769446929))) (node (node (lf 11208417415) (lf 1564735) (lf 1153054011731837136) (lf 876572)) (node (lf 12282159239) (lf 15503777927) (lf 9445872510601273245884) (lf 116561118134336)) (node (lf 8486285992611741450374) (lf 1540278906820018198) (lf 3326251) (lf 139654889193596)) (node (lf 1466419) (lf 127008828350631) (lf 3482023) (lf 1466419))) (node (node (lf 11342651529) (lf 17114341567) (lf 2007219) (lf 14362001443)) (node (lf 35736342732825) (lf 1794243) (lf 141304358969585) (lf 1925187)) (node (lf 1925307) (lf 2039961) (lf 3408193) (lf 1925307)) (node (lf 1098981675319574692) (lf 2056427) (lf 3359103) (lf 1098981675319574692))) (node (node (lf 188435) (lf 1441187618913386528) (lf 16443547861) (lf 14362673238)) (node (lf 417827) (lf 5302181903) (lf 3227907) (lf 125358687682646)) (node (lf 4228243495) (lf 17114587355) (lf 3391829) (lf 4228243495)) (node (lf 105015642742935) (lf 130307497500845) (lf 10200834072) (lf 105015642742935)))) (node (node (node (lf 565253) (lf 35738221912093) (lf 1974385) (lf 1335324)) (node (lf 47830433718291) (lf 11953940561512599404548) (lf 16846119099) (lf 116560447045686)) (node (lf 56628540203047) (lf 5839151123) (lf 3490073) (lf 15772467302)) (node (lf 97318524493969) (lf 1062975421309026468) (lf 3457381) (lf 97318524493969))) (node (node (lf 1122313) (lf 69823350956087) (lf 1153054011731607728) (lf 16912449564)) (node (lf 2214797335) (lf 1630345) (lf 1720444884831944766) (lf 126456722931776)) (node (lf 96768366002340) (lf 9076798001593970114710) (lf 3227955) (lf 96768366002340)) (node (lf 92484965266054652776169490) (lf 1071983720075411622) (lf 3506547) (lf 92484965266054652776169490))) (node (node (lf 11745239183) (lf 12819292335) (lf 2056419) (lf 15436374118)) (node (lf 53330676293661) (lf 5436448837) (lf 141304224751857) (lf 17047249022)) (node (lf 7315267629) (lf 139103053766869) (lf 3547567) (lf 7315267629)) (node (lf 134153036538020) (lf 62129722662957) (lf 3506559) (lf 134153036538020))) (node (node (lf 1946361875) (lf 141300197728417) (lf 16712130791) (lf 16107503728)) (node (lf 1466531) (lf 16040845519) (lf 3326211) (lf 131955757547606)) (node (lf 12819243183) (lf 193520556818464) (lf 3359063) (lf 12819243183)) (node (lf 1107986125593821334) (lf 1957999) (lf 100065759117336) (lf 1107986125593821334))))) (node (node (node (node (lf 1204357) (lf 4094124083) (lf 110620845065368920025317422) (lf 117657945423896)) (node (lf 3557007385) (lf 1153027620096835744) (lf 16577781943) (lf 105565196386356)) (node (lf 95119098552453) (lf 62128917192781) (lf 3547567) (lf 126458870415456)) (node (lf 16040452239) (lf 15504023779) (lf 3539287) (lf 16040452239))) (node (node (lf 2617319431) (lf 106115557187765) (lf 13577312605488510795824) (lf 548892)) (node (lf 10256632912558071889926) (lf 1630279) (lf 208915598884924) (lf 12214689846)) (node (lf 127005338443943) (lf 8043744303020015894674) (lf 3211559) (lf 2031851)) (node (lf 97318390276241) (lf 57731273252903) (lf 3506535) (lf 97318390276241))) (node (node (lf 11342520455) (lf 12953575611) (lf 811091) (lf 12080930868)) (node (lf 14698373275) (lf 12175328519692063703106) (lf 9445881521099733975230) (lf 138551351017536)) (node (lf 10994736881380318609442) (lf 16711868569) (lf 3408183) (lf 10994736881380318609442)) (node (lf 12282388627) (lf 893035) (lf 3375485) (lf 12282388627))) (node (node (lf 82209907429036952849072140) (lf 35738356260913) (lf 16980582645) (lf 17046683683)) (node (lf 10805780625) (lf 15906480325) (lf 141303956250817) (lf 14227955796)) (node (lf 12684992677) (lf 53332690034775) (lf 3162443) (lf 12684992677)) (node (lf 34638307581975) (lf 139104396091621) (lf 13087408144) (lf 34638307581975)))) (node (node (node (lf 1335431) (lf 16845873339) (lf 140203907735759) (lf 10201423896)) (node (lf 5704687641) (lf 1630403) (lf 8389615707) (lf 123157382692916)) (node (lf 125905424130181) (lf 16174948559) (lf 3293455) (lf 16644833376)) (node (lf 62126769446959) (lf 59930430971973) (lf 3473761) (lf 62126769446959))) (node (node (lf 10134560903) (lf 139100905971885) (lf 132507192107217) (lf 15033171996)) (node (lf 12282175639) (lf 12027736546106338197510) (lf 9445872513900345131196) (lf 138550679928886)) (node (lf 127005875364007) (lf 52232641470535) (lf 3195179) (lf 16644964464)) (node (lf 106114751733905) (lf 13208364209916567371814) (lf 3375473) (lf 106114751733905))) (node (node (lf 92919001391241) (lf 140200686117047) (lf 2023669) (lf 1597475)) (node (lf 999903581619536014) (lf 1695939) (lf 141304359002361) (lf 14362001475)) (node (lf 1532079) (lf 16711852185) (lf 3178813) (lf 1532079)) (node (lf 4094074917) (lf 1941739) (lf 3473789) (lf 4094074917))) (node (node (lf 7674638256168252850312) (lf 1441187619047702560) (lf 16980549861) (lf 12886278208)) (node (lf 1335331) (lf 7449747535) (lf 3162371) (lf 138552693194836)) (node (lf 3288719399) (lf 69825498701903) (lf 3342667) (lf 3288719399)) (node (lf 1396149973036613654) (lf 139104396091565) (lf 15771762704) (lf 1396149973036613654)))) (node (node (node (lf 873787397950718084) (lf 68723570860085) (lf 8855513644349823500462) (lf 138548666662936)) (node (lf 10182836931263069306884) (lf 55531042086981) (lf 16980598971) (lf 16644472884)) (node (lf 8412526040113556504708) (lf 16174948497) (lf 3375385) (lf 15772450916)) (node (lf 11215908654132681342992) (lf 13134568224772871192612) (lf 3375461) (lf 11215908654132681342992))) (node (node (lf 13355901063) (lf 35738356244535) (lf 1153054011731837104) (lf 1925148)) (node (lf 14429905047) (lf 8486466157489704943750) (lf 2089087) (lf 117660629778496)) (node (lf 8486322024707295297670) (lf 1540282755446259734) (lf 3178801) (lf 8486322024707295297670)) (node (lf 3691421747) (lf 131407143297191) (lf 3359091) (lf 3691421747))) (node (node (lf 95117487743109) (lf 12819325111) (lf 2056439) (lf 14362632278)) (node (lf 53328528777241) (lf 1925339) (lf 141304358969569) (lf 1925315)) (node (lf 1053944579064430754) (lf 1117015867253227672) (lf 3440961) (lf 1053944579064430754)) (node (lf 134153036538034) (lf 1941613) (lf 3383707) (lf 134153036538034))) (node (node (lf 12013723795) (lf 106115691421873) (lf 16443547829) (lf 15033761888)) (node (lf 811043) (lf 16040730831) (lf 3252619) (lf 126458199326806)) (node (lf 4228243471) (lf 17114587343) (lf 3424597) (lf 4228243471)) (node (lf 855784546461073558) (lf 8855504637150434525356) (lf 10939990040) (lf 855784546461073558)))) (node (node (node (lf 4630814725) (lf 68723839311917) (lf 62129856946257) (lf 1376284)) (node (lf 47830433718279) (lf 15369609413) (lf 9372081034554964132026) (lf 117659958689846)) (node (lf 56628540137479) (lf 14698586323) (lf 3522841) (lf 16644882534)) (node (lf 132503030849705) (lf 1099004218327990436) (lf 3506533) (lf 132503030849705))) (node (node (lf 13745036271623) (lf 69823350956079) (lf 1153054011597390000) (lf 17046683676)) (node (lf 1261025489527685128) (lf 1712325) (lf 1720444884026638398) (lf 12885778496)) (node (lf 92919873962120) (lf 1761493) (lf 3309875) (lf 92919873962120)) (node (lf 12282405043) (lf 1108012517094375590) (lf 3252619) (lf 12282405043))) (node (node (lf 13892722831) (lf 140200551833775) (lf 2056371) (lf 1925155)) (node (lf 35736342700049) (lf 7315497029) (lf 141304224751841) (lf 117661971955796)) (node (lf 7315365933) (lf 139103322218701) (lf 3178821) (lf 7315365933)) (node (lf 1499191) (lf 68727060930637) (lf 3539327) (lf 1499191))) (node (node (lf 3556974611) (lf 869299194305052832) (lf 16712130775) (lf 2031784)) (node (lf 1859747) (lf 16040714383) (lf 3350935) (lf 16644751446)) (node (lf 16040468655) (lf 1585320401457250336) (lf 3408215) (lf 16040468655)) (node (lf 1107989974220062870) (lf 69826572574823) (lf 105563317338136) (lf 1107989974220062870))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cde154836b0661 0x1ce605180a50005 0xdf41838367058d 0x116c0ff473b8702) (w 0x11540ee41f783ee 0x6fc0fd41d383a6 0x7fe24684bc83bb 0xcaa39ec3190665)) (q (w 0x55a39fc4a30886 0x12f2124c24904a6 0x172c2cc47418886 0x12d422884b28e87) (w 0x12d62eb857c8967 0x17223a2c5d70a89 0x1d262c687478b96 0xf8c3a5c37d0946))) (q (q (w 0xe7422983a28e9b 0x18e0c38062873b 0xe8e22d84610775 0x7aa3a7c3ff0975) (w 0x152c3a8c4bd088a 0x161428185050bb6 0x112c19947538b02 0x11c424a84ac8eab)) (q (w 0x1d662eb85d48eaf 0x1d1c2d8475b8b8e 0x1cc23aec4230946 0x1ae23afc46d08e6) (w 0x55a3b0c4e109be 0x1a2a123c24704a2 0x1ad2128c6970696 0x1bb23b1c6c50696)))) (q (q (q (w 0x18123b2c355069a 0x1d9430a87678696 0x1dae1a9870e8ed3 0xd44304476d86aa) (w 0x1dc63b6876f8c2a 0x3b638780ed0d89 0x16de28485b70899 0x1b1a3b9c5cb0aa9)) (q (w 0x1b22363c4d9099e 0x1b1e363873509c2 0x162a39ac4950961 0x1dde2ea87758bae) (w 0x1564282859106fd 0x134c362426b84d6 0x1b1e36387310e66 0x1de62d285b50b05))) (q (q (w 0x1dee242826103f5 0x18623bec5cb0ae9 0x1dd42be477f8ef6 0x14242be83308eeb) (w 0x1e0e3ba83308f03 0x15643c2c5930b21 0x1e263b985428f0f 0x12e23bfc77f0bf9)) (q (w 0x1744253478b891a 0x1e3e2e085768f1b 0x153a3c8c4430971 0x4140a147938b86) (w 0x15641394795834a 0x125425747978a0a 0x1e6e0df877a8f33 0x16461c087970b21))))) (q (q (q (q (w 0x414086871702ad 0x8f425e479781f2 0x154a3cfc48d0f3b 0x154c13947a18bae) (w 0x29e28a80a68f47 0x55a28ac7450aa5 0x116c0eb47a5820a 0x1ea61aa863a8f4f)) (q (w 0x1a5a0d2c1a502ad 0x6c414347ab86aa 0x16be2eb85ae8f5b 0x1ebe22a845f095d) (w 0x7523d8c51504e5 0x16242b647b3821a 0x1ed60a382c70a66 0x1ede1e8841102ad))) (q (q (w 0x1ee623984670d2d 0x75a3ddc46d0cd5 0x13fc29a47bd8386 0x12140fd4535828e) (w 0x1f063a083308f7f 0x8b408282490501 0x1f1624b81568f87 0x7f23e3c3ff097d)) (q (w 0x6fc0eb47c988aa 0x1f360b081568f97 0x5a2a1c5cb0a85 0x1bfa36dc6630db6) (w 0x7da3e7c34506aa 0x9640ab47d18246 0x1f4e1ec860a84b3 0x15ea3d0c7a10ba9)))) (q (q (q (w 0x133c245457b8b26 0x9340fd47d588f6 0x1f660d881428faf 0x1f6e07c80fb027d) (w 0x12f22d0c5d70b41 0x14cc0a347dd8926 0x16be2d785d48fbf 0x4b40a047e18976)) (q (w 0x1f963a083328fc7 0x1f9e0a18169086d 0x1fa605880ab002d 0x1ac23f5c1b10281) (w 0x9ba3f4c6dd0fd2 0x17042e647ed8a2a 0x1fc61ec84a88fdf 0x1fce30c84d50c25))) (q (q (w 0x9ba3fac23d03d1 0x136437847f78aa6 0x1dcc2e447f98d6a 0x19ca3fdc26f0ee7) (w 0xb9c1fc47fd8256 0x2006150839e8fff 0x1f02401c49d08c9 0x140c28285db0b0a)) (q (w 0xdb40f485490a96 0x17042c047c1847a 0x201e19885db100b 0x1f04222844b0f3a) (w 0x17042a447c186da 0x12f40f485498bb6 0x202e2df84f49013 0x1f4a406c0030a62)))))) (q (q (q (q (q (w 0x5a41fc47d38732 0x55a407c399073e 0x15aa408c229045e 0x171c251480b9016) (w 0x117c26648138a12 0x1ce42fe877f04c2 0x26430c86010bea 0x14042e484a68eff)) (q (w 0x205e3a484a6902b 0x1e940ec48198702 0x206e09585f88f4b 0x202c163481d8bfa) (w 0xcc419a83670efe 0x7623bfc6010c1e 0xf643f9480b837e 0x1fce25384a9091a))) (q (q (w 0x9ca40fc36d0661 0x1ddc25e4821847a 0x13f627f84fc9047 0x1ffa03dc1c300f5) (w 0x50c1cf81650866 0xe42219c10d0736 0x15d42cc832b088e 0x59c0ab44ff8a02)) (q (w 0x7740ec81d704ae 0x8842f94599837e 0x20960e284648fff 0xcc4413c4b50b8d) (w 0x186410d836d0fe6 0x20a627384d50bfe 0xa64198836b0efd 0x15f42bb832b052e)))) (q (q (q (w 0x171c2e685090a06 0x13ac10d84b70fe6 0x182c41483790bfe 0x185c23685fb08d2) (w 0x128a3bfc31908ce 0xdb42468331104e 0xf643bf84d90c32 0x17ec30588290c26)) (q (w 0x119c23684690c2e 0x107c25c477f8632 0x171c2ed837b0946 0x160428485030b16) (w 0xdb424683310afa 0x136427086190c2e 0xf5c3e947f38632 0x209e2c985848fa7))) (q (q (w 0x1ffc25448298a96 0xcac14a87d30fff 0x1e0418c85730b8e 0x1fcc2ff877f0632) (w 0x203c3054781854e 0x15ac16382db052e 0xcd439c84f509ee 0xa5400e881b0bfa)) (q (w 0x140c2be85770656 0xa9c2e385cd0a12 0x183c2fa8611076a 0xd2c30283190c02) (w 0xacc303836706d6 0x1ffc15c87d285b7 0xed430b878105b6 0x17fc23e83b70efe))))) (q (q (q (q (w 0xacc30386130fe6 0xae6153834b0c0a 0x55a16dc2a70f81 0xb6c40e4577838a) (w 0x17fc15c84cf0c32 0x181c08c86130fe6 0xa9c1a586050566 0x129c13481fe8573)) (q (w 0x162c2e385db06fa 0x15f42c085090a06 0xdb424682698662 0x13742ff86190c2e) (w 0xc6415c84e709aa 0x181415382b30c0e 0xc6413442b98696 0xacc3034269891a))) (q (q (w 0x17fc30c861704d2 0xa9c27384d509ba 0xae41b2834b0c0a 0xdf406e85f285b7) (w 0xcc42be85090b16 0x17fc18c82b906ca 0x184c15986070fe6 0xa9c1a5860505b6)) (q (w 0xb6e04985f28573 0x122a39cc34b0c0a 0x1ce42fd877f88da 0x129a15cc2b908fa) (w 0x1d241c04739891a 0x1e0623e848a8e93 0xdf23e9c4670915 0xf6435547838f06)))) (q (q (q (w 0x1fec25347f38d46 0x1e263c4826e8ff7 0xdf23ffc81706f9 0xce426148178eea) (w 0x1b7a19cc48b08a2 0x1ff434e481b8696 0x20ae24d8156903b 0xcdc416c82903d9)) (q (w 0xdb4417c0a1036e 0x20ce1a586729063 0x147a41ac34b0de1 0x21c315451f8a0e) (w 0x20e6185837e906f 0x11ac23688370d15 0x20ee15c847d0916 0x11b4310c0890c41))) (q (q (w 0x122a41ec47d0916 0x13d4001483f88d2 0x23c41e44f589ee 0x20f6234839889ef) (w 0x10dc21e82e507f5 0x210e10884a69083 0x13de15c84f71075 0x16b2191c3231005)) (q (w 0xb7c251483b8a6a 0x4bc2bb81fa85bf 0x6fc0ea484581f6 0x141e283854c908f) (w 0x1a522a6c12702ad 0x1a4434383d909ce 0x203640681468d0f 0x19aa424c3d70945))))))) (q (q (q (q (q (q (w 0x14c40a3484b811e 0x15ae2b582c68a63 0x12a2426c22702ad 0x83c3d2484f8ee6) (w 0x129a3d2c3d508be 0x15d42e4832b0886 0x16d42d945018a02 0xe04215858f0aeb)) (q (w 0x16ce04486388857 0x1fd22e4c16703ad 0x18823d8c23d0f62 0x11143ce4621811e) (w 0xfce1f9839a8f3b 0x214607180d70c49 0x13be27884ef0005 0x1192278c0890c79))) (q (q (w 0x13c415c485380f2 0x62c108827e90ab 0x216606b837c90af 0x6dc42dc82d0669) (w 0xdb4134485d8142 0x4ac04787ba84d3 0x11b4047868c8f77 0x1a5426a86988d1b)) (q (w 0x128c34383d90f82 0x171c2a581ed088a 0x15f42c285090a0a 0x1a1434880a1066a) (w 0x1eec3468319011e 0x464153846d08d2 0xf1c0af87b48d0f 0x6e411d84a3094e)))) (q (q (q (w 0xd9c16e80f5088a 0x7b40f7828906d6 0x152c195837d0702 0x14142b9858b0b8e) (w 0xcd42be85850a12 0x141607183190142 0x14142b9c0890c45 0x772282c2a70232)) (q (w 0x20aa346c099046a 0xd6c193469587aa 0x1a5423284cd00f2 0x202c0b3879b03ea) (w 0xca407d81bf0f96 0x1414095812f0cd6 0xed41db847d051e 0x22431f435b8d0e))) (q (q (w 0x18921adc35b0a0b 0x141426c86878112 0x1e4c2d5435b86b6 0xbbc20f8407044a) (w 0x57c10283c702f2 0x129c25181ff0972 0x162c2e385db06f6 0x15f42c085090a06)) (q (w 0xdb4134881f0112 0xe94153835b091a 0xdd4266435b8632 0x23c1ad45038932) (w 0x16ae14a832a86b7 0x2243164793907a 0xacc15c835b0f37 0x9fa1adc85509ee))))) (q (q (q (q (w 0x1a1c15c47bb81d6 0x146a415c35b09c2 0x4ac30f451b8b82 0x188c3e0863e90ab) (w 0x20ac08c82a710aa 0x207a415c35b099e 0x20aa42ac36d102e 0xae2415c2b90112)) (q (w 0xacc415862d0112 0x217e18c881e9057 0x119c23e882b0915 0x11f43e9435b86b6) (w 0x206e159881a9057 0x1f04430c2b30dbd 0x1bc408c82a70d3a 0x20ac27086b5099e))) (q (q (w 0x1f061ad87fd06b6 0x207c19b868d0e81 0x17561b6857d0baa 0xdf2346c34b0f81) (w 0x112c0f647418b16 0x112c19a47c1866a 0x15142be87c08ffb 0x1fea3e0c0a10a8b)) (q (w 0x206a40fc48d047a 0xa9c2a985090f82 0x1f061ad82b90232 0xe041be82ed0e75) (w 0x2842a285090b16 0x14cc27d856d1036 0x64c0c78237028e 0x1bac3e0827504de)))) (q (q (q (w 0x1a7440f86f109aa 0xa9c11086730256 0x1b9c36586510232 0xd6c1a586ef09ee) (w 0x18ac15c80e30d1a 0x19ca176c35b0696 0x13ee1a5835b024e 0x18ac28480d70e81)) (q (w 0xae423e82a70baa 0x13dc17687f906da 0x206a299c35b0696 0xf6440945d586b6) (w 0x10cc19b86e30afa 0x1a7409982bd0142 0x13ec2ea836d0a66 0x1fe4273848d0dd6))) (q (q (w 0x1bbc27b82ed0d6a 0xa9c236834b0dd2 0xae41da803901f6 0xe6a099c68d06b6) (w 0xf6408086e308d2 0x1bac25281d107ae 0x135410d85410b8e 0x151437887f90a12)) (q (w 0x217405088310886 0x464153881d036e 0x4cc34582b9076a 0x1a341ad86ef09ee) (w 0xdfa099c35b10c2 0x1a0a15cc3370eea 0x1192176c67506da 0x13321adc321038e)))))) (q (q (q (q (q (w 0xd2c09943b584b6 0x13de3c383808267 0x742099c3550265 0xf6425144fb8f12) (w 0x14ce1a386748a13 0x113420380f71075 0x85c0e682ef02f2 0x7fc1e3815f083e)) (q (w 0x128c253837b0972 0x171c2c585db0b7a 0x16142eb85c10b26 0xc6442f857d0b02) (w 0xed210bc36d091a 0x20a419a42ef8936 0x8ac42641f183e2 0x107e0b38232876b))) (q (q (w 0x10922a0c079064d 0x19da2a2c4b90b5e 0x14540f7457d86a2 0xdcc261451584e6) (w 0x1606095867686e7 0x1a3c2c0882f0d41 0xd941a887710de6 0xce4228846d0986)) (q (w 0xa9c23e81190916 0x1c4a19cc133076e 0x4cc19c858186a2 0x175628286f08673) (w 0x18ba2c0c1330b01 0x1a3637085d78112 0x160426b81330696 0xce609987710672)))) (q (q (q (w 0x10da2c0c0af03f5 0x1092347c43d05ca 0x150423247138fc2 0xf5416b83d30dae) (w 0xcd422383ac8a83 0xa0c0d083b48daf 0x5840ea473b850a 0x1e1e0b284af08be)) (q (w 0x12e23c4c05d00dd 0x17042ed47c187fe 0x11f41c383be8fc3 0x1fbe3f7859a8ff3) (w 0x204e01b803903f9 0x1ed240dc2fb0831 0xec240ec403080a 0xe1c1dd4829888e))) (q (q (w 0x20be0d182849057 0x11242c985a70761 0x7c619a81f10b0a 0x168a2c2c5c10b35) (w 0x16d42d2459b8fc2 0x1f861ec84a48b4b 0x107a2cec5b50b39 0x107e0ec81d70416)) (q (w 0xed4123817b0509 0x6ac12345b58456 0x6220d5c283050e 0x16d412381a100ba) (w 0x6260d5822b076a 0x7e20d0c8290669 0x12ba2dac485049e 0xffc372482987ce))))) (q (q (q (q (w 0x5f43e648318dd6 0x1e2613d87888f9b 0x75241dc45d0989 0x762426c45308c2) (w 0xa42ec45308c2 0x97c12c44fd89fa 0x11dc08981d884b3 0x218e0c181f890c3)) (q (w 0x6fc0ee818103f9 0x219e1c283ae90cb 0x762434c48703b9 0x8d40fb45c98b92) (w 0x15742ad486b8232 0x21b611a81f88ab7 0x1662437c25903b9 0x1214437459990ca))) (q (q (w 0x93c24281dc90df 0x21ce01a81f890e3 0x168a43ac59b097d 0x104434a45a38b82) (w 0x1dea43bc4cb098e 0xa1a43cc1bf015e 0x131a43dc22b035a 0x21f634a815704b6)) (q (w 0x132626484570995 0x127a031c2ff00c5 0xf4420d449f87aa 0xade14782b68837) (w 0xe2220bc3d1082d 0xa4419343898526 0xa9614682a4864f 0x4d209bc0fb026d)))) (q (q (q (w 0xf4420c413581f6 0xfde1e783f68833 0xfea1fcc3cf07f1 0x3e408a43fb879e) (w 0x45e07c8116822b 0x772265c46d108d 0x11b440541dd8902 0x21fe240877e9017)) (q (w 0x206a3e6c0f90f99 0x3cc090481b87a2 0x6f607a81bc8243 0xab214ec2890539) (w 0xa2c15742ad8516 0x3c60788102855f 0x101a081c2890535 0x11c3f1429b8792))) (q (q (w 0x1f8e33487e8880f 0xfca3f4c4751001 0x12042c043f388de 0x1e1e11787868b03) (w 0x21123f3c1a90fcd 0x11443d24801890e 0x6ae07581aa8f4b 0x62240ec3c91039)) (q (w 0x3e43e1418981d6 0x10ce23684328f87 0xa27cc4f90005 0x14b40a3400389e6) (w 0x51e297814689e7 0x6f2296c53d0379 0x159c16341bd8a7e 0x14f62b482c68a5f)))))))) (q (q (q (q (q (q (q (w 0xb1a29fc56d058d 0x16e422642c78ade 0x15a62dd844c8acf 0x159a226c5bd0899) (w 0x17042b445678b96 0x14762c9851c8ad3 0x13ca288c55d0a21 0x170c29744f38b86)) (q (w 0xe2e280028a5f 0x14f20a3c5c5028d 0x16fc291453d8b8a 0x14a62df85288a47) (w 0x14b22aec5bf0ac5 0x1624287452d8b7e 0x13e62c484f88a1f 0x14ea29fc5890a7d))) (q (q (w 0xb3c00b453b8aa2 0xa461488016859f 0x5a146c28d002d 0xa3c00b45518c9e) (w 0xa4e1498016851f 0x5a165c2cb002d 0x19c400b42d585aa 0x15b636680168ac7)) (q (w 0x5a2b7c6b3002d 0x1b4400b45898dba 0x16e630180168b27 0x5a2ddc6d3002d) (w 0x179c00b45bd8d12 0x5e31480168b7f 0xb6200ac01505b1 0x4416c400b8016)))) (q (q (q (w 0xb6607f83888023 0xa4a1c4c0ef0aa1 0x11b43e5429381fe 0x158e32185628aa3) (w 0x15ba2b6c6530ad9 0x19a42c4456f8c9a 0x164e32b85928b13 0x16ea2dcc5f70b71)) (q (w 0x191c2de45bb8cb6 0x16fe2f185be8b7b 0x1e1a00bc61d002d 0x20040fb45c188e6) (w 0x2c4055856e8b87 0x4400a86da8163 0xefa2e2c7270016 0x7aa2e5c12b090e))) (q (q (w 0x7e22f1c5df0a0e 0x8cc0eb45e7883e 0x180e22f849b0b92 0x187608681c303b1) (w 0x180a314c2590f7d 0x4ac1dd460388a2 0x40e2af81028c9f 0x1d1c1c984410945)) (q (w 0x4041ca46578e86 0x196e195844703a6 0x196a338c16907ed 0x19c232dc77d0e86) (w 0x12bc25881d505d2 0x1f12338c45708b6 0x12ce25984b102ca 0x75a344c495098d))))) (q (q (q (q (w 0xda43ee46b38382 0xc0c18382c68d9b 0x1b4e3bb837c8da3 0x7aa366c3690d9a) (w 0x26e04d86dd8376 0x17123c3c0b70fad 0x1e6425882e906ba 0x1f427c47c5892a)) (q (w 0xe141ff83ac8fbb 0x7a622281e89003 0xe02024c04900e1 0x1d643a84071860e) (w 0x1d462ca858b0a0e 0xf1c1e684a50e51 0x211624687e08e53 0x195a112c54f0449))) (q (q (w 0xf34251454f87b2 0x220e24884a69103 0x5cc25d42198432 0x5bc0f4817382e2) (w 0x14bc2b8416f82e2 0x14b429841e9861a 0x60c40842098412 0x2202186c0fb07a2)) (q (w 0x56c254452d878e 0xf8c14b84fe8ae3 0x220610a888289ff 0x211a441c3850721) (w 0xa02442c473045a 0xf2425c4887849e 0x8e41374889879a 0x222e011828c8473)))) (q (q (q (w 0x13b20aec15d0ae1 0x15c626384cd0812 0x1e62445c0f91115 0x2236239822f07de) (w 0x1cd623984d10e69 0x203214dc5ad0535 0x85411c45ad843e 0x103409783ba8473)) (q (w 0x2236268888c901b 0x8e644087730471 0x7aa3b9c45d0999 0x1e763a287590f3a) (w 0x21de26d824910ed 0xb7425187ef0721 0x8d4140488f87c6 0xc442e248918422))) (q (q (w 0xe3c2514893861e 0x1b4c0ff438f8656 0x225620683c08da7 0xeea44bc48d0ffd) (w 0x1024261889988ba 0x11741dc489b89aa 0x226c20481330986 0x141c2d4489b89aa)) (q (w 0x1fee11087fa8b53 0xda61b783690ad5 0xed244ec4cf0f31 0x6ac0c4873b030a) (w 0xc241c0418981d6 0x6b40d181568357 0x3f407c81d48347 0x196c1088500835b)))))) (q (q (q (q (q (w 0x154c3a281ea8e77 0x228624784a2913f 0x228e1f0884f04e9 0x8f43ce48a5843e) (w 0xb661e982d88f3b 0x1e7611e879d0f45 0x1dde1be87770971 0x1d5e1f683610ead)) (q (w 0x1e8e20882630989 0xe52453c2f70831 0x67c0ab48a981e2 0x102421c82ef0352) (w 0xab601682ac9157 0x167e2cf857b0655 0xf8c44783910886 0xa5c39f439185ba))) (q (q (w 0x1cfe3a3877d07c6 0x7e20c8c19104e9 0x42c0a1488f8246 0xee419c83ba915b) (w 0x129219cc47b096e 0x1e419344a58436 0x22c606b874a915f 0x1512459c0dd06f9)) (q (w 0xada2a2c3ff091a 0x123438942b785f2 0xf9c25642f987b2 0x83610680c88e27) (w 0x22d62c584b50665 0xdf245bc4430665 0x20542ec48b5916a 0x110c3ff4815891a)))) (q (q (q (w 0x60c1db81349173 0xc2c21543b78072 0x92414148bb832a 0x1fbc25448bd90f6) (w 0x22fe22188b48fdf 0x21741cf48c18ffe 0x231618082c49187 0xa76277855f0539)) (q (w 0xe6a2afc7490951 0xeea3a4c3eb0222 0x122a099c3b90266 0xe1c41e48c789aa) (w 0x218e0c288629193 0x772465c1310ff1 0x21ce0df848110e6 0xdf2466c4dd0915))) (q (q (w 0xe1c09948239046 0x13843e948cf88fa 0x1de63bc83b08fa7 0xffc3e085af0845) (w 0x131c43186948847 0x1b5a2d7c2590992 0x12ea36bc4b50b42 0xf0c1c9459b8b36)) (q (w 0xc6c45a48d1870a 0x57413a431b86ce 0x28419a415d843e 0x11a41c3846491a7) (w 0x235e06b838091ab 0x23661b6823d0ea5 0x189e36580890c4d 0x1322365c36d1165))))) (q (q (q (q (w 0x61c06748db8822 0xac41dc48dd8992 0x74a158c4830826 0x120c45548df821a) (w 0x187623b861c9157 0x1322470c1690229 0x1e8a471c40f06ee 0x13c06148e5892a)) (q (w 0x227c137404f81ce 0x239e23681d6913f 0x122a474c469118d 0xf9c1cd48eb88fe) (w 0x23be236878091db 0x1802478c36d0f3d 0x38441c48f386aa 0x23d6123827e9073))) (q (q (w 0x30a389c46f0e25 0xe1c1cf48f7815a 0x11be237882891f3 0x189a414c16b07f1) (w 0x10f2313c8f30696 0x134447248f3861e 0x189e31386d891cb 0x4fa47dc0dd04dd)) (q (w 0x4ac09f48fd825a 0x233623388cc91ff 0x762480c12b03f9 0x1b62481c1bf08ee) (w 0x434481490586aa 0x2426026813e920f 0x7b2485c21b04dd 0x5fc20c490d8eaa)))) (q (q (q (w 0x4340e081d4921f 0x6960cd81a49223 0x244e093819f0281 0x209248ac48703f1) (w 0x90c3da4825890e 0x8c08a49178482 0x246e1c385ca9233 0x23aa48ec48d0eed)) (q (w 0x542dc48eb88da 0x247e308800b0022 0x7aa03dc32100f5 0x12d43a280a10eaa) (w 0x248605781f68643 0x105a028c0510185 0x1f920c3c18705fe 0x1cf217fc23d06da))) (q (q (w 0xc641b6844d104e 0x16623f2c0f701ea 0x120432f80ef08da 0x24961a186549247) (w 0x248e05f80991245 0xcda493c2210ffd 0x20440eb4929854e 0x3bc0fc81231257)) (q (w 0x120423681bf0cbe 0x197c12e892a925b 0x24ae0df846d01de 0x24ae495892d0c81) (w 0x50428d803d1245 0x82c13787cd0aae 0x6fc32f81f9046a 0x214a491c2110902))))))) (q (q (q (q (q (q (w 0x4ac1c487a505b2 0x42c49180350246 0x12040778641120e 0x75c1a8865901c6) (w 0xe260df880b08da 0xed43d2c24b111d 0xe2432586410aa2 0x12040df865f01de)) (q (w 0xed40df841e8713 0x3bc0ee892b08da 0x197c240838910ca 0x3be23681bf03ae) (w 0x3bc1c4c3550be9 0x190612e81f681df 0x20aa077c0ef0cc1 0x1e44199465f825e))) (q (q (w 0xd7c1fb84ae8f23 0x20ae1a8866086bf 0xcca432c0a103d9 0xc641b6882d905a) (w 0x11ec32880a10cce 0x23ac3bf834b0caa 0x3bc32480f501e6 0x19841c4882b0cb2)) (q (w 0x248e2678660911f 0x17d2495c4e10cc1 0x19541aa82ff0142 0x209c41586590686) (w 0x1fd428385df0a96 0x3bc32480f301ea 0x223a17fc6670cc2 0x248c17f47f59256)))) (q (q (q (w 0xbfe44787f50c96 0x12ea3fac875075d 0xcb449245498a92 0x3d418c85669057) (w 0xdb43e040f781ee 0x3cc4324875891a 0x223e1c4886581ea 0x12e2491c34b0ca1)) (q (w 0x1dfa492c48d06da 0x1f94491492b89b2 0xd542fa80a1091a 0xbfc33280ef0c92) (w 0xd4432c882b0caa 0x3dc2a3888e85ff 0x3bc324834b0ca2 0x231207bc82b0caa))) (q (q (w 0x2fc1c08295007a 0x14743c282a70656 0x151c2a5885b0efa 0x3cc050886501c6) (w 0x1944221838901ea 0x24ac325834b01ee 0x192417f866708f6 0x1964415865501de)) (q (w 0x49c44a40ef86a2 0x3d607488f481e7 0x3de23b82271221 0x21ec1da8249105d) (w 0x3bc33042ff917a 0xe2620788f281df 0xce2207c9230cc1 0x24c30d45f58812))))) (q (q (q (q (w 0x3be0778645081e 0x122a207c0550185 0x121c32f461b8902 0x122c22983388c8b) (w 0x106a324c4d50812 0xbde21b843f05ee 0x227220dc9050c01 0x11ec495460188ce)) (q (w 0x192624186488c97 0x4ca328c4831135 0x11f446a413388fa 0x196623b89108cab) (w 0x200232fc44f0f4d 0x125430146618786 0x134e26987c28c07 0x1f12332c44f0ce1))) (q (q (w 0x3743fd447188e2 0xbfe26d82fe8ccf 0x16ba338c1931149 0x120c2b845af890a) (w 0xef422c83c08ae3 0xf0623d88e8877b 0x1e9e33f80530be1 0x1f723e1c1051109)) (q (w 0xa723e2c0ef010a 0x12d4486429d81de 0x22435a47dd8e8a 0xd542ff86250696) (w 0x114094813e8fcb 0x32606480d08ff7 0x6ee05181bb03d9 0x1d1c3be82df0655)))) (q (q (q (w 0x129c00e85ac85bf 0x3bc3a3877d0656 0x13bc28980968b5b 0x1054266409781de) (w 0x1fbe3f788d08a27 0x4400580150b7d 0x1dd439e45bf8bde 0x29404b477586f6)) (q (w 0x129a400c0a10146 0x37c0c8482b843e 0x124c1b884b881bf 0xdc62b282ae8323) (w 0x13ba2b2c0ef1039 0x3bc00144ef81de 0x13f607784fc8007 0x13e227ac0ef09e9))) (q (q (w 0x3bc3ef44f981de 0x14d607785348fbf 0x13ca298c0ef0a61 0x3bc0a344f381de) (w 0x1ed607787b4828f 0x245a104c0ef0411 0x11f435240ef81de 0x13e42958120903b)) (q (w 0x20be24088cc8a57 0x193a432c3a303f9 0xf0c3fa464f870e 0x142a3fac38507fe) (w 0x1ac2020c04109de 0x221630d848b08f6 0x1c8623d847d0e41 0x5400580110b75)))))) (q (q (q (q (q (w 0xc4421a488f8e16 0x73404b489587da 0xe3403a802b0ace 0xcc439e801d0196) (w 0x201419584a70946 0x17642ed877d0e8e 0x106c246891d124a 0xb1a44dc36d0632)) (q (w 0xac175889d89fa 0xdec00e829700ea 0x1e1419583310e7a 0x176c2ee877d100a) (w 0xbae1b683190bb2 0x4f2452c04d0b71 0x20da45ec1410042 0x3ec2a64837811e))) (q (q (w 0x29e00180a68a9b 0x23161b583670ad5 0x7ec2bbc1230aed 0x18a246ac48103ee) (w 0x13322bbc1f70aee 0x121c480462984b2 0x6dc05081ea91d3 0xf4c1e8813291e7)) (q (w 0x24061a8870a91eb 0x6c433d48f591ea 0x95439649058e46 0x2446243864e921b) (w 0x245e2b5855d055d 0x1c9a491c8f50e4d 0x119c257492b86aa 0x24be2b284ba925b)))) (q (q (q (w 0xbe23a7c48d0e9d 0x8d40c5890d07fe 0x24b217cc9230e3a 0x2412486c3cf07aa) (w 0x1c9c486872b05f2 0x241217cc27904ee 0x248c38e82f90786 0xffc2a488f285f3)) (q (w 0x1a4c39686fb091a 0x1aa43cb847b08fe 0x186c391839b0916 0xf3c0aa81510362) (w 0x24ac48f823507a6 0x1c7416682d305ae 0x9dc486872b1246 0xbe438b846904f2))) (q (q (w 0xa0a13bc67b0e4e 0x176406987471086 0x12341b68925123a 0xf843da42798df6) (w 0x136423d84c485f3 0x9dc1e883d50e4e 0xd441a5836287c3 0x152625682d7059a)) (q (w 0x1cac393846709c2 0x223a421c3cf07aa 0xb341a8834304f2 0x1c9c1ff82d705a6) (w 0x6c439183e10e5a 0x9de42182770cf6 0x223c1b680e10eed 0x1c9c1a184e90df6))))) (q (q (q (q (w 0xffc16b82d3059a 0x247c3968723091a 0xf8442182771256 0x19ec0d781b10b7e) (w 0x38616b82d3059a 0x38607088f50e39 0xdc213bc0a1066d 0x112c469427989fa)) (q (w 0x38439342cd83da 0xe6c48c839881c3 0xdc6051833285a7 0xf86195801d1001) (w 0xdb407180a10f39 0xdb446c83368b7f 0x1c5c3cb839a8f3b 0xf4c1e7815502a2))) (q (q (w 0x210e11086368f2f 0x1e5a447c3510e4d 0x3c247ac71708ee 0x1dfc11849058036) (w 0x5540a68601099e 0x55623d80e1079e 0x1e141b288b30c6d 0x8d410d826d0ab2)) (q (w 0x1dfc26284c30d26 0x11ec0c583d107aa 0x55439580e10d82 0x9b60bc87b48463) (w 0xdf4212888106ce 0x16342d885cf04e6 0xe4c2a7859d0aaa 0x14c37d813f0202)))) (q (q (q (w 0x10ac1c883030686 0x23d41c283c307b2 0x23c07186930ce2 0x1c740c586d5078a) (w 0x6cc39186c11246 0x544070823109aa 0x1cac1a586e9029a 0x18420a6c72702aa)) (q (w 0x1c9c0a6823186aa 0x1c2c26b8372829b 0x11ec1e883d5029a 0x15040fe414d8e4e) (w 0xdce240846d037e 0x16fc1e2c3430df5 0x1c2c0c583550c22 0x1a4a261c0e10d82))) (q (q (w 0xd0c1b985bf811e 0x223c26186a90dd2 0x8c4393814d0e5a 0x536393834b0e4e) (w 0x68615580a50341 0x9ca0a6c14d0cf5 0x116c0ea44c381c6 0x23d433d4601889e)) (q (w 0x5444058136921b 0x53439381391246 0x1cac3f887229233 0x15540aa84d50e8e) (w 0x38c3d882750e5a 0x46407086c10316 0x246409486a911ea 0x74c108888f0e16))))))))) (q (q (q (q (q (q (q (q (w 0x76422d877f036a 0x1c9c0a6846d0272 0x1ba2070c7270462 0x3842df4139811e) (w 0x1ba2070c92b0c22 0x1c9c070814d8696 0x1fb447940e18cf6 0x1cac233854882ab)) (q (w 0x532118c3cf07aa 0x24942ed88050e7a 0x1bec1ff836d0142 0x11fe23d847f0e5a) (w 0x11ac37480930c6d 0x11fc3bf848b0d26 0x1c8c1e981330e3a 0xf3c1e880e1086e))) (q (q (w 0x24041aa86110462 0xd5404786108463 0x11ac374887f0d26 0x8c435484810916) (w 0x1c5c3be87928463 0xc64492889b0bb2 0x4cc38e83ff079e 0x139c39183d307a2)) (q (w 0x13a438584d90e5a 0x11fe11884e10e56 0x1bec23f834f0dd1 0x1cf21a3c611068e) (w 0xd2c374891d017a 0xdb449285db100a 0x1c741ff84e10e56 0xf44274870b0266)))) (q (q (q (w 0x1cb4273872307a6 0xf141a3823109b2 0x1d542f184be868f 0xdb4050823d11b2) (w 0x4d43fa879688ff 0xc9c0ee800d046a 0xdcc23285410232 0xb5c0a883d5037e)) (q (w 0x1c8c267872d08ce 0x1c2c099871d09ba 0xf4c1e8823109be 0xd2c37485bf0902) (w 0xcb41b6847f0d52 0xf44099871d07fe 0x1cb426e872307a6 0x1b041aa8611099e))) (q (q (w 0x8c426f870b068e 0x4040a1400d878a 0x16142f788d100a6 0x12a42af85cd0616) (w 0x1cac07083d90cf6 0xf4419c871d001a 0x38c26a872307a6 0x1b0411884d70e16)) (q (w 0x24341aa8611068e 0x1b04006872b1086 0x23c0a64135868e 0x184409a8693029b) (w 0x1b34497413586aa 0x8f43e586a882a3 0x1ce40ae821102a2 0x156c3a3873f0eb2))))) (q (q (q (q (w 0xe042ca858d0b16 0x1c7411c84390602 0xde409980e309d6 0x1b541e983cf07a2) (w 0xd1c360823101c2 0x1cb424683550c22 0xd2c374800d0e56 0x364868901026a)) (q (w 0x1a4c1aa814d0c21 0xeac404400d801a 0xdb446c879d0eaa 0x386050823d08fe) (w 0x11b423581390d25 0x361aa8611001a 0x178a09ac3190655 0x1e7c09cc7530eaa))) (q (q (w 0x1f020a6c23d0142 0xdb413b4151900e 0xdbc20184b882bb 0x3c629280f083bb) (w 0x27604e809f09f9 0x242a118c48d0f81 0x9c166423981c6 0xe72014c0a10052)) (q (w 0x11041d742778576 0x1ed215dc3ff0f82 0x29427a42cd86ce 0x68608f81a085af) (w 0x1c9a1a3c0e9081d 0xa5c195400d801a 0xf16044861e86e7 0x12ea1e7c22d0c49)))) (q (q (q (w 0x13e40de43d1847a 0x8b42728286837b 0xaec43587c687a7 0xf5609883be8577) (w 0x91412580fb02ad 0x11fe00681fb03fa 0xf2e1e683cb0b6d 0x12f41798493058d)) (q (w 0x193412c44bd897e 0x16a26bc00d049e 0x93c263405b82ee 0x28c36e4177890a) (w 0x13a61c3839889bf 0x55a124c00d0491 0x341234157801a 0x134e00684d2848f))) (q (q (w 0x1662292c00d0b85 0x342194541801a 0x152600688408867 0xed22ccc00d101d) (w 0x343e643b5801a 0x96600682588b7f 0x21f22e1c00d1021 0x3443745e3801a)) (q (w 0x2e006800a8bdf 0x42259c00d0965 0x3400a4011801a 0x18460068876802b) (w 0x62230fc00d1155 0x340d14189801a 0xbfe00682fe8347 0x6922d7c00d0b5d)))))) (q (q (q (q (q (w 0x3407a41a5801a 0x18de00688d481eb 0x1532314c00d0c51 0x342bb454d801a) (w 0x15de0dc85b6801b 0x37416382dd0701 0x7420d809709fa 0x7860f085b68cf7)) (q (w 0x29e20d8075014d 0x7da2bbc4910aed 0x8ec3ef4693816a 0x89627982248d53) (w 0xed2360c8630c51 0x98448a46d58822 0x1b5636a82808dbb 0x230a374c5b30c25))) (q (q (w 0x182237dc10d08ee 0x141430c470b8bae 0x1c7609183b48e2f 0x1c8e31082db0bf5) (w 0x3605782610019 0x9843bd845f098d 0x692393c485015e 0x74c0eb84d30382)) (q (w 0x134e239822d035a 0xd7a395c1a50509 0x69425980f7092e 0xf4c3d6819b0b82) (w 0x178a0cdc473045a 0x98c46d435f8f46 0x75c24bc5c307a7 0x1254446835f08b6)))) (q (q (q (w 0x98c0ab435f88e6 0xfdc47285e28967 0x12c422d810505d2 0x237c0eb81d30f32) (w 0x1332174c473092a 0xfde22f81c10f6e 0x12c6342808f0bf9 0x7622e0c5730bf9)) (q (w 0x1a22342c0fd01f2 0x7642e1845b04c6 0x434239868511be 0x13240c380ce8e5b) (w 0x178c0ab848304b6 0x1d4e13188dc830f 0x1b023aac10d1185 0x144a360c495090a))) (q (q (w 0x12ca289c48304c6 0x61a3c9c4cd05de 0x125c39a41878ea6 0x1b042e1449789a2) (w 0x6fc3e586850b92 0x43447c46c188e6 0x1e5e01f80be8ea7 0x1e660cf81a902ad)) (q (w 0x32620b82d10191 0x95e12e825702ad 0x170a04ac095014d 0x2254257843f02fe) (w 0x1e7623983ed0622 0x170c3cc84110875 0x12b425782e30452 0xb8e239849507da))))) (q (q (q (q (w 0xee09280610075 0x2c00a8011002d 0x18601580a6802f 0x256015808f0129) (w 0x1a2053c1c711d1 0x9140ab43ed831a 0x10ee0df88e8848b 0x12b647484610b95)) (q (w 0x137c090c1750241 0x2f41be41758376 0x4ac48a41bb86da 0x66e272819a8f47) (w 0x502272c1290d25 0x2bc23f47ad8f32 0x6fc0e9865f020a 0x11602288f688ff))) (q (q (w 0x75c08581c30add 0x92c12247b183a6 0x2cc05a85ba848b 0x20404684fc8497) (w 0xdce3be83728b77 0x121c48d881b0c9d 0xaf40e287ac8c9f 0x12b609584ad11d2)) (q (w 0x197607e88e90cb9 0x179a3d6c4e30501 0x202c33145e7837e 0x1b6a3dbc0f90c8e) (w 0x18523e3c0b50166 0xd443e6c63b0112 0x1db4385836d0eda 0xa54162476d86da)))) (q (q (q (w 0xc9c16884168fdb 0x1f32193c465099a 0x1c5a3f8c73310f2 0x1f8e0ef85410fc6) (w 0x4ac16c8853064d 0x18a42f384d510c6 0x1b042f782590b5e 0x172408587e30c06)) (q (w 0x1fc4240846d1016 0xcb419481bf120e 0x322193c36504ca 0x117c0e384cd00c6) (w 0x52c02784d50256 0x1c9c49087bf0fa2 0x98400684e5015e 0x1a5c34c87230902))) (q (q (w 0x1edc1b2876d064e 0x22d40308782801b 0xd4c207870f01a6 0x1f340448091015e) (w 0x340ef83190c76 0x18f4365871080c3 0x48c12e81f880c7 0x1ce403180c98b86)) (q (w 0x12d43a3858b06a2 0x84404c873d0afe 0x120423681d70a82 0x343db81bf00c2) (w 0x1e140dd873c801b 0xd543914061904e 0x340ddc69700c7 0x119403c8290801b))))))) (q (q (q (q (q (q (w 0x21cc0fc812b05b2 0x1f8c30185ef04b2 0x11b440585c90216 0x6fc48387f10902) (w 0x1edc00681bb04ca 0x248438e847e801b 0x976362824d0f9a 0x2cc0fc871d0add)) (q (w 0x15040df80b504ae 0x202c0eb85c90216 0x6fc12e848108da 0x57c112425d8f6e) (w 0x128c102817902bf 0x12340ff878b094e 0x6ee12e81ba82f3 0x6ea112c7a50769))) (q (q (w 0xd44388400d801a 0x8960df82248377 0x206a12ec1071211 0xe8c2e58185095a) (w 0x12040fe846103ee 0xc9e1a987cc8523 0x11fe05480ad0db5 0x129c3cf80cb02f1)) (q (w 0x15fc41387470bba 0xc641b6873d116a 0xc9c3874179891a 0x1ab404c8179095b) (w 0x10341dd456f801a 0x1e14365870e881b 0x129c3e685d106a6 0x16be246863b0442)))) (q (q (q (w 0x179e05083470c29 0x1b14193870f02f2 0x34356856f0b5e 0x144c20a88988adf) (w 0x234a2d7c1270906 0xde43b845ef8ef2 0xcac15387ec8d33 0xc0425a878f066a)) (q (w 0x12a42af85c70b9a 0x1b0606e83190442 0x129c04884411151 0x15e42bd859d0ba2) (w 0x9c22bcc2210656 0x15dc3da823b031a 0x17c42ca858b0ab6 0xc5e18083170702))) (q (q (w 0x8641d8811d0f69 0x15fc2c187470b4a 0xb1438f82a7066a 0xa541c683170c3e) (w 0x1cbc46285230af2 0xf5c1ec83e507c6 0xc6c1b2836b0d82 0x3743318319116a)) (q (w 0xc9c38780550442 0x189c2b787330c76 0x86600686ad0f9a 0x148c27a82990af1) (w 0xc641f283e3118a 0x1e1433d832a871b 0x12a42e685d10f1e 0xc641b3836b071a))))) (q (q (q (q (w 0x10c1f6438d8442 0xc5c28687df05ea 0xc27c85f10602 0xa6402783e5058a) (w 0x13fc39d84a9052a 0x124415385110e8e 0x16542c68441091e 0xe341be87ff0f06)) (q (w 0x2ec11080dd0632 0x18ec193870f00aa 0x28c04c87cd0c4e 0x343568219014a) (w 0xe360738050862f 0xf642af830b0be2 0x86404c83170e5e 0x884193870f01ba))) (q (q (w 0x16210cc7cd0c76 0x1b40378313115a 0x9fc1da822b00ba 0x36c2f887a7035e) (w 0x95431d866301a6 0x6c436a84c880b3 0x1741da406d89b6 0x17c40d7827f00de)) (q (w 0x1be33183010616 0x1bc2af88570855 0xf641ab80e900aa 0x22d41b2806d0e5e) (w 0xc64196832900b2 0x16612a870f0cc6 0x1b1402c80990bcd 0x15bc39983270432)))) (q (q (q (w 0x185202cc00d0d5a 0x42c23f406d86a6 0x13441af421983a6 0xdb439983650cc6) (w 0x9c218bc319116a 0xf6c2ad87b5046e 0xe04215859507ba 0x11fa138c30b032a)) (q (w 0x1740ce80cf115a 0x5b413182710be2 0x1cbc33182110b86 0x9c42f8405d80aa) (w 0x170c02e816d01ce 0x17639786630422 0x1e4a10cc219081d 0xff40e9865f020a))) (q (q (w 0xe042c785750852 0x39c2f8830b032a 0xc5c397805d0432 0xd9c1b58733092a) (w 0xc6445a836506da 0x17631d80dd0cc6 0x1634138c3730979 0x1b341b682eb10aa)) (q (w 0x37418c823d0d96 0xd5e1ba85c4862f 0x134424b82e30712 0x24427e83170e66) (w 0x18ec33185c3033e 0x163427e8270862f 0xdb417588550122 0xc6411e86cb0d9a)))))) (q (q (q (q (q (w 0xdd4264427181ba 0xc5c131841106c6 0x134433182e30b86 0xde431d82710e66) (w 0xdd417442eb8652 0xb8c175873506c6 0x9c4399866309a2 0x18ec02e80a3014a)) (q (w 0x9aa175c32906f2 0x13d43ef88c5046e 0x2441ee83db09f2 0x17c418581951176) (w 0x170c0b6840f01ce 0x18ec06e86630422 0x1b6c153803a84d7 0x7040e1878302ae))) (q (q (w 0x75c46281050216 0x196c14c84f503a6 0x22ec1c083db0b1a 0x86407385f10616) (w 0xbac397805504d6 0x17404c80a3014a 0x198c18c863b01ba 0xdb446c873c8077)) (q (w 0x12b401d87cc80bb 0x1cc43af86ad0c4e 0x1c3c076819a8077 0x862076c6c50cc6) (w 0x66e18c88b501a6 0x66c1b684d30e65 0x1b143e6819b845a 0x862076c73101da)))) (q (q (q (w 0x3b4050861501d2 0x1cc401d86c5045a 0xee00686ad00b2 0x12c0c1817f0275) (w 0x11413186db099a 0x8cc0b5839a80b3 0x11dc0ec885d0382 0x1b6a10cc4a1021a)) (q (w 0x30e02280c30096 0x994086821903a5 0x9ae14a85008433 0x86601d82190e31) (w 0xd94025806f0ee9 0x103c02c872f08fe 0x1c3c33180e905fe 0x218422d845f04a6))) (q (q (w 0x9fc1da840f08fe 0x5e439980e904aa 0x43430e83530e1e 0x1f3433180f7034a) (w 0xec38c800d0d5a 0x30a02cc2190d8a 0x28430a80e90c3a 0x86436280590132)) (q (w 0xec38c800d0d5a 0x1cb4255839a80b3 0x43423b81d310ba 0x22d41b2836d0e66) (w 0x18ec0cd86c501ba 0xc9c38787cd0632 0x16aa037c7310e32 0xf5c2c683a10efa))))) (q (q (q (q (w 0x1cbc18588bb0702 0x217402788ed0be2 0x43431d80dd08ee 0x66e1f981568187) (w 0xd4c38783190185 0xfcc07a40c38132 0x8b407b81a5109a 0x28430a80c30d8a)) (q (w 0x43402c873100de 0x198c356803b0e32 0x21340cd403b801a 0x50c0bd85c30cb2) (w 0x105419c4059827e 0x30e0ce814080df 0x1cdc16381a109f9 0x64c0c782cc81eb))) (q (q (w 0x3de10188b30606 0xe520cdc3550075 0x1f6c02c42038b3e 0x16ec1634059821a) (w 0xb3614b82028433 0xea175c5bb058e 0x47c0f842ff86a2 0xa6439d41f18556)) (q (w 0x1e7c17985d904f2 0x7fa18bc36d04d2 0x171c3ac85b703c6 0x17fc27386130a12) (w 0x1e040998383062e 0xdb423683190c1a 0xff405280a3091a 0x22042d641e39136)))) (q (q (q (w 0x12343cf85d90e8e 0x10f41618794862f 0x17fc27381b10a92 0x10141ff8613062e) (w 0x28c05283fd03c6 0xc640bc836d1136 0x342fe803b0c4e 0x66c30486170c16)) (q (w 0x3dc2f941e385fe 0xff40ab875d084a 0x11041c1813300de 0x16141958393052e) (w 0x16342d885cd0f1e 0x404108854f0952 0xc640ec81d70b92 0xf6432585ff0bee))) (q (q (w 0x11b423d88c70c26 0x101c452814281ef 0x55c08281d302c6 0x11840e081c300de) (w 0x23f2037c5f701ee 0x20c2f940f7808e 0x684247832b0cf6 0x16dc3c787850e6e)) (q (w 0x17342e884b50b42 0x6d410884a90b8e 0xf6418c81d903a6 0x5b40ab41a1870a) (w 0x87c0eb87b50382 0x1424254848f0422 0xa5c39b85770b9e 0x80c2bf85970b3a)))))))) (q (q (q (q (q (q (q (w 0x404082854f11a2 0x17f42fb83190342 0x184c1ec864b0bfe 0xe14236847b118e) (w 0x189c01d806f0c1a 0x78c30c819b001a 0x182c17f86090c2e 0x5fc09e406f8336)) (q (w 0x74c09985c3061a 0x29445a416d90ba 0xc6404180dd04e2 0xb120d0c5f306da) (w 0x243c45382c9054a 0x101c15a83bd02fe 0x182a0bfc047025a 0x197c3bf41e38342))) (q (q (w 0x17fc11684e10407 0x133c3bf41e383c6 0x78c30c827188f6 0x189c2fe860900de) (w 0xbfc01d819b001a 0x244c15e80f280df 0x704082815681e7 0x3ca0f1c1d703a6)) (q (w 0x5e427840f388fa 0x342e080a10e16 0x5e603782ff0336 0xa96006819b0b81) (w 0x1ed427a823703e1 0xdac1f283e3118a 0x12d42d080f4861b 0x12a42af85c70722)))) (q (q (q (w 0xb3207ac3850632 0x87c0e987b50202 0xc3407a8211042a 0xc6445a836b0636) (w 0x3c417540f5870a 0x51411d81f109f2 0x234040838501ea 0xc6445a836b0636)) (q (w 0x13aa078c0a101c6 0x1dfc13280f30b5e 0x3d601480be81e7 0x141c28f84b50b76) (w 0x157c2e985c70da2 0x284071831b0952 0x51410881e2828b 0x18fc463863907b2))) (q (q (w 0x3c4390863301e6 0x11b434280890c4e 0x38c18c88b506ca 0x5e438582a50142) (w 0xec0cd82ff00de 0x3c603780890c62 0xc0c079c2a90571 0x3c431e414586d6)) (q (w 0x1a1a078c06f0112 0x5e407885050c96 0x172078c03b00de 0x1c2c2e081798142) (w 0xa9606a862e83e3 0x5fe23e88cd02fd 0x7c60f882710a09 0x122c15cc22d0cbd))))) (q (q (q (q (w 0xb3623687610d72 0xdcc0c882a9058d 0x16ec35e83ff0cc2 0x1ec42bf802502fe) (w 0x1384361873d0d76 0x42c3bf88cd0142 0x169c0e9865f0b82 0x22403083cf0bba)) (q (w 0x11b431383190652 0xa020c8c36d04e2 0x18040d88105048e 0x1b1c116848b0cca) (w 0xb340c886690d92 0x3c4250827103e2 0x11b400682ff00de 0x20a2006c03b0336))) (q (q (w 0x10ca037c39b053e 0x1d5442e80f18582 0x6463bf846d021a 0x11b41c380f10ea5) (w 0x66e1ef82f881e3 0x11b40ec845b0321 0x646006803b021a 0x1a143aa861d0519)) (q (w 0x64402c8047009a 0xee01d846d001a 0xee01d87230f56 0x9ca0c8c4670fa9) (w 0xa7c1ce41f1831e 0xddc1ab42cd87d2 0x5040c084c885d7 0x8a42e187990822)))) (q (q (q (w 0x198c17182eb05d2 0x231a171c72f00aa 0xfbc12342e988f6 0x8b414084af035a) (w 0x23343f281b108ae 0x24c31d42f988da 0xc361fe83bc85ff 0xea18bc12b0521)) (q (w 0x13041d1435785fe 0xd7e09588e903ee 0x219a1b9c0e51175 0x23c30443918b36) (w 0xe860bd8136873b 0x23c16dc35505b5 0x17fa01dc3570076 0xd5430b435786aa))) (q (q (w 0xf3e3b586148747 0xf6e39c875b11e1 0x186a1eec311087d 0xd5430543ed88d2) (w 0x10961aa860887e7 0x502214c4690f01 0x10ae09585cb057a 0x10ce15582a91139)) (q (w 0x7da186c2a70619 0x4ac488864f030a 0x3940ca82728883 0x117e05d87cc88af) (w 0x122e08f82ab10b5 0x1caa255c2370d51 0xd541ce44ad848e 0x12be1aa85f2873b)))))) (q (q (q (q (q (w 0x1a92260c3550c19 0x122a266c61b0f02 0x26415d448b814a 0x12d42d087590666) (w 0x131417e86888577 0x8b410144d3892a 0x8b447342038bf6 0xff409944ff8cd6)) (q (w 0x143642888b48a03 0x80a291c7d30fc9 0xd5427085f30126 0xbe617c86648407) (w 0xbe215cc2b91095 0x188417cc4e1045a 0x148c101838b0572 0x152604782028573))) (q (q (w 0x1a4227fc45b09fd 0x8b43d942f985f2 0x119c27f82f90c42 0x80c15c854908b6) (w 0xbfc101c7e50a46 0xa8c089839e8573 0xdec21084b88227 0x12d4413858b0bba)) (q (w 0x103c04c80ec85f3 0x1a5c25080e90cfe 0xae610186150572 0xeea1bdc0550fb5) (w 0xdec2fb440f882a 0xa8c08788f886f7 0xbfe17f86968843 0x23c15c44ff8406)))) (q (q (q (w 0x3b605080ec8a47 0x152610182b90942 0x4ac3e182451229 0x1524356454f837e) (w 0x19fc10186630a9e 0x80c38f85230d2e 0x9163e182448a93 0xa0412280ed0d59)) (q (w 0x1c641e1872f0362 0x1284291869711be 0x19fc01d86630572 0x1c62076c2030e4a) (w 0x19fc01d88df0786 0x138c397872509fe 0x3b6101854901da 0x80c076822d05fd))) (q (q (w 0x916091814081db 0x120c0ab854d081d 0x80c07686c48573 0x80e12d815681db) (w 0x10da207c48710c9 0x10fa27fc18302f6 0xb4c1cd82bf02c2 0x46418642bf907a)) (q (w 0x12ce12d84b2861b 0x44a291c4150c89 0x121c406411388ee 0x25e20d80968a93) (w 0x18a214ec2890539 0xa2c13c454d890a 0x78e0d681e284f3 0x245a2a0c6850a81))))) (q (q (q (q (w 0x116c1fb454f8516 0x66e1e3819a87ef 0x5d2219c28b0865 0xa2c25e40018002) (w 0xa2e23482be82eb 0x5d215fc0fd07ed 0x11f446641759112 0x12f640988ca87ef)) (q (w 0x15be30a80d50c75 0x15de20083ff04f1 0x17ca2bcc5a90761 0x1722bdc0dd01c6) (w 0x189c311863f1002 0x216a046c089011a 0x112605085ef0892 0x17e22c1c4cf10fd))) (q (q (w 0x166e1aa83c5878a 0x39418584f708ad 0x5f41ac84c881cb 0xf9c3ce843706c6) (w 0x11bc2e184110e26 0x19fa1acc4d1092a 0x104c19c43638b36 0x146c07a4339870e)) (q (w 0x154c2ab8745096a 0x1f2c0df80c8886f 0x18c23386850902 0x682064c5c106c6) (w 0x1c5c04683f30c1e 0x116c0ec810d0e16 0x9c423381cb119a 0x189c1b1806301da)))) (q (q (q (w 0x1c5a046c0c903be 0x1c320d0c06304e2 0x12fa1f9c61302f2 0x21543ac80a50aee) (w 0x1b2c06e858b116a 0xc6403985f30122 0x3b40bc836d047a 0x4340bf85b880e7)) (q (w 0x18340b6810b00e6 0x119c342832902f2 0xd8c03180ed04e2 0x2340d083f30e16) (w 0x182a039c0ed0192 0xa320b6c70502f2 0x187402c82a3008e 0x38430740598df6))) (q (q (w 0xf0c00683cd0e12 0xfcc039805902da 0x1a140e5808d0342 0xd8c03180ed08ce) (w 0x361a883550192 0xb8c3e6407385fe 0x1cc006841d09a2 0x343e6408d86c6)) (q (w 0x170c3cc82448193 0x5b623987cb0452 0xcac27e829702e9 0x22d43be8759014a) (w 0x3742c6858b10aa 0x18ec04880830d96 0x1540b686ad047a 0x234399836d0192))))))) (q (q (q (q (q (q (w 0x1b6418c80590e32 0x1c3c1b180ed0cc6 0x12fa046c073001a 0x10ec2bb86ad047a) (w 0x162c04c802b0eb2 0xdb43658855116a 0x29606e83190e66 0xbd40ca804300d1)) (q (w 0x14442f8850b0606 0x165402784ef04f2 0xdf43c180990056 0x78a021c6d9116a) (w 0xd94289804f8b86 0x37405284950086 0x1f3404480910106 0x1c641e1871f0c76))) (q (q (w 0x11cc046872f00b2 0x3b4331831900e6 0x1c3c39283630076 0x343e68353001a) (w 0x170c2088434801b 0x13441ac846f062a 0x1622021c3e7092a 0x71415c4059816a)) (q (w 0x4ac12c891508c2 0x1ce0c2864e80d3 0x1b82046c8350e65 0x13843c040a586a2) (w 0x3f407d81fc8193 0x3ee179826c81db 0xa4202fc05f019d 0x4ac1d2835f0cba)))) (q (q (q (w 0x22f40b48116819f 0x5f40ab416d827a 0x5f61a486ec82eb 0x5fe149828f0b95) (w 0x5fc12b810711fd 0x2442083c0b50166 0x59c0ab407380e6 0x84c10e87de832b)) (q (w 0x1f7418687908343 0x954269415d82ba 0x12d43ac815c83c7 0x20aec36d0142) (w 0x629884f90a52 0x7da109c0870c75 0x84c34b421d806e 0x33e067861a8453))) (q (q (w 0x84a114c34b0451 0x21c006862b0696 0x914114868a848b 0xc741b84229801a) (w 0x8a4006876884db 0x29e05580a68453 0x190a055c5350535 0x120440e427986f6)) (q (w 0x7b422385788523 0xa5e224844b10b6 0xa5a14dc37707a5 0xa6c10142978142) (w 0x110c15d420391c6 0x6b4323429b8f82 0x9bc0c984aa835b 0xc7419a42b984ea))))) (q (q (q (q (w 0x153a04ec09d09fa 0xaee19883330056 0xae40d0823b03e1 0xb5a171c53f03e3) (w 0x9c27a40a38146 0x6860d082b885af 0x16214dc7590535 0x13fc3f540598166)) (q (w 0x3e407f87e88573 0xc3c188800a81ff 0x3543e281a085e7 0x1b5c0f383b281ab) (w 0x3d406a41a18b42 0x3d60d787ba81ab 0x79e0cc84f30a6d 0x28407088d9116d))) (q (q (w 0x1f2444240e186da 0x12ea17ac12b06be 0x12043eb42ff8f42 0x90c08e8390861b) (w 0xc3e11381a2823b 0x19cc18ac00d0ce9 0x6600c80be863b 0x47e08f82ab052d)) (q (w 0x146c04d801909f9 0xa5e2a985570e8a 0x162c05f806506fd 0x19605083210a2e) (w 0x7bc00c82d7017d 0x1654283851f0136 0x1941b582c70356 0x8540c685310a6a)))) (q (q (q (w 0xc6c1378273043e 0x9c44e40658142 0xdac00c80bf0356 0x146c3c2809b03de) (w 0x155c2ac87450642 0x28418d80650aa6 0x26e062823280cb 0x31634f800d0d39)) (q (w 0x4bc2928185081d 0x12c0bf418d8292 0x29c095813f0ff6 0xc5c25b82f4814f) (w 0x238441e4273890e 0x6b2163c469073e 0x6b6323822d08e6 0xeb20cbc53b032d))) (q (q (w 0x1b6a156c3af055a 0xb5e00780090026 0x3e407e846d03b1 0xd2c047865281f3) (w 0x2400980f90b7a 0x2613c82d7001e 0x1062007c089002d 0x5e1df83b90306)) (q (w 0xd542b6800f0b71 0xb2c16782d50696 0xcd2007c6db0012 0x94c11940f98886) (w 0xb1207ec20b0292 0x8416242538626 0xe640b482e5022a 0xd42da40218b32)))))) (q (q (q (q (q (w 0xa01ac1bf10e2 0x2c007400380fe 0x16602c81fc84f3 0xb2e24084e7107d) (w 0x13ea167c3e90731 0x1e5c0cc42d58436 0x51c27c8539013e 0x9d413781710fbe)) (q (w 0x51e23488f8813f 0xf720b8c221103d 0xdb444b419987e2 0xb9645f877685af) (w 0x94217ac445113d 0x6140ab42518652 0xda424987c08627 0xc5e2b0855d0a7a))) (q (q (w 0xcec0c6881b081d 0x10f40b58312831b 0x220a189c20b087e 0x4ca198c3d90786) (w 0x1a2a19dc47b1076 0x18e128869700c6 0xab2128c4810f0d 0xab62d08759062e)) (q (w 0x7fa18bc21105ad 0xdb405081398272 0xd661f484e883ff 0x1921afc0f9094d) (w 0x584034406581c6 0x118c0f9833c86c7 0xcf6268875683e7 0x5d2001c08b0005)))) (q (q (q (w 0x202a0bac20b02c6 0x37449343698216 0xdee42f876886e3 0x6f21bfc8050756) (w 0x6c03a820703ca 0xaac2b484a7039e 0x1da41d683190e7a 0x1d1c1b6848d0836)) (q (w 0xdfc2d188050bb2 0xe9c1bd401b8bb6 0x7940e681bc839f 0x129c14c8075040e) (w 0x1cf415583950ad2 0x1da41d6801b0632 0x123420d837f039e 0x17643a3874306da))) (q (q (w 0xe142ed85a3100a 0xa6406580968037 0xcac2538075039a 0xdf439e82ab0ad2) (w 0x1df43b483b10632 0x168c40285d90e8e 0xe142ee87850bb6 0x1da418c838e80eb)) (q (w 0xdb4246801b00ea 0x6e2ec87470efa 0x1d624382b507a9 0x80204bc3251005) (w 0x121c0978645030a 0x4be10587ca8197 0x11dc097807910d1 0x119410787ca825f))))) (q (q (q (q (w 0x6fc1c38487025e 0x884315412f88ee 0x5ac0ed41858d6a 0x44623b81110736) (w 0x4440ab80b30195 0x6fc1c38013025e 0x32e1c380748027 0x4c065817f0ac5)) (q (w 0x4e00483870226 0x1062065c4770e91 0x181a088c49f05a2 0x1bfa089c605001a) (w 0x16fa097c6ed001a 0x23a40fb8141038a 0x5fe09580a700aa 0x7b20afc20502bd))) (q (q (w 0x322090c1eb0242 0x11e43de40c988ce 0x1160748044837b 0x9ca0e6c469059d) (w 0x5d418941cf83be 0x57e1e3815e83b7 0x61a055c3c90155 0x2c40bf41878012)) (q (w 0x29e32680a7021e 0x1d414780771229 0x246c220812b00e6 0x3a03bc009070e) (w 0xd62058c1c70842 0x87c06f417f853e 0x1a540bd83ba81bf 0xcca0efc48308ba)))) (q (q (q (w 0x1ddc2ed80bd100a 0x2f61b683ff0f82 0x52c0a784170a99 0x7962468508829f) (w 0x1e8a100c2a3073d 0x1e00380b9020e 0x11840e281a50855 0x41e14f82528173)) (q (w 0xcea0d2c24d0b01 0x131a103c4d50812 0x1cc2107c49906ea 0x13c430b42538746) (w 0xb8a139c73106aa 0x23141be428f8ab6 0x4043f7429989ea 0xf640eb81d90422))) (q (q (w 0xd9c3688380859f 0x14bc081431386fa 0xcee07183808207 0xd661ec88a10da1) (w 0x227a0a6c36d0299 0xc4a0dcc2150372 0x156408d8785052e 0x2840c784c30a2a)) (w 0x11b81c6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4516322870451773115206901572833039801252888580),(1,1769950940997296134),(3,38385799254702364366471959571600556165),(4,163),(5,119860593524869),(6,16979255381),(7,9798992004),(8,119860593524871),(9,127008962437301),(10,119860593524883),(11,76775866424604137023455430),(12,1261025489527685125),(13,948300458099523999769880616984),(16,41875631369448579203028976807133380773),(20,103374594950219900188172295),(26,1148524020133961863),(29,761166618121920597),(32,2435051291319650533380),(33,77078356138427325426868386),(34,106114214731911),(36,7674638256168252833925),(39,9335151479123592159394),(40,87971199107217),(44,76775866167869817178062974),(45,1216014784571498502),(46,38386973832974677137874966),(47,8191286718314249896081),(48,129661980063564547953958937),(49,1474612),(50,20771337609743961784390301034488209425),(52,9408879909722651959458),(54,16644841496),(55,623995533130296754882104238244),(56,1585329197751574560),(57,76775645023141754001875113),(58,127008761110663),(59,76775645023141753464889476),(61,959366236768223379),(70,17046683732),(74,382845004613591063),(75,74357940935341589365407891),(77,9298023808193461969043),(78,1012738318503066872746860396548),(79,239478005787934450217542915456459301486157282133819396),(81,14647106643980540108804),(82,136903425523796),(83,69823915556322338925649984),(85,33854018585804027250196524),(88,73752998423679365465579654),(92,8523265057399223165090),(94,314473646385412920766337007641),(97,788222854663643272),(98,1139528367697477686),(100,139104932913345),(101,1085493419445756077),(103,9187577554022310420630),(106,2096693380652512734807619436242222704152742674994162769942),(111,11806479192864682352657),(112,38387195238940657437827097),(114,508960088569397265),(118,135252212474006),(119,2576128490155799620174094440783916),(120,77682782190776390266560681),(121,255044968012293734397450125334),(122,869299194304995473),(123,127004935749767),(124,1540298698364862486),(125,2251609936497299083896645445173292),(126,1148556456263917743),(127,15369674915),(129,262470492258846274375257702404),(131,1031437027898433672),(136,76776087835077566113726638),(137,1139528367697231896),(138,810742502202318980),(139,1026919682631049348),(141,18777495616066587975034590444067872793),(142,314473646274736963223181254703),(143,3837386685925652897799),(144,93702598165046504173256710),(151,139104865665236),(153,1121527164602957921),(154,186922815889476),(155,1035927981531652230),(156,38388006882169101574660118),(162,34155954870289456265691158),(163,1121523316177797284),(166,38388006895679900658098201),(167,5172633491494854327308035040927906),(168,314473646385412919117069566022),(170,215421214167891416914290016281),(171,102266259734690),(174,124830113842983000930181145),(175,32945590051500394952376348),(182,8744783610621226983590),(183,14094708658021262041135),(184,4686035980413466574877),(185,1720444884831576111),(186,105016045478050),(187,9445881521098123124919),(188,38386973832974677137874969),(190,16644841556),(191,1099010815733571789),(194,954868682508107837),(195,77380661375799826956157078),(196,1153027619626958993),(198,76775645023134057957351590),(200,17114833145),(202,851282595832701090),(203,15089724909611687182352),(204,1153054009516753069),(205,309519165997544756919495245870),(208,1022571721747150195295640870967),(209,1085473625552068770),(210,1121502422369714329),(213,1585320400316006417),(214,139101174259764),(220,37781330218942360132517910),(221,138555176222816),(222,117110606307475),(230,9187564042126802657476),(231,9187518980837935956118),(233,12617949348),(237,9445818447611515347106),(238,14093884496543895789647),(239,77078282337941328869294242),(240,124826092322162295106363431),(241,9445881522749001294017),(242,1711437685778686053),(243,33853833920188962826453008),(244,277330608654923736974124138512),(248,1000352269977598010409147957277),(249,74357129229051205103542439),(251,104465886920854),(255,38388006895679900456771609),(256,1099004218327728261),(257,9445881516149313994914),(259,9408961006405741428833),(260,262462330902642123870004674578),(262,119859452272786),(263,1153061708849963198),(265,16643432473),(267,314474552673922235021151223861),(268,262470492295739762522475143174),(270,896320791733649543),(274,74356059200793093166407842),(276,16980017239),(280,14093884498193834369118),(284,96718677692073663508422681),(290,139094059819033),(291,106115691282594),(292,1148524020670759074),(293,1008906931979452512),(296,1121514517668749490),(297,16912449560),(299,105015642783906),(300,1148522920622260386),(302,95119098560645),(308,38388006895679902000398401),(309,1878109354898137148),(310,1540282755446136851),(312,140204713124021),(313,16912449621),(315,1062975419496824969),(316,981897982155833478),(325,633900564638779330363789836456),(326,887298196832829572),(327,589387837002664151426275704592225465008157),(328,136905774383158),(329,124804368744580),(332,58488181990140950046975194948603789316),(333,1022593785491953435013056020567),(334,3689691126247949647876),(338,1008859097451470873),(342,37726427264749947154101270990001396369246539841602),(343,1468229558850871302),(344,140203236540623),(347,1035950524204638342),(348,77380144848935421862027400),(349,6936846558568276579038940627583052),(351,77077913330979720920457388),(355,75264081897717705106325636),(357,1121528813735911607),(358,132506520756388),(359,73751153519556523247591525),(361,73753182891143742128226472),(362,37781330218939061262123040),(363,4686035998007800332320),(364,15436906723),(365,136894902345752),(367,15385147574503101579341),(369,435580207154399965940830382033066233430045),(370,38387453493361539138453526),(372,140204444647665),(373,140204377366732),(374,1144031964371361887),(375,1148553160883421371),(377,132505782591621),(378,37176867309135595300978710),(379,77380624486822979638263982),(380,103670075054450457950560350),(383,1445725307562475582),(390,1121502422369714326),(391,8892199942172083364002),(393,1010265461698437987236072407072),(394,139102583586901),(395,6973441285740873572384),(397,436899197472735254),(398,139102583947432),(400,15237433991081979469849),(401,74357940935341591244529842),(403,16644841557),(408,13134644792563942072388),(412,1148554809681158351),(413,1585320400517603353),(414,1148557009375371469),(419,106114214731926),(427,136902083084312),(428,8276163990502839726534314276036674),(429,75566940623001156706558099),(431,114860570999333975805624342),(433,77077544220450713630974114),(436,1121496924677283973),(440,4612235510914549817373),(441,4169450606599229415441),(452,1153061708514320560),(454,10268885137),(462,1121519458960711733),(464,1035927981732978822),(465,138555176222744),(474,869298644079460514),(475,131404995559591),(478,130857387475110),(480,140204444623077),(482,11275534421),(485,227056332455986),(487,16643784728),(488,14093884496544365289527),(493,38388006895679900658139191),(496,6896234692501102830416671679938583),(502,140754200338615),(507,139104932995303),(508,1135039063399170220),(509,1135037413527748780),(515,127005405552775),(518,9076883578784056729766),(524,1144046262788145326),(527,9298257997024627957938),(528,1099005318040723589),(529,314473646385435442613838397520),(530,136904230830104),(532,140754200355045),(533,1040455771018887337),(537,262474421489161483201370275844),(539,97019507005258390101475335),(541,1040432131384615062),(550,1927607717301207090),(559,16643694617),(568,77380661434360918514974908),(575,136349710737540),(581,3800421137435417001991),(587,77078356138423477673042082),(594,14020088513050138124341),(597,14905446628856175190060),(598,77378373736312819101745312),(599,16710336536),(600,819754098429173814),(601,140200551743650),(602,3383639),(606,75264709109552351511199879),(608,136904633532440),(613,1121499673590669476),(614,1153058410179903542),(619,1148522920622260288),(623,1396163717401862163),(626,104465886945415),(633,1751958533056086060),(634,1787965337157812228),(640,1121523315975774305),(641,1148553160883396798),(642,139646433140761),(643,3547447),(644,1711436586065731685),(646,58032018433238699270676502),(647,3318031),(648,3547409),(653,3449113),(654,3514649),(655,3547417),(657,1148544913941913775),(661,30830043577577798159613956),(662,25502392427),(665,136900473200726),(666,1842030525603495980),(671,14942340130748496445506),(672,1108019661034135702),(673,3416373),(674,314474553079800153585719427120),(676,1085494518957400239),(679,32040297760945562395926534),(680,136901815623861),(685,3547457),(687,4612172460518827065376),(690,314470321470415540720478142508),(691,1878068121400131634),(693,14610298737421724516418),(695,136349642924065),(696,5172638446277990141194655717916862),(697,100061262823449),(698,3481969),(699,38387564236863727164506116),(701,83569393803297),(702,16711483488),(705,1148557009911996597),(706,3449189),(712,3579028674008131698720),(713,963850593599782998),(720,3383655),(729,131948912222233),(732,684627416702812184),(737,1139514621721690274),(740,134152566751405),(741,1040455772025577641),(746,139652204838937),(747,123151745458201),(753,77380661402821424854696098),(762,1148554810352263394),(769,140204578439349),(776,77078097884006443927306402),(781,140754200461495),(787,67),(795,75262642858011976906588310),(800,100617059352726),(804,140204444623079),(805,140204444229813),(808,9408961006405741690977),(810,9224493560170953719986),(811,15385147566807795408932),(818,77380587620358628872519861),(819,4612235510912603635741),(824,563012080190726176),(834,16376045731),(835,105558821044249),(838,123159530176537),(839,1153054011731583152),(841,104465886920839),(842,1148555905367113890),(844,1843224),(857,134153036587189),(867,141295700901952),(870,572010485097414688),(872,123314603042287727034376258),(873,4686035998008270110752),(878,1148544910854865062),(884,131951596798037),(901,123155503644757),(907,139648178307157),(916,208924121587772),(924,208915733127228),(926,1540282755446382614),(927,1878069770868924493),(928,226505905651744),(929,3416421),(930,3383607),(931,3416445),(933,4612235516962065334304),(934,37783433323428041827393568),(935,14093884498193834369086),(936,13023973324872827199510),(940,3383679),(941,3137917),(942,37783433377478385121165392),(945,12885590080),(946,1253460),(947,136899398893592),(948,688152),(951,10201333784),(952,786456),(953,9408947493957323702462),(955,4686022494356415168544),(957,140200014921878),(958,3416405),(959,140754200477877),(960,140754200461543),(961,3579091736498885148704),(962,3514721),(964,636364051456599911014700556424),(966,235303877951548),(967,3449173),(968,115465033918161135642271766),(972,1085469776657326242),(973,117653516230681),(975,14093884498192558989367),(977,1040435979809603753),(979,16644120592),(980,1253404),(982,9335137974922853712048),(983,1153060608666992819),(986,262470492037476332793191841836),(988,16980549684),(994,1823994134915129350),(995,136351724003460),(997,134153036554421),(998,16644243541),(999,1253462),(1001,139104933036225),(1004,1085473624411111560),(1005,11342733448),(1008,14020088513050473963580),(1010,16711680064),(1011,9445818464102981640328),(1013,1085473624411127944),(1017,8855464076159572877366),(1019,1855518784765788192),(1020,1121523316177813670),(1022,1540278906014556182),(1023,4612235510914549776416),(1026,3449175),(1034,210565000568892),(1035,188572754493472),(1036,4612235510913610252320),(1039,4686035980413802307616),(1040,11806488200064608370720),(1041,4686022487209387999264),(1042,75566866777478066511241399),(1043,3514711),(1045,1711436586065338413),(1046,28412966863738020437475350),(1047,139104932995255),(1048,8855473099851636269140),(1049,16711483476),(1050,139654687866964),(1051,14227513369),(1052,12987016787982039588881),(1054,1121526064957112516),(1055,140754200477925),(1058,14020097521898996146236),(1059,1098981675453816996),(1060,208923115102330),(1063,176480005750844),(1064,105559626096665),(1068,1585320401456832537),(1070,15235195044),(1071,12618144956902162473030),(1073,1108016912255041711),(1075,13208364209916567396390),(1078,1107986125593821247),(1081,1121500773102297223),(1082,115457101809203891151839319),(1084,140200014946457),(1085,9445818439364506919072),(1087,140754199961781),(1091,9445881489759759950000),(1093,108312969494662),(1094,1148557009375109293),(1096,1153027619290603581),(1097,136355616866513),(1105,37783101119884784417742880),(1111,981902380739747991),(1112,37783433354953239218593817),(1114,3579091736498884837398),(1116,4612122919273859874848),(1118,96768366002309),(1120,37782510954693659118010390),(1124,1121526065091354820),(1125,9187519006128649724039),(1126,139104933036273),(1127,1121527164602982497),(1128,13134590746619634556964),(1129,12617964804669589348377),(1131,1585320400517308441),(1133,9445881516150320775343),(1139,136901815607474),(1140,1040432131183288470),(1141,140754200223925),(1143,140754200354997),(1144,115457101809195093984813111),(1149,11806353092076257116189),(1151,1040432130579267720),(1153,125906363785380),(1154,160532187676709),(1159,1144046262788145329),(1160,1071983720276615337),(1162,1040435979809603750),(1165,1040457421293019305),(1166,4686036005155297280032),(1167,981897982155882520),(1170,14093884498193632993367),(1172,1540340480276619286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721055,get4 s2721055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7aa14bc0a1086d 0x7ae3a284b50ffa 0x129a1bdc3f10871 0x59413b415f82be) (w 0x1a4084813d11fe 0x2092034c12b1236 0x13ca084c1570d2a 0x7414e413d8476)) (q (w 0xa763c483b484ef 0x139c141830f0509 0x11cc35981a28507 0xed403141a3845a) (w 0xdfe1168062861f 0x1ca065c3870195 0x1a6095891500d2 0x3a039c60300c5))) (q (q (w 0xd0c37e438f8152 0xe5613986ee8723 0x139c43d82470505 0x1baa141c46d0d0a) (w 0xe9e37483998696 0xa0e1aa80630506 0x184c1a5808f0dd5 0x6521d6c28306aa)) (q (w 0xb0c3f587d90302 0xa14143820b03b6 0x60627381b10012 0x6040cac08f0ce5) (w 0x76e1d682830696 0xd540ed81810bf1 0xd0c18a4181875a 0x2ae2b280aa83b7)))) (q (q (q (w 0xb0c21787e707f5 0xd2c41b420b8622 0x11c08b87d88507 0x343154005800a) (w 0xb0c15c42858c5a 0xa1e0d8843f05ee 0x5dc0b580cd0c6d 0x11c09b8887049e)) (q (w 0xadc17382c4819b 0x5a430883fb000a 0x10f40c180cd0fb2 0x240d8820b02da) (w 0xf0423d84e70686 0x1617484510c92 0x92408b820f05e5 0x59c12a8280819b))) (q (q (w 0x10fc16187d9019a 0x72c23d83c1000a 0xd0c08981b10bee 0x208a002c4e70696) (w 0xdb424682d71122 0x44c13980050c32 0xd0c30486050c0e 0x34c1a881b10696)) (q (w 0xd5414185f909ce 0x84447340058302 0x116c13980cd85ae 0x181408987710c32) (w 0xd2c325877f0c0e 0x175a09bc4e711d6 0xd440698137019a 0xd2c1ca877f08b6))))) (q (q (q (q (w 0xa1c33940cd89ce 0x1b841b6874b07ae 0xd44069848d019a 0xe5423687810c96) (w 0x4dc2ea84e70696 0x336325834b01a6 0xdb445a84431045 0x1bc4370823502cf)) (q (w 0x31400682810142 0x3340d6822d0346 0xd2c1a8864b10fe 0x34c031813709ce) (w 0xd540c08005065a 0x5ae3cd86de819b 0x4dc06688eb0696 0xd54273800500c6))) (q (q (w 0xd541d3818101a6 0xd1c022838e800b 0x1cba066c1d30216 0x136420c40d3800a) (w 0x13843bf413789ce 0x3161a180c482db 0xd5425841778696 0x5dc34e842901e2)) (q (w 0x1a020bbc66d0696 0x4cc1f684310856 0x10c42154181870e 0x232a0c1c38707da) (w 0x222c11a8131043a 0x18c0da81c705aa 0x12f2098c1010026 0xbfc11c41a388fa)))) (q (q (q (w 0xa3405981fb046a 0x23424681310346 0x10b441e839b0046 0x17d41fe846908fa) (w 0x38c04783870266 0xa2a011c01300c6 0xe1c09980130306 0x25e04b80148263)) (q (w 0x55c04b82a30519 0x11f409883eb07d2 0x4cc205854908d2 0x8c1c38075070e) (w 0x1d6449286de8263 0x129423285c7063e 0x55c2468323093a 0xf5c1f5808d0016))) (q (q (w 0x4c446482c7039a 0x17d41fe846908fa 0x4cc0c1840b0a92 0x4c031808f070e) (w 0x55c1f5828a8017 0x1524011800b038a 0x4c1c381330306 0x2c07f86528017)) (q (w 0x2e0098063011e 0x2492011c7650c09 0xff41aa8619102a 0x86c1c385f50266) (w 0x17e2046c01300c6 0xe1c09981830016 0x2c04685330302 0x6041c381330306)))))) (q (q (q (q (q (w 0x126419286548017 0x45403c8636811b 0x51c1fa82590212 0x23400a829f1192) (w 0xe1c23483390a46 0xb4a03cc1c70026 0x13ac214408d87f2 0x1e413283790016)) (q (w 0x241c38075001e 0x18c04785f88017 0xd2c21080798ce6 0x4c234800b06aa) (w 0x2c1a1831c8017 0x10840c8807681ff 0x1de005846901fe 0x5da07fc3b70319))) (q (q (w 0x2c417834b00ee 0x60c337400b82ee 0xb2c00583870266 0x23c35a407782ee) (w 0x42600980630696 0x4242ff80a70cdd 0x18a005c00b02ee 0x5dc1a58013032a)) (q (w 0x2405c8068814f 0x944457830c8173 0x2340a5811108ca 0x218c09b82c905a2) (w 0xd2c26c801308fa 0x13841c381330172 0x82046c4690852 0x85c1518201054e)))) (q (q (q (w 0x1d430c86070b72 0x18c1c383a506aa 0x136423483a30026 0x71c21484e10172) (w 0xbf40f94013811a 0x4c07f83bf002e 0xd2c053808d0046 0x2c21484d90172)) (q (w 0xe1c23e813300ee 0x1bca005c57d02ee 0x1d40584013801a 0x24440c1800900d2) (w 0x11a41c381770016 0x243c1b188fe8017 0xeec21582fb057a 0x4ac004847d0b96))) (q (q (w 0x860598292802f 0x4ac12e816101ee 0x11843d1800904ae 0x22f4203802080d3) (w 0x5c067812b00d2 0x8422980168043 0x8640b8336802f 0xd5434e80890bf9)) (q (w 0x5c034c6230696 0xec17c873c802f 0x1e0201dc36d091a 0xd9c3a5407589b2) (w 0xac2bb4077891e 0xdb442f89250e7a 0x23612686928057 0x29e1aa83c51065))))) (q (q (q (q (w 0xe743704017802e 0x92c21d40b18696 0x2c4031867706d2 0x45a058c3510d42) (w 0x6a43ed88ff000e 0x23a401b82b3057a 0x114c22a83bf0856 0x11f4095861b06aa)) (q (w 0x5c034887f0016 0x1a443f8078800f 0x19d2005c46b000e 0x1ce42e38759124a) (w 0x69433786830436 0x1a443f80630016 0xff42fa8455000e 0x5c05884530266))) (q (q (w 0xd0c233846b072a 0x150403140078f02 0x143201bc08f0017 0x1adc05883190132) (w 0xdc00b800709ce 0x1a423e86b50912 0xd0c35b80b106da 0xd2c00b800709ce)) (q (w 0x5c00384e706ae 0x164c1b48674806f 0xdc41b680b3016a 0xe5424680370162) (w 0x1c26e80690696 0xbb41b84079802e 0x11f403c80ed039e 0x123401b84d50162)))) (q (q (q (w 0x1374034834b072a 0x18b203cc017000e 0x75c108857b05ae 0xd541ca8079037e) (w 0x1a405883430696 0xdc00b800709ba 0xdb407187fe80f3 0x86c24686df0046)) (q (w 0x9a404a83328047 0x1f3c30340958632 0x2e41b680948173 0x23c25385c7096a) (w 0xe54246821b0046 0x1c26e80b10686 0x1e40318037002e 0x8e00384890696))) (q (q (w 0x1a405781cf0d05 0x5c26a80230012 0x8c41a4037800e 0x1e600b800709aa) (w 0x18c0df836900b1 0x1a0c0958079011e 0x135401180370c32 0x11f400b8069000e)) (q (w 0x5e1aa8716800f 0x1a1c3b14023906a 0x14d4189809e806f 0x744394827502b2) (w 0x1d1c28e87850aa6 0x151c2a587450a86 0x86c045807f01c6 0x1d1c25a835e80b3))))))) (q (q (q (q (q (q (w 0xb405f85190a2e 0x1640f6852b004e 0x86c0aa823b046e 0x6dc07180a10c4e) (w 0xdc31e808b00fe 0x91404383a5000e 0x14d411d811a804f 0x16607186270626)) (q (w 0x1a632480bb074d 0x87c03481931145 0x8dc0dc407981c6 0x19426f804080ff) (w 0x2fc01480190c4e 0x12d42ca85070a3e 0x38c03f80590b16 0x425540418142))) (q (q (w 0x6401480410476 0x141c28f84b5017e 0x189c02c85950b16 0x605080e300fe) (w 0xd2c37380890c69 0xe9400380790002 0xd2c1ca402980d2 0x18c13880290083)) (q (w 0x9e0118037004e 0x192c235883700c5 0x9e011802700ea 0x192c03182db0ed1) (w 0x247c3cc81988053 0xdd41bb825b0966 0x243098651040e 0xd54309403786aa)))) (q (q (q (w 0xde01b84d500b3 0x1da2034c18b084d 0x12e42ec877d026a 0x233c46483fd052a) (w 0xdb41eb83d90c16 0x740154075891a 0x1d643c7826d0656 0x762e385cd096a)) (q (w 0xd2c30283190946 0x8c246836d000e 0x1812015c02300ea 0x24a43fc407586aa) (w 0xa4015800480f3 0xca406483950c0e 0xc6400e40298ed2 0xd54014401d86da))) (q (q (w 0xd4421240298ee2 0x1df41f0805c8057 0x23c41ed85d90436 0xa3a02ec3190c4e) (w 0x157c2e983070606 0x182c1ec84a900ee 0x24c031877f01e2 0x8841ed8023006e)) (q (w 0x181c30b85f30af6 0xd5430785ff0226 0x189c23e80290056 0xd0c3b48329000e) (w 0x4e00986e08053 0x792014c0290bf1 0x1dfc114401d803a 0x1402015c47d09c2))))) (q (q (q (q (w 0xd5401440378706 0xd541a181128053 0x128c42c815e8117 0x4e42e3858b0486) (w 0x12340a6836d02ba 0x8f40b340958142 0x19f40008680813f 0x18b2000c6790cea)) (q (w 0x9e2058c6b70442 0x38c04f40118022 0x54008409f8142 0xd442eb80288023) (w 0x1bca00ac34b014a 0x123433340c98686 0x1c0431686b7047a 0x3b60a686de819f))) (q (q (w 0x8c1a586ef0686 0x1c23e8649119a 0x1d8c1cc80150052 0xfdc1c840f1800a) (w 0x8a07bc0f1001a 0x141c88649019e 0xd0c00a800701ee 0x1c0bc8026819f)) (q (w 0x33c00a80f10052 0xe5404a8026819f 0x54078832901ee 0x1406783430d6e) (w 0x19ba067c0070052 0x3c603180230c96 0x3c407186710001 0x33c250841d074a)))) (q (q (q (w 0x1c014832d002a 0x1c0148015012a 0xd2c01d862a8003 0x10040cd403b8c6a) (w 0x1d2c3bb82410486 0xec06b831b02ce 0x4013836d091a 0xa400386270142)) (q (w 0x5aa000c015019e 0xee1a580290686 0xd0c36f40018002 0x76c1ca40958696) (w 0x30a078c0010652 0x3c4029804f024e 0x8c11e80e50bd6 0x33c004846d099e))) (q (q (w 0x18c0b686b7000e 0xca41ca800d08fa 0x23bc00a83430002 0x9c00a402380c6) (w 0x13e0148023012a 0x1d8a061c34b0ddd 0x30c027809f0056 0xa40038023012a)) (q (w 0xea000c001002a 0x560148001048a 0x8e1ae83610021 0x1b82015c1c9012d) (w 0xc2b0404f811e 0xcd419982f1055e 0x2840008627074a 0x149a04ac0070052)))))) (q (q (q (q (q (w 0x161c28381210006 0x6dc31383a5012a 0x1c01480a10002 0x249401b85668007) (w 0x209c2ee8027091a 0x6dc02788d30afe 0x1041a583510052 0xde0038001002a)) (q (w 0xe01b802d0005 0x23c370836d004d 0xec0508003105a 0xa40038001036e) (w 0x17a2001c34b06a2 0x1f8441c821101ea 0x171c2c58235000a 0x5741b681ff0ec6))) (q (q (w 0x1b843398027029a 0xc221803b0632 0xd2c1a88029000e 0x1e2001c0150082) (w 0x141c40281ed0232 0xdb449285df0bb6 0x1b8c467802707fa 0xd4400081b70dc2)) (q (w 0xc00a80410696 0x23c00380290142 0xd0c31680010052 0x60148001010e) (w 0xe118875b1089 0x1d742e383070559 0xffc1ec83c30a12 0x12340ee848d070a)))) (q (q (q (w 0x123418c80bc800f 0x9e11b813c802b 0x1e003875b03c9 0xdb405080d705c9) (w 0xb60eb80628053 0x18a01bc37700bd 0xf7c2af403b859e 0x70c0314041860e)) (q (w 0x17e45c8782809f 0x157a03cc48f0ffd 0x18a047c3e30612 0x41403140958aa2) (w 0x27e0ea8062812f 0x18a05ec1d900c5 0x8ac03140c3844e 0x3960e98062819f))) (q (q (w 0x18a078c46d00c5 0x11dc03140f588f2 0x3fe085806281ef 0x18a082c1bf00c5) (w 0x43403141098382 0x43611780628217 0x18a088c84700c5 0x21fc03141158996)) (q (w 0x46e43c8062822f 0x18a090c5c900c5 0x170c0314131883e 0x4de3e580628267) (w 0x18a09cc85d00c5 0x2234031413d8cca 0x52e0c48062828f 0x18a0aac87300c5))))) (q (q (q (q (w 0x240c031407b80f6 0x57e325806282bb 0x18a0b0c2bf00c5 0x894031416b892e) (w 0x10e021806282db 0x18a0bbc58300c5 0xd40314181837a 0x3360668062806b)) (q (w 0x18a0c1c29d00c5 0x437240638196 0xe1c10040cb8dda 0x2d405985928313) (w 0x126c0848464816b 0x64e09c839e831b 0x1b0a0cac44306e1 0x34139419981a6))) (q (q (w 0x113c22d80bc8337 0x69622c87728347 0x11d40c941ad86ee 0x42c33f41b78542) (w 0x1da20dbc34b036e 0xd2c0dcc3290426 0xd2438741b7836e 0x12d43ac8790837b)) (q (w 0x70619f86fe837f 0x70e1b683ff037d 0x19fa0e2c0e10ed1 0x8f447d40a7814e) (w 0x17602e819a838f 0x1c0a095c12b014d 0xe02006c6f1001a 0xa1206dc30b01b6)))) (q (q (q (w 0x1b7c3e781130112 0x3fc05341138696 0x72e0a180a68393 0x29a04bc097014d) (w 0x42c053412d825a 0x73602780bc8217 0x29a09dc13b014d 0x3340534127824e)) (q (w 0x29c00484ac819b 0x3a406680c3019e 0x33e0db87188187 0x30400780ff0285) (w 0x334061827b0152 0x1160538347008a 0x1f3a054c16d014d 0x4fc05340c18336))) (q (q (w 0x3363f580a68187 0x1bda074c0d71031 0xa9430440ff8002 0xe342f6413f8af6) (w 0xd4c057862f01b2 0x2bc06e87a8815f 0x36609480a6815f 0x442094c4e5014d)) (q (w 0xd442b74143812e 0x22a057c0af027e 0x2dc05a408b8696 0x2de134819a816b) (w 0x66a021c1b70085 0x3dc0c9401d803a 0x64e000857082db 0x53a08ec4050239)))))))) (q (q (q (q (q (q (q (w 0xa24081414f82a6 0x1861b680608207 0x29a0a9c27d0305 0x6a40534183834e) (w 0x6a60d780a6834f 0x29a0d7c1b1014d 0x674053419f833e 0x14e02980a6833b)) (q (w 0x29a02ac055014d 0x11c053404b8096 0x48e09180a6808f 0x29a092c125014d) (w 0x134053410f821e 0x29e0a080a6809b 0x79a0a0c22107b5 0x60c024417382e6))) (q (q (w 0x438d404980ae 0x426040578e4a 0x69c0cf81568307 0xad409683bc8363) (w 0x72c1d080c2839f 0x69e0d381ca83a3 0x1c3a0aec10b02b9 0xbc419941d386aa)) (q (w 0x36406641d5866a 0x10240e740cd808e 0x55c04b81ca83af 0x1032018c1250062) (w 0x5a40e541d9824e 0x4340a1416582ca 0x25c0d3410d8f72 0xe6c230809e8287)))) (q (q (q (w 0x4ea0d3c0f702d3 0x74209dc1f502ea 0x72a01cc0c30072 0x1c20bac1a900a6) (w 0xdd400841db81ae 0x104446d868f03bb 0x136c1c4830f01fa 0x74c30440fd86fe)) (q (w 0x43e087818883db 0x67e0cf8127014d 0x3a0f9c12b0db9 0x76415881570056) (w 0x42c07b817f0312 0x75c241838700c6 0xdc0ee81868057 0x1b442a7809c806f))) (q (q (w 0x182a031c303060e 0x1a5204ec6bb008a 0x10240c981a503b2 0xcfc376417f8012) (w 0x1c7c1e180ce830f 0x6260048248819f 0x91a0abc00902ad 0x2434a41a58012)) (q (w 0x766004830e83af 0x4ca0eec00904b1 0x242f141338012 0x5ae004816a83eb) (w 0x10a0fdc00904ad 0x2425940438012 0x77e00481de83ff 0x52a0a9c00902a5))))) (q (q (q (q (w 0x24101414b8012 0x3f600480fc8403 0x6c209dc0090275 0x2405441b18012) (w 0xc600480308153 0x20fa004c0090055 0x7c081402b89b2 0x40e1a4812e803f)) (q (w 0x18ec0dc80930dd9 0x3740ca87828373 0x12ac2488666832b 0x1d02101c53f0f6a) (w 0x64437742078536 0x21c04987688417 0x6e414184ae810f 0x6843a74087810e))) (q (q (w 0x1c02049c3ff0eb2 0x11ec01541138226 0xd2c1a880128057 0xd9c03c40138376) (w 0x68609181f880f3 0x6b615884130359 0x7320dcc3ab07a1 0x7ac3fb420f810e)) (q (w 0x2cc0aa800e8427 0x21c08282610ef6 0x46608c886c8167 0x12e007804b03a1) (w 0x2e40aac3450c29 0x185402286c4842f 0x17406e86d28437 0x1760cd836d047a)))) (q (q (q (w 0x34404f80c70419 0x7fc0d8803302c2 0x72c06182eb015a 0x154166804b0286) (w 0x42c07b81cd0012 0x1743998615010e 0x85c0db86ed0d5a 0x43c096800e8013)) (q (w 0x5a2019c08701ee 0x72c07b816302ca 0xda063c0870216 0x7fc0d980e7020e) (w 0x12c01c80ad018e 0x72c061817b0066 0x42c07b81cd00aa 0x1ab402e8733010e))) (q (q (w 0xcb409784ed0dda 0x241bc8265036e 0x21c10d82170c2a 0x1d1c42481a68013) (w 0xc240554033810e 0xcec1e8816f02e6 0x151c2c685d91042 0x1b341b780330aaa)) (q (w 0x84410a821f0da6 0x42c071881f047a 0x392019c087091a 0x117c0044037810e) (w 0x1bb2004c1b70dda 0x22c129403988be 0x1742fe404b8012 0x2e41aa85ff0c32)))))) (q (q (q (q (q (w 0x1400483430782 0x2402c80090ed2 0x44c070800c80b3 0x1ad437783430086) (w 0x21c00281b70196 0x66c1a181128087 0x1aba021c0430117 0x240db8043018a)) (q (w 0x3b4378404380b2 0x6dc07b82e90686 0x2ae0db86b5010e 0x14140bc86f90065) (w 0x2ac07b82e90686 0x1e32019c087000a 0x123401b821100c2 0xba41a186c90d6e))) (q (q (w 0xcc04380f70216 0xda019c0050156 0x1a7c16b80ab8422 0x42c17483430d62) (w 0x316043800901ee 0xea411f82090899 0x24740408061043e 0xdb416b80b70da6)) (q (w 0x21c18c80e3091a 0x1a6c07180c480c3 0x16431380050066 0x207a019c0430012) (w 0x22c37540438156 0x1bc0b64059836e 0x3dc08580e50272 0x16602c84a1010e)))) (q (q (q (w 0x1be043810b006d 0xce004803300b1 0x1660db80750011 0xe6c16081650465) (w 0x39409c816d0212 0x21c08580f7017a 0x12c250826500eb 0x2061aa80088097)) (q (w 0xaac09a826d04ed 0x5443be82df100a 0x21d41b685d90bb6 0x18640cd8319091a) (w 0xe2c1a1815f0172 0x60c04085ff010e 0xcc00480590096 0x12c04085fc8097))) (q (q (w 0x1660c880748097 0x6dc36f80e10de2 0x24025834304ca 0x5e402181128103) (w 0x68c41f404381c6 0xde40db800d09d6 0x164043810b04ca 0x107408580810086)) (q (w 0xcc025834304ca 0x44a006c0870012 0x22431940438336 0x6dc00686e500b3) (w 0x3602580090002 0x6dc00685730d39 0xa4315400d8096 0x1bc441883430dbe))))) (q (q (q (q (w 0x420e81b70056 0x3a2040c1b70d6a 0x84431685eb0616 0x123435b806f02ea) (w 0xd0c021810b002a 0x57c03a406f810e 0xd0c02184a10a0a 0xcc025800d0102)) (q (w 0x16203ac0870012 0x204000807500de 0x240258033001a 0xac03786b080eb) (w 0x1a7400086a50066 0x1d434d804b036e 0x27a004c009001a 0x21c05e400d810e))) (q (q (w 0xb6043802c8057 0x3c2019c087009d 0x21c3dc404b810e 0x1be04380f4809f) (w 0x42203ac0870209 0x21c1bf4081810e 0x2de0438110813f 0x2a05cc0870229)) (q (w 0x21c04a400b810e 0x2f604381d8812b 0x46a062c087022d 0x21c09040c7810e) (w 0x386043813081a3 0x4da072c0870265 0x21c09e40e9810e 0x1ce043807281db)))) (q (q (q (w 0x1ea078c087028d 0x21c0af407b810e 0x3de043816a81eb 0x602082c08702ed) (w 0x21c01a4107810e 0xee043803a806b 0x52a084c08702a5 0x21c0c6410b810e)) (q (w 0x1160438044821f 0x25a088c0870391 0x21c0ae4097810e 0x3f604380fc822b) (w 0x50a086c0870219 0x21c4824117810e 0x2a604380a88237 0x272018c0870061))) (q (q (w 0xd4c0f64087810e 0x276004876f0012 0x48631d856f02e1 0x6dc004868d03d9) (w 0x4c60dd87308013 0x4ce0db83510dd9 0x4d61ca8043025d 0x24099845f0139)) (q (w 0x1bfa004c00906a2 0x454004409d81fe 0x1b1402287cc8013 0x84408080b881ff) (w 0x4560c386fe8173 0xaa099c06f0059 0x4ca015c06f0222 0x7ec0fb812301ca))))))) (q (q (q (q (q (q (w 0x16a086c075021a 0xfe0358067007e 0x1bfc08a845f02a9 0x27c0d787ac80b7) (w 0x3c088803680cf 0x264005406b820e 0xfbc3d7800c820f 0x138c03381a5012e)) (q (w 0x1bb2027c09f009e 0xd0c02d40678f9a 0xac05a800a822b 0x22436f40b580ea) (w 0x71c34f8481016a 0x2c439c85d30ab6 0x44c3e786070c5a 0x16c02581150d6e))) (q (q (w 0x2c4064805a8163 0x44a058c05b000a 0x1bd404e86cf000e 0x1bcc05880090df2) (w 0x1c62003c05b022a 0xd3430a409d8012 0x1c0cd86ed0163 0x1c0a0863a816b)) (q (w 0xdf205ac0b50d8a 0x1b1411e80e30ea2 0x1c05a80a106da 0x3260918640816b) (w 0x48c06c80e500d5 0xcb4086812e81cb 0x1d401587c7000e 0x1ab4003832d025e)))) (q (q (q (w 0x18ea05ac0b50e62 0x2d424686c506e2 0xd2c05ac00706da 0x32c0e286b4821b) (w 0xcb405a8043021a 0x20bc34e4113800e 0x44c08683950dd6 0x2d4003832d0086)) (q (w 0x182c00d860c822b 0x1c1b6879f069e 0x17fa00dc0090002 0x45405a801b069e) (w 0x88c20180ee8037 0x1d3416b802902ce 0xdb442886250636 0x1afc0508627091a))) (q (q (w 0x1af4004814d0d76 0x1c00d80ef829a 0x6e08a80b50002 0xdb41b8805d0c55) (w 0x1760038357091a 0x17602e80ef000d 0x45405a80010036 0x12341b884ae8037)) (q (w 0x1a92077c35706da 0x186353869d00c2 0xdb418c81071169 0x184240862b020f) (w 0x41b6837101c6 0x1c077848d0096 0x1204428810680c3 0x3bc030869b0d6a))))) (q (q (q (q (w 0x6c086804b000e 0x1cba00dc0b5022a 0x13e00d8731009e 0x3ea030c0450c29) (w 0x1ddc01082050446 0xc6c460874d0da6 0x18ec246836d01ae 0x18405087250e32)) (q (w 0x6c02780070c4e 0xc5c03540218012 0x1ab431d80cd01ae 0x6c010806101a6) (w 0x114033804f000e 0x6e00d80050036 0x81a010c19d014d 0xdb4089869d015e))) (q (q (w 0x32c37183c30d6a 0xcb400d80b50086 0x13e004810d000e 0x43405a800100b9) (w 0x5434e405d809e 0x17407784cd018a 0x43405a804b000e 0x107402784a109d6)) (q (w 0xa2027c4b70036 0xa202ec63b07fe 0x17438f81cf07fa 0xa631d809f00d6) (w 0xa435680e50119 0x1854398809f00d6 0x13c022801b000e 0x22c431d40298696)))) (q (q (q (w 0x18402ec09d07b2 0x13c00d800706da 0x65a014c029091a 0x171c185835902b6) (w 0x4740e184230a8a 0xa2001c0030786 0x3b43e940298696 0xe5404f86ed09c2)) (q (w 0x6c20e80070336 0x19e0048029009e 0x1d6430a88750305 0x99404381e50b8e) (w 0x172043c009008a 0x19c043848d06da 0x176003801b009e 0x2437180150e29))) (q (q (w 0x1b9c00186e4811b 0xdb40508627003a 0xe04683d9091a 0xf6445880150c55) (w 0x41b6848d011a 0xa4033808700ba 0x56003801b009e 0xa4435280a901d1)) (q (w 0x4001804b002a 0xa4033808700ba 0x1c00d804f04ca 0x1c3c19680128007) (w 0x7ba009c003000e 0x1d143ac81eb0372 0x1c00181ed0142 0x2040184015847a)))))) (q (q (q (q (q (w 0xf4035802d014e 0x9bc05f818b0422 0x7b4050806f1042 0xc35c823d000e) (w 0x145c2a981d3027e 0x1ae40008707002a 0x56009848d0006 0xac125806f0015)) (q (w 0x1a8424080750006 0x2e001870f002a 0x2c00280030e1d 0x1d3c19781e0800b) (w 0x1d6404981bf10ce 0xe14009848d0b42 0x438383c307fe 0x28400287050e1e))) (q (q (w 0x24003800303da 0x1c2e381e4800f 0x1400187050026 0x4643a740078012) (w 0x4c2d0875910ce 0x438383c307fe 0x120403a80050e0a 0xc38780070d42)) (q (w 0x2e4468400b8012 0x2c2e38597108a 0x438380070d42 0x4c00283d90e1e) (w 0x1a3400480030e0a 0xd04001c00303da 0x1e1a88002800b 0x1bfa005c0bd00d5)))) (q (q (q (w 0xa002c005000e 0x2ec09040138d32 0xde40818130802b 0x5400dc32d0006) (w 0x1ea00ac0050026 0x1ac00780d10136 0x4a200ec02b00de 0xac3e3801d01c2)) (q (w 0x1bc00a86ad00ea 0x1400d82650942 0x6e03086c4802b 0x4c200ec3490005) (w 0xde409786ad0242 0x74002832d0006 0x1600380130176 0x1400d801d0071))) (q (q (w 0x7aa002c00306a2 0x2a403540138a9e 0x4a4064800a803b 0x54362824d0f8e) (w 0x1600280750056 0x1437683270005 0x30430a4003800e 0x3da002c0b10dda)) (q (w 0x804011801106ea 0x1e19e84d101e2 0x2e00281c10071 0xcb409780070e65) (w 0x1f140f840158006 0x1f414c402381c6 0x146c3c2801900e2 0x18ec01185570ab2))))) (q (q (q (q (w 0x1c9431380e3023e 0x5439783c30142 0x2c00286ad0e62 0xcb409781bd013a) (w 0x742002c7310016 0x1854056847f0222 0xdac15481948017 0x11143a3882a802b)) (q (w 0x84c245857f0956 0x20c21984f5066a 0x23c29f856b0146 0x37403c83190122) (w 0x7d200cc0150442 0x2c02840238092 0x18ec00c85f101ce 0x27400286270e1e))) (q (q (w 0x1543568725074a 0x16c05886ed0c2a 0xc14079400b80da 0xb841cb401986d6) (w 0x14443a1811b007e 0x6ac18485950b1a 0x1ed4287852107c6 0x87c13384ab004e)) (q (w 0x37a013c23b01c6 0x23c3da83e5109e 0x19411d8019004e 0x6607180a1070a) (w 0x9e11082f50ccd 0x80c0f483e50abd 0x5640f340298442 0x156c2c28275072e)))) (q (q (q (w 0x12a416e85d30b9a 0x88401483e30abe 0x10433882028053 0x64013823b0052) (w 0xe1400a831b00fe 0x6f400cc2210142 0x274313863b0ade 0x2c05d8725000a)) (q (w 0x2c01c805b0d5a 0x3c039835a800b 0x1d412f81a08017 0x1bc0054029890a) (w 0x4ec05b400b890a 0x7e401781dd012e 0xac00580d903fa 0x2e242807500de))) (q (q (w 0x185400180c70e65 0x2c01c402d800a 0xe9416c80050e66 0x24001802d04ca) (w 0x1c439f858c800b 0xcfc3e680ca805b 0x85c05d86ff000a 0x163413582c48063)) (q (w 0x224c02f837d054e 0x140c06e822106ca 0x75c0ff863b0326 0x99402a819f022e) (w 0x4d409786150906 0x2c40658379065a 0x1438f84090062 0x131201cc0030e66))))))))) (q (q (q (q (q (q (w 0x49c13180a703be 0xf62418149082a 0x1441b2802308fd 0x12d42f882bb01ce) (w 0x171c18083030616 0xb403b84a90abe 0xf431d80dd0442 0xe439784ed07b2)) (q (w 0x4d4097831900aa 0x99430a80b10196 0x1c7c24187190e4a 0xde41968733000a) (w 0x8e00480030062 0x224c00881b106f5 0x140c0d682ef02fe 0x9c460823506ca))) (q (q (w 0x120c132863b0442 0x1cc407180a106f2 0xc40118409000e 0x1ccc35680050e3e) (w 0x12d406a40078006 0x162c2ad85070a3e 0xc82008c0a10b2a 0xdf42c580110476)) (q (w 0x63c008402781c6 0xe607183810b22 0xb8c2a982970025 0x28418d8039060e) (w 0x4e013836b01c6 0xa5c25a808500c5 0x76c1c082e30aa6 0xdac009823b0022)))) (q (q (q (w 0x1c9431d831b004e 0x1cbc07180a1000a 0x1ab40188023000e 0x117c06540078c4e) (w 0x1e0028023000e 0x1c1e74011837a 0x1400880cb08be 0x3c017813a800f)) (q (w 0x1d4037820f001a 0x1ccc0f9871e801b 0xc002800700ea 0x1864003c355000b) (w 0x1d9c00240118006 0x22c0024013800e 0x3c09280208047 0xcc04b811102ae))) (q (q (w 0x58c0ab400f8102 0x74406181cb024a 0xec040800f006e 0x3e029804b0002) (w 0xd4430483730bc2 0xf64000860d0786 0xba430980130046 0x182c002804b0022)) (q (w 0x12003c009000e 0xc37880118696 0x14008820a8027 0x6431540218026) (w 0xd0c37086df01c6 0x1a7437386e306a2 0x189c00080110dca 0x240108005000e))))) (q (q (q (q (w 0x66002808b0023 0xc00385050021 0xba42d980108043 0x1c002804b0042) (w 0x9e0a282188047 0x171c1e581b50075 0x1be402b852d0632 0xc60448630805f)) (q (w 0xce0048011000e 0x2841e1811f004d 0x1e6c04480770c66 0xf640168343005e) (w 0x12c00080230066 0x1c0718627000a 0x1792011c0190022 0x1fcc1e18373001e))) (q (q (w 0x8c35186a50d56 0x8417480190002 0x3e00480050096 0x3c00883510bad) (w 0x1baa003c007000a 0x99400982e90016 0x1400082d90096 0x5c007c009000e)) (q (w 0x22ba008c003000a 0x75c0a7810f05a2 0x72c1b2816302ae 0x254088804d116a) (w 0xc643bd80b30132 0xa417483430dfa 0x12c00783290022 0x2bc03a800105b2)))) (q (q (q (w 0x2400280070902 0xcc400f8392801f 0x10425485cd0b0a 0x1dc3158185002a) (w 0xf0c1ec83430dbe 0x1b9437386e3070a 0x4c082800b0dde 0x2bc00082d904ca)) (q (w 0x240078005000e 0x183401d860a8023 0x2401840158012 0x1d4025803a802f) (w 0x10c00a801700b2 0x12c000834306aa 0x14003800f00ea 0x2c052400f8022))) (q (q (w 0x416c82650026 0x240078007000a 0xd541a8870a8003 0x600780050002) (w 0x622002c0030e65 0x1ac1408047022e 0x1b1426d81af01fa 0x1bb400280010332)) (q (w 0x11c407681e2800f 0x143638731013e 0xc00480010d8a 0x12a408080aa801f) (w 0x461ec87470cae 0x42c12a810904fd 0x17c43d381a901d6 0x1446b80db0602)))))) (q (q (q (w 0x4e000801b0d8a 0xff4053830700d1 0x11c0e7812d0a9e 0x8440ea806b004a) (w 0xf0c067844301f2 0x12d42ba85090952 0x162c2c787470022 0x35c03b80130b1a)) (q (w 0x28400783d90c76 0x6c356833f0dfe 0x1c20e87250e32 0x1e00486ed0002) (w 0x1e003817d0e1d 0x7f426b80970019 0x1214000812b122a 0x72006c0750056))) (q (w 0x3416c800b006a 0x143768007090a 0x407f40058012 0x43f28005800a) (w 0x407a88348003 0x1c5a003c003000a 0x400380f5008a 0x3000a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h20 h28 h44 h46 h58 h59 h64 h78 h79 h92 h100 h108 h116 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721055 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1393,Z2814,Z3926⟩,⟨(R u10 Z463 10),(R Z1654 u92 92),(R u121 Z3029 121),(R Z4032 u20 20)⟩,⟨Z883,Z2011,Z3331,Z4131⟩,⟨(R u85 Z1166 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3719,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1516,Z2865,(R Z3944 u78 78)⟩,⟨Z522,(R u100 Z1752 100),Z3158,Z4056⟩,⟨(R Z959 u20 20),(R u121 Z2100 121),Z3488,Z4153⟩,⟨Z1216,Z2592,Z3784,Z1216⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1566,(R u57 Z2923 57),(R Z3981 u20 20)⟩,⟨(R u108 Z600 108),(R u108 (R u100 Z1859 100) 108),Z3246,Z4074⟩,⟨(R (R Z1040 u92 92) u116 116),(R u108 (R u100 Z2254 100) 108),Z3563,(R (R Z1040 u92 92) u116 116)⟩,⟨(R u121 Z1268 121),(R Z2645 u116 116),Z3861,(R u121 Z1268 121)⟩⟩,⟨⟨(R u79 Z343 79),(R u79 Z1598 79),(R u121 Z2943 121),(R Z4011 u60 60)⟩,⟨Z795,(R u37 Z1912 37),Z3303,Z4115⟩,⟨(R u85 Z1103 85),Z2372,Z3644,(R u85 Z1103 85)⟩,⟨Z1352,Z2768,Z3895,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1458 21),Z2837,Z3931⟩,⟨(R u10 Z472 10),(R u37 (R u1 Z1666 1) 37),(R u108 Z3090 108),Z4037⟩,⟨Z922,Z2026,Z3341,Z4135⟩,⟨Z1180,Z2537,Z3756,Z1180⟩⟩,⟨⟨(R u1 Z92 1),Z1533,(R Z2884 u64 64),(R Z3948 u78 78)⟩,⟨(R u79 Z539 79),Z1782,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4060⟩,⟨Z970,Z2117,Z3501,Z4158⟩,⟨Z1221,Z2606,Z3792,Z1221⟩⟩,⟨⟨(R u100 Z180 100),Z1583,(R u57 Z2927 57),Z3985⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1889 101),Z3261,Z4078⟩,⟨(R u85 Z1060 85),(R u108 (R u100 Z2260 100) 108),Z3575,(R u85 Z1060 85)⟩,⟨(R u121 Z1280 121),(R u37 (R u21 Z2716 21) 37),Z3874,(R u121 Z1280 121)⟩⟩,⟨⟨Z378,Z1609,(R u121 Z2974 121),Z4016⟩,⟨(R u79 Z809 79),(R u101 Z1939 101),Z3309,Z4119⟩,⟨(R u85 Z1109 85),Z2385,Z3663,(R u85 Z1109 85)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2791,Z3907,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1500,Z2841,Z3935⟩,⟨(R u10 Z477 10),(R u101 (R u65 Z1703 65) 101),(R u57 Z3112 57),Z4042⟩,⟨Z927,(R u100 Z2049 100),Z3399,Z4139⟩,⟨Z1196,(R Z2562 u58 58),Z3762,Z1196⟩⟩,⟨⟨(R u65 Z117 65),(R Z1547 u78 78),Z2894,(R Z3953 u78 78)⟩,⟨Z546,(R u100 Z1797 100),Z3207,Z4064⟩,⟨Z982,(R (R Z2191 u44 44) u59 59),Z3521,(R Z4165 u60 60)⟩,⟨Z1226,(R Z2618 u59 59),Z3827,Z1226⟩⟩,⟨⟨(R u100 Z185 100),(R u79 Z1587 79),(R u121 Z2931 121),Z3995⟩,⟨(R u79 Z776 79),(R u101 Z1895 101),Z3292,Z4084⟩,⟨(R u85 Z1068 85),(R u108 (R u100 Z2266 100) 108),Z3613,(R u85 Z1068 85)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),Z3878,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z405,(R Z1630 u64 64),(R u121 Z2978 121),(R Z4021 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1969 37),Z3318,Z4123⟩,⟨(R u21 Z1131 21),Z2394,Z3689,(R u21 Z1131 21)⟩,⟨(R Z1367 u59 59),Z2795,(R Z3915 u60 60),(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1510,Z2856,Z3939⟩,⟨Z512,Z1732,(R u121 Z3143 121),Z4049⟩,⟨Z936,(R u57 Z2067 57),Z3433,(R Z4145 u60 60)⟩,⟨(R Z1205 u20 20),(R Z2588 u116 116),Z3776,(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),Z1557,(R Z2908 u116 116),(R Z3957 u78 78)⟩,⟨Z562,(R u108 (R u100 Z1846 100) 108),(R (R Z3232 u59 59) u64 64),Z4070⟩,⟨Z1016,(R u108 Z2201 108),Z3546,Z1016⟩,⟨(R u57 Z1248 57),(R Z2641 u116 116),Z3835,(R u57 Z1248 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1592,(R u121 Z2936 121),Z3999⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),Z3297,(R Z4097 u60 60)⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),Z3618,(R u21 Z1077 21)⟩,⟨(R (R Z1338 u74 74) u92 92),Z2764,Z3882,(R (R Z1338 u74 74) u92 92)⟩⟩,⟨⟨(R u65 Z447 65),Z1641,(R u121 Z2982 121),(R Z4028 u20 20)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1995 101),Z3325,Z4127⟩,⟨(R u21 Z1144 21),Z2435,Z3712,(R u21 Z1144 21)⟩,⟨(R Z1389 u92 92),Z2803,(R Z3922 u20 20),(R Z1389 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1447,Z2823,Z3927⟩,⟨(R u10 Z466 10),(R Z1655 u92 92),(R u121 Z3036 121),(R Z4033 u20 20)⟩,⟨(R Z904 u20 20),Z2019,Z3333,Z4132⟩,⟨(R u85 Z1168 85),Z2488,Z3721,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1520,(R Z2880 u64 64),(R Z3945 u78 78)⟩,⟨Z528,(R u100 Z1754 100),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4057⟩,⟨Z967,(R u121 Z2102 121),Z3491,Z4155⟩,⟨Z1217,(R Z2593 u116 116),Z3787,Z1217⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z1571,(R u57 Z2924 57),(R Z3982 u20 20)⟩,⟨(R (R Z612 u74 74) u92 92),(R u108 (R u100 Z1862 100) 108),Z3258,Z4075⟩,⟨(R (R Z1041 u92 92) u116 116),(R u108 (R u100 Z2257 100) 108),Z3564,(R (R Z1041 u92 92) u116 116)⟩,⟨(R u121 Z1271 121),Z2648,Z3866,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z349 u69 69),(R u79 Z1599 79),(R u121 Z2944 121),(R Z4012 u60 60)⟩,⟨Z796,(R u101 Z1933 101),Z3305,Z4116⟩,⟨(R u85 Z1104 85),(R Z2377 u78 78),Z3645,(R u85 Z1104 85)⟩,⟨Z1353,Z2770,Z3899,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1475 85),Z2838,Z3932⟩,⟨(R u10 Z473 10),(R u37 (R u1 Z1672 1) 37),(R (R Z3100 u92 92) u116 116),Z4039⟩,⟨Z923,Z2031,Z3351,Z4136⟩,⟨Z1182,Z2541,Z3758,Z1182⟩⟩,⟨⟨(R u1 Z103 1),Z1537,(R Z2885 u64 64),(R Z3950 u78 78)⟩,⟨Z541,Z1785,Z3199,Z4061⟩,⟨Z971,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3505,Z4159⟩,⟨Z1222,Z2613,Z3818,Z1222⟩⟩,⟨⟨Z181,Z1584,(R u57 Z2928 57),Z3987⟩,⟨(R u10 Z683 10),(R u101 Z1890 101),Z3262,Z4081⟩,⟨(R u85 Z1062 85),(R u108 (R u100 Z2263 100) 108),Z3578,(R u85 Z1062 85)⟩,⟨Z1288,(R u37 (R u21 Z2719 21) 37),Z3875,Z1288⟩⟩,⟨⟨Z379,(R Z1627 u28 28),(R u121 Z2975 121),(R Z4017 u20 20)⟩,⟨(R u79 Z811 79),(R u37 Z1959 37),Z3314,Z4120⟩,⟨(R u85 Z1111 85),Z2387,Z3665,(R u85 Z1111 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2792,Z3908,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1503,Z2849,Z3936⟩,⟨(R u10 Z478 10),(R u101 (R u65 Z1704 65) 101),(R u57 Z3117 57),Z4045⟩,⟨Z929,(R u100 Z2050 100),Z3412,Z4140⟩,⟨Z1197,(R Z2563 u58 58),Z3763,Z1197⟩⟩,⟨⟨(R u65 Z126 65),(R Z1550 u78 78),Z2900,(R Z3954 u78 78)⟩,⟨(R u79 Z550 79),(R u100 Z1799 100),Z3208,Z4066⟩,⟨Z983,(R (R Z2193 u44 44) u59 59),Z3524,(R Z4166 u60 60)⟩,⟨Z1232,(R Z2619 u59 59),Z3829,Z1232⟩⟩,⟨⟨(R u100 Z186 100),Z1588,(R u121 Z2932 121),Z3996⟩,⟨Z777,(R u101 Z1896 101),Z3294,Z4086⟩,⟨(R u85 Z1069 85),(R u108 (R u100 Z2267 100) 108),Z3614,(R u85 Z1069 85)⟩,⟨(R (R Z1335 u74 74) u92 92),(R u101 (R u85 Z2745 85) 101),Z3879,(R (R Z1335 u74 74) u92 92)⟩⟩,⟨⟨Z406,(R (R Z1631 u28 28) u64 64),(R u121 Z2979 121),(R Z4023 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1970 37),Z3319,Z4124⟩,⟨(R u21 Z1133 21),(R u79 Z2418 79),Z3707,(R u21 Z1133 21)⟩,⟨Z1381,Z2797,(R Z3918 u78 78),Z1381⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1513,Z2858,(R Z3941 u78 78)⟩,⟨Z515,(R Z1734 u36 36),(R u121 Z3144 121),Z4050⟩,⟨Z953,(R u57 Z2076 57),Z3434,Z4148⟩,⟨Z1213,(R Z2589 u116 116),Z3778,Z1213⟩⟩,⟨⟨Z139,Z1558,Z2909,(R (R Z3958 u60 60) u78 78)⟩,⟨Z565,(R u100 Z1848 100),(R (R Z3233 u59 59) u64 64),Z4071⟩,⟨(R Z1036 u92 92),(R u108 Z2205 108),Z3551,(R Z1036 u92 92)⟩,⟨(R u57 Z1251 57),(R Z2642 u116 116),Z3837,(R u57 Z1251 57)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u79 Z1595 79),(R u121 Z2938 121),Z4000⟩,⟨Z792,Z1905,Z3299,(R Z4098 u60 60)⟩,⟨(R u21 Z1078 21),(R u101 Z2313 101),Z3619,(R u21 Z1078 21)⟩,⟨(R Z1339 u74 74),Z2765,Z3883,(R Z1339 u74 74)⟩⟩,⟨⟨(R Z455 u74 74),Z1647,(R u121 Z3026 121),(R Z4029 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1996 101),Z3326,Z4128⟩,⟨(R u85 Z1156 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3713,(R u85 Z1156 85)⟩,⟨(R Z1390 u92 92),Z2804,Z3923,(R Z1390 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1449 21),Z2824,Z3929⟩,⟨(R u10 Z470 10),(R Z1657 u92 92),(R u121 Z3038 121),Z4034⟩,⟨Z920,Z2020,Z3337,Z4133⟩,⟨(R u85 Z1170 85),(R u57 Z2490 57),Z3722,(R u85 Z1170 85)⟩⟩,⟨⟨Z88,Z1521,(R Z2881 u64 64),(R Z3946 u78 78)⟩,⟨Z532,Z1763,(R (R Z3180 u58 58) u64 64),Z4058⟩,⟨Z968,(R u121 Z2109 121),Z3495,(R Z4156 u60 60)⟩,⟨Z1219,Z2594,Z3789,Z1219⟩⟩,⟨⟨Z175,Z1580,(R u57 Z2925 57),Z3983⟩,⟨(R u79 Z656 79),(R (R u100 Z1867 100) u116 116),Z3259,(R Z4076 u60 60)⟩,⟨(R u21 Z1044 21),(R u108 (R u100 Z2258 100) 108),Z3572,(R u21 Z1044 21)⟩,⟨(R u121 Z1274 121),Z2700,Z3868,(R u121 Z1274 121)⟩⟩,⟨⟨Z372,Z1606,(R u121 Z2945 121),Z4013⟩,⟨Z797,(R u101 Z1934 101),Z3306,Z4117⟩,⟨(R u85 Z1106 85),Z2382,Z3651,(R u85 Z1106 85)⟩,⟨Z1355,Z2771,Z3902,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1481 85),Z2839,Z3933⟩,⟨(R u10 Z474 10),(R u101 (R u65 Z1692 65) 101),(R u57 Z3106 57),Z4040⟩,⟨Z924,(R Z2034 u36 36),Z3352,Z4137⟩,⟨Z1190,Z2547,Z3759,Z1190⟩⟩,⟨⟨(R u1 Z104 1),Z1539,Z2887,(R Z3951 u78 78)⟩,⟨(R u79 Z543 79),(R Z1787 u36 36),Z3205,(R Z4062 u60 60)⟩,⟨Z972,Z2170,Z3517,Z4161⟩,⟨Z1223,(R Z2615 u59 59),Z3825,Z1223⟩⟩,⟨⟨(R u100 Z183 100),(R u79 Z1585 79),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3988⟩,⟨(R u79 Z757 79),(R u101 Z1892 101),Z3263,Z4082⟩,⟨(R u85 Z1064 85),(R u108 (R u100 Z2264 100) 108),Z3579,(R u85 Z1064 85)⟩,⟨(R u10 Z1294 10),(R u37 (R u21 Z2720 21) 37),Z3876,(R u10 Z1294 10)⟩⟩,⟨⟨Z400,(R (R Z1628 u28 28) u64 64),(R u121 Z2976 121),(R Z4018 u20 20)⟩,⟨(R u79 Z813 79),(R u37 Z1960 37),Z3316,(R Z4121 u60 60)⟩,⟨Z1129,Z2388,Z3668,Z1129⟩,⟨(R (R Z1365 u28 28) u59 59),Z2793,Z3909,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1504,Z2850,(R Z3937 u60 60)⟩,⟨(R u10 Z479 10),Z1712,(R u121 Z3132 121),Z4046⟩,⟨Z930,(R u100 Z2054 100),Z3424,Z4141⟩,⟨Z1202,(R Z2565 u58 58),Z3764,Z1202⟩⟩,⟨⟨(R u65 Z128 65),Z1553,(R Z2906 u116 116),(R Z3955 u78 78)⟩,⟨(R u79 Z555 79),(R u100 Z1801 100),Z3210,Z4068⟩,⟨Z985,(R (R Z2194 u44 44) u59 59),Z3525,Z4167⟩,⟨Z1235,Z2636,Z3830,Z1235⟩⟩,⟨⟨(R u100 Z187 100),(R u79 Z1589 79),(R u121 Z2934 121),Z3997⟩,⟨Z789,(R u101 Z1898 101),Z3295,Z4092⟩,⟨(R u85 Z1073 85),(R u108 (R u100 Z2269 100) 108),Z3615,(R u85 Z1073 85)⟩,⟨(R Z1336 u92 92),(R u101 (R u85 Z2746 85) 101),Z3880,(R Z1336 u92 92)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z1632 u28 28) u64 64),(R u121 Z2980 121),(R Z4024 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1971 37),Z3321,Z4125⟩,⟨(R u21 Z1140 21),(R u79 Z2424 79),Z3708,(R u21 Z1140 21)⟩,⟨Z1384,Z2798,Z3920,Z1384⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1514,Z2859,(R Z3942 u78 78)⟩,⟨Z516,(R Z1735 u36 36),(R u121 Z3150 121),Z4054⟩,⟨Z954,(R u57 Z2080 57),Z3437,Z4149⟩,⟨Z1214,(R Z2590 u116 116),Z3780,Z1214⟩⟩,⟨⟨Z141,Z1560,(R Z2910 u116 116),(R Z3959 u78 78)⟩,⟨(R u10 Z566 10),(R u108 (R u100 Z1853 100) 108),(R (R Z3234 u59 59) u64 64),Z4072⟩,⟨(R (R Z1037 u92 92) u116 116),Z2222,Z3557,(R (R Z1037 u92 92) u116 116)⟩,⟨Z1256,(R Z2643 u116 116),Z3840,Z1256⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1596 79),(R u121 Z2939 121),Z4004⟩,⟨Z793,(R u37 Z1906 37),Z3301,Z4102⟩,⟨(R u21 Z1080 21),Z2361,Z3620,(R u21 Z1080 21)⟩,⟨(R (R Z1340 u74 74) u92 92),Z2766,Z3885,(R (R Z1340 u74 74) u92 92)⟩⟩,⟨⟨(R u10 Z460 10),Z1648,(R u121 Z3027 121),(R Z4030 u20 20)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1998 101),Z3327,Z4129⟩,⟨(R u85 Z1157 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3716,(R u85 Z1157 85)⟩,⟨(R Z1391 u92 92),Z2806,Z3924,(R Z1391 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1452 21),Z2829,Z3930⟩,⟨(R u10 Z471 10),(R Z1658 u92 92),(R u121 Z3040 121),Z4035⟩,⟨Z921,Z2025,Z3339,Z4134⟩,⟨(R u85 Z1171 85),(R u121 Z2516 121),Z3724,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1527,(R Z2883 u64 64),(R Z3947 u78 78)⟩,⟨(R Z533 u15 15),Z1765,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4059⟩,⟨Z969,Z2112,Z3500,(R Z4157 u60 60)⟩,⟨Z1220,Z2604,Z3791,Z1220⟩⟩,⟨⟨(R u100 Z177 100),(R u79 Z1582 79),(R u57 Z2926 57),Z3984⟩,⟨(R u79 Z660 79),(R u37 (R Z1888 u5 5) 37),Z3260,Z4077⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z2259 108),Z3574,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u121 Z1277 121),(R u37 (R u21 Z2710 21) 37),Z3873,(R u121 Z1277 121)⟩⟩,⟨⟨Z377,Z1608,(R u121 Z2973 121),Z4015⟩,⟨(R u79 Z808 79),(R u101 Z1937 101),Z3308,Z4118⟩,⟨(R u85 Z1107 85),Z2383,Z3661,(R u85 Z1107 85)⟩,⟨Z1358,Z2790,Z3905,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1482 85),Z2840,Z3934⟩,⟨(R u10 Z475 10),(R u101 (R u65 Z1698 65) 101),(R u57 Z3111 57),Z4041⟩,⟨Z925,(R u100 Z2043 100),Z3388,(R Z4138 u60 60)⟩,⟨Z1191,Z2553,Z3761,Z1191⟩⟩,⟨⟨(R u65 Z116 65),Z1544,Z2888,(R Z3952 u78 78)⟩,⟨(R u79 Z544 79),(R Z1788 u36 36),Z3206,Z4063⟩,⟨Z980,Z2181,Z3519,(R Z4162 u60 60)⟩,⟨Z1225,(R Z2616 u59 59),Z3826,Z1225⟩⟩,⟨⟨Z184,Z1586,(R u121 Z2930 121),Z3990⟩,⟨(R u79 Z775 79),(R u101 Z1894 101),Z3291,Z4083⟩,⟨(R u85 Z1066 85),(R u108 Z2265 108),Z3598,(R u85 Z1066 85)⟩,⟨(R u10 Z1305 10),(R u101 (R u85 Z2736 85) 101),Z3877,(R u10 Z1305 10)⟩⟩,⟨⟨Z404,(R (R Z1629 u28 28) u64 64),(R u121 Z2977 121),(R Z4019 u20 20)⟩,⟨Z830,(R u37 Z1961 37),Z3317,Z4122⟩,⟨(R u21 Z1130 21),Z2390,Z3670,(R u21 Z1130 21)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2794,Z3913,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1507,Z2855,Z3938⟩,⟨(R u10 Z480 10),Z1729,(R u121 Z3138 121),(R Z4047 u60 60)⟩,⟨Z934,(R u100 Z2056 100),Z3432,Z4143⟩,⟨(R Z1203 u20 20),(R Z2566 u58 58),Z3775,(R Z1203 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),Z1554,(R Z2907 u116 116),(R Z3956 u78 78)⟩,⟨(R u79 Z557 79),Z1817,Z3211,Z4069⟩,⟨Z988,(R (R Z2195 u44 44) u59 59),Z3545,Z988⟩,⟨(R u57 Z1239 57),Z2639,Z3833,(R u57 Z1239 57)⟩⟩,⟨⟨Z285,(R u79 Z1591 79),(R u121 Z2935 121),Z3998⟩,⟨Z790,(R u101 Z1901 101),Z3296,Z4094⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u108 Z2272 108),Z3616,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1337 u74 74) u92 92),Z2753,Z3881,(R (R Z1337 u74 74) u92 92)⟩⟩,⟨⟨(R u65 Z446 65),Z1634,(R u121 Z2981 121),(R Z4025 u20 20)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1987 101),Z3322,Z4126⟩,⟨(R u21 Z1143 21),(R u79 Z2428 79),Z3710,(R u21 Z1143 21)⟩,⟨(R Z1388 u92 92),Z2802,Z3921,(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1515,Z2862,(R (R Z3943 u20 20) u78 78)⟩,⟨Z521,(R u100 Z1750 100),Z3155,Z4055⟩,⟨Z956,(R u121 Z2096 121),Z3439,(R Z4151 u60 60)⟩,⟨Z1215,(R Z2591 u116 116),Z3782,Z1215⟩⟩,⟨⟨Z146,Z1562,(R Z2911 u116 116),(R Z3960 u78 78)⟩,⟨(R (R Z590 u28 28) u44 44),(R u108 (R u100 Z1855 100) 108),(R (R Z3236 u59 59) u64 64),Z4073⟩,⟨(R (R Z1039 u92 92) u116 116),(R u108 (R u100 Z2251 100) 108),Z3560,(R (R Z1039 u92 92) u116 116)⟩,⟨(R u121 Z1265 121),(R Z2644 u116 116),Z3854,(R u121 Z1265 121)⟩⟩,⟨⟨(R u79 Z335 79),Z1597,(R u121 Z2941 121),Z4006⟩,⟨Z794,(R u37 Z1911 37),Z3302,Z4114⟩,⟨(R u21 Z1085 21),Z2369,Z3632,(R u21 Z1085 21)⟩,⟨Z1341,Z2767,Z3886,Z1341⟩⟩,⟨⟨(R u10 Z462 10),(R Z1653 u92 92),(R u121 Z3028 121),(R (R Z4031 u20 20) u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2000 101),Z3328,(R Z4130 u60 60)⟩,⟨(R u85 Z1159 85),(R (R Z2460 u44 44) u64 64),Z3718,(R u85 Z1159 85)⟩,⟨(R Z1392 u92 92),Z2811,Z3925,(R Z1392 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
