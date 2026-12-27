import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2719865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436873824) (lf 57349) (lf 57349)) (lf 88521223381137) (lf 811075) (lf 69826371108926)) (node (lf 92919001391241) (lf 1532077) (lf 14966989007) (lf 3293511)) (node (lf 10537312403) (lf 12550856883) (lf 16980385949) (lf 15302098972)) (node (lf 120407194837147) (lf 139101174472877) (lf 1958123) (lf 12080144436))) (node (node (node (lf 1335443) (lf 139654889193596) (lf 1335443) (lf 1335443)) (lf 1351843) (lf 118211393167559) (lf 141304157438144)) (node (lf 1171471) (lf 15906218149) (lf 123709085573265) (lf 83572547584016)) (node (lf 30238650343447) (lf 34088551858214) (lf 52232909938719) (lf 15302115358)) (node (lf 10537312397) (lf 69823216705567) (lf 131407143362735) (lf 15302311990))) (node (node (lf 1105927) (lf 6641602578041397330052) (lf 114362699792520) (lf 3178773)) (node (lf 114910844690577) (lf 16040468655) (lf 1613973) (lf 139647641436176)) (node (lf 118208171548823) (lf 16845873339) (lf 122609976598687) (lf 1597603)) (node (lf 8191210140627843072142) (lf 140200686117023) (lf 1859795) (lf 1638467))) (node (node (lf 1122313) (lf 8486285992611741450374) (lf 7315529805) (lf 3309863)) (node (lf 14161240211) (lf 106114751766697) (lf 1827035) (lf 10201423896)) (node (lf 13745371906056) (lf 68723839311901) (lf 129757741859012) (lf 17046986878)) (node (lf 53328528777233) (lf 106115691323553) (lf 2072701) (lf 14362935382)))) (node (node (node (node (lf 155655) (lf 139653010145376) (lf 155655) (lf 155655)) (lf 123708011454621) (lf 1859779) (lf 1153061709118554334)) (node (lf 6198790635083801870468) (lf 3288703013) (lf 16040714439) (lf 3293515)) (node (lf 10537345173) (lf 1482805) (lf 1135030266031079580) (lf 139648446742556)) (node (lf 981871590655615122) (lf 139100905971869) (lf 8389501005) (lf 123157382692916))) (node (node (lf 1409359877) (lf 1351717) (lf 118210990497927) (lf 3227907)) (node (lf 96217938927759) (lf 8707709976289488437388) (lf 1008921229322191048) (lf 11275468816)) (node (lf 47832447000599) (lf 105015642742935) (lf 123710025195735) (lf 139648580960286)) (node (lf 52231030448159) (lf 69823216607263) (lf 1144045712696787118) (lf 139650191573046))) (node (node (lf 2617434119) (lf 1368103) (lf 745551) (lf 3211543)) (node (lf 7674638256168252850316) (lf 12819226767) (lf 51682885648406) (lf 10939990040)) (node (lf 100615985488019) (lf 9224227824150620029082) (lf 1843297) (lf 14362632278)) (node (lf 35736342749213) (lf 105015642808479) (lf 2056315) (lf 15033172035))) (node (node (lf 84122371432583) (lf 96768366002340) (lf 15906513101) (lf 3244331)) (node (lf 29138736029715) (lf 864788446912544936) (lf 16846151899) (lf 86871887822876)) (node (lf 88520954929289) (lf 95507501207548606221221916) (lf 129757741613220) (lf 1376323)) (node (lf 53330676293657) (lf 141300197728417) (lf 8389492796) (lf 1638507)))) (node (node (node (node (lf 9518817198302440767492) (lf 16913301628) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454609) (lf 15369576645) (lf 1148555359906676926)) (node (lf 42333143965709) (lf 7315234853) (lf 8781650092566125265038) (lf 3318163)) (node (lf 99516339626117) (lf 32988905898004) (lf 53332690034719) (lf 98966650126366)) (node (lf 1286173) (lf 35738356244535) (lf 130307497500845) (lf 138550545711156))) (node (node (lf 9463472261) (lf 125905692598437) (lf 127008023044231) (lf 3326211)) (node (lf 927837191354310790) (lf 7449485359) (lf 5839151123) (lf 9664225296)) (node (lf 84022336846697872777953286) (lf 104465886920854) (lf 123710025162911) (lf 12080930868)) (node (lf 3468267126628559306766) (lf 106115691405495) (lf 663601) (lf 117660629778496))) (node (node (lf 10134560903) (lf 96218610196615) (lf 1679555) (lf 3293473)) (node (lf 10134659219) (lf 1450033) (lf 122609976533143) (lf 105563317338136)) (node (lf 118208171532423) (lf 68723839311931) (lf 53332622835744) (lf 1867939)) (node (lf 53328528793625) (lf 9371810785588751483038) (lf 8523833403) (lf 1884227))) (node (node (lf 110511187370119) (lf 96768365985928) (lf 1679501) (lf 3178813)) (node (lf 29138736029701) (lf 3691421747) (lf 16980386011) (lf 98966515908636)) (node (lf 84122707067016) (lf 139101174472891) (lf 127008761233574) (lf 15033761888)) (node (lf 88521357631633) (lf 1153027620231151776) (lf 17249050813) (lf 123159664394326)))) (node (node (node (node (lf 1597573) (lf 17047535742) (lf 1597573) (lf 1597573)) (lf 303139) (lf 15369543813) (lf 141304224555201)) (node (lf 112710479126669) (lf 11879686285) (lf 5436448785) (lf 3162491)) (node (lf 6641530511650192507012) (lf 846776247694688404) (lf 69825498701903) (lf 13087522846)) (node (lf 270233571774644236) (lf 69823350956087) (lf 8523735119) (lf 13087719478))) (node (node (lf 10000375941) (lf 99517413499013) (lf 110514274869385) (lf 3178765)) (node (lf 44533509398541) (lf 7449600047) (lf 1728659) (lf 123154966773776)) (node (lf 100615582834835) (lf 8254890043) (lf 140202699612375) (lf 12886237248)) (node (lf 7010483411371519295630) (lf 106115691372703) (lf 67076786634802) (lf 12885778496))) (node (node (lf 11208417415) (lf 127004935774343) (lf 1794243) (lf 3326245)) (node (lf 10403111059) (lf 4362477585) (lf 122060220711062) (lf 117657945423896)) (node (lf 7896026205551422750854) (lf 35738221977629) (lf 1153045214564843680) (lf 1925283)) (node (lf 18143888220177) (lf 35738289143840) (lf 16980598971) (lf 16912449603))) (node (node (lf 110510650499205) (lf 483363) (lf 6375989319) (lf 3277119)) (node (lf 10182836931262867980292) (lf 3691405331) (lf 1843405) (lf 13087506460)) (node (lf 50029859676187) (lf 106115557138605) (lf 909419) (lf 16912810108)) (node (lf 106113677910169) (lf 1597507) (lf 69827243532351) (lf 15772336214))))) (node (node (node (node (node (lf 155653) (lf 15033262176) (lf 155653) (lf 155653)) (lf 106113677893785) (lf 1614019) (lf 141304358887647)) (node (lf 110511187435657) (lf 1532079) (lf 16040730831) (lf 3342663)) (node (lf 12147925139) (lf 12282388627) (lf 2072781) (lf 15436316700)) (node (lf 102815008776339) (lf 139101174472861) (lf 1925347) (lf 13087703092))) (node (node (lf 1597587) (lf 1368227) (lf 127007486189767) (lf 3162371)) (node (lf 9961593105863934074886) (lf 12684992653) (lf 123709085556937) (lf 85771570872336)) (node (lf 47830836387863) (lf 34088551858198) (lf 69825364418639) (lf 15436333086)) (node (lf 6936696433977169445004) (lf 34638307647519) (lf 140203773255855) (lf 15436529718))) (node (node (lf 1543577607) (lf 8412490009117514285188) (lf 114362699776136) (lf 3227925)) (node (lf 6493974569610265067656) (lf 12819226791) (lf 14094467220) (lf 85772107743256)) (node (lf 100615582834823) (lf 12819325083) (lf 140202699579551) (lf 1638435)) (node (lf 8191210140077751713934) (lf 105015911309471) (lf 1859763) (lf 1638595))) (node (node (lf 13745036271623) (lf 92919941079177) (lf 486432745389064204) (lf 3326247)) (node (lf 7748434236364146507923) (lf 97318390276241) (lf 1794259) (lf 15771828248)) (node (lf 17593863946248) (lf 33538661785629) (lf 129757741858980) (lf 12080971828)) (node (lf 53330676293661) (lf 141300197744817) (lf 8389607532) (lf 15034024032)))) (node (node (node (node (lf 548871) (lf 1884388) (lf 548871) (lf 548871)) (lf 106113677861009) (lf 178125514752004) (lf 1153061709118554302)) (node (lf 7379382255801213173892) (lf 4094042157) (lf 16040845519) (lf 3342667)) (node (lf 99516071190661) (lf 32988906012708) (lf 1826911) (lf 10603487262)) (node (lf 981886983952629915) (lf 139100905906333) (lf 8389500973) (lf 15302295604))) (node (node (lf 2483101701) (lf 1315075282931302404) (lf 127007083520135) (lf 3252619)) (node (lf 113810124972175) (lf 3288719399) (lf 1008921229322190992) (lf 98965710602256)) (node (lf 47832446984211) (lf 104465887019174) (lf 140202833862875) (lf 1376291)) (node (lf 52231030431767) (lf 96111964126363120197550110) (lf 7449976913) (lf 12885450816))) (node (node (lf 4764917767) (lf 30239724199943) (lf 745539) (lf 3227927)) (node (lf 7674638256168252850312) (lf 16040583343) (lf 47834259308566) (lf 11275534360)) (node (lf 118208171532435) (lf 1548349) (lf 53332689952801) (lf 15033172003)) (node (lf 53328528793629) (lf 140200551833775) (lf 8523849851) (lf 15033983072))) (node (node (lf 92918464454791) (lf 792726454291169416) (lf 1679557) (lf 3260715)) (node (lf 29139004465171) (lf 797232803100295312) (lf 14967070875) (lf 10469269532)) (node (lf 720660063086346376) (lf 95509714830349899919622172) (lf 131407143526599) (lf 1597608)) (node (lf 53330676293649) (lf 141300197630113) (lf 139105067180221) (lf 1925320)))) (node (node (node (node (lf 1106053) (lf 17047519358) (lf 1106053) (lf 1106053)) (lf 8265006124671624773776) (lf 13490495621) (lf 141304359002337)) (node (lf 9887797121270329483268) (lf 7315365933) (lf 1712209) (lf 3342691)) (node (lf 10537312389) (lf 103366241173668) (lf 53332690001999) (lf 100066161770526)) (node (lf 33537319477269) (lf 35738356244511) (lf 1067481769849749676) (lf 139650057355316))) (node (node (lf 10000343173) (lf 99517145063557) (lf 7896134315035445444742) (lf 3350935)) (node (lf 26939175854089) (lf 4228243495) (lf 12470404365078690807826) (lf 13087408144)) (node (lf 84023517438318590189256710) (lf 855784546461073558) (lf 140202833862863) (lf 12214255651)) (node (lf 88521357615255) (lf 106115691405471) (lf 1007699) (lf 123158187999296))) (node (node (lf 11208302727) (lf 127005338443943) (lf 1794253) (lf 3178789)) (node (lf 10403094675) (lf 4362477615) (lf 122060220809414) (lf 10201096216)) (node (lf 118209782210711) (lf 33539064504349) (lf 53332622835744) (lf 1884195)) (node (lf 35736342749201) (lf 9371806279240076607646) (lf 114248139091603012690067514) (lf 1884355))) (node (node (lf 110512261111943) (lf 368675) (lf 1695823) (lf 3244349)) (node (lf 29139004465157) (lf 3959857203) (lf 2072795) (lf 100066027552796)) (node (lf 87971199107208) (lf 103916399665309) (lf 130857387475110) (lf 1867944)) (node (lf 106113677910173) (lf 9445602264933595480224) (lf 16980484285) (lf 15302574166)))) (node (node (node (node (lf 1204359) (lf 16912449643) (lf 1204359) (lf 1204359)) (lf 319523) (lf 8412634141899923931268) (lf 141304291885280)) (node (lf 112711552868493) (lf 15906250925) (lf 6510223377) (lf 3187075)) (node (lf 1237015) (lf 103366241058964) (lf 53332689936415) (lf 13423067166)) (node (lf 88521223397517) (lf 35738356146207) (lf 8523735087) (lf 13423263798))) (node (node (lf 11074183301) (lf 125906229502117) (lf 114362699792580) (lf 3244301)) (node (lf 2951695233922430500872) (lf 11879702695) (lf 14698602707) (lf 15302000656)) (node (lf 118207768879251) (lf 4501284810151336230938) (lf 122610245099679) (lf 548899)) (node (lf 8191075032088930599054) (lf 140200686117047) (lf 2056419) (lf 15772155968))) (node (node (lf 13355901063) (lf 127005875364007) (lf 1925339) (lf 3211559)) (node (lf 12013723795) (lf 106114751783081) (lf 999917328870719638) (lf 123155503644696)) (node (lf 1253401) (lf 68723839311925) (lf 1594332548849745954) (lf 16912449571)) (node (lf 35736342732825) (lf 35738289045536) (lf 17114816731) (lf 16913031292))) (node (node (lf 92919001325701) (lf 876603) (lf 7449731143) (lf 3350935)) (node (lf 99516071190675) (lf 12282405043) (lf 2072801) (lf 13423050780)) (node (lf 10404368998033204142098) (lf 106115557138589) (lf 876643) (lf 17047027838)) (node (lf 123705863954585) (lf 565315) (lf 69827176546398) (lf 138552827412566))))) (node (node (node (node (node (lf 286725) (lf 15772418144) (lf 286725) (lf 286725)) (lf 123705863938201) (lf 1630403) (lf 140204578824383)) (node (lf 110512261177481) (lf 1053944579064430754) (lf 14027448463) (lf 3162443)) (node (lf 86321931657349) (lf 12550824083) (lf 1679517) (lf 10469859356)) (node (lf 120407194820755) (lf 103915996946589) (lf 2056427) (lf 13423247412))) (node (node (lf 873787397950718084) (lf 1466531) (lf 113812943986823) (lf 3187075)) (node (lf 9961593105864873598982) (lf 15906349229) (lf 114912724066449) (lf 86871082516496)) (node (lf 30238247673863) (lf 30239925518358) (lf 52232641437727) (lf 10604077086)) (node (lf 1302559) (lf 69823216672815) (lf 1144045712696983758) (lf 12214689846))) (node (node (lf 2617319431) (lf 8412526037914533249156) (lf 630851) (lf 3277077)) (node (lf 7674566190327676371080) (lf 11745419407) (lf 1761367) (lf 86871619387416)) (node (lf 118207768879239) (lf 12550824091) (lf 140202699514015) (lf 1638563)) (node (lf 1318945) (lf 140200551866551) (lf 1728691) (lf 14362001475))) (node (node (lf 13745036271621) (lf 97318121808009) (lf 14027432133) (lf 3162411)) (node (lf 1220629) (lf 106114751766673) (lf 2056411) (lf 138548666662936)) (node (lf 17593863929864) (lf 68723570810925) (lf 125909249589412) (lf 12215189558)) (node (lf 35736342700049) (lf 106115557105825) (lf 68727664902204) (lf 1867976)))) (node (node (node (node (lf 286739) (lf 1867883) (lf 286739) (lf 286739)) (lf 123705863905425) (lf 13758963909) (lf 1153061709118423230)) (node (lf 7379454313395251101828) (lf 7315267629) (lf 14966972559) (lf 3227987)) (node (lf 10268876933) (lf 32988906012692) (lf 53332690034775) (lf 10940039198)) (node (lf 981886983818403986) (lf 9298023808194401632412) (lf 139104127590605) (lf 15436513332))) (node (node (lf 2483134469) (lf 99517413531813) (lf 127008023109831) (lf 3260675)) (node (lf 113811198713999) (lf 4228259887) (lf 1728595) (lf 100065222246416)) (node (lf 47832447049751) (lf 104465887019158) (lf 123710025162959) (lf 1376419)) (node (lf 2287540397372235497486) (lf 96114251527134608856825886) (lf 7449976881) (lf 13087801408))) (node (node (lf 4765048839) (lf 1324083581831888902) (lf 12175328519692063703106) (lf 3277079)) (node (lf 7674638256168252833928) (lf 16040452239) (lf 51682885550102) (lf 98966247473176)) (node (lf 118209782145171) (lf 35738222026805) (lf 6510329936) (lf 15033720928)) (node (lf 18144022437905) (lf 140200551833759) (lf 8389615707) (lf 1867843))) (node (node (lf 110510650499207) (lf 92919873962120) (lf 15906480325) (lf 3309867)) (node (lf 15944596496389) (lf 864788446912544912) (lf 16846119067) (lf 10940022812)) (node (lf 720660063086346376) (lf 106115557187765) (lf 130857387704518) (lf 1638568)) (node (lf 87046201075363972919820304) (lf 869299194305052832) (lf 17249050861) (lf 16913072252)))) (node (node (node (node (lf 1204357) (lf 1884267) (lf 1204357) (lf 1204357)) (lf 8265006124671490523280) (lf 125907571875973) (lf 141304359002305)) (node (lf 86321394720901) (lf 11879686309) (lf 6510223439) (lf 3285391)) (node (lf 12147990677) (lf 103366241173652) (lf 69825498701911) (lf 105563719991326)) (node (lf 2213753419977885646860) (lf 35738356211759) (lf 1135037413930401964) (lf 105565330604086))) (node (node (lf 11074084997) (lf 125906229469349) (lf 8486430125394151096454) (lf 3178761)) (node (lf 44533509398543) (lf 7449468967) (lf 1761491) (lf 13422952464)) (node (lf 84023517546408279781031942) (lf 4228358203) (lf 123710025097375) (lf 12215148598)) (node (lf 87421577519247) (lf 140200686117051) (lf 1007667) (lf 15302393920))) (node (node (lf 13355786375) (lf 100616656707719) (lf 1695939) (lf 3227941)) (node (lf 12013707411) (lf 35737416605713) (lf 122060220809366) (lf 13087473688)) (node (lf 118209782145159) (lf 68723570860085) (lf 6510215200) (lf 1884323)) (node (lf 53328528793617) (lf 1581121) (lf 17114833147) (lf 876611))) (node (node (lf 84122371432581) (lf 483373) (lf 5436465223) (lf 3211583)) (node (lf 10182728842672787832836) (lf 3557187603) (lf 1794205) (lf 105563585773596)) (node (lf 87971199090824) (lf 139100906021045) (lf 1071983720075411622) (lf 1884328)) (node (lf 123705863954589) (lf 1153027620231053472) (lf 1153060609606910140) (lf 15436791894)))) (node (node (node (node (lf 1335431) (lf 17046683755) (lf 1335431) (lf 1335431)) (lf 417827) (lf 1630279) (lf 141304291885248)) (node (lf 918828891648401540) (lf 12684992677) (lf 123709085573321) (lf 3219847)) (node (lf 30238247673875) (lf 1499191) (lf 69825498701855) (lf 117658348077086)) (node (lf 10537361557) (lf 69823350956063) (lf 140203773452495) (lf 117659958689846))) (node (node (lf 13221798021) (lf 125905692565637) (lf 936859236700815496) (lf 3211535)) (node (lf 88520417992845) (lf 12819243183) (lf 14430134419) (lf 15436218384)) (node (lf 87421443301511) (lf 12819341499) (lf 140202699612319) (lf 1597475)) (node (lf 8191210140627843104918) (lf 106115691307167) (lf 2056403) (lf 138551351017536))) (node (node (lf 13356032135) (lf 127005875298439) (lf 1053962173398220994) (lf 3227943)) (node (lf 14161207443) (lf 97318524493969) (lf 6376087635) (lf 15302066200)) (node (lf 18143619768341) (lf 35738221912093) (lf 15504023779) (lf 16912769148)) (node (lf 53328528777241) (lf 35738154827808) (lf 17114816699) (lf 17046683715))) (node (node (lf 110511187370117) (lf 10994736881380318609442) (lf 7449862223) (lf 3342661)) (node (lf 10268876947) (lf 12550840499) (lf 1843357) (lf 117658213859356)) (node (lf 87421711769747) (lf 139101174472885) (lf 1007723) (lf 100067638165556)) (node (lf 106113677910161) (lf 581699) (lf 69827176546366) (lf 139652339056726))))) (node (node (node (node (node (lf 548869) (lf 138553498501216) (lf 548869) (lf 548869)) (lf 106113677893777) (lf 1728707) (lf 140203773386943)) (node (lf 110512261243017) (lf 1417261) (lf 14966972615) (lf 3244363)) (node (lf 99516339658901) (lf 6863008549520194945170) (lf 2072733) (lf 138548935098396)) (node (lf 837756402579759250) (lf 139100905971885) (lf 1941613) (lf 117659824472116))) (node (node (lf 1089541) (lf 1859747) (lf 127008023060679) (lf 3195139)) (node (lf 87420906365063) (lf 15906218125) (lf 123709085524113) (lf 10939924496)) (node (lf 47830433718279) (lf 34088551759894) (lf 69825364418591) (lf 138549069316126)) (node (lf 52229017165847) (lf 69823216672799) (lf 1076488969238724782) (lf 138550679928886))) (node (node (lf 4764803079) (lf 8412526040113556504708) (lf 647235) (lf 3293461)) (node (lf 7674638247921714299016) (lf 16040452263) (lf 51682885648454) (lf 10200834072)) (node (lf 118209782161559) (lf 16845856923) (lf 8265145767599913156766) (lf 14362001443)) (node (lf 18144022470681) (lf 140200551866527) (lf 137454121795762) (lf 14362894422))) (node (node (lf 1188959098322862084) (lf 792726454291169416) (lf 1712333) (lf 3195179)) (node (lf 15944596496403) (lf 106114751733905) (lf 1794203) (lf 139648178307096)) (node (lf 88520954929301) (lf 68723570810909) (lf 1062975421309026468) (lf 12886278208)) (node (lf 53328528744465) (lf 141300197728433) (lf 8389607484) (lf 1884360)))) (node (node (node (node (lf 548883) (lf 1925348) (lf 548883) (lf 548883)) (lf 123708011454617) (lf 125907840344261) (lf 1153061708313116862)) (node (lf 24740957921293) (lf 4094009381) (lf 16040714383) (lf 3277139)) (node (lf 12147957909) (lf 29140413874196) (lf 69825498701915) (lf 11275583518)) (node (lf 981886983952621714) (lf 1564735) (lf 139104127590573) (lf 12080472116))) (node (node (lf 2483200005) (lf 95119098552453) (lf 118211393151111) (lf 3293443)) (node (lf 113810124955783) (lf 3288719375) (lf 6107619411) (lf 105562780467216)) (node (lf 47832446984199) (lf 100617260679318) (lf 140202833862871) (lf 12080021539)) (node (lf 3468267126628559306774) (lf 96114251522628260181950494) (lf 892977) (lf 13423345728))) (node (node (lf 9597689991) (lf 100617059377319) (lf 1695949) (lf 3244315)) (node (lf 1543675923) (lf 8781505959783715618958) (lf 423386199232135190) (lf 100065759117336)) (node (lf 100615985488007) (lf 35738222026781) (lf 6510329888) (lf 1867811)) (node (lf 35736342749209) (lf 140200551768223) (lf 8389615675) (lf 1867971))) (node (node (lf 92919001325703) (lf 96768366002312) (lf 1941709) (lf 3326251)) (node (lf 29139004497941) (lf 1466419) (lf 1843419) (lf 11275567132)) (node (lf 87971199107220) (lf 106115557187741) (lf 130857387704486) (lf 14362673238)) (node (lf 88521357631641) (lf 1153027620231151792) (lf 141304224653501) (lf 17047289982)))) (node (node (node (node (lf 1335429) (lf 16913318012) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 15369609413) (lf 141304358772929)) (node (lf 95118293082253) (lf 12685025453) (lf 6510223437) (lf 3252619)) (node (lf 12147925125) (lf 99517749035156) (lf 53332690001951) (lf 10603749406)) (node (lf 144131132739452940) (lf 35738356211743) (lf 1957999) (lf 12214362166))) (node (node (lf 13221568645) (lf 125905424130181) (lf 8486466157489704943750) (lf 3326217)) (node (lf 44531361882121) (lf 4228243471) (lf 1794259) (lf 117657408552976)) (node (lf 87421443301523) (lf 4094124083) (lf 140202833862815) (lf 12885426211)) (node (lf 122606218076311) (lf 106115691372719) (lf 679987) (lf 15436611648))) (node (node (lf 13355835527) (lf 127005875314855) (lf 1794255) (lf 3309861)) (node (lf 14161191059) (lf 4362477613) (lf 118211594469526) (lf 13423018008)) (node (lf 7895918115861830975622) (lf 35738221977645) (lf 17248821457) (lf 1925155)) (node (lf 53330676293663) (lf 35738289143856) (lf 16980599003) (lf 1925187))) (node (node (lf 92918464454789) (lf 876589) (lf 6376005711) (lf 3244351)) (node (lf 10182836929063844724740) (lf 3959873587) (lf 16980336797) (lf 10469531676)) (node (lf 1269787) (lf 139100906021021) (lf 893035) (lf 1376363)) (node (lf 88521357598865) (lf 1153027620096835744) (lf 2089087) (lf 14362173526)))) (node (node (node (node (lf 1597575) (lf 17047576702) (lf 1597575) (lf 1597575)) (lf 811043) (lf 1468216364241534982) (lf 141304291655872)) (node (lf 918828892453707908) (lf 11611185293) (lf 114912858284177) (lf 3277179)) (node (lf 47830433718291) (lf 34638307680279) (lf 69825364451415) (lf 123155906297886)) (node (lf 12684861595) (lf 69823216705591) (lf 140203773452463) (lf 123157516910646))) (node (node (lf 7231862348606289805445) (lf 125906229436549) (lf 110514207752328) (lf 3293455)) (node (lf 97317584773263) (lf 11879702671) (lf 14161584277) (lf 138548129792016)) (node (lf 100615985504407) (lf 12685107355) (lf 140202699579599) (lf 1335363)) (node (lf 8191210140627843104910) (lf 140200686117039) (lf 2056371) (lf 139650862661696))) (node (node (lf 7305658333200028598407) (lf 6715398561535624495238) (lf 1679437) (lf 3260711)) (node (lf 12013756563) (lf 106114751783057) (lf 549490837693284378) (lf 15436283928)) (node (lf 17593863946260) (lf 68723839311917) (lf 8634112179769926238370) (lf 17046683683)) (node (lf 35736342732817) (lf 106115691421873) (lf 9372081034554964132026) (lf 17047249022))) (node (node (lf 110512261111941) (lf 1433773) (lf 14027448519) (lf 3211591)) (node (lf 99516339626131) (lf 12148170899) (lf 16980385997) (lf 123155772080156)) (node (lf 102815008792731) (lf 106115557073053) (lf 1941739) (lf 105565196386356)) (node (lf 123708011454623) (lf 680003) (lf 69827176415294) (lf 15302656096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf622e9c57d0ba5 0xcb2411c1c9072e 0x8cc18d482585f6 0x172c2ff48278222) (w 0x68a415c3a71053 0xa1214fc29d053e 0x17fa1dac3b5077e 0x14fc269482d8b66)) (q (w 0x20c628e882a905f 0x188c31286530455 0x170c2b748338022 0x8d41168592906b) (w 0x171425f846d0632 0x20e62de8608906f 0xc8a41dc5b70991 0x20fe096883d85e2))) (q (q (w 0x68a420c14109a9 0x132a421c17d01fe 0x108426c4845825a 0x104c26148478a5a) (w 0xc32425c1171093 0x213e1ac884d81de 0x214618183010319 0x5ca32fc6950cbd)) (q (w 0xef4142485383f6 0x7e40b943b38766 0x83c0fc871e877b 0x1c5242ac7b302e6) (w 0x5cc42a820f03f6 0x215e1e6832c90ab 0x15c242cc411087d 0x2176213885b84ae)))) (q (q (q (w 0x135a42fc4270ae1 0x14c426a4861884e 0x21962d985fa90c7 0x1362433c5d50be9) (w 0x21ae2a188698852 0x1bd2436c3990bfd 0x21be0b983bd03de 0x1c54438c2030dd1)) (q (w 0x4c2437c17310de 0x43c37841318c92 0x21ce17082848c93 0x1d8a43ac2f1061d) (w 0x43c3c94877821e 0x19b4348868890f3 0xc5243dc27d089a 0x9243ec10305fe))) (q (q (w 0x10a4012487f8206 0x9f4319866e9103 0x220e084816c8cdf 0xfba442c2550661) (w 0x221e1be822d076a 0x192a420c5431081 0x424324464b8d2e 0x22260f7870e8c93)) (q (w 0x119621f84650881 0x135a445c2950509 0x93c198488d8852 0xf161e28284911f) (w 0x9b2440c4051101 0x21a2448c2210446 0x171419748938a52 0x19b6336827c912b))))) (q (q (q (q (w 0x9c244bc25904dd 0x132244cc2e1045a 0xb6c137489b905a 0xbf40ac828500b2) (w 0x227644c889101b6 0x41e101810702e9 0x1c6638687190049 0x88c112832f0e69)) (q (w 0x50c09c8024913f 0x21fa450c7df0f52 0x172c2f3487f822e 0x103423384429147) (w 0x229e041816c914b 0x110a2a8c1e10aa1 0x5ca454c49300c2 0x106426148ab8106))) (q (q (w 0x22be25a84d4915b 0x5d2458c3990641 0x1a6c33248b3820a 0x3d413e8641116b) (w 0x22e62088564916f 0x24c13e88b50c71 0x22d62db830c8c73 0x182245dc1d70d89)) (q (w 0x1a5c31448bd8baa 0x165245fc0110cd2 0x23062b085650542 0x165414d82a104e1) (w 0xdd41c382849187 0x70c0f88850870f 0xc2a0e1c32d0382 0xbec18b48c585e2)))) (q (q (q (w 0x232628a84c6918f 0xc822c6c58d0ac1 0xe2c14248cb85e2 0x18cc318437786ee) (w 0x18c617f80e28717 0xc541e1829d0509 0x18ce17d8825062e 0xa12466c3010b8d)) (q (w 0xe6446548cf8602 0x234e114830e91a3 0xeca46ac5dd0509 0x7cc1fb83f506fe) (w 0x236624d855291af 0x4246dc4930aa9 0x6f2314c62b0c52 0x233c196462b82fe))) (q (q (w 0xc4a46ec22304b6 0x94c14248df85f6 0x22fe45f827c91c3 0x1e6a334c66904f9) (w 0x1132471c76d04ae 0xdb414246878d0e 0xe141b9828491cb 0x16462c8856286e7)) (q (w 0xc1a473c29d0629 0x126c35a430781be 0x23ae2c7856291d3 0x23b60f481dd0de9) (w 0x42477c5b50bfd 0x6f2311c6250c46 0x7742a7462582fa 0x23ce08d84cc91e3)))))) (q (q (q (q (q (w 0x57a46ac58511a9 0x23de08d88f581ca 0xc9247cc5d50c15 0x141c37748fb85e2) (w 0x23fe28386f291fb 0xc92480c5070e11 0x1592481c4cb0b6e 0xf3430849058832)) (q (w 0x24260788164920f 0x322485c50b09a9 0x16d42f3490d812e 0x24462e485e6921f) (w 0x244e3b785150ef5 0x245625c83030b8d 0x245e080817d01c5 0x24663ca82570ecd))) (q (q (w 0x142248dc0750189 0x153a48ec44f08ae 0xd142e3491f8396 0xd942f24921868e) (w 0x25448d49238b16 0x249604381749237 0x2392493c3670de9 0xa741c648e586f2)) (q (w 0x24ae27e87089253 0x17fa496c4b50985 0x55a497c527073a 0x2392498c021003a) (w 0x24ce1fa83f105be 0xfc41fb82e50769 0x24de2ae8570926b 0xfc4160829705d5)))) (q (q (q (w 0x14b4269493987ea 0x12ec29484d29277 0x24fe25e84d6927b 0x12d426b4941829a) (w 0xeec297860c9287 0xdbc1bf8284928b 0x252629b860c928f 0x252e02d805d065d)) (q (w 0x21fa4a6c4890b51 0x15742b7487f880a 0x252c1618260929f 0x51c26b832f065a) (w 0x5d401a83169297 0x149c41549518216 0xfdc1db89469057 0x43c18b495387ea))) (q (q (w 0x252c0a3889e92ab 0xaec0a182609297 0x986195832d0446 0x15d24abc3c10e21) (w 0x256e2cb8959883a 0x1fec41085270e4d 0x257e08d832e92bb 0xce0b9803302dd)) (q (w 0x24a24b0c0370985 0x24a618b8315067a 0xfd24b1c10f0629 0xb941d949658576) (w 0xb3a4b3c3f107ee 0x96c19549698152 0x25b61d8828492d7 0xcaa4b7c17f0691))))) (q (q (q (q (w 0x185c4a249718776 0x222e15e888a928b 0x130a4b9c0550ae1 0xdc2b24975821e) (w 0xf4e1e983ec92ef 0xc5a4bcc5c30625 0x12d44ba497b8b86 0xe2e1c5801092fb)) (q (w 0x25961db89650655 0x7024bfc25d065d 0x29c06549818152 0xf4619e83d09307) (w 0xc5a1e2c3cb0789 0xb0c1974985847e 0xf44161c2fb104a 0x10ac22043d1904a))) (q (q (w 0x239e4738316930f 0x5624c4c52f09a9 0x7024c5c0150026 0x26361e48331058a) (w 0xf424c7c3c51049 0xbec18a82c30c66 0xf461dd88248587 0x90a248c0ab0921)) (q (w 0x18ce18b84c30822 0x26460ff83b307e9 0x264e110822512a9 0x26561c083710509) (w 0x265e4ca82c111f1 0x1bea497c5cb125d 0x18324ccc7ed06c2 0x16d42e48323071e)))) (q (q (q (w 0xbec09f88569337 0xa141e3860c933b 0xbfc0ac499f91aa 0x149c41449a185f6) (w 0x16162c285de9347 0x10da2d2c5810b49 0x16042d34437880a 0x10d620284348b4f)) (q (w 0x10ca2afc4090abd 0x100c20d4433880a 0x97e111825e8837 0x164a2d4c5810b51) (w 0x15fc2ca45938afe 0x90e11082428b2b 0x912120c2210481 0x88412342458442))) (q (q (w 0xc1e1a28306848f 0x25322efc2211115 0x86c12645818b02 0xfee1fd840a849b) (w 0x107a205c3ff0965 0x15ec2ad441f87fa 0x8ae10c822a8967 0x225a2adc15110d5)) (q (w 0x1d84450486b80e6 0x225e100891a9117 0x259a450c57f1185 0x15fc41b48c383fa) (w 0x246e1f38996906f 0x252a443c221110d 0x864419494b863a 0x18be31780109067))))))) (q (q (q (q (q (q (w 0x42313c6270021 0x199413e40118c5a 0x1996333827c8c5b 0x113213ec66b04f9) (w 0x1a2422646678d0a 0x1136345844c8cd7 0x102a342c68d0815 0x1a4c259440b8d1e)) (q (w 0x1a2634f85d28967 0x18b22e9c6990ba5 0x1a6c333462d8d36 0x174e34d85d28ccf) (w 0x1992313c69d0c4d 0x1a5c32146658d3a 0x195634b86548c87 0x1a1232ec6970cb9))) (q (q (w 0x1a5400846858d2e 0x9f634a827c8023 0x191a31fc6910c7d 0x1a4432846478d22) (w 0x1a0634886808ca3 0x19aa317c6910c5d 0x19ec32c466b8d22 0x198e33d86628cb3)) (q (w 0x9231bc67b0c6d 0x101c012445588aa 0x100e2018024880f 0x9233dc73d0049) (w 0x101401243f987f2 0x10262048024880b 0x92228c4510049 0x1dac012445988b2)))) (q (q (q (w 0x1a363e780248d17 0x92347c7c30049 0x1f6c01246918f5a 0x1a563ef80248d27) (w 0x9234bc7c70049 0x1f4c01246998f32 0x1a7636a80248d37 0x9234fc7cb0049)) (q (w 0x1acc01246d58f06 0x9637c80248d67 0x1172011c02308b9 0x6422e46f98e82) (w 0x7e00f845c8033 0x157a22ec7590df1 0x894183455f844e 0x19ee10b867a860f))) (q (q (w 0x10221fcc73f07f1 0x87c2594409844e 0x12ce396868a843f 0x1a3a345c7510d19) (w 0x1ce4348468d8e8a 0x1a463ae86928d1f 0x1a5a349c7610d29 0x1cd434c46958e92)) (q (w 0x1a663aa869a8d2f 0x1a7a34dc6c90d39 0x1cc436a469d8e9a 0x1a9e35386b28d3f) (w 0xcc2012c6ed0049 0xf7c48d46b391ba 0x1b5617d889c87bf 0x1bb60a181390d1d))))) (q (q (q (q (w 0x17042f485870acd 0xd6c38346f98986 0xbcc45f473586b2 0x1044221473d85ea) (w 0x50c09c84028e83 0xe5c09683228eb3 0xbb615e82ec8ed7 0x21ac1368295048d)) (q (w 0xe3418a478384b2 0x1e662df85dd11ce 0x1eb611a82ff062d 0x12ca3e1c3c50659) (w 0x1daa3e3c0fd021a 0x101421f47cb85e2 0x1d6609c81430eb2 0x12ca3e7c233062d))) (q (q (w 0x208a3e9c1430272 0x4e434f47db86c2 0x95c2b747df8286 0xf7c1df83f49047) (w 0xb944b643df932a 0x21ae1fb83f105be 0xfc244ec3b707e9 0xec18943df87be)) (q (w 0x23762ea860c917f 0x246e17282df0509 0x11324a6c11d0c51 0x153a4b3c495092e) (w 0xbf44b745118a22 0x12f40a580e292db 0x4d4008864c92df 0x265e17c8322826b)))) (q (q (q (w 0xf0438949a5823a 0xeec39449a78f52 0xc8a4d3c9a70772 0xf0446e49a98b6e) (w 0x19124d5c6150a86 0x7c437a40118022 0x45c1fc46458d5e 0x109421e46af8206)) (q (w 0x26be210882e935b 0x1a3a4d8c0e70c5d 0x1a3e00c801f0046 0x1a4a4d9c5b50641) (w 0x26d640f8019003e 0x26de04a80790199 0x260a4dcc61511b9 0x127c066498380da))) (q (q (w 0x26ee04a80790032 0x17fa24bc4970aa9 0x4944a649bd8742 0x26fe0a98714929b) (w 0xc8a4e0c1550d25 0x54443449c38242 0x199c3388368938b 0xeb413e867886d3)) (q (w 0x15f42f14667866a 0x271e17b85b88ce3 0x17f24e4c5cf0bcd 0xeca158c2ad0562) (w 0x26cc15849cb812e 0x134a158c2ad0556 0xbec18a49b3884e 0x25a61e48968939b)))))) (q (q (q (q (q (w 0x22ba4e7c3cd11b9 0xaac19349d182a6 0x15dc33849d3855a 0x275614585e88ce3) (w 0x3e24ebc3511391 0xdf446f40118022 0x15f42bc85fa93b3 0x2776213856c93b7)) (q (w 0xf6201ec03d0805 0x1a2a4efc3510726 0x278600c8023003e 0x18324eac28d13a9) (w 0x12d443049e38c42 0xf6110803c93cb 0x279e08d850b09b1 0xc92347c7bb0d1d))) (q (q (w 0x11ac28447bb8242 0x8c20249e98986 0x6400f869493d7 0xeba34ac7f90046) (w 0x16ec30843af8cf2 0x40c47386328b77 0x135a319c84b05fe 0x10f23fcc42902aa)) (q (w 0x18f405149ed881a 0xdec08a89cc93df 0x26ce25a89b293e3 0x106a4f9c4270881) (w 0x40c4fac4c308d6 0x14742a749f7802a 0x27ee00f803c93f3 0x27f628c850f0cd5)))) (q (q (q (w 0x207e40f80231369 0x26d63f785430e35 0x27fe3ee85430e2d 0x280611282210625) (w 0x92501c5bf062d 0x27aa502c115022e 0x212a4f5c4210852 0x15042694a07896a)) (q (w 0x40c5024a098842 0x15b4163825e940b 0x1194255425f8ae2 0x160c2af4a0b8882) (w 0x110401b843a8abf 0x283e08184c2941b 0x169a45fc8bf0629 0x14421e4a118596))) (q (q (w 0x285627285849427 0x17ea50bc4bd080d 0xf244b54a198b96 0x4541b983149437) (w 0x4841cb8322943b 0x2886030826a943f 0x322511c2d104dd 0xf72512c0cb0062)) (q (w 0x146c2a942d585aa 0x289e29c84d28a37 0x63a514c35b0bc9 0xc404f4a2b81b2) (w 0x5d2018c0c90196 0x12742ac4a2d821a 0x3f40b74a2f8a6a 0x11c40d0809e9463))))) (q (q (q (q (w 0x31406582990072 0x68603884b28073 0x11c603e810b02e9 0x28ce09b813d0965) (w 0x25d21efc3bb07bd 0x254401b8a358b8a 0x28de2c3856892a3 0x13524b9c05312e5)) (q (w 0x147448f4a39828e 0x23e630a88f8923f 0x135a51dc07502e9 0x101a51ec147112a) (w 0x4f40b94a3f80e2 0x290e03481f71483 0x29160b7805102e9 0x1582523c55d0ac5))) (q (q (w 0x53c2594a498aba 0x40c2594a4b8292 0x16642fd4a4d822e 0x2946213843a949f) (w 0x294e0fe891b07d9 0xf7252ac50d0a9d 0x211a52bc35f13aa 0x13e400f849d1426)) (q (w 0x211e21484ef0982 0x296610d821d0641 0xff452dc1290995 0x15742e34a5d87fe) (w 0xc5417f803c94bf 0x60438b4a618636 0x3bc0af4a638dee 0x57a533c1dd14cb)))) (q (q (q (w 0x7745314a6983d2 0x34c1fc4a6383a2 0x183c16681c094d7 0x29ae0868a6a94db) (w 0x1c5a537ca5d0f89 0x18344cd83c10242 0x1bda4cdc5cb0fba 0x29c6178830d06b2)) (q (w 0xe44144827d0d11 0xc2c1ee83950732 0x1cec1ac81e307b2 0x29ce178844b0faa) (w 0xd7c33280b313dd 0x277c4e98163035a 0x1cec22383db07b2 0x73c1cb800b0faa))) (q (q (w 0xff442240b38242 0x2e431c41ad87fe 0x15540cc8a5707ba 0x1f5439d81e306c2) (w 0x1ac205cc445000e 0x5b43e081998106 0x5b231cc5550936 0x7ac358884580ea)) (q (w 0x5f41fc81ef0c72 0x132c08d80b90dee 0xe540bb83ff07fa 0x132a31cca6b0722) (w 0x27be1ff83fd0236 0x3dc047835d0329 0x174c344864104fa 0x132c18f85b914e6)))))))) (q (q (q (q (q (q (q (w 0x1f5439d83ff07fa 0x112c200800f000e 0xe641ca8177011f 0xe5404740f78722) (w 0x15b2047c3910732 0x3da0cac59d0846 0x1f6428386f702b6 0x140c01140f78c72)) (q (w 0x21141fc444b8fae 0x704055844b0ba7 0xe3c07b86b103ee 0x29ac31c87d913de) (w 0x1f6428386f703c6 0x141c37b40f78c72 0x131a31cc1e30897 0xffc1fe80f70a16))) (q (q (w 0xbf417f818c81ef 0x1bdc1ac8781062a 0x29ac1ec834b0a0e 0x1eac31c80f70d13) (w 0x22da422c79709ce 0x173c0f189d50556 0x16e41ec83d7061a 0xffc178835b1196)) (q (w 0x3c00387d50e76 0x5f42e942ab8802 0x78c0f586f70d62 0x1da22e9ca6b038a) (w 0x1bdc0be83f9104e 0x174c1ec834b06c2 0x132c08d82ab0f02 0xff407b88450fb2)))) (q (q (q (w 0x1e5c0ad84e707fe 0x6b438b40f78f56 0x3de3cb80f7104f 0x19940cd834f0ded) (w 0x20431e80c70196 0x124c05a86b10146 0x1f5439d84470aa6 0xf6414582d10016)) (q (w 0x5dc0d882af0142 0x1da40eb839707b6 0xd1c1a189e28143 0x12d434484d51456) (w 0x1f2438b81d7072e 0x142c28e87dd0f56 0x1eac3e487170142 0x4cc32586688147))) (q (q (w 0x1f5439d883d069a 0xc5205ac00f0016 0x4cc19182ef14d6 0x1f5439d827d0c9a) (w 0x1e041a5800f0016 0xf6c14582b1016a 0x271a007c15b07b2 0x2d620083ff0672)) (q (w 0xf6405a81a5001d 0x2d625a8840801f 0x1f1400780c78fba 0x4ce0a085d2801f) (w 0x4cc0078399018d 0x1f143d587c90146 0x139c3cb87c901ee 0x8140fd8188801f))))) (q (q (q (q (w 0x31e16c83da8147 0x3de1ff83fd0995 0xfe2099c5330c1d 0x5d20cdc0230032) (w 0x17042b381b1806a 0x106414084c30b2a 0x139c1fc80a3031a 0xac620887c0855f)) (q (w 0xabc07083398986 0x13ec27c84fd0f9a 0x632007ca6b001e 0x5ba157c33f06f6) (w 0x174e0c5844783f2 0x153a31ec90b0a9d 0x18f43e2864b8a2e 0x5bc0e2820f0f92))) (q (q (w 0x3842e981830e2e 0x80c0b745d381b2 0x1f022e9c0d90ba6 0x19360ba863d80fa) (w 0x1a2610181f90311 0x29ac2e983f90c9a 0x1bda007c4e7001e 0x8d418d45d382fa)) (q (w 0x1cee20884c28c9b 0x1f34420c2350ed1 0x22de157831a908b 0x1f0453788610fa1) (w 0x211445b80e101b2 0x3c369879709ce 0xe042fa48458d5e 0x8aa45bc58f0baa)))) (q (q (q (w 0x24c31d890b8caa 0x65c2aa8363016e 0x77443a8165061a 0x111400384fb0f92) (w 0xbc437b80ef02ee 0x34c08983f8800f 0x1e28380068127 0x1f1404984b50671)) (q (w 0xd9c186409394ba 0x1bdc0cbc0ef016f 0x1f3400387d90126 0x1b4c422878105e2) (w 0x2132003c797001e 0xd84369809385e2 0x10641fc43638dee 0x1f244c484c301b2))) (q (q (w 0xe443ee80b9096a 0x1abc1ec83950732 0x76c1b083630f02 0x29743e281770dee) (w 0x170c48240b98da6 0xfe411f819f0632 0x5dc059871702fa 0xd8e3d580b90da6)) (q (w 0xd8c069811107f1 0x17a21b1c7ab0172 0xc2c20c8229146e 0x2cc38b817d07f2) (w 0xd8c3c082f106b6 0x1b4c3d581770172 0x1e5c00780070f9a 0xe2418a40b98fb2)))))) (q (q (q (q (q (w 0xc521b1c0df01a6 0x37c069818b067e 0xf641a58314888b 0x27fc26a463b8f56) (w 0x29743e2863b0732 0x1b4c3d581db0f2e 0x21162ae88b88c77 0x10442b4484d846a)) (q (w 0x11140d2863a9313 0x3c27383630dee 0x38406980b9000e 0x1c5a069c0df01b2) (w 0x16e450f8a730ba6 0x37e178840107fe 0xbc4280884f0ded 0x34c3c080df0f92))) (q (q (w 0x1eac3cb800f0da6 0x34e05c85e1000e 0xc5206fc11b10c5 0xbc442740e18d5e) (w 0xcfc070878106c7 0x139c0c8818d068a 0x1c06986d30f56 0x2e42258797001e)) (q (w 0x135424384d6800f 0x2e627d87c8801f 0x270a069c1f7114d 0x11ac26140e185e2) (w 0xd1c1a1860c868b 0x11162e5886c868f 0x1c5c3e2812d099d 0xffc1fe85370a5e)))) (q (q (q (w 0x11143ee444b8a16 0x382225c50b0896 0x12d426940e1874e 0x134c02d84d4899f) (w 0x54421784d88a03 0x14022e9c189003e 0x54426d463b896a 0x218e02c84d6909f)) (q (w 0x6c051813d0381 0x1824508860c914f 0x27562088560938f 0x1be2508c2f10619) (w 0xc2c186822901ca 0x28ae037826e943f 0x3dc38b811b0779 0x29743698071035a))) (q (q (w 0x23a51bc7c10f56 0x29741ee83db06c2 0x23e35886f705b2 0x5b406981c503de) (w 0x3dc08d81ad0e2e 0x1e02069ca5d0da6 0x394087810914e2 0x5dc52e86d301a6)) (q (w 0x1e5c0038a370f82 0x1c452d86d281a7 0xffc1fe87c101a6 0x1c5a069c797000e) (w 0x26bc4e287dd0a3a 0x139c2a7801f0a16 0x28de25a87d7068a 0x34c3e2800703d2))))) (q (q (q (q (w 0x1f043698a6901ca 0x29c62a0801e94d7 0x7a539c1e711b1 0x13ac53ac5410a06) (w 0xe9c38b89c50fae 0x62253bc6150fba 0x140439d84eb033a 0x186c3e684b50ab6)) (q (w 0x29de2a4801b14ee 0x1eaa53cc40d0875 0x1c5a53bc7c114ee 0x20a4418850b138a) (w 0x142c0e881ae94f7 0x1f742ad85010e2e 0x6ba2adc4b514f6 0xc8a0d7c1d10a3a))) (q (q (w 0x142c4e24a7d8b6a 0x6bc38b8a7d0bfe 0x156c3ec86150fba 0x29ac3d58a770f82) (w 0x34c3e2800702ee 0x16e20d7c6d30f2e 0x1f642e58a7b063e 0x13ac2a0801f0a06)) (q (w 0x10041ff87d7138a 0x1f040908717063f 0x156c4ff88ae8ab7 0x1b4c0d781210236) (w 0x1c3cb80d30f8a 0x43c51b87c0835f 0xe641ec83590f02 0x18e43e285070dee)))) (q (q (q (w 0x13ac53881888ab7 0x6c214850309b2 0x1f5c28386398f82 0xbc42dc4a6b828a) (w 0x1a22538c40107fe 0x29de087816f09ce 0x1e0253dc3b307d9 0x1f642e58a7114ee)) (q (w 0x10a43e04a6b94d6 0x51425a84d714ef 0x1c06987c5035e 0x1a24441818881a7) (w 0x135c26a805509d6 0x51400d84b5016a 0x51400d8a6a835f 0x7a0d7c1af0fba))) (q (q (w 0x43c217834509ce 0x29c4285878109b2 0x5143eb85cb088a 0x156c3ec442f896a) (w 0x282217c4c5085e 0x2d426a87170a16 0x12d40a2842f0fba 0x1e5c00381af0f56)) (q (w 0x2d603787688143 0x139c28180af003d 0x1f643d583c10382 0xbc4186836706b2) (w 0x43c08487810dee 0x4f43eb816d01ca 0x7dc04787aa835f 0x6bc0e281f903de))))))) (q (q (q (q (q (q (w 0x23243ee80b502ee 0xffc1fe84c70a16 0x1c05087c5104e 0x272c1f9408f8f2e) (w 0x5fc48d806d0186 0xabc37b86b1014e 0x298c0ee81e70e2e 0x1f5c39f81c503a2)) (q (w 0x1f042a780a18036 0x130c0ce8118816b 0x1f1425a84c1033b 0x27120d7c6d314ba) (w 0x74438b82af8a82 0x6bc2738a37003e 0x12d43eb819d081a 0x1b4c05a8a5d0f8a))) (q (q (w 0x153a05ac01b0026 0x2d43e0419d83a2 0xd1c1e08186816b 0x1f020d7c50711ba) (w 0x14741918717063e 0x1f640d787dd0bf2 0xbc453885c91336 0x28da0d7c50b0036)) (q (w 0x28608a87c10142 0x10a451b88f709b1 0x28437b81dd0f82 0x29bc28581af0f02) (w 0x1f12050c6d3016a 0x27fa05aca5d115e 0x54405a850b088a 0x2cc52e87170f8a)))) (q (q (q (w 0x1c05087ab0fb2 0x5dc069808f0da6 0x29dc26d40b58f2e 0x17640c781510b7a) (w 0x21b20c7c4ed0036 0x17543ee818f0a16 0x28605087ab0b92 0x13ac2838a750311)) (q (w 0x174a0c7c01b0fae 0x1f5c2fa84e708de 0x54431c41af8036 0x1f5c0d7833f030e) (w 0x2d4050818f0036 0x1c3cb80d3011e 0x1b4c53780b50a0e 0x10fa047c797011e))) (q (q (w 0x23c05c40a18856 0x157412c8570816b 0x14c40c440b98856 0x39439d40d389d6) (w 0x1c5c298863a830f 0x5dc52e87c50166 0x2bc232801e8167 0x6341a188a700ae)) (q (w 0x1c43eb81090312 0x2cc369801b0896 0x5de27e818880af 0x1c402b816d027a) (w 0x1f6405986d30146 0x1f2405a84e70036 0x1f043cb8007011e 0x28e17880b680af))))) (q (q (q (q (w 0x43c08487810dee 0x139c0bb40b381ca 0x6c059816d027a 0x2ce3e08071041e) (w 0x1c00d84e70311 0x6dc4e28a6e816f 0x1eac05986d3016e 0x1f6404787c900ae)) (q (w 0x2de3cb8007016a 0x27120bbc89314dd 0x62452e87c501a6 0x1b4c00d80b702ee) (w 0x1f6402b87ab0166 0x1c04787c9016a 0x23c3e484fd0f2e 0x73c1ec40078f82))) (q (q (w 0x38a047c39700af 0x4ec07d82ff097a 0x1c5c3ed86f68167 0x7c0cd40b58f56) (w 0x12744d640b78fae 0x13bc27c8411016e 0xa9c2ca40d380e2 0x101c11f803f0ace)) (q (w 0x13ec4ba85c10972 0x1cfc27c8411021e 0x12e439d417781a6 0x1f41fc80fb0313) (w 0x1592069c0d302ee 0x296c3e241778aba 0x1f5c1fe86af108e 0x1704460418f87fe)))) (q (q (q (w 0x63c39d84fb09f2 0x1f5c06986d30822 0x34e3e087cd0f2e 0x183a0c7c39907ad) (w 0x1be20cdc4810906 0x39411487cd0562 0x1f641b3830d0616 0xbc427e86f709f6)) (q (w 0x34e06987810f2e 0xc8a0d7c20f0ab1 0x16520dbc2f10732 0x3f41fc42b1854a) (w 0xcfe1ad830a863f 0x3321a3c4bd10c1 0x190c339442f8132 0x13062ed89e88897))) (q (q (w 0x13ae0b288a90aa9 0x13d41fc82af016d 0x1bdc08081130a0a 0x13ac0e881dd0e2e) (w 0x104425a873b01ca 0x1e5c3e08a5d0f8a 0xabe3e680d30f92 0x3f422a8071087d)) (q (w 0x1f34208873b021a 0x1b4c39f87c10842 0x13cc05b84b5055e 0xc7c39d44eb8a06) (w 0x170421280350ab7 0x15842b4843b0886 0x108c22044258822 0x159e0f183d88883)))))) (q (q (q (q (q (w 0x1cec01a8071063d 0x15a423f85c1087e 0xc7e20884250ac2 0x1c403e88390ab5) (w 0x10ec21f84810906 0x122430444258822 0x10962ea8425090e 0x17b421288c90fb9)) (q (w 0xffc1fe87cd063e 0x2dc27587c50f82 0x34c3e4850309e6 0x10f205bc2af0da6) (w 0x51426c80710902 0x51409d83f8863f 0xaae15587aa884b 0x1354212810d1159))) (q (q (w 0xf0415544eb896a 0x1e5c06987c9071e 0x126c35842ab855e 0x6f40e281f70aaa) (w 0x3dc38b811b0556 0x142c27587c5035a 0x1b4c06987c9000e 0x29c42e587dd055e)) (q (w 0x66422142ab8f2e 0xaac2a684930936 0x1f243e687c10822 0x1f6415786d301a6) (w 0x43c19c4199816e 0xaae15786d3096a 0xce615781750da5 0xdc20d807107f1)))) (q (q (q (w 0x25f41a282ab0672 0x1f140e284b50166 0xffc1fe84c70a9e 0x43c06987c9000e) (w 0x2d2069c2af0da6 0x1e5c10081f70416 0xfe205ac2af0da6 0x1f04425842510d2)) (q (w 0x1b4c00384b50166 0x806069850b055e 0x1eac1b082d907b9 0x7bc0fc86b10dee) (w 0xabc36981c5016a 0x2d63cb81ad0e2e 0x18f41fc84b90c61 0x2d40dd816d009e))) (q (q (w 0x6b407b87170236 0x43c00382010f8a 0x34c28582af0da6 0x1f640cc87810f2e) (w 0x1ec1fc4007816e 0x10d426940b580de 0xd14284845709c2 0x34e12c826c816f)) (q (w 0x51c43080871295 0x10fc21387d081ef 0xc0c25e80f68333 0x1c0cc807107f2) (w 0x666086817081ef 0x51c07b81ad80fa 0xd41fc40f7800e 0x170c18180530aca))))) (q (q (q (q (w 0x806003832d0662 0x234a07bc0f70f81 0x170c0b8856501ca 0xf3442b820105de) (w 0x46c28b87dd0e2e 0xff426584c71192 0x3dc3e2800707fe 0x1f744ce87168557)) (q (w 0x131c00385150a2e 0xffc1fe82ab0f02 0x1da2155c0f70f8a 0xaac3e440b5816a) (w 0xabe1ac83d88557 0x131c0d5810f0f02 0x1c5c3d586f70996 0x214c0e2820f040a))) (q (q (w 0xff44f7817302e2 0xaac07b87c507fe 0xce627e86f68357 0x1c5c0d383d906b2) (w 0x1c100838f079a 0x5bc07e80b4834f 0x149c38b81fb0403 0x132c15581a70fba)) (q (w 0x3dc3e283fd098e 0xc5a07bc1ab07fe 0x1e0417d810f1082 0x80207bc00701ee) (w 0xaac07b87ab041e 0x4e405a40f78356 0x2d600381ab01ee 0x62207bc25704d9)))) (q (q (q (w 0x1c40b941a781fa 0x2d43e641ab8286 0x8061dd8330816b 0xcba155c0870885) (w 0x15451e43f984ae 0xb441eb441b80a6 0x13ae177830c884b 0x2d43e084110f99)) (q (w 0x8d407d8316816b 0x174e1e683328ab7 0xf622ecc07f04d9 0x20ec19245f986b6) (w 0xf1e1e3896c8c13 0x136426a8431142d 0x18e616085a88c63 0x18ee11a82fd0625))) (q (q (w 0x1bd231ec2db10e5 0x157442d43898712 0x124624f84908ce7 0x1a260f581d70d49) (w 0x1a6a357c1e91175 0x1b8c00c801f0046 0x6361a1818c8d63 0xd0e24e84a3003d)) (q (w 0x1b8e094883b0645 0xc3237cc1c714c9 0x12ec513473d8e7a 0x1e5e0c681ba8e7f) (w 0x172c3e6c3670bcd 0x1f6e14885e88faf 0xb36166848f0b4d 0x123e1b287db0615))))))))) (q (q (q (q (q (q (q (q (w 0x132a2d3c5bf12c9 0x1f6e0978325009a 0xcfa3eec475083d 0x209e3978219043a) (w 0x20e6293839d1135 0x1f3a420c14709ad 0x4e433d47cf822e 0x48c41c48478286)) (q (w 0x95406c81569073 0x214e17d87ce81b3 0x24da434c25b129d 0x2194264486d884e) (w 0x21ce2e2831690cb 0x1d3a441c50b1365 0x1cac3a18753109a 0x224e11d88ea909b))) (q (q (w 0x136a453c4b50e75 0x27722b5c5c70ad6 0x8b413448a98aba 0x172c28a85fa915b) (w 0x234e21387429177 0x249247bc48b003d 0x18ca4a5c20f021e 0x7e453d46338972)) (q (w 0x25961b6863a929f 0x25b62b784890865 0x5ba4bac07b02e9 0x2134413499b8236) (w 0x272e4b6885a904f 0x23024f7c1d10c95 0x1d3c208855d0a0a 0xd9c37587570ea6)))) (q (q (q (w 0x27fe10c821d0616 0x1d0c426872f0bc2 0x289e2348560942f 0xc3a51bc3010655) (w 0x21343978219043a 0x29ae28386ea94c7 0x21343978a6f86b2 0x12e40c180e294e3)) (q (w 0x1bc31e867b060a 0x85c0b583ed00f6 0xd2c39581f90eae 0x87453180e50616) (w 0x1b1c426872f0432 0x21c0b640e38e16 0xd6437581ef0e86 0x298c072830b0e56))) (q (q (w 0x4b438580e30e6e 0x2964192838f0236 0x1cbc10c821d0436 0x1d6a071c6c7109a) (w 0x3d20c1ca1714e2 0x34002836b0896 0xf7a002c27904e6 0x145c3af870b03f2)) (q (w 0x140c9854f0a2a 0x1d5c10b81830e6e 0xc3c50b875b0d8e 0x1cbc10c821d0616) (w 0x360718733109a 0x1d6c00684fb0e95 0x1ec423400d942e 0x298c072817502de))))) (q (q (q (q (w 0x1bac1ac830a8307 0x1cdc3958183040a 0x1d6c10c821d0c32 0x1b1c426872f142e) (w 0x38e00680e30e66 0x21343978a6f0615 0x1d6c0c1c21d0432 0x14542a74217942e)) (q (w 0x18540c9875f04e7 0x285c3ad8737000a 0x1d2c531830b042e 0x86410e800d01c6) (w 0x153a002c84d0e5e 0x38e28a800d83d2 0x64e53180ef14d5 0x21343978a170eb6))) (q (q (w 0x124c2a94005800a 0x219213cc50b042f 0x46c2e184cd12b6 0xc1628a83310656) (w 0xdae24382570869 0x10fa1efc55d10b9 0xd1a21ac41500fa 0x12ec47b43478276)) (q (w 0x25cc43084d908ca 0x10d41a3867b028a 0x1d5c2ae84270ada 0x10d63a980050e8e) (w 0x46c0a383250e65 0x143a3821d0436 0x10d621a874e8897 0x10b441a83b70b51)))) (q (q (q (w 0x12ee51e832f0662 0x1d0a3a5c14704ae 0x64c3634435886a 0x1d6c426872f086a) (w 0x1d1c46986728327 0x1d3c3958753000a 0xe3c0f983f08e9f 0x1ccc3dd8a590e16)) (q (w 0xc2c39b834b0e9e 0x298c07786eb104e 0x1cbc10c821d0436 0x1b1a0c9c193109a) (w 0x1d4a0c9c193086a 0x17dc00287470e96 0x17dc27e861a886b 0x64c53180ef0dd6))) (q (q (w 0x213439784350d8e 0x298c07786eb0a0e 0x213439784350d8e 0x1cbc0778a62886b) (w 0x37c385474b909a 0x87410d87bb064a 0x37e0028747096a 0x37c30d874b14d5)) (q (w 0x21d206fc5f70326 0x1cbc21a87330432 0x37c3634219909a 0xe9c08d870b088e) (w 0x87410d8a59064a 0x86407284350e66 0x13541b5832e81bf 0x19ec25e89410606)))))) (q (q (q (q (q (w 0x5c420d808700f6 0x86c22588b10e66 0x1cdc0028747043a 0x141c3ad400581be) (w 0x1b1c07786eb104e 0x37c39b80e5000a 0x16531884d0e5e 0x64c30a81830e6d)) (q (w 0x1cba002c0050ebe 0x143ad884d13fe 0x12d40c340058e86 0x16002872a81bf) (w 0x87a05ac0b50da5 0x185445b41838802 0x64e52e80b4830f 0x18ca10cc5d50f31))) (q (q (w 0x1854443421b8042 0x87e0098782843b 0x27da1b5c2ff0ab5 0x1cc10f44018972) (w 0x106e068893e843f 0x26c221ac22d13b1 0x27ea225c00501da 0x26fc3ca44bd8046)) (q (w 0x12c408f84ca8ab7 0x19ee09481608c67 0x9b2363c80f13c1 0xc92369c06f04aa) (w 0x28ea375c12b05f2 0x83c0ba470b8216 0x239412980b68e57 0xf9422d898b04ce)))) (q (q (q (w 0x5d40b889e903f2 0xbec03d8013002e 0x8cc18d837b06fa 0x1f3c2e2884b021e) (w 0x114422c8508816f 0x147428b87fc8e5f 0x1c7428a87288e67 0x88439747338e66)) (q (w 0x149c1d3889a8e6f 0x9441334743825a 0x2dc515873684a3 0x5d239bc37b06fa) (w 0x1002132c3e504ca 0x8d41378737010e 0x282a132c10f04ca 0x94414243e5886e))) (q (q (w 0x1cbc22d806f0c7a 0x8942e282ff13d2 0xde41be836d06f6 0x2dc087831b062e) (w 0xa1412983e484a3 0x4ec4f4845b08ae 0xdb439784b90802 0x8d411080b706fa)) (q (w 0x5d41058107045a 0x944131817100b2 0x25f44d04107821e 0x164083831514c2) (w 0x98c0ba817103f2 0x1b52083c251021e 0x7e410189e908b6 0x1bc0b88145148a))))) (q (q (q (q (w 0xbfc2e284c30806 0x94411080b7062a 0xfac51543e5821e 0x29142c983e50bea) (w 0xbfc1a284c30806 0x43c18a85bf0b8a 0x8b411a8221016e 0x41c132810704a2)) (q (w 0x78437440b784a2 0x75435141078d4a 0x293a083c1070396 0xf044a442518b66) (w 0xf9626e840a84cb 0x100216ac1e505a9 0x13621f5c1030f5a 0x24f2205c05100aa))) (q (q (w 0x149c432445b884e 0x148426444dd8246 0x29f42fe46d58246 0x1a0e341841e8e5f) (w 0x58a309c613139d 0x1d1e0918737839e 0x189a311c0050c45 0x141c54627800a)) (q (w 0x18a600286288717 0x19b2317c0050c5d 0x14337466d800a 0x19a600286688cdf) (w 0x1992316c0050c59 0x1413e4665800a 0x4d6002813484fb 0x423a5c00510f5)))) (q (q (q (w 0x143334011800a 0x1d3e002894c8ccf 0x15a002c0050e79 0x19841264057873a) (w 0x21143fa473d8c5e 0x19b23a9c7e10fe6 0x157441147578c5e 0x1d7e04286a08eb7)) (q (w 0x1e0e03386230c69 0x8c00c801f0d39 0x78c2a74799900a 0x1b3c41f86c48f9f) (w 0x20161c783bb0782 0x5b2411c22311c1 0xcb2205c1450816 0x20ca413c5c5028e))) (q (q (w 0x211e185830d005e 0x4c211ec23d0ad1 0x10c42b841318c4e 0x144c2868686909b) (w 0x1f0c12788ce90bb 0x42c4c248618662 0xbc4094832290f7 0x149c09184c8910f)) (q (w 0x160c2bf89d4916f 0x160e02a84328aff 0x28d2467c41d0ae5 0x43c522831514c2) (w 0x213e218884e91a7 0x23860b980d102e9 0x1d2a2bfc57f0fd5 0x434395458b8b16))))))) (q (q (q (q (q (q (w 0x15fe2bf880e8fd7 0x1822407c94b016d 0x4a426648f78252 0x1a0e1c58682927b) (w 0x23ca49fc5cb0bc5 0x296a479c333083a 0x5aa4a4c3250b6e 0x4ac2644105820a)) (q (w 0x4ec07e81709297 0x256e17d8954929b 0x296a477c8ef0641 0xcaa4c5c1291352) (w 0x8cc13649a985f6 0x46c19949b180f6 0x17443149bf871e 0x27562e585e490c7))) (q (q (w 0xc824ecc10902dd 0xe3c443432185de 0x27de3a7866893c3 0xc2a49ec5151279) (w 0x52448b49fb85e6 0xe2a48bc4b90606 0x179208fc11f024e 0x17e24ffc5cf06aa)) (q (w 0x1144a44a0b83d2 0x196a4a4c129008e 0xfd250bc24d0cca 0x10e42b44a2b8772) (w 0x28f612483268873 0x145c096883b0ed5 0x293e1c886688ed7 0x2966311864101e9)))) (q (q (q (w 0x276252ec4930879 0x14dc3094a638406 0x1c242e986e88a6f 0x11ec50c46138de6) (w 0x131a23dc523098e 0xdf41c447dd8fba 0x29ae33a83ac8713 0x1792537c3c11371)) (q (w 0x82438f4a718b9e 0x267438f4a7583e6 0xeec1964a778f3e 0x29fe12e857094f7) (w 0xec41db82230509 0x2a062bf832d065e 0x16e2541c2fb065d 0x26f22bdc57d0af6))) (q (q (w 0xee41f849bd8ba2 0x17e053805e950b 0x2a1e2e883350bfd 0x15fc1dd87390789) (w 0x27ee1aa89fa9513 0x26e2052c2b70149 0x1e843da82b78776 0x894111832a9517)) (q (w 0x2a3e1dd860c951b 0x265a53bca770db5 0x163c120412b8256 0xed62bf83b48483) (w 0xeca142c57f0509 0x15fc10e43b38afe 0x1ace2bf86b2843b 0xdda46bc57f11ad))))) (q (q (q (q (w 0x15fc1b943778afe 0x23062bf88c086e7 0x251a472c57f11c9 0x15fc4a949478afe) (w 0x177e2bf85de92a7 0x230a1e2c57f0789 0x15fc4c848c38afe 0x26562bf89949323)) (q (w 0x267a1c3c57f070d 0x15fc16149978afe 0x263e2bf898e8587 0x1f0a499c57f1265) (w 0x15fc00c47c38afe 0x21ae2bf886a8033 0x246a49ac57f1269 0x15fc00f491b8afe))) (q (q (w 0x8e2bf8022803f 0x28724cfc57f1375 0x15fc4f549bb8afe 0x28762bf8a5293d7) (w 0xd0a31ec57f0c79 0x15fc4a743438afe 0x12f62bf84bc929f 0x2182411c57f1045)) (q (w 0x29bc3c9457f8afe 0x206a430c7110efe 0x33c0984a538ce2 0x29dc4044131816a) (w 0x6434f4a6f8f12 0x2a460a7833094ef 0x1bcc374899d0e11 0x2a561ca866c9527)))) (q (q (q (w 0x2a5e00c80230d2d 0x64011801f0d31 0x7f40f986a29533 0xde41da41fd8c8a) (w 0x1bfc0ff86e88c8b 0x7c53b4a7594ea 0xb841da4a778046 0x18f254dc3f107ee)) (q (w 0xc6c18a821d05fa 0x18f210ec37d1402 0x8c2594a9d86e2 0x18f41fa4a9f8032) (w 0xe041b88aa1876a 0x21c2551c6151536 0x8c4138487183f2 0xec431e494f929e))) (q (q (w 0x2272552c3f707e2 0x2a941b889950c7a 0x2bc3cb81c0913b 0x6cc06c40af827a) (w 0xa1418083490656 0x16d418540d98afe 0xd341ab866c8367 0x1e5e1b086ee8693)) (q (w 0x1a8a553c1b30bcd 0x88418b4aa983ca 0xf3c5364aab844a 0x1bba556c99714db) (w 0x8d40bb48899112 0x88c498832e955f 0x2ac612a832e9263 0x2a6c1b7837f1541)))))) (q (q (q (q (q (w 0x2a4061436f8c2e 0x2a6e031816286ff 0x1be2442c1431109 0x7bc38a46f98246) (w 0x82438a4aa190e2 0x194c1154ab383ea 0x2ade11a88de956b 0x2ae61e483c30509)) (q (w 0x362515ca9d1455 0xeec1f782db05c2 0x154c0308a5c81b3 0xf142bf43ef82ca) (w 0x8c00f80248aff 0x48c3744a5d8032 0x3fc088869a953b 0x173426f4abb8d86))) (q (q (w 0x2ac617d8ab089bf 0x2a7a55ec30307f1 0x7c54b4a9f803e 0x2afe1d88284952f) (w 0xf6a560c2fb07f1 0x932561c39505a6 0x1bac0958ac58566 0x2b2612b832a958f)) (q (w 0x2a92565c2551521 0x28ae30c81ff1456 0x2642566c2e10765 0x26461c083710c7a) (w 0x1a7255fc3b7157d 0x17f2567c149029e 0x16043ad4ad18b36 0xa441854ad38ce6)))) (q (q (q (w 0x17f42d683d695ab 0x2ae4315828487af 0x2b5e037868c8c57 0x2a944a982db128d) (w 0x4fc0fd816e954b 0x25b64b6857095b3 0xb0a56dc5810add 0x2b7617d88e71502)) (q (w 0x23aa56fcabf111d 0x23541e34ae18462 0x4a40af43c7850a 0x25e4475828495c7) (w 0x9c415d83870c76 0x8d404382bb84da 0x23ae10383ec8c77 0x1a5a069c97301a5))) (q (q (w 0x1bc3494ae5826e 0x1a2c09b872095cf 0x2bae236859495d3 0xaee11a88910575) (w 0xa12575c2a515d5 0xc5418d82fd045a 0x162e2c4858a95db 0xe0e37883830efd)) (q (w 0x1842577c2b50bf9 0x11439e4af18b46 0x13c427f8a7695e7 0x13fe2cb857289e3) (w 0x184257ac59d0865 0x2b92166c1c1059a 0x4dc3494ae5827a 0x53c3484af7827a))))) (q (q (q (q (w 0xacc3334af98292 0x2bf64438afb864a 0x2bfe0f3849b0aa9 0xf8e31e83e3146d) (w 0xcca3eec7dd0a99 0x73c0af4b018792 0xdbe104836e9607 0x31a27fc41d09fd)) (q (w 0xe4454a40c783d6 0x2c162c78866952b 0xc42583c065023d 0x175406c4b098056) (w 0x4f434940d9913a 0x2c360f588d89617 0x2a5a581c1231605 0x1592587c53d0a8a))) (q (q (w 0x2b341f84b118452 0x2c4e0f988d7159b 0x7fc4c88acd07ed 0x61e0c383b49323) (w 0x1754305848b11b9 0x2c561638936959b 0xf3c1c38b05132d 0x7e454248dd91ba)) (q (w 0x41603e8104932f 0x9062b082410ac9 0x9ba542c0590ae1 0x23e2582c8910c7a) (w 0x21c44848f98b3e 0x167c2b748918e8a 0x18f44118268962f 0x15744b2823515c2)))) (q (q (q (w 0x224644886c89633 0x15c258dc2c110d1 0x108c2b94adb95b6 0x2c7e55f832a963b) (w 0x10d617d8257086a 0x26541c083b511f1 0x6400f868c91f3 0xee45464b218046)) (q (w 0x2c9651587109647 0x208e1428823162d 0x1bfa207c40f0b19 0x92427f458d83b6) (w 0xa9e15381a289ff 0xba258bc49f0189 0xba606680c5057e 0x2a7a593cab90d65))) (q (q (w 0x12c0984b298a7a 0x13c651784f08263 0x21a2517c25b1601 0x16744834b018b3e) (w 0x21ee17d887a9657 0x2b92550c1911541 0x185c1324ae5827e 0x1b5625786d484cb)) (q (w 0x24c2341c3fd0d05 0xdcc1e34931844a 0x28065008aec878f 0x162a057c01b015d) (w 0x2aac161458b8aee 0x2b1e0048ac68587 0x2ba06cc61501b1 0x18644c840af88ae)))))))) (q (q (q (q (q (q (q (w 0x2ae44c0862a9323 0x15142ce84908c57 0x26060ed815e8923 0x1b0a0c0c1810379) (w 0x2bc2576c1e303d2 0x2c5a578c545079e 0xe1c5004b178156 0x23bc27f86009403)) (q (w 0xcb2477c5151192 0x10ac2024b2d8b86 0xccc1c78600965f 0x15c42b985c30b2e) (w 0x2324264841d0236 0xc044114b318a2a 0x95c1e2832b0b86 0x2b4e1658ad29667))) (q (q (w 0x2adc11a85f30ad1 0x2cd628386fa8be7 0x2a7a59bc5ed0ac1 0x2cee2798b398a06) (w 0x10ac0a7806d00bd 0xeec5664b3d84ba 0x145428b8860967f 0xadc48948618a16)) (q (w 0x141c4764b418a16 0x2d160ee88fe9687 0x273a5a3c12302bd 0x38c2a7877b0a16) (w 0x2d263b28b030e1e 0x1d9c5a0cb410a9d 0x2d263b28b49098a 0x2d245a5c1dd11f9)))) (q (q (q (w 0x1c242858b2a9693 0x1bd452e80e30a9e 0xcb442881bc9657 0x57c2a7811b0a16) (w 0x12f4120824490a3 0x2fc05582a90032 0x2cb410a81c3017a 0x57c08d854910a2)) (q (w 0x1e4a05ec54f0a16 0xe3c1e687bf055e 0x38c37780bd017f 0x17b4281850709e6) (w 0x57c08d8b270be2 0x1cb45a3870f0ece 0x1d942628b411692 0x1f742578966817b))) (q (q (w 0xffc46441c38a9a 0xbbc199421587fa 0x2f65a580bc8483 0x902122c5070d85) (w 0x26541868abf04b6 0x1ac2120c34b0702 0x1b2a154c4f30a06 0x13ec3b840bd817a)) (q (w 0x1a0a05ec0bd07fb 0x2ac0e044bd88f2 0xebe13e83ae8383 0xa122f8c63904d5) (w 0x14542a94639857a 0x1f7612b89ca8d07 0x2afc2fa82a104d1 0xfe419885bf07c2))))) (q (q (q (q (w 0x2972150c89d04ae 0x1c221f0c4f30a06 0x17d628386ff01c6 0x76c4c089bf07b1) (w 0x5941688a2090a3 0x46c0af49bf87ba 0x1efc45a8b309397 0x1ba245ac77f0f66)) (q (w 0x13cc37f88ed1656 0x1754433846f0a0e 0x17d658183590bea 0x7a4510c5070dfd) (w 0xbbc1148851137e 0x95c2fa830d0622 0x9ac03b8ace8beb 0x1ae41bb82dd145e))) (q (q (w 0x7943a686ff0e3e 0x8a442889bf03d2 0xd2c186831105de 0x9ae12b8b030bea) (w 0x151429e850314ed 0x1c440718793139e 0x9ac3c481e9168e 0x19bc4b3854c84d7)) (q (w 0xc3c2fd828f0b36 0x2a1c2db85b3095e 0x1efc45a85151662 0x1dfc3d987b90f56) (w 0x2b3405f87148b37 0x1a3c4f786f511da 0x11bc28384f3017f 0x1ecc2cd85f710ce)))) (q (q (q (w 0x13cc28180be8b37 0xd2c45a85f70a0e 0x95c13587b30b36 0xd642758850817f) (w 0x167428383e084d7 0x184a1f0c257106a 0x17dc12b83e10a0e 0x9ac0f4815f0236)) (q (w 0x2c0c1358a2104ae 0x8dc482426b84ae 0x2b843c543e18aba 0x174c2e183011046) (w 0x7a45a387111396 0x187c13587310f12 0x9ae05e80bf04ae 0x165c2b9883511e5))) (q (q (w 0x16cc41685fb071e 0x2a2a2cdc5151662 0x20d4411860315c2 0x46c2e985c30602) (w 0x1ce45a3815f0e2a 0x2d0c12b859b0f7e 0x2f405f826b0f66 0x8a424485f0817f)) (q (w 0x170c41a830f10b6 0x1012135c25705de 0x216c4b987dd00fe 0x8942e1830304d6) (w 0x1024202885a84d7 0x17c6569875a8ba7 0x19b205fc4fb017d 0x24c21a7c34f06ba)))))) (q (q (q (q (q (w 0x904150435d9646 0x22740e2815f0236 0x9045a387108483 0x186444e81c51322) (w 0x9ac4af81608543 0x18541f1826f00c2 0x362120c2570482 0x1e4a06cc35d11f2)) (q (w 0x131412087890b36 0xd7406c82a104ae 0x2fe05e84c5017e 0x269c4dc8503161d) (w 0x13cc54b40d98f52 0x15743cd840f032a 0x1e7c07187a90f42 0x90605f879509f6))) (q (q (w 0x1e7a135cb4502bd 0x1c4a150c4fb168a 0xa8413940d981b2 0x1e7c135812301b2) (w 0x2fe05f824109f6 0xc3206cc2570b35 0x245434d424185e6 0x1b742ae83e10172)) (q (w 0x1b9c05cc5d50dae 0x13ec36d86cf01b2 0xcaa05ec0bf017a 0x165c1c785750b86) (w 0x1334432882d083a 0x256426340bf8992 0x9ae300882d0b2e 0x1cbc2cb88cf1315)))) (q (q (q (w 0xa860948a3d0252 0x4a453484fb0f11 0x129c22143e38efe 0x1dfc1cc82a08beb) (w 0x924030826c8c07 0x21d411483250cf6 0x2f41f1812905e2 0x184e258873c87c7)) (q (w 0x196c258857b0cc9 0xa3c19a824d0e7a 0x2844159802b1292 0x21d444383250cf6) (w 0x4a418e800705e2 0x13c630c84f08c3f 0x24f430484ff10c9 0x13c43c4886109ff))) (q (q (w 0x57c3a181c50e22 0x1e141f183d50252 0x255a347c0bd0c3e 0x29dc0ee8acd168e) (w 0x13ec27985030f12 0x1e4c30a85070de2 0x2f41f1861f0d1e 0xf8c30f876287c7)) (q (w 0xe9430943e3817a 0x1c37186090992 0xf72309c129063a 0x1a3e1ab83110512) (w 0x13fa397c50b0a9d 0x1b7227fc5150252 0x21d411486d7108a 0x2f61f186cd017a))))) (q (q (q (q (w 0xaa64028acd0551 0xf8e28a882d11dd 0xc943a6c04d0999 0x2acc37a47ab825e) (w 0x201627d8a208fbb 0x100a416c0bd01de 0x105c22e801f0046 0x38c37a44178832)) (q (w 0x20b405e80ef0a0e 0x48c29380be90a3 0x95c1ae889d14ea 0x3bc1fe88ff098a) (w 0x2a721aec851017a 0xc1618280bf0772 0x1bba1fec0d911fd 0xd741fe850701de))) (q (q (w 0x28821aec0bd01de 0xd7430c80bd01de 0x95c182435d90a2 0x3bc37986ef0a2a) (w 0x214405e835d0a0e 0x13ec0718788860b 0x1e221aec3050efe 0x1cc44308527164a)) (q (w 0x48c05f43fd87aa 0x95c3988a2b0e22 0x3643c443fd87fa 0xd743be876307fa) (w 0x141c37a4305860a 0x180c0778129036e 0x20120dbc305017a 0x1c39e804d127a)))) (q (q (q (w 0xbc40948325063a 0x3c40778887074a 0xd7605e830501d2 0x4a4304874d0c25) (w 0x7fc278878487fb 0x1e22278c7430e22 0x6dc1ae84f109fe 0x5742a741b7860a)) (q (w 0x3bc0db890082bb 0x252439e4305817a 0x18444f086f286bb 0x1ba42ce8545120e) (w 0x13cc28189ef14ba 0x20b428385d501de 0x151a182c305017a 0x1e2a278c44f08a6))) (q (q (w 0x29dc3c281950aba 0x6dc3c984f30a06 0x12bc26441b7860a 0x1b6a2a3c51f060b) (w 0x131a301c1b709f6 0x2d452c41318262 0x180c06c86ca898f 0x252a309c1b70dce)) (q (w 0x6dc12246198962 0xe2c33f81c2848b 0x186412280f30c4e 0x184c36782f10f56) (w 0x180c28a86e1016a 0x6dc05e86cd0dce 0x2f405c86ca817b 0x1d7c13840b9836e))))))) (q (q (q (q (q (q (w 0xf7411482d105b2 0x1b0c1ac81e30616 0x1b5c36586cd0a0e 0x1b3c17884fb0db6) (w 0x2e60db86cd0172 0x1b420e1c6150551 0x6dc36681c30172 0x4e455e40b9817a)) (q (w 0x70e05380c4817b 0x285a122c4830ad9 0x171419542a98746 0x101a309c4c30c07) (w 0x77436f445d88ba 0x4b444d46278e06 0x75c325467f874e 0x1d7e28387008e9b))) (q (q (w 0xa8c018480583c6 0x72c387482d8192 0x142c2a288518a9e 0x216e1df85a30c1e) (w 0x1aa448d80ad0061 0x15340e281e10926 0x265442d89130a9e 0x2cec37783710702)) (q (w 0x141c262872d0ece 0x168c30743718a06 0x216e0ee8ae28703 0x131a1c1c3890705) (w 0x2b3459d43898c32 0x1cb43b3877b030e 0x28d44b146198ee6 0x2196139861890c3)))) (q (q (q (w 0x21ac4cb8507020d 0x12b4464489b838a 0x10f401c841d0e76 0x126c35480830156) (w 0x104459d854d0926 0x1d9433f870f0eda 0x71428a872d1136 0xe45a586ca8073)) (q (w 0x21941b886190ee6 0x78c47e40398ece 0x15740ca8b3a86e3 0x1dcc3bd876d0eea) (w 0x10741b88272883b 0x2a5201cc7710072 0xdc61ee83d905ae 0x7c44db89830965))) (q (q (w 0x18661408a1c883b 0x1dd4208855d166d 0x186435948658eda 0x127c54f46198772) (w 0x219401c489b894a 0x1a32432c7730a92 0x434585489d80ea 0xdc4561834e916b)) (q (w 0x94c4ca434f8cd6 0xaaa464c94f04de 0xb9c46442ab8822 0xe4433248c98102) (w 0x23be24f8440919f 0xd26335834906e1 0x2492479c497069d 0x7e41de88e1116a))))) (q (q (q (q (w 0x141c37448b5810e 0x23f636281dd11f3 0xe2a47fc12914c9 0x1a8a483c0f101d2) (w 0x185428383f305ce 0x295447949318782 0x19824a5c31d000e 0x2e436f46818d02)) (q (w 0x1c340c38720929f 0x142c28b89b90782 0x19fc40c470d8a9e 0xaaa4abc7a30e46) (w 0x85e40987ef042e 0xef423f813d086d 0x104404382ab087e 0x131440587e712ae))) (q (q (w 0x24940868ae892af 0x19fc39081f9077a 0x25663f2821f010e 0x10fa33fc67f0e35) (w 0x21c0d38411165e 0x236435a495f87c2 0x25644af867f1192 0x257c3cd467f90ca)) (q (w 0x85c4ab867f0f42 0x1c344a788651122 0x1ccc45a87ee842f 0x131438682170a2a) (w 0x1eba10bc94f10ca 0x19fe39c87b512be 0x21944a782170f6e 0x1e8c47f8702842f)))) (q (q (q (w 0x56c0db85070f1a 0x117c1a44217842e 0x154c54c85130a1a 0x124c21f84f308fe) (w 0x21c15584111586 0x1e3440a880b0fce 0x85c00388650f46 0x20344a5875e8693)) (q (w 0x2cd222fc2170f42 0x257a386c7e91296 0x1e6a39cc8450442 0x144c22f87390e1a) (w 0xd2410b88650a9e 0xd740b14349929e 0x3c40748395064a 0x4a4178861f107a))) (q (q (w 0x6dc00387a30f1a 0x85e10b834902b6 0xd2636f80b70f6d 0x8d41be89791171) (w 0x117e05b867e86bb 0x1b243688b190db9 0x1f9a1a4c34908be 0xd763db880b06ba)) (q (w 0x164c34580731131 0x219c08b81030a06 0x1ed41be8615043a 0x13fc409421d8fca) (w 0xd241ae821d06fb 0x2c6210ec54910ca 0x8d442287af0e8a 0x8743d0434986ba)))))) (q (q (q (q (q (w 0x87610b88650692 0x84c21581370809 0x9bc16082dd0ae6 0x28040b882531362) (w 0x43c04389250a0e 0x198c4b385528427 0xe54026824d095e 0x1b8c30484cd0992)) (q (w 0xd7640682c18252 0x143440688f30ebd 0x84c36e835d0a26 0x152440587e50ea2) (w 0xc621aec3d510ca 0x206407288dd0bde 0x145c391851514d2 0x4a440a82c10a16))) (q (q (w 0x170c113863b0dbe 0x1f9c20888b90ad2 0xb06432835d046a 0x1b5c1b58ad70575) (w 0xbf441b85c68577 0x1fbc2ea882306ea 0x158c15d84ff0e8a 0x15741f088451126)) (q (w 0xd7411a82c1155e 0x10443cd42c190ca 0xb043d187a1155e 0x1c4328217043a) (w 0x10dc281801e842f 0xaac279843f08fe 0x1c0a10ec411010e 0x1b7c0ee82c18a0e)))) (q (q (q (w 0x131440587e7043a 0x1e8217ec21710ca 0x204a1aec51512b2 0x117c33f835d1546) (w 0x85c0e288650a92 0x23b21aec75105fa 0x71428388fd1262 0xc241c181e703a2)) (q (w 0x2e436e837d03ba 0x85c43287a106ba 0x232438d435d85fa 0x72c0f087450d6a) (w 0x2e439c867f166a 0x219417e835d0692 0x87436f42fd842e 0x2cd21a4c80b0fce))) (q (q (w 0xd240f188050e72 0x219410b82fd03d2 0x211415d435d898a 0x2e436e823507c2) (w 0xbf40f4834906ba 0x85e43284c5042e 0x2a0215dca670e05 0x223c17ec2850602)) (q (w 0x774077815f0236 0xd24160858f157e 0x1f9c20885f30f1a 0x131443282171016) (w 0x46c28382ba86bb 0x15a42e182311502 0x10442f9878d0ac2 0x22e215dc80b0fce))))) (q (q (q (q (w 0xaea1b5c221044e 0x85c262834906ba 0x219440587e706d6 0x188c3ea862c8577) (w 0xbd4093822b0ca6 0x1a3c18882ad05e6 0xf741ec830d02be 0x5921aec35901de)) (q (w 0x3bc1ae83759612 0x7a4160835d86b2 0x17cc3c682bb0f6e 0x202c3f383490822) (w 0xaee10b8865098a 0x21c58283b1146d 0x1f9412b86dd0cfe 0x6dc21a87b48693))) (q (q (w 0x85c432834902b6 0x204a0dbc7510576 0x174c1178b3301b2 0x84c043821f01ee) (w 0x85c4328549017a 0xf543a887e50576 0xaf41c340d9836e 0xf6a109c8df04d2)) (q (w 0x2ccc40986830b62 0xcac1c78213045a 0x2e436e82fb03d2 0x95c3a881b701b2) (w 0x36643282170576 0x2e20dbc3c50be1 0x84e4228739046a 0x7405c81b71109)))) (q (q (q (w 0x84c219805b1582 0x19cc2ae848915c2 0x85c15d80d90eb6 0x1b9a06cc4c510ca) (w 0x45c34d41b790f2 0xaee07e8ae6842f 0xd7215ec03302e6 0x13ec400434983b6)) (q (w 0x3643ff435d81b2 0xe0e12b89a886fb 0x131a1bec4fb06f9 0x3643f14387819e) (w 0x17b401c40d989f6 0x1574208856109f6 0x3641be835d0426 0x17441cf85fe8073))) (q (q (w 0x1fa41ef880c81b3 0x45c4c242138eee 0x1fdc109881486bb 0x28a43dc42138f4a) (w 0xe742fc437d8f1e 0x14ac547439d839e 0x14b421084d287bf 0x10de1d48ad0886b)) (q (w 0x106c45784e113d5 0x1674216856c8837 0x5540a6840288bf 0x24e1b38092898f) (w 0x15a60b1802902bd 0x15ce52b89d70cd1 0x14222c7c6070b51 0x1a9a271c4c309c6)))))))))) (q (q (q (q (w 0x20c03e86a5026e 0x1ad409b889c8b27 0x5bc52285930e36 0x13e4590459382ea) (w 0x17b62e283448b63 0x17be11f897b1209 0x1d5a2f9c9d307b5 0x15a40b182f7008a)) (q (w 0x26942f98323064e 0x8244a383f085ef 0x181e01b88a08bf3 0x9b4369807b0ba5) (w 0x15c205ec0bd04ae 0x1d242138223044e 0x188e01c87868ba7 0x8400e80170d19))) (q (q (w 0x88c00e896c802f 0x21143a84223844e 0x5e00b87550442 0xc5a113c9930e61) (w 0x88400e8225140a 0x89624589b28443 0x18ee16c81e507b9 0x18aa329c53113a1)) (q (w 0x9e421e462b82a6 0x98c21f427989a6 0x1a6436388b910be 0x11642048b210966) (w 0x114422a84050806 0x23043634263802e 0x58c03082788cc7 0x68a13cc4d70236)))) (q (q (q (w 0xe4331467f812e 0x98c34a84030812 0x5c228845508b2 0x14d40fd80ae84c7) (w 0x10262d984ca815f 0xcf413f83bf0719 0x10ec51388c0871b 0x114608684c2877f)) (q (w 0xbec1e8805912e1 0x198e0a18ab088b3 0x1c09588870021 0x291c4094683863a) (w 0x17a411485871032 0xd3a345c367154e 0x153c24b850d0a26 0x33424280c2869f))) (q (q (w 0xb7c4a34485840e 0x5cc15d816e85bf 0x4340d842bb95ee 0xf4a0d8c1fb0576) (w 0xa0613f8281053a 0x1cf215dc4fd1011 0x54434943d381d2 0x13e4460468d8296)) (w 0xd2b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,1491011),(6,53332622712857),(7,118211594543254),(8,19949194611137382822494212),(11,163),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(24,515044718053547161499015979150),(25,87971199107205),(28,2072663),(30,108312969494662),(43,571992890830741529),(47,59847953106111429574983815),(71,292766964819157017),(73,562980193548083225),(80,1040442027995627655),(81,562980193548083220),(82,9961593115210722435078),(87,8301967165713808564359),(89,968373436022988947),(90,548888),(91,1008912431551160473),(92,1139537711398584407),(94,8523220013705361375385),(95,69822218338743175975985174),(99,53330676531217),(105,1040455770079264903),(108,69825297080375),(111,125908511432725),(112,571987392802840601),(113,572010484829003801),(123,1040432130579267720),(130,7416311779893550694533),(131,711654512695975969),(143,15089828501747556081668),(149,47832917008403),(152,1906761929095064361599917285875716),(153,9445881514501254799550),(154,212945636025492529259076435972),(174,436900842579353621),(187,127008962543780),(192,67103463518288104782012566),(193,3342435),(195,9408979014204631015586),(196,125907571474579),(198,981889732597473426),(199,571992890830938160),(201,5839020087),(202,1148544913740783817),(203,562979093835128857),(204,84122706968709),(205,1153061706366836926),(206,53332622434329),(208,7416347806491076534404),(211,125907571515539),(213,905324141154082951),(214,110511187476613),(215,9445746397715199697049),(216,76775091341561179298537598),(217,67623992074276),(219,1143996227424518168),(224,67103020796430335752716433),(225,62870046294216368882516103),(254,725166955476254736),(256,1148524020133838998),(265,7181353014),(266,69825498636355),(267,6678405983749633261592),(268,9408969986663605567636),(269,110513066672275),(270,76473044624341177596190873),(271,8523422693281852891271),(272,12148039708),(273,127007955943587),(274,1076487318964658377),(275,10939998260),(277,160531650748420),(286,1062975419295572101),(288,32989308690452),(289,1026915284316102788),(290,1040455772763971782),(291,1026919682631049348),(294,161631296610310),(296,69825297277007),(303,8523413684433464918150),(304,69520245214845787398537369),(305,9798992004),(306,1148555359034024095),(309,69823804758733514997424190),(313,69825498636320),(316,532377692914726224354403942425),(318,1806001728584532012),(320,628931877343177156989958750366),(322,102266259734690),(335,6383316631413488566420),(336,8522967767039405907993),(339,71635791567149200395419796),(340,262462331050229583409802633222),(341,1031438677367398553),(343,292768064196575261),(344,138554371571901),(347,1148557008100139191),(349,139648513851488),(350,76773025265685929508642942),(352,16980426780),(353,9371810781190369230996),(358,631424986385772032009985843350),(362,292766964148019217),(367,7121294490099111927953),(372,515041091128496350622567727240),(374,864796143695265936),(379,2150098845719594947859730302967830),(382,7121267466852751392918),(386,51683154124822),(387,100067639189659),(399,64987400661665223802036359),(400,98410451886118),(412,15100043292),(415,562985691106394148),(417,1013429776953188487),(418,14094540948),(419,1040449724912705683),(420,391848905266143257),(423,262472607989657015174788546589),(430,125906229543045),(433,292764215905853465),(436,144294678971646624732480153884450944811036),(437,15369576611),(439,9408852893622244491421),(440,14905446628855973863456),(441,851279847053607069),(442,2213847997219260760069),(443,1139514621251829917),(446,7084360440965059412075),(447,53199193144132843315757192),(448,9445881505703953678511),(449,1040435979809628329),(451,1033125767164584837124),(452,232759023551496071958751133700),(453,1842008532686258180),(454,9408974489714014150812),(462,4686035980413332348953),(471,311992928758686608703401328670),(473,869299742987010207),(474,1148524020670759074),(478,869282149525799048),(479,9298190461722586300612),(482,1148522920622260386),(483,77075699505508196780597405),(488,1148524020133961878),(489,163424105150056199035300134916),(491,4686022493804511608892),(495,77380661420837475651690679),(496,127008962322565),(497,8522967772538641825847),(498,1801492083522560018),(501,109963310866579),(503,497711744852354372390789259284),(508,1040432131183288470),(509,21743837188),(510,4685896380919645937668),(512,125357748822163),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,67625804152854),(517,8191322730618124664967),(519,1139536614974398665),(523,125908712800453),(525,532375879525834647538779709572),(526,515043811359164435578936770705),(527,179225630400518),(530,97311141642300),(535,62871706577752443885592712),(537,963883583378350214),(538,1013428127752904905),(539,69827176030239),(540,8707894637619850805385),(544,1040445877025054856),(546,572025878461554743),(547,869282149525799060),(549,14942159953224739758086),(550,15053020595190753755202),(552,115461875507333),(554,932334193106534532),(556,1148524020133961863),(557,1040455223679312073),(558,65894242622850078675615876),(559,1148544913740849359),(562,112713432350856),(568,905323041642455173),(573,572025877991931983),(578,62569032400989367489888392),(583,68723033915437),(584,77077544328550300773507217),(587,6510190624),(601,92368775725188),(605,628943363356025171523239354518),(606,427880998470991876),(608,77078319289972425367978132),(611,7932987261437885997188),(615,14899929286),(622,572017631654305817),(623,563001636575395866),(625,9298167931629485654164),(629,98410317651988),(632,1008928926440464542),(639,8522967772538641768473),(640,122060220809351),(648,53332421115935),(653,436893149621911583),(667,1148557008301383839),(675,69825095983126),(680,436900846270390289),(685,7932964725840985636894),(687,15436906723),(691,436884902144081949),(692,17593863946245),(693,619042261483807790925434208406),(697,14610384314609864917024),(701,7181320242),(703,9408663730893022838934),(704,139654017376430),(705,963883583378350217),(706,1144052860663316666),(709,37782953658532082238308398),(710,8264843959344669401113),(711,1076482920314036398),(712,1031448573240516772),(713,720660062951161872),(714,138554371571884),(717,8523220012053610373207),(722,139654017630414),(723,9445863475360914858144),(724,139654017433774),(728,123709689544904),(733,1148548762098712766),(745,127007083225174),(748,905316444975431813),(751,105015844151461),(758,13758783636),(759,125906229297285),(760,9371986446865275478185),(761,2398355982998862823446),(762,1013420430231478408),(764,77379554359468629844836509),(769,116011228913830),(771,9298226478424708685957),(772,423386197419933718),(777,882809992851538068),(780,571986635757442112378788561041),(783,391843407707971604),(785,139102583685172),(786,67102393472023290916814995),(787,1035913686403522593),(788,1787965337157812228),(789,4503227301542266204636248473313425),(790,1751958533056086060),(791,1823994134176776196),(792,8523395679379461947524),(793,47833453633555),(795,3350793),(796,860289795288826018),(797,35738154639377),(798,869296994543542434),(799,3318031),(801,3252501),(802,9408708777335999340706),(803,3318037),(804,84122639171612),(805,53332152680479),(806,1031427680908943508),(808,3318049),(809,123709488029855),(810,3252517),(812,3350821),(814,3252519),(815,3285287),(817,824258248953766023),(818,1769972931565568044),(819,311992928795602618697247981598),(820,1783483730447679532),(821,14942340130748496445506),(822,1819512527466643500),(823,1842030525603495980),(824,1024107),(825,1040457421293019305),(829,391843405828882440),(831,56825896815999337094086801),(832,2679079),(833,215420307215128157227577294852),(834,1787978535861379090),(835,14610298737421724516418),(836,711647912471830561),(837,1143983582973698077),(838,9371914350785645805694),(839,292763115857379348),(840,1134987379439861884),(841,1143994578694602878),(842,1135033015347192004),(843,819735405523927094),(845,684627416702812184),(846,1008886589873487968),(847,810728206269186100),(855,711652310518341665),(856,981897982155882520),(857,1040435979809554582),(867,125358956986572),(874,50033617788953),(881,423386197889835033),(885,47832447107091),(886,7084373967159050666048),(892,391842306719981593),(901,815239503753126021),(908,711649014467035166),(917,1013416029299310728),(919,14966071328),(921,1144031963700273247),(922,1134992872366907445),(923,292751019887214600),(924,1040457421494231193),(925,125908175888532),(926,2435177404754204606468),(927,140202431144134),(928,125908041670792),(929,69824827285535),(931,391848903789715464),(933,262470492037476332793191841836),(934,53332152950815),(935,14647012062339038109700),(937,14362640470),(940,60755274673633356132974724),(941,1071983720276615337),(949,436896996973273119),(961,2435051291319650533380),(971,756690507694350397),(972,1008926177124515936),(981,423386197420032007),(982,1031423831812767891),(989,247725469846462489),(993,9408663734191759048854),(995,92369245610118),(997,391848905400557599),(998,68727664451613),(999,53332622712861),(1001,824251101054427268),(1003,69827377405981),(1005,391858251249369095),(1006,8301899612812734611484),(1007,6752319063033396625460),(1013,1013416029299212421),(1020,968389382095954055),(1031,905329640121639065),(1039,1144034165945630846),(1042,104465887043734),(1043,968389931113570457),(1044,69827377741886),(1045,572025877991710751),(1046,515044718533180521813973803150),(1047,1148536116574019782),(1048,572025878662799391),(1049,2435168396455438237700),(1050,130857387319462),(1052,572004985794191385),(1053,51682885394454),(1054,34088551882774),(1055,391847256133115935),(1056,968389381894627481),(1057,56826191963905616159858828),(1058,127008962584740),(1059,19949489871648497523113990),(1060,115462211010693),(1061,115462211281029),(1062,1040455773166289031),(1063,8523395679382683246727),(1064,756691605327167517),(1065,100617462030469),(1066,5645379301272462032926),(1067,1148518522240098454),(1068,125907571884168),(1069,3579060193705750372372),(1070,119687567288493311217205314),(1072,107764757471385),(1073,118211594215559),(1076,1071983720276615343),(1077,77378373745326065200660625),(1078,1040457422434017446),(1079,5645379301270314270748),(1080,869283249036443676),(1081,116010624778388),(1082,30240126828564),(1083,92369245610036),(1085,1031424932129742981),(1086,12617949331),(1087,896315842521899142),(1088,7933005284632488460420),(1089,127008023060575),(1091,391847256133115929),(1092,756693258352181276),(1093,9371635123209427206198),(1094,968389382095683719),(1098,116010759012502),(1099,7674552683927042113669),(1101,981899631222128785),(1103,10939973686),(1105,8523849788),(1106,13758963848),(1107,125908511432852),(1108,1071983720276877513),(1109,905311496300576913),(1110,815248301188522150),(1111,14899929238),(1112,571992890495352870),(1113,720662262310830213),(1115,572004986935042073),(1116,125909249630372),(1117,572025879535558743),(1118,1153061709319880926),(1119,103366241173637),(1120,1135033015347019972),(1121,9445602263832338882705),(1122,32989040255012),(1123,100617461989524),(1125,34088551882790),(1126,1126024165750956215),(1127,118780872779649556926545964),(1128,571992890495377446),(1129,103366241026201),(1130,1148555905367113890),(1131,9445602257235269116061),(1132,53332622442513),(1133,14026547232),(1135,103366375415972),(1136,87971199082632),(1137,127007016149046),(1138,869298644079460514),(1139,99517749108884),(1140,109960827248721),(1141,7121298999746992775313),(1143,1040445326866129032),(1144,53332622417945),(1146,81915763957782),(1147,423386197419933721),(1148,139098824359964),(1149,30240126844950),(1152,139654956302364),(1153,391851654179504150),(1154,125909249327237),(1155,15089733919008555704326),(1156,238708374114467845),(1157,218256011206660),(1158,62870636653085369849487502),(1159,8389099571),(1160,16845348924),(1161,1144031964371361887),(1162,137454121574547),(1163,100615985537171),(1164,1040437078246555702),(1165,869296994543485073),(1166,138553499181212),(1167,69825498177565),(1168,124258908332187),(1169,68727664451629),(1170,905316444572688532),(1171,7084252354570109820981),(1172,76169411045732989051043988),(1173,139653077254172),(1174,14430011540),(1175,572025877991792671),(1177,77378373754332164943773841),(1178,77380661164111952100982929),(1179,127008962560166),(1180,77380070868302693309612176),(1181,1013428127752904902),(1182,4685909891719534927897),(1183,8523849836),(1184,118210789040275),(1185,14430027926),(1186,9408965501208202059959),(1187,869298643609600157),(1188,391843405828792327),(1190,118207768846472),(1192,815239503753060485),(1193,77378373722804218773110941),(1194,99517749035161),(1197,100617461989529),(1198,9372081014208897974367),(1200,115458654150789),(1201,103366241173657),(1202,1031430430090764457),(1203,15053020599039849799746),(1204,71937838568131166416920721),(1205,1040435979809603759),(1207,7932901679850289528979),(1208,1148524020133937318),(1209,127008760733831),(1210,761196308224704645),(1211,1031448570488758405),(1213,124806717800596),(1214,118210654806169),(1215,1040432131183132807),(1216,292749920375586836),(1218,1031423832416747653),(1219,1040445876621869191),(1220,129757741654180),(1221,391851654649405465),(1222,8191178623676855869590),(1223,9408663735841026490518),(1228,1135017067729657917),(1229,87971199090711),(1230,1148518522441425049),(1231,539803519761609985081052635269),(1232,7896021713497137275014),(1233,572025877991768095),(1235,869299739899117598),(1237,1148557007630377119),(1238,7674777890300112208007),(1239,1148536116574019785),(1240,815244452427931781),(1241,127008492937417),(1242,1004420927826411550),(1245,815249400767201437),(1246,69825297080351),(1248,76774722469722402436710526),(1249,279253416822431769),(1250,999917328266420359),(1251,9445881521098660233422),(1252,8389099579),(1254,103366375415956),(1258,69827377856572),(1259,8389140539),(1260,87971467567254),(1261,8523702366),(1262,1071983720075550921),(1263,562985691508899871),(1265,77078319285468826546208958),(1266,127008023060630),(1267,118210788319255),(1268,9298167939327006572692),(1269,65894390187793823386845316),(1270,936861435925414024),(1271,53332152672281),(1272,106115154485405),(1273,1040449725382860936),(1274,1026936177184374916),(1275,2150098843603716468584700197396484),(1276,69825498185759),(1277,68723436593188),(1278,122408425186410819356295234),(1279,68726724976693),(1281,138000857333908),(1282,99515802632220),(1283,118210990350469),(1284,968389382498754719),(1285,4612122903329531928601),(1286,114362699792517),(1287,115461875736723),(1288,32989040254996),(1289,7674750867053080666247),(1290,139654890217658),(1291,3910970977696532979718),(1292,69827377872990),(1293,1040432131183337631),(1295,8449491560009442959410),(1297,92919873732657),(1298,7674638256168252850309),(1300,563017030878896181),(1302,87971198992517),(1304,87971199107219),(1305,756692158841544836),(1307,104466155495590),(1308,999917328870596761),(1309,720660062952104069),(1311,63778253305456582278062212),(1312,720663361822457991),(1313,87421443252359),(1314,87971199090823),(1315,129757876101284),(1316,129757876101316),(1317,824251101457080452),(1318,99517077823622),(1319,119687567144360528807575596),(1320,1040449725382860996),(1321,2064491),(1323,68723839180832),(1325,391858252256043033),(1326,981897982155915292),(1327,1126026915805282482),(1328,887312492832915590),(1329,106113409425558),(1331,436878302859436054),(1332,436884899660742676),(1333,118479379190005248588890142),(1334,77380661294709194334920854),(1335,67704494910301063121977368),(1336,68726724984891),(1337,53332622385169),(1338,869283245211238428),(1339,981897982156111924),(1340,114362968252614),(1341,1148524020133937302),(1342,67624126308374),(1343,1040455772025577607),(1345,100617462005910),(1346,1040455772025315463),(1348,1148522920622260288),(1350,12752183459),(1352,855784545655709831),(1353,54709649410832983379918876),(1354,14905446628856175190060),(1355,981897982156128310),(1357,144128933447737351),(1359,119860593524904),(1360,725165861937610782),(1362,77378373722800370482413725),(1363,68723503702052),(1364,5756032705080064180249),(1365,12148039828),(1366,633902377326244210292368334998),(1370,213308208881668),(1371,1031427681043259561),(1372,860288145685758111),(1373,6678405983748827086872),(1375,869299743725289634),(1376,1040432131384615062),(1377,35737819275296),(1378,161632437460998),(1379,161634048204819),(1380,1040435979809603753),(1381,855784545857036423),(1382,1153061709319626942),(1383,8264965591174996852832),(1384,69827176153135),(1386,490925348289396781),(1388,1013410532143866004),(1389,1144041314113142950),(1390,9371770247692936200340),(1391,58337423092961339508015254),(1392,1139536614974136489),(1393,391843406298685460),(1394,716156463525953590),(1397,138554371514557),(1398,702645111263600673),(1399,572024227046481959),(1400,1148555357825917087),(1401,2435177404754204631044),(1402,77077839584549018143350918),(1404,9297983259302731743356),(1405,20937491027505779936238007667455672342),(1406,1405091241687656415246162025162602923925118998),(1407,6509764625),(1408,1148544913941913775),(1409,391848903789715476),(1411,123615875086315979421130761),(1414,53332622712849),(1416,125909249589285),(1417,77378373745318368619258013),(1418,1076487319904108719),(1419,62569327476838052316414088),(1421,1040457420286337199),(1422,1071983718800367782),(1423,7121267469051774681250),(1428,9408843893572164190367),(1430,124807321936022),(1433,9408879909722651959458),(1434,16980181020),(1436,139102852333736),(1437,16980230312),(1438,8523301086194899755143),(1439,9445881522746383933623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719865,get4 s2719865 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719865 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207a34cc35b154d 0x12d427c84ef086a 0xfbc4f3815e8d4f 0x1fe43d443ef83ba) (w 0x6dc0d388750d26 0x39425a82290dce 0x2082369c8a70076 0x106c384850306ce)) (q (w 0x1fe434980d10202 0x1d8418888750f52 0xfba20dc0e5096a 0x40c38486930852) (w 0x202420d8793022a 0x104411486d30d4e 0xfbe453803b01ca 0x135c2708487082d))) (q (q (w 0x134a20dc4b50c62 0x1fba243c56d0916 0x5344e043ef87de 0x97e542825e8d4f) (w 0x141427a84850031 0x141427a8018890b 0x1c36216893a8da7 0x1d1627c84ef0031)) (q (w 0xf721f7c3ef1025 0x5ba146c293051a 0x6243f742bd857a 0x20620c4c69301a2) (w 0x16602c805b126e 0x1640c482370ef5 0xd9c18840599026 0x2364360418981de)))) (q (q (q (w 0x2c4c0e282070e66 0x1d842a4861b154a 0x1e4c0c487090576 0x8a43fe80391042) (w 0xa7456f89468577 0x62438487610576 0x1ff401c88210f26 0x2b7215dc77b0452)) (q (w 0x48c0e3815f01ca 0x71e4f887090ec2 0xaec18e89a71049 0x16415d87fd038e) (w 0x8d4409405987de 0xaee25c8a0e838f 0x157438485051181 0x21d4208881901de))) (q (q (w 0xe411488130fde 0x6a426646c18f26 0x1ff40e386c08e67 0x1dec02c87a907de) (w 0x71e178833e80b3 0x19ec0ed8ac701f1 0x2b14000894902c6 0x2a5433286470cb6)) (q (w 0xc8c1ca8391064a 0x1a643c940f98252 0x8a4409877b046a 0xfbc3fe80391042) (w 0x16602c87bf0cf7 0xaf234cc03b12e9 0xd9c46242bd9116 0xfac3c984fd0e12))))) (q (q (q (q (w 0x8a44928a4502b2 0x6c43fe80391042 0x83c34c82bd063a 0x1d2642c87ee8d83) (w 0x5ba140c2950501 0x91a360c20f0d82 0x5cc02d810f0e92 0x1b0407e869300de)) (q (w 0x1a6415e831d0502 0x1efc1f7820f0362 0x6c602c86e70cf6 0x80c08489250fdd) (w 0xaf657d83228503 0x1e4c34582810e11 0x1ff401c8821016e 0x1b9c1f781b10f7e))) (q (q (w 0x1663bd867b00b2 0x105a0d8c61b07e1 0x104c22842818a76 0x27ac210801887df) (w 0x140c26984f308a3 0x12042338a768cf7 0x24e4305448189c2 0x1a4e27c8a768d17)) (q (w 0x22bc29d845109ad 0x1a660a984b50a06 0x91a08cc0130231 0x11b430346c185c2) (w 0x181e11b85630aca 0x1d264a3825b12d1 0x20a23a8c19b0ab1 0xb7c43547558a2a)))) (q (q (q (w 0x13b42c242df92a6 0x68a276c9210b8e 0x644324475782fe 0x135427485c68ebf) (w 0x171a06ac0d101aa 0x130c272841b01b6 0x3562ae84b501aa 0x26cc21384810875)) (q (w 0x1e2c3c284110f1a 0x106e277869281b7 0x230200ac01501a9 0x1e2c06ac4110aba) (w 0x13961cc85fc8903 0x17fa274c49b0aa1 0xe9e1d3812114fa 0x10ea2a8c0db0c45))) (q (q (w 0x17fe281841108a2 0x16942d484271629 0x1f603e8a3e8b4b 0xe9a349c095162d) (w 0x1a40e143a78a3a 0x18ae0f8862a8387 0x9b23b0c0db0f0d 0x1e12360c26f0d82)) (q (w 0x135a3eac78d0e72 0x53419748058862 0x12d4446481f8606 0x20de08689609047) (w 0x4620cec51d0339 0x176c4e341198036 0xa2e14582f690b3 0x27922d4c2cb0b51)))))) (q (q (q (q (q (w 0x2b82263c413098e 0xa5c31c485f8aba 0xac43a433d867a 0x1bf231cc90901e2) (w 0x18b2432c6d901de 0x1f621c9c39b0726 0x10ac53f439b8072 0x21a416583328fb3)) (q (w 0x40c4e6486784b6 0x157425c85c70682 0x40c18c434185f6 0x8ec2b182a510d3) (w 0xbec2ae825b050a 0x16a212dc3410042 0x35c19985c70c0a 0x15c424482fb01a2))) (q (q (w 0x3462ae825b0ade 0x8ec2b182a50631 0x103c2eb802281af 0x37421985c7142a) (w 0xa145808867029a 0x15bc24480d101ae 0x841a0825b0ae2 0x34617d855d0036)) (q (w 0x100a111c36b0445 0x8fc12dc565120a 0x15bc2b6825d080a 0xd0611180d10aba) (w 0x96e12d823f04c5 0x8ec06b84bf0ac9 0x160430283c50b8e 0x15c402d88670666)))) (q (q (q (w 0xbec2ae825b04ba 0x35e1a0822301a2 0x5c2ae80d104b5 0x88e2188a7e81a3) (w 0x3462ae80d701a2 0x1ba201fc111007d 0x50c4bf40d7839e 0x239c3e182c28223)) (q (w 0x16c2b842c385f6 0x1ae40e9871e8683 0x16041418584897f 0x172c1eb8a288507) (w 0x13e454f43d786b6 0xc042ef456d89de 0xfe4198826f0b03 0x85a1fcc0bd010e))) (q (q (w 0x3f413142178206 0xce0b780330b0b 0x3f4086c10d04c5 0x1014201843e8b53) (w 0x11be23788c08baf 0x1d2a1fcc25707f1 0xf642f482ad08c2 0x17a652b89d707ba)) (q (w 0x219e02380451205 0x107e20f86811589 0x1a0a1dac0170769 0x2b8c1938569009a) (w 0xc92193c1291316 0x1dfa340c323158a 0xae450c46838e6e 0x5fc0df42b99052))))) (q (q (q (q (w 0x1cde30a8b3e82ff 0x85a165c2cb0b1d 0x45c2f74217821e 0xf7e2ed83de8b1f) (w 0x107a216c42d090d 0x5c556441f809a 0x87639c821c890f 0xb0a2f7c13f0c31)) (q (w 0xe542f942c39556 0x15ce33885728be7 0x2c22f4c6710bd1 0x2c606680c5057e) (w 0x95c3ac89b10f15 0x22b215fc08707f2 0xe0c1d88abf0c7a 0x2221d8c01704ae))) (q (q (w 0x15dc1be4089806a 0x18661af82f686fb 0xb52435c3c5146d 0x5c1e2487986be) (w 0x222e00c8262910b 0xd944ea82911189 0x223e2c5893e911b 0x101420388410d2d)) (q (w 0x101e2e685e6880b 0x1a5e09d81450d39 0xcd619b83350645 0xfa19bc55d08dd) (w 0x1402237c0950826 0x13bc2d848418a5e 0x22461ad83dc8b63 0x20e041810f02e9)))) (q (q (q (w 0xcd4149858906d1 0x1de21b4c5e70bc6 0x18f413448938072 0x1afa44cc23512ca) (w 0xe4417b46bf83ce 0xbaa13ac27b04ea 0xfc414b868b0b4e 0x205a13dc3bb07ea)) (q (w 0xbae3f688110e72 0x153a17bc04310cd 0x1de22d3c62910ba 0xd443942eb85d6) (w 0x1832345c10f106e 0x259c2aa43e987d2 0x5d242ec54f0a1a 0x145415c489d8212))) (q (q (w 0x22b657f86aa9143 0x1b3445682e70ec5 0x82e10588aa915b 0xf62222c5150889) (w 0xe642b348ab86a2 0x176611785d88acf 0x22b430d874907e5 0x165c1dc85490e62)) (q (w 0x1e4c05c87911176 0x74435586f10e22 0x9cc0e281e703ba 0x1e4c0ad80e30efe) (w 0x1574208869484e7 0xa0c48a869e8d2b 0xf8433984ef0fb2 0x1d8c3c5855d0eb6))))))) (q (q (q (q (q (q (w 0x2e413987890f0a 0x1e12139c76102b6 0x2f43ef8237057e 0x1d8c39882730d9a) (w 0xafc1fc8784857f 0x1cc413986cd0ec6 0x2f611880bc84e7 0x181c11880d30d3d)) (q (w 0x170c181878b10be 0x9cc398832f0afe 0xdc11e40d384ae 0xb8c14d84390116) (w 0x8c405e826901ee 0x95c339805b1666 0xf6c0308a228117 0x1dfc1c781cf0d06))) (q (q (w 0x5244b88ac90e22 0x1f7c34f86cd0606 0x1e1410f8b330bb2 0x1cc4069811b0116) (w 0xf7a045c25704e6 0x235446640bd8c2e 0x22c3b140d3850a 0xd842f485548117)) (q (w 0x153423085e281ef 0xeec4138a38843f 0x9ce09184cc847b 0x185c1b782df04f5) (w 0x22e045878c84f7 0x1b3214dc3950c59 0xafe045877d09fe 0xafc16fc7390f15)))) (q (q (q (w 0x36c3c387890f1a 0x1e2a06dc7850ec6 0x153215fc7630faa 0x1b3409484cd08ea) (w 0x22c3be8513057e 0x198456242bf8f12 0x16cc257821f0cd6 0x1b8c26684c9009a)) (q (w 0xafc3c0878f0c12 0x1df43c486cd0252 0x131431187910116 0x19e432f868086df) (w 0xc9415983df875a 0x16cc2e78a7d0fb6 0x7a40ee83690b6a 0x36c3c0878f0aaa))) (q (q (w 0x1df43668129057e 0x131431187910116 0x1e241b7850d0a2e 0x18dc17b806681b7) (w 0x152c4b381630ad2 0xdbc2868aff01b6 0x1b3409487810f1e 0x22e045877d0f12)) (q (w 0x1d8a06dc1e301ed 0x1e343c2808b05be 0x73c30c408b8ec2 0x2162047c08f0242) (w 0x15443c842bf88ae 0x22c2518a7885bf 0xb7c2f087850902 0x108c20d42df8f1a))))) (q (q (q (q (w 0x1e3416f808b0f0a 0xb7e0eb854e8117 0xe3c1e089c30e39 0xf86472808a86df) (w 0x14c34881030f59 0x18f42c7889904e2 0xe43ae823512ca 0x183220dc0391022)) (q (w 0xe5452744398bb6 0x195432380f50256 0x4ae017822b0cae 0x1b1a22bc1e907b9) (w 0x1dca230c5410a76 0x1d2a1fcc80b07f2 0x20a42fe847d15a2 0xb941d9817e88eb))) (q (q (w 0x105c0bb417f9236 0x109c263843e82ef 0x11f61d18af285cb 0x2012240c80504c5) (w 0x86404544ff828a 0x5a60b489508433 0x98a2a5c0711481 0x15fe2a58551826e)) (q (w 0x98a15fc539057d 0x2122080c1130202 0x52c457458f8226 0x173c2c782628b9f) (w 0xefa2c7c4b5138a 0x279440543bf8aba 0x1766429808a8b9f 0x65e0cb8367121d)))) (q (q (q (w 0x202a2f4c30304c5 0xfe21d8c7730762 0x12340dc43f9802e 0x53413141b9837a) (w 0x4e413141bd82aa 0x14c0288330891b 0x181e09c8a308bfb 0x2754148c2910621)) (q (w 0x106c3bc461986ca 0xbac372441b8ff6 0x18b601c87f48c47 0xeaa31bc0390fe5) (w 0xa9a1d5c6650cea 0xa7e14f8563054a 0xa9620883371491 0xa9e18680e9108d))) (q (q (w 0x34a19bc4830951 0x14f40c044a99602 0x14f629584388303 0x19ba31ec1511009) (w 0x82413d435f86be 0x191e1e5896a84f7 0x120232bc3b712d5 0xee45484481837a)) (q (w 0x1fb405c87e08cbf 0x3de20380f68cc3 0xc12203c2ff10d1 0x19bc42e43058a1a) (w 0x19d61ad8a108ce7 0x5ba33cc3911155 0x2b1c07a46838aa2 0x1a7e28286b08d23)))))) (q (q (q (q (q (w 0x4ca355c14504c5 0x1aac31841338b3a 0x1ac61ad88a28d57 0x18c6355813b0c61) (w 0x191649a86451265 0x70a211c4230921 0x25cc4c341c383ee 0x290c38586828923)) (q (w 0x43c04541f783ee 0x1a0e42286d6821f 0x6fa355c5070df9 0x19fa0dfc0a9079e) (w 0x5f40df83c706e6 0x25c1e340ff81fe 0x10fa33fc1bf0346 0x1172366c42b12e6))) (q (q (w 0x1e5c3bc40198032 0x91623f824488bb 0x27a22ec45d0ecd 0x27e06580c50532) (w 0x8e011801f1115 0x32e2ce853f1179 0x6208ac1150115 0x140c0114019803e)) (q (w 0x294214cc4f3003f 0x8a371c40d08ce 0x12f426446f18946 0x1c4627c8022897b) (w 0x1bd2398c74f1079 0x13f437e473989fa 0x1d6e074815e8e93 0x13d43b0c5050045)))) (q (q (q (w 0x8a3bec6ff0ec7 0x13f437d452b8a56 0xd9456a85e48eff 0x1e160ed8aa88f03) (w 0x22a14dc3910535 0x122445e437b86f6 0x12d459d853f105e 0x1e1e30a80390ede)) (q (w 0x1dec285854310a1 0x29341a284e28f13 0x1dd4213876c89c7 0x1e263c484b509a6) (w 0x16cc07587db108d 0xd9c24785e71422 0x216c36540eb85e2 0x1e0a3c5c0e510ee))) (q (q (w 0x2bfc07380ed10ce 0x1e0e09481dd02c6 0x1f443083e902e9 0x1db4208873b0436) (w 0xfa6365872d0ee6 0x1e0c1f480eb0115 0x3943c387790ed2 0x13062de84c08f07)) (q (w 0x1e0a325c1cb0c95 0x6442a480e50982 0x1e1c325870f0782 0x1e2c26083e88f07) (w 0x1e0c051885b0116 0x1c3c1e081910a92 0xfa63c387790c96 0x3ac045878b03ed))))) (q (q (q (q (w 0x153c36581e10d52 0x1c3c1f4850b11e2 0x1de43c4876f0c96 0xfa63bd87690f0e) (w 0x1db2223c141088d 0x1aa404586cb0106 0x13a407588f1038a 0x1bba041c7690a9e)) (q (w 0x52c31244c18a0a 0x58a312c3c10a86 0x189438781d10242 0x81c03680790966) (w 0x22940308aff0d52 0x1db43bd83e90dde 0x1db422884ce80db 0x13d454f853f0e5a))) (q (q (w 0x1dec1f486ef00da 0x12d44d786d280db 0x135409d84b30eda 0x80c25a81090816) (w 0x14e42828a9e8817 0x1b4365840b0a7e 0x1b63bd83e90dde 0x1b2c084873b0ee5)) (q (w 0x1324256876d13de 0x179a205c517025a 0xacc2d983df066a 0x182441d84c9009a) (w 0x1dbc20583d5099a 0x1bbc283877900da 0x5f40dc433587d2 0x4140388a9f0966)))) (q (q (q (w 0x1b2c084816d0a0a 0x5f608d81290302 0x5f441d83350645 0x102c38781f30782) (w 0x1bbc3bd806d0ede 0x1da41b441b987d2 0x143428983d50eee 0x141c3bc883d14fa)) (q (w 0x107c19243238dde 0x144c19185b50812 0xfa4036876f0372 0xc941788368866b) (w 0x178c14986670566 0x1da419183350bce 0x141c3bc83d50eee 0x144c1f486ef0816))) (q (q (w 0x1b43b781b90a1a 0x1c3c0f983c102fa 0x1dec036876f0816 0x1b63b683e90dde) (w 0x5f64d580390edd 0x141427a89af153d 0x2ce20dcc76d096a 0xa4e39b82b70a72)) (q (w 0x29ec43187c70bd9 0xc8e25a81470402 0x65c045845909c5 0x11ac25a83230d96) (w 0x1bbc14987790a92 0x12cc503876c8647 0x22c412814d08b2 0x1de41dd86ef032e)))))))) (q (q (q (q (q (q (q (w 0x14fc54f414d8526 0x534365823d0a72 0x5363b281b90646 0x1c3c0dcc5451651) (w 0x8f6285854f0396 0xa7425989050ee5 0xbf42f7825d0606 0xb3453d8201165a)) (q (w 0x1c3c354813f131a 0x1cb40e281cb03c2 0x4fc105425d8776 0x126c38786a90eda) (w 0x9742a785550a2e 0x97645f808a8417 0x179c3e9834b06ce 0x82c2df85c914f6))) (q (q (w 0x1322105c2b70ef2 0xc342d980f30262 0x29ec1b382ef0bce 0x267409f87790116) (w 0x153c27881cb02fa 0x1b2c105850b047a 0x5343b787650a92 0x292c4c2877281e7)) (q (w 0x116417d83d1149a 0x5f43bc81970116 0x1d9407989ef0e1e 0x682079c14d0ede) (w 0x29ec0b581050606 0x28ec35441058406 0x1c3c28b854f03aa 0x1db2098c7d3027e)))) (q (q (q (w 0x80c0848131020a 0x1bbc3b787650d96 0x702082c14d01e6 0x16f426141318a8a) (w 0xcdc01b861102d7 0x2544cf8a250186 0x4c40bf8a4b0226 0x141454f85450156)) (q (w 0x7cc27a8aff0d52 0x1bbc08289ef0e1e 0xeec0a6876f01e6 0x1cb42a4806d0eca) (w 0x14cc2b640378ef6 0x156401b87710ef6 0xdc3b8877b0c2e 0x12742778a9e80db))) (q (q (w 0x1b4079c76d0946 0x1dc2036c0370ee2 0x222079c03701e6 0x21142ae84430d9a) (w 0x8443b987750822 0xdc3b8806d041e 0x1dd201bc76d01e6 0x14142f0877301aa)) (q (w 0x5044f2877480db 0x1dbc48980828113 0x1bbc01b85f70112 0x1f1c0b7408980da) (w 0x2243b2813f0356 0x27e401b408983f2 0x1bbc044870f0396 0xd2c461406d80da))))) (q (q (q (q (w 0x1cb457f85e70d52 0x17842a4861b0b96 0x1d941d3870f0bee 0x22603686cb006e) (w 0x54c13c81d10e1d 0x1cb44f28427098e 0x1b4a079c775096a 0x2cf425980790d26)) (q (w 0x1bbc3ba81fd122e 0x29cc478870f0d52 0x3cc3b7891313de 0x1b436585f707aa) (w 0x1dd2036c089006e 0x1dc403cc7730d2a 0xc7a036c5e100da 0x6f412f40898842))) (q (q (w 0x109c422855d0076 0x1dcc3ba88a713ca 0x1b4449876f0077 0x3ce24582ca80db) (w 0xb7a036c06d0ed9 0x1e43b641058a3a 0x53627e86ee80f3 0x22a047c397011d)) (q (w 0xbcc153417d85fe 0x5fe2e5892306aa 0x1a3a0d0c0391035 0x6ca0d5c1db01de) (w 0xa341ee8a290512 0x234c04541b386ae 0x82e0a289e483fb 0x22a11ec3850115)))) (q (q (q (w 0x8b404542398472 0x97e189808a845b 0x22a13cc3170115 0xc54045428d904a) (w 0xa761b6808a8527 0x22a153c3790115 0xc6c04542b78632 0xb36421808a8597)) (q (w 0x22a07dc0fb0115 0x42c04541038206 0x45e08b808a8217 0x22a119c2330115) (w 0x8d404542df85f6 0x8ee11d808a846b 0x91a11fc23f0115 0x237c04542478612))) (q (q (w 0xbee1b9808a85df 0x22a17ec309060d 0x25f404542ff933a 0xc4e473808a860f) (w 0x22a18ac9290115 0x24cc0454317931e 0xc6e4bd808a8633 0x22a18fc9a10115)) (q (w 0x86c04543238802 0xcd6425808a8437 0x22a19bc9bb0115 0x11c40454369940a) (w 0xdce326808a86db 0x22a1bcca610115 0x255404540b38166 0xf46503808a870b)))))) (q (q (q (q (q (w 0x22a1efc8c70115 0x1c2c04540b7816e 0xfae1f5808a87d3 0x22a200c87f0115) (w 0x21ec045440b901e 0x11ae541808a8843 0x22a238cabb0115 0xf1c045448b9582)) (q (w 0x128e55b808a878f 0x22a267ca930115 0x88404543838706 0x2e618480b88443) (w 0x22a271c9630115 0xaec04544f18cc6 0x143643e808a8577 0x22a22cc4590115))) (q (q (w 0xc241be40d181a2 0xb0e161808a86fb 0x22a01fc03f0115 0xc24360425b84b6) (w 0x85e10b808a8adb 0x22a08cc3090231 0x280c045435d86ba 0x1726439808a8b7b)) (q (w 0x22a237c46f0115 0x256c04545e38d16 0x106e20d808a8bdf 0x22a1d8c3b10115) (w 0x5a40454407880e 0xc26184866082d3 0x22a308c6450115 0x3fc04541f783ee)))) (q (q (q (w 0x22e33f808a81ff 0x1fca312c74f02c1 0x1d4206ac7f501aa 0x191629983bb0c2e) (w 0x3ae18e800701d5 0x62a24ec49d0de1 0x170439d418b89ce 0x110c02a840104b6)) (q (w 0x159212dc2bb0876 0xd441af44018636 0x134c2e0819486a3 0x6fc17d435f884e) (w 0x83c1b6408b8116 0xdb625a89ae837f 0x8a21dca131285 0x13e427784b5086a))) (q (q (w 0x139e10683e8886b 0x1f82325c29b1569 0x43c11a831b1172 0x1d7c0ba464d8ede) (w 0x198e084873a8cc3 0x1bbc2a7851301ed 0x3de3b7877108ba 0x1d0222ec5b50bc9)) (q (w 0x144e0d3836b00fa 0x62284c4670a11 0x158421f846908fe 0x1f425b85c10822) (w 0x6628981a706d6 0x13e41a189ad0045 0x98c038841109de 0x1f600c83ef034e))))) (q (q (q (q (w 0x10f414c84e10a11 0x514214808909b2 0x304137408980e2 0x16c02e84ab02e6) (w 0xaac21f891d08ce 0x1c40508775043a 0x69c131807d0112 0x104400c866307de)) (q (w 0x126c0f085548033 0x1c635f86e480bb 0xff203ec17d0b8d 0x16ea044c0f10a2a) (w 0x40c13140a18a8a 0x69e45383d10183 0xdac277849d04b5 0x127c01141e18822))) (q (q (w 0xb4420e870e843b 0x1d9c3b8889113de 0x3dc3bc425b8ef2 0x1d9c37781e30ed2) (w 0x3de2a481910ee2 0xf641d785af14e1 0x76c1ee82d705a6 0xd8418e81a50eee)) (q (w 0x1db2155c0370ece 0x1b2a16bc7730032 0x1de42fb82d70556 0x215a0a6c14d0a6e) (w 0x1dbc01c89e30b7e 0x17dc01b83cd029a 0xb5e07b84c08557 0x150c0dc876f0072)))) (q (q (q (w 0x17dc01b814d0ee2 0xd0e21a876c829b 0xd0c3b7803900f1 0x1b4071876680f3) (w 0xaaa071c0790ee2 0x4a43878765029a 0x536262811b0246 0x38c01b800d0ecd)) (q (w 0xba2006c0790ee2 0x104c04a803f052a 0x245c12d84b3083a 0x1aa43b2889b03e2) (w 0x10403189490eda 0x1c3c27a876703d2 0x3dc377800d0a2e 0x1e43b884c5006e))) (q (q (w 0xfe03080e30072 0x278a020c23f0ee5 0x10415b834b1222 0x142c01c80371126) (w 0x3428b870f079a 0x38c3bd80790ee2 0x8ec15b404185be 0x10452582aa80c7)) (q (w 0x7a40af80e50a16 0x145c387877b0ece 0x13140718037001a 0x15ca006c0790ee2) (w 0x224407482ad0c52 0x1da43b2800d1416 0xfc2b4815f1126 0xdc3b381e902c6))))))) (q (q (q (q (q (q (w 0x3603c877101c6 0x9d447d81b3142d 0x295c07c40418be6 0x34020801105f2) (w 0x57c2b48163007e 0x3dc44987690eee 0x1d9c0f48039098a 0x1e43b880e3006e)) (q (w 0x36071877b029a 0x1dec082888902dd 0xe41ea80f70f86 0x1e43b8810f0626) (w 0x1b2c16f872d098a 0x1dca01fc765001a 0x1d9401f87d30842 0xda01fc00d0d96))) (q (q (w 0xd2c01f87671146 0x224c3b282df09c6 0x224a01fc00d0d96 0x1dc401b85150106) (w 0xdec0d8404180f2 0xe3c0fc80410dde 0x145441888290e1e 0x224c3b380370bee)) (q (w 0x1b2c03c87710072 0x2c34020c03f001a 0xb5a041c0790ee2 0x10401c83d5098a) (w 0xe02071c0790ee2 0xf3c07180230372 0x3dc377862109ea 0x1dec3b5870f098a)))) (q (q (q (w 0x1dc401f8893088a 0xe403c804107aa 0x225c0e184b281c7 0x1d8c2a680ab0926) (w 0xf1c17d8097059a 0x1cb404186a901c6 0x1c3c44984450ef6 0xf5407b88890dde)) (q (w 0x343658039098a 0x1dc401f80410ed6 0x924190408380f2 0xe3c14a805f056e) (w 0x70c09880c308fe 0x2ac2598a3300d2 0x8e4237876c80bf 0x3fc04b805f00ea))) (q (q (w 0x343658889021e 0x1dec1e380830a16 0x1dac3878893088a 0x1bbc39682fb007e) (w 0x131402083d501ee 0x17e01c80790ee2 0x7ac1ca83910ce5 0x17c3b14069818e)) (q (w 0xf1c14380690d52 0x1dec3b4872d0eee 0x1bbc3878893088a 0xe426283d501ee) (w 0x1dc401f80410ed6 0x168c369405f80f2 0xf3c536860f1466 0x11143bd862100be))))) (q (q (q (q (w 0x2224377870f1126 0xe426283d501ee 0x1043b5800d0d96 0x142c03c8771007e) (w 0x1094486403f8106 0x28cc0988487071e 0xdc3b381ef112e 0x1db2020c0ab0bee)) (q (w 0x8c0dc8041093e 0x1d9c1ad86ef0d96 0x1aa444985f7006e 0x13d4006803f0a0a) (w 0x17dc01b86ef0c42 0x2242006c03900f2 0x1d9c00682d903d6 0x1dc444985f7006e))) (q (q (w 0x1d9a006c03f00f2 0x1ac401f404180da 0x343bd80411126 0x1c3c3a68040801b) (w 0x3603c8771001a 0x3407b87d7006d 0x13144498039007e 0x26f2006c0790ee2)) (q (w 0x10643b940378a3a 0x36c23b87ce807f 0x1062f385cd0aaa 0x343b7803b0ed9) (w 0x28242798022801b 0xaba01dc4b50a06 0xa24462405f872e 0xe9412588ca80d3)))) (q (q (q (w 0x232c024883c80db 0xc405682848093 0x12450b4031889e 0x196c1ca88ce80f3) (w 0x240678681107a 0x72402f400985e2 0xe9457788ca80bf 0x1b7c06886dc8107)) (q (w 0x1b7c2f886ca8157 0x32056c5f70dba 0x8c434140c78946 0xf1436e86df0d96) (w 0x2b636480ad0dce 0x33e21685a513b9 0x15c206dc39907ad 0x1fca071c56f15ea))) (q (q (w 0x1a5c41140f78c9a 0x86c19a84350806 0x12d418382270816 0x20dc39587e281f3) (w 0x3e425a810f13ea 0x62c05940f981ee 0xde4201837b053a 0x43c2238307044e)) (q (w 0x5c402a89428167 0x3e207fc10f028a 0xc1c07f80b30832 0x9c400640f981ee) (w 0x62e1bd82ca829b 0x175a0dcc2350019 0xfc05941c38ba6 0xfe07b830701fe)))))) (q (q (q (q (q (w 0x2ce38d891f0df5 0x3e42a480b7007d 0x3de0378262807f 0x3207cc1f903f9) (w 0x2dc3b940ff816e 0x7f41b9800c83fb 0x5bc18f829283fb 0x83c01f84c5148a)) (q (w 0x98a07cc0f903fa 0x249452281bf0436 0x128441641bf841e 0x90c2618345082e) (w 0xb2427384ef070a 0x3741f0891b0632 0x13140ac831f0042 0xa74153837b007e))) (q (q (w 0x83c0b78a4501f2 0x2914046402183ee 0xfe107872b0bc6 0xfa010c1bf0042) (w 0xc4011403f837e 0xfc27784f90aae 0xdec01083e7002e 0x83c07c829d054e)) (q (w 0xfac2f180f68043 0x3fc01081bf0e56 0x195c05b87748043 0xb7c07c822707c2) (w 0x5a439540318042 0x8409c814304c6 0xc4107816f0062 0xc60fc854a8043)))) (q (q (q (w 0x44201fc06f0019 0x43c010406f85be 0x23600c879a8043 0x15b400640b78f42) (w 0x3de136800c81bb 0x202a07cc4ff0fcd 0x13fc07c80ff8032 0x3e400b85d681f3)) (q (w 0xd1c0e14159929a 0xe444fb41bf898a 0x14ec3cc41c3872a 0xab400241f78a82) (w 0xf7402183d90356 0x3bc1ac816502be 0x6ae0178386800b 0xbea0fec83d0092))) (q (q (w 0xb7c546832b049e 0x25403a80c28437 0x50c09c82c50e32 0xc5c10d82610656) (w 0xb7c11e82fb110a 0x1a9416f84e305fe 0x17dc18e84cf05fe 0x4c434f40c3802e)) (q (w 0x8d61e68181044f 0x31211cc5450da5 0x67c0cd82b7006a 0x22c0da86d30c42) (w 0x1a6c04a80390472 0x53c0a486d908e2 0x2bb41e6823502a6 0x7ac06186af0d42))))) (q (q (q (q (w 0xb7c2a481e303ae 0xd61ea8017038a 0x52434d85d90ee9 0x22e1e6828d029e) (w 0x1b140e484fd0d85 0xd601a86db0116 0x22e16f822d0709 0xc5c09c85d904c5)) (q (w 0xd427880170116 0x50c27e8024806b 0x5d4045c1690272 0xd400640c38c92) (w 0x3162828798806b 0x13f440041318262 0x1c0c01a81e902d3 0x3201ac03503b6))) (q (q (w 0x66e01a83cd0706 0x191c0cfc017066d 0x1b120dac03505be 0x1b0a11ac1db0392) (w 0x30a06bc23501ae 0x6d406b81c50392 0xfa435240c38336 0x714267871903be)) (q (w 0x44409c80c301ae 0xb7c18e81b501ae 0x30e0cd80350bee 0x1abc38f81cf0db5) (w 0x78c0eb86e88337 0x29bc0e486fe846b 0xc740ad82ff046a 0x8e60da80c30bee)))) (q (q (q (w 0x8ee576858d0db5 0x30e06181b50472 0xd406881db0db9 0xd424586ee81a3) (w 0x13f4068c0c301a2 0x7ac11386a0836b 0x66c0e281810db6 0x7a409886b883d7)) (q (w 0xf340c081eb03ca 0x71406881b50336 0x1d7c0b740d18186 0xf5406182c28263) (w 0x940e487188303 0x4c40c0810b01f6 0x30c06882ff0222 0xd60e282df006a))) (q (q (w 0x1c640ef80750d49 0x1d435140c38dd2 0x30c0e481d3004a 0x5bc52281750272) (w 0x2b6203ac10f038a 0x5ba03ac075021e 0x1d43af80c3838a 0x5d403a81910116)) (q (w 0x1d603a875f038a 0x22e34e81d70e31 0x22c1f48689097d 0x71409f81430272) (w 0x43c061407580ea 0x73c055407580ea 0x141c393408b80ea 0x34610d87748187))))))))) (q (q (q (q (q (q (q (q (w 0xa4c088c34b1145 0x1ca406182df022a 0x34201ac08b006a 0xcdc1498a1b0792) (w 0x64416f81150442 0x177c1774035806a 0x14d452e809b0192 0x53c00d818d0376)) (q (w 0x29c1e1801d1572 0x27c029832e8037 0x4c16f801b08a6 0x1bea009c0a7029e) (w 0xa8c064401b894e 0x29c00d8013052e 0x8ec0e281db0f0a 0xd406b801d1572))) (q (q (w 0x4e03a80ab00ea 0x35c0098acb0019 0x92009c075006a 0x3414681490bb2) (w 0x76c009807501ae 0xe437e401b806a 0x741b48314803b 0xb7c0ed801b0ca6)) (q (w 0xd411d80d707aa 0x1d4055801300ea 0x202421a87ee8027 0x9601c879c8037) (w 0xd629c853f0045 0xdf2029c53103ed 0x14fc1af40758afa 0x26e16f8b1e8117)))) (q (q (q (w 0x18c204fc3f90fc9 0xdac2ff40a7802e 0x30e04a84848157 0x32068c2e10019) (w 0x8bc00640d785c6 0x606116800c8263 0x320c6c2db0019 0xb74006419b85ce)) (q (w 0x206040800c836b 0x32042c0850019 0x1ec0064087810e 0x1de03b800c80f7) (w 0x32035c06b0019 0x8cc006407380e6 0x726127800c8377 0x320ebc2530019))) (q (q (w 0x95c00641df84b2 0x7de118800c83d7 0x3210dc2370019 0x954006407f80fe) (w 0x89e134800c8443 0x32116c2670019 0x4743ad400d84de 0x8be2bb8474823b)) (q (w 0x8c61ed828b07b1 0x15c2119c1b90ac9 0x21c21f423783d6 0x8ee00c87ae8473) (w 0xee411fc1eb0661 0x92e0e489468487 0xee444f833107da 0xeaa127c31d02a6))))) (q (q (q (q (w 0xac18742538c32 0x24da12ac0f102c2 0x205c40881eb0856 0x207c13142578fda) (w 0x12a4141425980f6 0x98c22989150972 0x104410d81f71182 0x24dc2ae856f108a)) (q (w 0x96e3f6875d102e 0x2042130c08701ed 0x4c455f425b84b6 0x12133c0f70656) (w 0x16077835906ea 0x95e0f5825704b5 0x146a002c1db0009 0x7ac006425b892a))) (q (q (w 0x9b60f5897084d3 0x2afc219805b0d65 0x13c0644237846e 0x4540c5404f819a) (w 0x1e6c3a1871a8193 0x62e3f086170fde 0x98a137c07b0fd5 0x9c647081730286)) (q (w 0x1fb213ac0390dc9 0x170c13542838072 0x46c198832f071e 0x98a05fc1eb017e) (w 0x2fa135c271007e 0x1c6c3a1879b0a4e 0xbc115428b8fce 0x4c6098822c851b)))) (q (q (q (w 0x8a0ccc07b0331 0x2834131429389de 0x15742d284830922 0xc3a14bc4271152) (w 0x58214ec0e905ea 0x312025c0470096 0x1232062c36d09ea 0x4f42a842a38286)) (q (w 0x1fc0398262827b 0xabe0dd85ee8557 0x8060a182210401 0x241215bc0190ffd) (w 0x10f2162c55d0436 0xfc42a42c98a12 0xb5e0438854859b 0x99a07cc4b501f1))) (q (q (w 0x63412382850602 0x7ac00680f701a2 0x99e20c8306848f 0xb2a138ca2d04e1) (w 0x962085c10b0376 0x6e413c425983d6 0x3216dc32302fa 0xb76198832f0b02)) (q (w 0x1f8a170c1b907bd 0x1ec09842b7856e 0xc0c069826301a2 0x8040f585c30b8a) (w 0x1994535413184da 0x9061aa82408403 0xb8e26584790991 0x9b40f5859f1069)))))) (q (q (q (q (q (w 0x7ac49b41318262 0xb7616e80f685cf 0xa9c1f081c90135 0x32e06582988137) (w 0x17742cf80d10509 0xa9e306860f07e6 0x1642108c2110c21 0x8c2cf828503ee)) (q (w 0x183421c860f0bba 0x1c42174c55d002e 0x2f605e820f0c8a 0x4ce099853d0045) (w 0x25140ab81190bd9 0xcc42df830304ca 0x5c0f5826d04f6 0x2f61dd8133017a))) (q (q (w 0x83c303826f04d5 0x13bc29a80228233 0x1564277849c8267 0x55c299852a82af) (w 0x1ec131426589f2 0x9ae181803f807e 0x3ee09c80fb0585 0x556110815508d5)) (q (w 0x1c1cb81210461 0x1d440d4231863a 0x8c60e7823085eb 0xf1a17dc8150e46) (w 0x7cc1f680d1031a 0x80c45942ff8782 0xbc4247812a860f 0x1982095c675038e)))) (q (q (q (w 0x4ec1314205840a 0x8160438204861f 0xc4e194833d0459 0x3218ac19b11d5) (w 0x66c04283150496 0xc561a584ea8497 0xc5e0cd80850299 0x59217fc37b05fd)) (q (w 0x17e218cc15f160e 0xc7e10483f5031a 0x1b6a190c1dd092d 0x96416e4323856e) (w 0x157411181eb028e 0x8e420a81be8653 0x21b40ef8427010e 0x22c2328022866f))) (q (q (w 0x22e21380870e7e 0xfa1a1c3170d59 0x33209bc175026e 0x25e0f8809701ae) (w 0x3d40fe829b0c81 0x78c1a740cd805e 0x27ec146824081af 0x6cc16986590cde)) (q (w 0xd6c0f4845710ba 0x2600480cc81eb 0x33632e8ac70c51 0xb720fec0e908f9) (w 0x24dc071805500b6 0xcfa02ac1eb0aba 0xb3a02dc2f10c96 0x75c1e780a9036a))))) (q (q (q (q (w 0xbdc06640a98b3e 0x19e40b185690cd2 0x4a40f288791586 0x38e2ae840e819b) (w 0x1ef2031c23d00c5 0x1b720ebc7a70776 0xd544e441e58042 0x7960f287b4847b)) (q (w 0x1f9a146c6250cd1 0x1dc13140ff81fe 0xd433d406b80d6 0xd600b84b50a06) (w 0x271c08d88f502d5 0xafc011840d115e 0x1cc21e407786da 0x5ae284888104c6))) (q (q (w 0x5c1e882bb0ec6 0xbea14dc023081a 0x7a43d180770a86 0xd8c06286fe80ef) (w 0x188436f80770f3e 0xafc14d87b7006a 0x1f9c1b680350c42 0x2534440407781fe)) (q (w 0x51c04381ad09ae 0x1d8c38140c5896a 0x1b7c07fc817032e 0xafc14d8017018a) (w 0x1f9c01a836d0c42 0xd84020407780ee 0x3160cb86f28083 0x202c07f80190dbd)))) (q (q (q (w 0xafe3f3803506da 0x22042ed855f00f9 0xafc1e8829b034e 0xdb401a850109a6) (w 0x5c25a87e7086a 0x1fc10d814c806b 0x1060f1804080fb 0x12d441e811b09a9)) (q (w 0xa6431082e9071e 0x1e6c3f2855d08be 0x32a0f1c0351366 0x1d8c37d40cb8c2a) (w 0x78c06587ed0126 0x1b5c2ae845f0f36 0x26cc3f282c5014e 0x541314093806a))) (q (q (w 0x1f9427c82c50046 0x12d404988410e1a 0x24e00b80351366 0x136c19984310bd1) (w 0x15aa065c1eb037a 0x15bc13186050606 0x15740de80cb0446 0x24c0f587e5058a)) (q (w 0x24e01a89b3096a 0x200c3cf82310e3d 0x1c6c04787ec8197 0x2132047c0070f36) (w 0x297c0be826303be 0x117c2b284170bb6 0x1f9416281b90aba 0x12d401a89b30126))))))) (q (q (q (q (q (q (w 0x13d42828450806b 0x3143674093802e 0x1040048674818b 0x23ea004c6d1038e) (w 0xa2400441bd8e9e 0x1b3c37081c71122 0x4340ba4009800e 0x14e400f410d929a)) (q (w 0xc3a0f1c0350a7e 0x43214dca630da6 0x41e0e281070102 0x7ac0cc881f0901) (w 0x12d436b8077028e 0x34a086c0350a5e 0x157420b856503ee 0xafe00b87e51602))) (q (q (w 0x7440b2815d02c5 0x12d4087834482bb 0xba628186e4859f 0x14e401185030fd9) (w 0xba404580350a7e 0xd429f85390046 0x157458881c685f7 0x4343f2879b082e)) (q (w 0xbec29c853f0f5e 0x43601a852f00ee 0x1b4400482e70db9 0xbec086808b084e) (w 0x2601a852f00ee 0x1b7c36e8427077d 0x6b426882c880ef 0x103404381590117)))) (q (q (q (w 0xba428285030fda 0x14e4011852f096a 0xd12086c0350a7e 0x1f9c3f282c50b0a) (w 0x14e407c8023096a 0x98a0acc0350a7e 0x1034043894d0116 0x14bc07c829b02b2)) (q (w 0xd429f85390046 0x103403b408b8bc2 0x14e4011808b0dae 0x4342f080350a7e) (w 0xd6c49340098012 0x1bd40e5871480ef 0x41a045c505046a 0x10f2083c0f90536))) (q (q (w 0x1b0c04284a50126 0x7540e5840d0d42 0x8c08386c50dae 0x8c2a180090116) (w 0x2601a853f0a72 0x85c44085090875 0x10341a282bb022a 0xb3c36b83d10a06)) (q (w 0x8c29784b50012 0x5c01a853f0a72 0xafc0f1808e8013 0x14e429f84b50fce) (w 0x1ebc3f480350a86 0x1b8c07f408b8012 0x8c045808f8a06 0x2401a853f0a72))))) (q (q (q (q (w 0x18402780b08117 0x1bec0ae82070132 0x66c28187ed032e 0x14e4011854311d2) (w 0x17dc4da808b0a7e 0x142c00485530926 0x14e4011808f006a 0x13e00480350a7e)) (q (w 0x7740e885050dd1 0x14fc29c80230a86 0x1f940dc81768117 0x13c29f85390fce) (w 0x23e01a80090116 0xd1415d811502d5 0x23c1e88503081a 0x12d4004808b009e))) (q (q (w 0x14fc29c80230a5e 0x2002004c017006a 0x14fc29c80230dc6 0xd429780090fc6) (w 0x15e427282128013 0x7dc0a640358afa 0xa14180832c809f 0xa02045c0171572)) (q (w 0x25dc116408f8a82 0x2b6c1318b1b0436 0x24e0f5855d0446 0x207a04cc1b506fd) (w 0x98a049c09303d6 0x2c625a884f058a 0x1aca083c1f3049d 0x41c1dc815301a2)))) (q (q (q (w 0x56600b827a821b 0x54c068818d0115 0xd94334408b820e 0x1b4c131410786aa) (w 0x12d448b87f91412 0x5ae2ab844282bb 0xeca0bbc0170509 0x5c46b41ad802e)) (q (w 0x72e00b8376836b 0x251a0eac01707c1 0x5c3ac41e3802e 0x86e00b8454840f) (w 0xf1a111c017157d 0x5c0c34235802e 0x93e00b862a830f 0x101200ac0170029))) (q (q (w 0x5c19e427b802e 0xa1600b84c68503 0x1a62069c01701a5 0x5c440429b802e) (w 0x4c600b81308577 0xbfa11bc017046d 0x5c18f42bf802e 0x92e00b824a8593)) (q (w 0xc4a153c017054d 0x5c17242cf802e 0x91e00b824685cb 0x26a108c0170421) (w 0x5c435409b802e 0x3f607e803e802f 0xba60a083bd088e 0x666218819904c5)))))) (q (q (q (q (q (w 0x66426d80f30ae9 0xcc419788950b86 0x3ce0a381eb103e 0x8b20ccc1ad07e1) (w 0x1d5c0bb42c7858e 0x66204cc0990396 0x6660da81f301a2 0x3a0e5c52d0e21)) (q (w 0x159a10dc21b028a 0x118439042fb86b2 0xc3e04285f485ff 0x8da17ec2fd09d9) (w 0x2b6c2b7827f0b42 0x17a211bc55d03d6 0xedc0c6896b00fa 0x7ac2ae87d915b6))) (q (q (w 0x20a415c83aa80fb 0x78a13fc51f0daa 0x824153860f0b3e 0xbc457e42a78c2e) (w 0xaac12342b98252 0x9b4181c3030627 0x15740f5856e863f 0x34e0fb80d2865b)) (q (w 0x78a199c1e71535 0x6660da8199031a 0x22720dac0d102ed 0x21c44e433d8406) (w 0xcbc13582dc867f 0x16a40ba426b83d6 0xce166803282eb 0xed2132c61704c9)))) (q (q (q (w 0x5e426f42cd81a2 0x167458e41798a42 0x2b6407e8270868f 0x83c132434f83f6) (w 0x346068859486b3 0x9c21afc14d0ac6 0x197a040c20d0102 0x83648b82630442)) (q (w 0x8340cd806b0185 0x53c131406b922e 0x1c9c3a187a68187 0x226044861e829f) (w 0x141404e819b07e5 0xbf414f81a3035a 0xb1425a85070c36 0x285c0de409d8aba))) (q (q (w 0x68e18e80070cd2 0x20f40bd874f0c9d 0x3641cf833b0a1e 0xe9c18e80070ba2) (w 0x3a407788c5005e 0x17ea0bdc2f1061a 0x90a0d6c5990a32 0x24c11b415382a6)) (q (w 0x1edc03586bc8127 0x18b440b41bd8e06 0x7600e8706846f 0x1cc2121c5070ff5) (w 0x8f424786690402 0x54c374420185e2 0x1c8a0a9c7030de6 0xa3214fc7a30116))))) (q (q (q (q (w 0x724195428d8482 0xcee27d87fa85fb 0x6d205ec6170179 0xcac1f68301031a) (w 0xc5419541b58772 0x7ac0ff83b9036a 0x5fa180c7a90f7e 0x248c2a3827f024e)) (q (w 0x291c3d041278b96 0xd243db417f8f46 0xd243da43158e06 0x161c18a8a470e02) (w 0xc442da82290bca 0xc3203bc077061a 0x213c131431588ba 0x1e7400487a88693))) (q (q (w 0x206400487f486c7 0xdae12b87a686d3 0xdb641080090ff5 0x1e9c1b9c1eb0b35) (w 0xdd626282370112 0x1fd4381829f0f6d 0x15e445d8802853f 0x1c74004872886ef)) (q (w 0x1efc00487b086f3 0x1fc4004880886fb 0x5ee1aa817a86ff 0xe063fb80091039) (w 0x1e9a1c1c039100d 0xa4418a4025804a 0x1a40c7429186ca 0xd4c186406986ae)))) (q (q (q (w 0x27f42a7418f85e6 0x774190818f0cda 0x16b405d418f81de 0xcec3f840bb8b56) (w 0xc4e40f831285e7 0x1e61cc807911a1 0xcee22d849d13e5 0xd4e40980090fe5)) (q (w 0x1d821c2c0850459 0x14a1c3c5410a76 0x10d438f89b30a06 0xe4621a880680a7) (w 0x109c4a082ab05c9 0x1f443e087c5072f 0x236c05543b3800e 0x1f9c28384f30c4e))) (q (q (w 0x205c27d88011016 0x47403688328157 0x7740c788750c72 0x1e6c59a806d81de) (w 0x243d787e50126 0x92443682fe823b 0x54a0c7c0e111f6 0x153c0e8855b0a0e)) (q (w 0x46c2858a67031e 0x4744f289b30a06 0x8942d2411d8766 0x4743f688111152) (w 0x1b8c011411d8012 0x63e4d985410a76 0x2aa112c0e10e4e 0x2cd43f6411d823a)))))))) (q (q (q (q (q (q (q (w 0xed639789b285ff 0x47400281e905fe 0x1f8a08ec0ab0766 0x14a17fc7ed09f6) (w 0x250414b405381c2 0x2421a879f0ffe 0xe4417f8053084e 0x14e055811d05fe)) (q (w 0x20543f4888313b5 0x7441bc405380a6 0x243f7818f076a 0x2022055c05306d2) (w 0x14c1b680ab09f6 0x1b435540538012 0x1fca036c7f70766 0x1f84055c79d00fa))) (q (q (w 0x1fec3fa806d0f62 0x1aaa036c5f700a6 0x1fdc1d9806d000a 0x14c17980530ff6) (w 0xd4c0c38acc80db 0x1ff41be86150532 0x38c0ca8022823b 0x1bf427a83530aba)) (q (w 0x4743fe87f7000a 0x1f6448a826281c7 0x17541a9855d058a 0x1b4071411d8ffa) (w 0x14c3fa87e10ff6 0x13f400e40538766 0xe0c30f80ef00db 0x8fa071c4c506ea)))) (q (q (q (w 0x91c1dc807f15f2 0x9405f807d12ba 0x8dc2fb87bd01c6 0x1403640e3898a) (w 0x6841ba838301c6 0xe12036c4c50736 0xe0c11480710336 0x142c15c82a7118a)) (q (w 0x1340b184cd0352 0x924159873d1292 0x3a447d838f003a 0x4a444380f101de) (w 0x20841cd81a10c3e 0x131411b830900da 0x1c602980390f7a 0x157458080d31089))) (q (q (w 0x75c0f5831f0c06 0x20843de8071004a 0x131411b830900da 0xe0a038c0530072) (w 0x25240b181e909fa 0x3a447d83950e7a 0x187c094888701e2 0x6841cd8005003a)) (q (w 0x6543b140d3898a 0x167405040e38aba 0x95c01240a1832a 0x1c406984c5030f) (w 0x14c2628039046e 0x21d41478a1080a7 0x34e07782c080e3 0x200414d819d0e45))))) (q (q (q (q (w 0x1e8c40b87e709f6 0x34c03884c506d2 0x3bc59a40d3902e 0x24c3f2419580e2) (w 0x6763cd87af0127 0x150400f41a18012 0x1ad438d824f09ee 0x1416a80570df6)) (q (w 0x9dc14381a106ae 0x6543cd80090fde 0x14c06984c50766 0x3840c788f8803f) (w 0x2403880ef1202 0x65600f805301a6 0xb943cf81d10e25 0x10d40af816100c2))) (q (q (w 0x1bca0d0c9e50236 0x3bc4968507050a 0x6a60c781a101ca 0xcaa0a9c1530de9) (w 0x6a400f41d78446 0x7e0ca805301a6 0x2794172807f0d4d 0x1314112836c832b)) (q (w 0x34c00f836b0fda 0x8a43a9401f80a6 0x1c4121886481a7 0x7c11b80b900a6) (w 0x75c03e830280e3 0x6a63ce81eb0f62 0x98c04a81130131 0x21459e81f1122e)))) (q (q (q (w 0x15c37e86b70e3a 0x9dc143800505aa 0xa1c2fb81a906ae 0x1e7408e80b90f3a) (w 0x14c05c83b300e2 0x14e00f82370612 0x7412483470ec5 0x187c09480ef11f6)) (q (w 0x1fec11b806d1042 0x5c580817680db 0x61a00bc1eb063e 0x8dc184805300da) (w 0x15040e0401f803e 0x1b6252821c80a7 0x1ffa038c03905e5 0x1f1204ac7e301be))) (q (q (w 0x2400d4099886a 0x55c27c81328037 0x27431e81008173 0x4340f984b50fca) (w 0x4343cd8a110696 0x1f9c3d786fb0e36 0x17dc0cb85490fc2 0x1c0c0c786fc813b)) (q (w 0x20540c787f681bf 0x1d3c02288fa8203 0x41c12081a3051a 0x40439241079422) (w 0x3fc02986bc8203 0x232c4f2838f0e46 0x7140f3811b0ea6 0x431c8255142e)))))) (q (q (q (q (q (w 0xecc2f08101020e 0x20c17886190482 0x21d4114801f0b96 0x63c0cc87b080a7) (w 0x68438e40ff81be 0x43430d80fe821b 0xa7c2fb85490bc2 0x7c04e819700a6)) (q (w 0x2760a986fc80a7 0x178430d811107e5 0x4460cd85f70a92 0x494199838f0d6a) (w 0x1c6c0d181f30092 0x65c3f487af0df6 0x172c041817b111a 0x37e06f86e88227))) (q (q (w 0x1ada08ec3870b1d 0xe3c19987b10222 0x1140b181c50092 0x1c82022c12511f6) (w 0x37c02288a7023a 0x22340cb81010346 0x44c2e5808302f6 0x7c02980e501e2)) (q (w 0x1c6c045879a808b 0x1c4a029c7e10f5e 0x186c07f871d072e 0x22e04e8053053e) (w 0x65c2a485e1008a 0x1d2a022c5f7003e 0x84c49184970a22 0x74401b825b086e)))) (q (q (q (w 0x172c1d9804501c2 0x9041294037803e 0x1a1c48589fa808b 0x248c0d681270756) (w 0x3c42e5821f042a 0x228428a8829008a 0x27bc044854906ee 0x7c358801f006e)) (q (w 0x1f8400487ee806f 0x1c2400486fc808b 0x37e05087628113 0x1141be82f106de) (w 0x2241bc87fd06d2 0x7c1bc818f032e 0x3fe01b804506d2 0x18e40af81fd02c5))) (q (q (w 0x74409087bb1386 0x3fe1d982f101fe 0x4060f5886d0625 0x1ff4088c0e3063d) (w 0xdf407f83630202 0xdc044804506d2 0x58a07fc01f032e 0x18450586390386)) (q (w 0x8a41688289029a 0x7c1ad81c708ae 0x38c1a9411383d2 0x240ca41218ffa) (w 0x3fc08983630242 0xda41c080450112 0xdc00f81970766 0x145c33882008113))))) (q (q (q (q (w 0x23ec159873d0f56 0x221c09480f101d2 0x3fe178861f0326 0x6d42df8af103c5) (w 0x83413681f30da6 0x1bec38d88e30f36 0x44e3f387af0fde 0x47c18c8333120d)) (q (w 0x9c0de81e710ba 0x1edc39187a3041a 0x65c40a87d10e06 0x7dc422402781fe) (w 0x1bd400bc017063e 0x10ba062c709018a 0x4860cd808500da 0x1ab40f3831910b9))) (q (q (w 0x2840f980230242 0x1ea43ca83c109ea 0x16407b4125800e 0x49c1e680de824f) (w 0x37e0f589170556 0x4443894125824a 0xe2a093c7290e2a 0x79c42e811f0666)) (q (w 0x28401181210d5a 0x1e5427a89a703e6 0x3a406f80070f52 0x37e093812501e2) (w 0x1d43d281111039 0x3fc08980c501be 0xdc0448027032e 0x9e04489ef003e)))) (q (q (q (w 0xf5403a819301e9 0x1f9c52387e4818b 0x1f4407a40df8b0e 0x8b207fc3d500ea) (w 0x1ea40f589170556 0x3d2088c7090e52 0x9c1ea80750dee 0x44e00f81970112)) (q (w 0x28605084f50045 0x1414050871701e9 0x37c07f81110226 0xebc4fd89ff0452) (w 0xab44f782d1018a 0x1d422b81b3071e 0xf541ad81e91416 0x65c01b8089004e))) (q (q (w 0x20ec12a4027803e 0x172c0418106806f 0x279406940898522 0x27414f829d00a6) (w 0x46c1d98089026a 0x1e7403586b6818b 0x14c4f2810d0f62 0x18e4032809d053e)) (q (w 0x10c4518367018a 0x7c0af81650236 0x14e0ff80b88087 0x6c3f887fd0c2e) (w 0x1ae1be8379008a 0x1aa021c0270086 0x2ec49f40c58fae 0xf942248a19014a))))))) (q (q (q (q (q (w 0x16e40f688cb0d0a 0x18fc328865d049a 0x4015802d0306 0x19b4334827d0006) (w 0x21d404180890cde 0x90414885cb05e2 0x27427e808a8003 0x17dc1d985e10002)) (q (w 0x9c02180c500d6 0x63c3f84001803e 0x1d22001c8010e3e 0x1f8a001c003086a) (w 0x9c00186fb09fa 0x2b3a000c00101de 0x8fc03e824700fe 0x1ecc38f879f0772))) (q (q (w 0x1f9a001c8010fc6 0x202a016c5f7033a 0x46c0bf8989047e 0x1954115802b02c2) (w 0x172c1178687071e 0x1c0a015c5870452 0x11ec015404389fa 0xc444ea85b70b12)) (q (w 0x904148861f061a 0x1ae0f581b48057 0x1ac03fc4fd0de5 0x22627e86e880d7) (w 0x29d4015834b00d6 0x187c13f861f0086 0xce43eb82910482 0x187405c402b8fae)))) (q (q (q (w 0x22e3ee871500d7 0xc01687d70056 0xae30f85e10bee 0x1ecc40480170f3d) (w 0x1e6a00bc8010fc6 0x1f9c3d787ef017a 0x202c05e8812813b 0x8a42c3898902fe)) (q (w 0x2961b38189062a 0x10c13283010e51 0x1da052c0a514ea 0x5c04e80a509fa) (w 0x223a015c61f0056 0xe7c1fe85470a46 0x20e44381290106 0xac07887c90006))) (q (q (w 0x20a001c5cb0bee 0xaaa041c5cb0326 0x8fc03e82470292 0x1f627e86f30772) (w 0x22c2fb80430112 0xc041802d0bee 0xac07780f10bc2 0xe00f80270002)) (q (w 0x4a447d82b30401 0x1f2041c193110e 0x1ba203ec0b90c2e 0x29d4021807d024e) (w 0x20c00b809d0e72 0xac07780f10006 0x600f80270002 0x1fbc3cd81590df5))))) (q (q (q (q (w 0x19c400040038f5e 0x4043cf4001803e 0x20043f187b30fe2 0x1ec405587f48057) (w 0x88a021c5f7086a 0x66c042824b009e 0x13e381880b0d7a 0x38401580430059)) (q (w 0x352015c001004e 0x1142f0801b09f2 0x6e013801f06fe 0x1cec3d0402b8056) (w 0x10e05f804e805b 0x10c3db832d0f69 0x58c14581cd005a 0x18bc025804701ca))) (q (q (w 0xdc2cb87810cda 0xe841d489db04e6 0x16dc25683ff0962 0x268c293874309ba) (w 0x48c0d285cb116e 0x824132402d8df2 0x24aa01bc7a90de6 0x5643814043817a)) (q (w 0xde01b80431032 0x1efc37a80e30f69 0x5c00180370f6e 0x58a001c02d0df2) (w 0x48c4a4804d0e66 0x64c1e9861e802f 0x1eec12a83a3002e 0x48c00182f1110e)))) (q (q (w 0x5e20680228007 0x7c00080030055 0x162c5144001804e 0x11c26684090a4a) (w 0xe4c31a80670016 0x22440d983d905a6 0x2c0c09186d50052 0x1d43a381cf13be)) (w 0xe1ad863b07aa 0x1c0c0f583470525 0x1fc27c84fd0e12 0xb8efe)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,83567179112473),(1,4612077867332654063641),(2,3911007016939516305433),(3,1491011),(4,2089175),(5,123703514284060),(6,11812520072),(7,118211594543254),(8,19949194611137382822494212),(9,100609676443681),(10,1040457422702567571),(11,119860593500357),(12,15369576601),(13,684616418364661785),(14,117658214170652),(15,83571205644313),(16,12953264180),(17,14631420108),(18,117659959001142),(19,83569393704985),(24,905329638645112967),(25,5903647236799859261470),(26,69826169716801),(28,2072663),(29,139102650966175),(30,108312969494662),(31,10268852361),(32,563003284164976669),(34,13422805078),(36,34088551882759),(41,1153045213155434655),(42,9408879935014238224567),(43,571992890830741529),(44,17047003262),(45,309517048753925342996803715076),(46,6509797393),(47,292764215905869853),(49,8449410521610939695156),(52,571992890495377453),(53,76776087717962532171022495),(54,119860794826897),(55,1040432129505288244),(56,139102583226464),(57,13490004103),(58,105561505751093),(59,58034195288650983500095508),(60,314468808911044346098263375916),(61,10268778629),(64,123707340300433),(66,13490069641),(67,13490135177),(70,125906296447030),(71,1031446924644360351),(73,1144041312368468151),(74,123159731503125),(75,7674624744820420255880),(76,123708547711043),(77,106115557154868),(79,125356607742102),(80,77077544315039501354524829),(81,562980193548083220),(83,1040453574142926980),(84,1148544910317838481),(86,105015642619928),(87,8301967165713808564359),(88,8523427208428701081746),(89,900806797362716769),(90,548888),(91,12215066678),(92,1153045213155164319),(96,81922609938484),(97,824246153117843588),(99,125906699345972),(100,106113879220276),(101,8264961087021922131993),(102,309517049565595598536598298641),(103,76775312972739580318597321),(104,1135037411917045937),(107,32040113279987428610203677),(108,69825297080375),(109,572025876515315765),(110,8412584583608231034933),(117,562997785868541981),(121,127008022913177),(123,11141415048),(124,14429659271),(125,864791744037937204),(126,10268876937),(129,10000425012),(130,69825498456095),(133,103364361756724),(135,10268876852),(138,10537312308),(139,10000310324),(140,123708011634841),(142,118210990170269),(149,309517049565591089439278596120),(152,1148544911525994649),(155,720663361822580884),(158,87421443301508),(167,9297978755151737880663),(170,118209782014004),(174,968384433085472925),(180,15436324960),(181,1157548812782829704),(186,87971198992518),(188,4612095893827737608221),(190,12013690932),(192,11611185204),(197,77681785908953378146664606),(198,12953460911),(201,5839020087),(204,140750441668765),(207,97868213100596),(211,1031442525657808948),(213,1365185175439756402694),(215,9445746397715199697049),(216,76776087713454534363152544),(219,1143996227424518168),(220,15369281588),(221,11074052148),(223,69823399088004176815374468),(228,12282355879),(229,123710025187543),(234,106115557081140),(239,15503515783),(240,125909182521396),(242,125348620959768),(245,15503646887),(258,1013420427614298164),(259,7416415360485822627972),(261,1040449724912705671),(264,9445881507352281227316),(265,7181353014),(267,81922609283096),(268,9408969986661927780404),(269,7933045821426577326212),(272,12282290311),(275,11812520100),(280,477417298320416793),(281,125909249589300),(282,9408623198495705374772),(283,15436791932),(284,110514207752345),(285,125906967535680),(286,8389091381),(289,117658281279574),(290,127008761323727),(291,8523422688884007436341),(296,69825297277007),(298,238718269719232517),(300,8523364136589280223366),(302,103366039478324),(303,103366039732276),(304,110512060006553),(305,9798992004),(306,1148541613528064160),(307,1031442522436575284),(308,127005875372168),(309,127005875183766),(311,123708011389061),(312,100616052613256),(314,83571205922840),(316,97867541938228),(317,7932789082711437377590),(320,12819341489),(321,13422788695),(325,109961767018583),(331,9371986446866886238354),(332,2072782),(336,8522967767039405907993),(337,100615582834820),(338,138553969123529),(340,262462331050229583409802633222),(341,13490077833),(343,100615582687284),(344,138554371571901),(347,15033639008),(349,968384434159108228),(350,2555846072693502838372161886076950),(351,1148524018523152436),(353,864791743836618804),(354,15504023685),(355,1076457079710187656),(356,1153045212618539165),(357,103365100077108),(358,140200686117041),(359,7047507517102942773384),(363,7416280250844042493982),(365,109961096093748),(366,100616455241864),(367,12282388532),(368,125906363514932),(369,47834259382294),(371,127008962560183),(372,118210453299353),(373,16912687228),(374,864796143695265936),(375,103366375276596),(377,117656066457686),(378,138551350878261),(379,47832446869511),(381,4685909879623900373021),(382,104465887019183),(386,53332421566486),(387,869281050014056581),(391,123708548612241),(395,110513871945873),(397,124805576818740),(400,53331481567257),(401,15033171992),(403,3210012722241076428825),(404,1040457422433869977),(406,130857387729079),(410,115462210887732),(411,1040457422434017433),(413,1040455223410761864),(414,106113409425544),(415,110511657296025),(416,1040455769877831815),(417,7416460412425886679056),(418,14094540948),(419,1148544912465666214),(420,69823657405502941157277828),(423,123707340349593),(424,15089999660526313381934),(425,15301853270),(428,1148541613528064153),(430,125906027847732),(431,76170776262433075906248840),(433,100064014549046),(437,138553968263222),(440,14905446628855973863456),(441,1040432127760146519),(444,86869875015710),(445,106115556941876),(446,105561572687936),(449,123153624596567),(452,232759023551496071958751133700),(453,1842008532686258180),(454,9408974489714014150812),(462,4686035980413332348953),(467,572010482681241625),(472,125357279076404),(488,118210989957172),(491,572025876515373109),(497,8522967772538641825847),(509,21743837188),(512,1031432077814431796),(515,103365100068916),(525,1135024766794563636),(527,42885718728743),(529,9408879922918737567889),(534,1040455773166649551),(538,15101255881),(544,1040445877025054856),(546,4686035998007800373303),(549,14942159953224739758086),(550,15053020595190753755202),(556,1148524020133584948),(573,572025877991931983),(587,6510190624),(590,123709689569481),(605,628943363356025171523239354518),(606,26297162162413942295543812),(628,53332622417937),(639,1040449725516685447),(646,12617670708),(675,69825095983126),(687,15436906723),(692,17593863946245),(701,7181320242),(703,7416311780993062330500),(705,963883583378350217),(713,720660062951161872),(714,138554371571884),(723,2150175604651639207684296268627972),(724,10268876934),(728,15101182152),(734,137999716352052),(740,116009483796532),(743,125358755618966),(761,292764215503224854),(766,104465886683271),(772,423386197419933718),(777,882809992851538068),(785,16912449560),(793,47833453633555),(795,16980410582),(797,35738154639377),(801,3252501),(806,1031441972680376372),(814,3252519),(821,14942340130748496445506),(826,562985691240636436),(833,1040457419011063832),(838,9371914350785645805694),(840,727992162191338193253480701956),(856,69827377504309),(867,125358956986572),(873,13825712261),(885,47832447107091),(886,7084373967159050666048),(917,1013416029299310728),(922,1134992872366907445),(926,2435177404754204606468),(929,69824827285535),(930,15101182085),(937,14362640470),(938,572025878663061566),(949,436896996973273119),(958,123159127523356),(959,15101132828),(981,423386197420032007),(997,391848905400557599),(998,68727664451613),(999,53332622712861),(1003,69827377405981),(1005,391858251249369095),(1044,69827377741886),(1045,572025877991710751),(1048,572025878662799391),(1052,572004985794191385),(1054,34088551882774),(1055,391847256133115935),(1058,127008962584740),(1069,3579060193705750372372),(1070,15053020599039648350240),(1074,7895909108658213396501),(1079,5645379301270314270748),(1080,869283249036443676),(1090,140200551833772),(1091,391847256133115929),(1094,572025875844210733),(1095,38388006864149755531313198),(1096,562985691106377760),(1104,572025878663061551),(1105,8523849788),(1107,125908511432852),(1111,14899929238),(1112,571992890495352870),(1116,125909249630372),(1143,1040445326866129032),(1147,423386197419933721),(1149,30240126844950),(1162,137454121574547),(1163,100615985537171),(1164,1040437078246555702),(1167,69825498177565),(1169,68727664451629),(1175,572025877991792671),(1182,4685909891719534927897),(1188,391843405828792327),(1207,7932901679850289528979),(1209,127008760733831),(1216,292749920375586836),(1220,129757741654180),(1228,1135017067729657917),(1229,87971199090711),(1250,999917328266420359),(1260,87971467567254),(1261,8523702366),(1266,127008023060630),(1268,9298167939327006572692),(1270,936861435925414024),(1271,53332152672281),(1288,32989040254996),(1291,3910970977696532979718),(1293,1040432131183337631),(1295,8449491560009442959410),(1315,129757876101284),(1321,2064491),(1325,391858252256043033),(1327,1126026915805282482),(1332,436884899660742676),(1348,1148522920622260288),(1355,981897982156128310),(1360,725165861937610782),(1377,35737819275296),(1389,1144041314113142950),(1393,391843406298685460),(1394,716156463525953590),(1397,138554371514557),(1421,1040457420286337199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719865 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c0c880ef00ed 0x108c3be400b87aa 0x1c7c40486b9000a 0x2c40087e30f92) (w 0x18ec1ea80750d62 0x1f6a001c00306b6 0x16c39e89230b66 0x64c17883d500ea)) (q (w 0x23ec12a80e9072a 0xbc444381290cea 0x7c00080270006 0x10d427e88648007) (w 0x2e07780030efe 0x1fc2014c0990f81 0xc013800b012a 0x1c740fa806a8017))) (q (q (w 0xf542f084350dfa 0xae1ce877f0bee 0xd6c50882130009 0x2c00180290056) (w 0x1e7a014c01f0002 0x15c33a871f02ba 0x1f243f880050dfe 0x9c01488030fc6)) (q (w 0xc00f800106b6 0x6001801b0016 0xe291825108f5 0x1b7436f855d019d) (w 0x1b6400484b50dae 0xa92005c001000b 0x1b7400086d70bc2 0x9d400086df0002)))) (q (q (q (w 0x72a000c0010016 0x2e16280a70a52 0x1ffc3f980870675 0x1f8200dc0010fca) (w 0x7e00d80010032 0x51401f830704c5 0x1f8a013c9d90276 0x6c00f83370016)) (q (w 0x643f3400b8002 0x2c40580010037 0x7ac0a384ba8017 0x200fc0010012) (w 0x2e43f24027804e 0x7ec2fb83d50c3a 0x24bc39040298002 0xadc00087a1069e))) (q (q (w 0xe440880010016 0xa4390402b8016 0xe400082b71056 0xe401588110016) (w 0xd3c38a40298016 0xca015c0010232 0x1c4c107826f15ca 0xae000802b0f2a)) (q (w 0x59c17684130c25 0xb7400682950dda 0x464040826104e2 0x372016c08703d6) (w 0x9bc39585a903be 0xa2c043802d0f2a 0x415b802b034a 0x1f942bf82d68057))))) (q (q (q (q (w 0xadc0fd87b504de 0xb639080290002 0xac016882b1021 0xa600580390052) (w 0x21c1a38745040d 0x7ac00087e5013e 0xb6209816a8057 0x2842015c02b1025)) (q (w 0xb409e816d01ca 0x21c1ad81fb0172 0x1c02016c0010fca 0xb4390805f09fa) (w 0xac3d080391022 0x400582b70052 0x1f941ac87b48057 0xa401580011026))) (q (q (w 0x32014c001056e 0x2b6c24485831636 0x15740f5832d05ce 0xb604680008057) (w 0xac01680db0fd9 0xa400c8039098a 0xb62fb80010016 0x6940fd813d0065)) (q (w 0xb1400c802d0516 0x400582b70052 0xae02a802a805b 0xce16c81d31121) (w 0x6401bc02b0f35 0x400584c50052 0x16a405785b0807f 0x4f40fd816f0212)))) (q (q (q (w 0x1c6c02f877e8087 0xa416280190086 0xfe01f8001056e 0x40b780fd02e5) (w 0x11e0ef83408087 0x12e000820f0f5d 0x39408480a30de9 0x8ec000404d8002)) (q (w 0x14cc12281ae809f 0x13e427780230fde 0x13c021813d0316 0xb401f802b0096) (w 0xadc2628019058a 0xa42ae800b0002 0x1c8a016c80b0053 0x2041a786bd0066))) (q (q (w 0x415b84c5046e 0x5ba019c00b0052 0x39420c81fb027a 0x1f2c33a8a1f0e46) (w 0xb401987a305e2 0x1314014823706b6 0xb6000800b056e 0x20ac40c82650fcd)) (q (w 0x10c3d1813d0e46 0x1edc107826f0232 0xadc0148237005a 0x2e000800b098a) (w 0x82c11c8413037d 0x1fcc014c087084e 0x4fc135402d8002 0x43ce81050e3a)))))) (q (q (q (q (q (w 0x51c12c81708067 0xb601687e4807f 0x41b183290055 0x541a28a968057) (w 0x13fc194827b0b52 0xac01984b5085a 0xb400c82c50aba 0xda00ac00b0002)) (q (w 0xae3f28015098a 0x401580190f41 0xf743698734805b 0x81c02c82d1068e) (w 0xb74130800d038a 0xe401681eb04e2 0xac0008087002a 0xdcc35880248057))) (q (q (w 0x2c00a84c50056 0x56c075812a802b 0x543f680258002 0x1141ea803905ea) (w 0xc2c0d5830c8057 0x72016c00102b6 0x22bc019c7fb0a0e 0x1e415a86010a16)) (q (w 0x12401a802d069a 0x46c17d80691162 0xe64178800b107a 0xe641eb802b002a) (w 0xe641f180150056 0xae00a800b0056 0xd601480190fe5 0x35a01bc0010056)))) (q (q (q (w 0xbd4000815b016a 0xe400a800b07aa 0x46c41e4049806e 0x2840f7838f02de) (w 0x12438385050212 0xbd401288210e4e 0x2c01b80390ed6 0xac000801507aa)) (q (w 0xe641f18036804b 0x560058015004a 0x4022801906a5 0x1a42015c283004b) (w 0xb201bc6430cba 0xe22016c2f1025e 0xbc000815b0f56 0x126178830d0616))) (q (q (w 0x12428b823d0759 0xb441e88fb0566 0xc3401780370cee 0xbc4000815b0616) (w 0x23ea016c00b01d6 0xbe096883f0552 0xba01bc0150f5d 0x2c17885170f56)) (q (w 0xaf408d8042805f 0x3ac178802f10e2 0x94016835506ca 0x401b802b002a) (w 0x2a844cd402b8fd2 0x1bd4026802f057a 0x3ac00082f10f72 0xde016835506ca))))) (q (q (q (q (w 0xbc15e811b10dd 0x1c12017c2f10002 0xd5401b802f067a 0x21c075802d06ca) (w 0xac00c88110002 0x5400080250072 0x1e5402a87e4804b 0x131400a80250f7e)) (q (w 0x1e6c09887ee8057 0xae00080250056 0x59c442803d0c25 0xb7414a81390286) (w 0x1e5400680f704e2 0x3604387bf1232 0x21c0068247016d 0x54012802b0032))) (q (q (w 0x7c3fe400d8002 0x341b1837d0262 0x3600a8001004a 0x285c550899b0c11) (w 0x3ac450888d0dea 0xe400087bd009a 0x276c17887ab0e86 0x7e005851501b2)) (q (w 0x21c41c7834b0361 0x152407588290092 0x43a185150bee 0xae30d8198804b) (w 0x1fb4043803102e9 0x7c012814f03f2 0x3400a8001063a 0x9aa00fc0390016)))) (q (q (q (w 0x43da82c50dda 0x9600f80150f2a 0x24c37981990515 0xe42fb85490c36) (w 0x9400f800b001a 0x164a016c00d0fae 0x1c4c0e280310b52 0x1bcc48f84e90a9e)) (q (w 0x640438247067a 0x2c0068515005a 0xdac0128001003e 0x1eba00fc039003e) (w 0x5400087b10052 0xba43744025803e 0x9c38e402d8dfa 0x20c4438802d0332))) (q (q (w 0x17dc00585490c36 0x942f0801f001a 0x342e587cd0002 0x50448f8714804b) (w 0x12d437a8299001e 0x43de87b10a0e 0x7c00680150016 0x7c121400f804a)) (q (w 0x41018027004a 0xca013c6fb001e 0x7c00080270052 0x7c3f04025804a) (w 0xba40c880b2804f 0x3c006800b004e 0x401a80250002 0x3cc3ca400b803e))))))) (q (q (q (q (q (q (w 0xfc3cd400d8f62 0x2c01380f90b52 0x91c3ce400f8002 0x3c00c8029010e) (w 0x5400f800b001a 0x363f3800b8002 0x3400c800b1015 0xb6c10d40018002)) (q (w 0x99c25a8019021e 0x2e17582990002 0x2c17580390c99 0xa5c40b400b8002) (w 0x1fec00488a70206 0x1fb2006c7ed0002 0x13140dc8237108a 0x98a006c001001a))) (q (q (w 0xac41af850d12e6 0x291c162823308da 0x3e00081b90aba 0x69c2148073087d) (w 0x1b5c00ac0010822 0x2c00680390db2 0x101c2f58a5e8017 0x159404780b102fa)) (q (w 0x1c6c3f3855d148e 0x12d40dc87e3074e 0x400a8039008a 0x2e005800d09f6) (w 0x554170835d0181 0x2c3cd800105be 0x6e43a9400b802a 0x400680390016)))) (q (q (q (w 0x106404783488017 0x1a0c36f400d896a 0x7e00081e08033 0x17845238aeb0ac9) (w 0x9600081b90016 0x6e418d82cb0036 0x6200dc001021e 0x6600d80010372)) (q (w 0x3200dc4af02f1 0x9438d8233080e 0x1f8c3f383a70aba 0x40dc8753002a) (w 0x11400a8752801b 0x3600081b9001a 0x560be810304f1 0x322006c00d0031))) (q (q (w 0x107c47b40278002 0xc28a8755127a 0x19ac1a88370805b 0x12c42bd82e310ba) (w 0x15a44a4801105f2 0x29a4561849702c6 0xc7400381e90082 0xbe0008129060a)) (q (w 0x45403185050b29 0x42e1800b0bc2 0x1ebc42287b68063 0x4005802f0372) (w 0x3940f38ae28067 0x104418b84010d46 0x40dc80270df6 0x39c4a485a6806b))))) (q (q (q (q (w 0x216c076816314a6 0x1c2f081dd0642 0xca01bc129063a 0x340058037006a) (w 0x2114400400d8032 0x343f180010372 0x3e00787e6801b 0xe644cc81db07b1)) (q (w 0x1eba019c6fb0bc2 0x11427e8033001e 0x3e00f800b0bc2 0xdc40b189490895) (w 0xce1b081db1302 0xc7400387e90efe 0x2c007801f0252 0xe3c06883ec806b))) (q (q (w 0xa84012823308da 0x7fc3f3855d148e 0x6e42f087af0e36 0x2c3a18035003e) (w 0xb1a012c001001e 0x7541c6860b031a 0x39403082cb0b7a 0x1ad40ec8ae302c6)) (q (w 0x185c01382110df6 0x409487ef0f5e 0x7c0078035004a 0x6400585e1001a) (w 0x52006c0010372 0x5a4381400f8002 0x430b8210802b 0x1e5402e83428033)))) (q (q (q (w 0x22e401886f30082 0x6e4003800b1312 0x343cf879b0002 0x3400f879a8017) (w 0xa042fe400b8016 0x98c110822701ee 0x6e4063800f06ba 0x2e005800105be)) (q (w 0x9e2006c00104bd 0x4165401f8002 0x9e0008102804b 0x5f2018c001022d) (w 0x416f40358002 0xfe00082ee807b 0x862021c0010635 0x419a40458002))) (q (q (w 0x4600080108093 0x972025c001033d 0x41e8404d8002 0x1560008234809f) (w 0x143202bc001036d 0x422c405b8002 0x17e00082c280bb 0x1722031c001042d)) (q (w 0x420d40678002 0x1ae00083b080d3 0xdea039c001021d 0x401040758002) (w 0x1be000806e8043 0x4a03bc0010375 0x40c040138002 0x1f6000810a80f3)))))) (q (q (q (q (q (w 0xafa03fc0010409 0x407d40818002 0x22600081548107 0xaba045c0010135) (w 0x40f2408d8002 0xb2416683f68003 0x1d630b80750412 0x23e02789c504c5)) (q (w 0x13602d804d04c5 0x24e013803104c5 0x7e0188077003d 0x256131804f0fc9) (w 0x1c8204cc00b0db9 0x2c2e7409b8016 0x25204ec00b0fca 0x27404d81510296))) (q (q (w 0x2c3f9800b020a 0x2c3da800b0ffe 0x2c01086dc812b 0x9603b80248043) (w 0xf4044808b0099 0x2c1d38720809b 0x136005804d0f42 0x154c011849313d9)) (q (w 0x23c28585410a76 0x22602782ab0576 0x9c4b7818513d1 0x1c1c0ee8089006a) (w 0x9e25a803b023a 0x9613180310049 0x8402680270fc9 0x1c02013c00b012a)))) (q (q (q (w 0xac37d811d0016 0xae2fb85e1009a 0xd2c02d80890fc9 0xc600581dd1146) (w 0xaa01ac00b0f41 0x84013804d0062 0x2c3f24027812a 0x9602d80248057)) (q (w 0x1fcc00580270ffd 0x20c13140278016 0x202c3d0806f011a 0xf2419840318016) (w 0xe43de403b8392 0x2c31b8810809b 0x1be013805b898a 0x1bc01384450f69))) (q (q (w 0xc436e40838016 0x202a018c0830016 0x1c84380804b1436 0x1e8441c87cf007a) (w 0xc400585150f6a 0x82018c0270106 0xc4013806f005a 0x2c03587a0804f)) (q (w 0x2c3ff8031004e 0x7ec09b816e804f 0x9c000892f0e42 0xb600586dd00e6) (w 0x12c48b80c30075 0x2c3d0803d003e 0x18416882688063 0x46c009816307b6))))) (q (q (q (q (w 0x7ac195838f065e 0x1a40264013807a 0xee262854900e2 0x2c01384350fe5) (w 0x1ac3da40278056 0x18603b82ce809b 0x9a02dc05b004d 0xa84016c05b005a)) (q (w 0x2c1cc80271016 0x228a035c00b0f42 0x1c84018870106c2 0x16c013802d1072) (w 0xb6005806b063a 0xa841d2839f111d 0x4a440585470006 0x16c01380010f42))) (q (q (w 0xe0058007005a 0x2c001802d0099 0x9604580248007 0x9e13180451229) (w 0x724110804b00c6 0x7c05686e70656 0x17a016c003007a 0x7c01680730546)) (q (w 0xf2c17e402d807a 0x24c0134031807a 0x1e4167803e804f 0xcbc1958051110a) (w 0x7c02580270442 0x1fba013c031007a 0x1a344f240318006 0x1ff440c8031009e)))) (q (q (q (w 0xc40e823106f2 0x206401487ee8063 0xc400180050ffa 0x98a002c0030f52) (w 0x21c0248171008e 0x3c03380430fde 0x1b9c40c805900ae 0xbc40440298006)) (q (w 0xe4410870909fa 0x4a440e80330006 0xa400180391042 0xc00387a9000a) (w 0x2c0018352800b 0x2a404b80548053 0x1c82018c08500da 0xcfc19181ef0ed6))) (q (q (w 0x2c36e800b00fe 0x202a019c00b0e02 0x8c24e84410016 0x8e04384f909de) (w 0x26401180410645 0xd401c86230066 0x8e0158029000e 0x2411b802f0029)) (q (w 0x1bac171841e802b 0xbdc00884b10c66 0x29a40b18569064e 0x1ae2008c12903d2) (w 0x200c06684f50062 0x1c1c180cb0dfe 0xc3c27780168057 0x334351808511de)))))))) (q (q (q (q (w 0xac27e801d0e0a 0x2400380150022 0x16dc25e8a5a8023 0x39c17b873d064a) (w 0x26040b185f30ad2 0x1c094801103b6 0x8c00280290f42 0x1600587e50016)) (q (w 0x46005855f0059 0xa8c03d806100f9 0x7ac197832b015a 0x2062008c03d0022) (w 0x2c001855f004e 0x141ea80110026 0x98c02882ce800b 0x3601e800f001a))) (q (q (w 0xe00580031025 0x3e00580050f69 0x27bc38080810e41 0x8400587a1006e) (w 0x3c014803900d2 0x1ffa008c0030012 0x4e005800300ea 0x5600580110ffd)) (q (w 0x118a00bc03b05e5 0x762c480910932 0x113423984ef0d8d 0xe2c33e83fb003a) (w 0xbdc073801b09f2 0x58c0af872100ca 0x1aec094805303b2 0x43d087e50e02)))) (q (q (w 0x2c30b8007101a 0x5400c80170052 0x44002800f0026 0x32000c0030012) (w 0xcac1978a8900f2 0xf400f800503d6 0x9c02e8024800b 0xc00080050abe)) (w 0x16 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h60 h64 h92 h106 h108 h110 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2719865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4134 u51 51),(R u1 Z3 1),(R u1 Z3 1)⟩,Z814,(R u37 (R u1 Z1678 1) 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z184,(R u85 Z1062 85),(R u101 Z1986 101),Z3649⟩,⟨(R u106 Z492 106),(R u121 Z1274 121),(R u110 Z2371 110),(R Z3953 u50 50)⟩,⟨Z648,Z1541,(R u101 (R u85 Z2742 85) 101),Z4036⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z862 65) 85),Z1796,(R (R Z3316 u120 120) u124 124)⟩,⟨Z300,(R u85 Z1109 85),Z2046,Z3895⟩,⟨Z518,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2395,(R Z3973 u50 50)⟩,⟨(R u110 Z715 110),Z1569,Z2851,(R Z4057 u50 50)⟩⟩,⟨⟨Z88,Z930,(R (R Z1869 u108 108) u116 116),Z3412⟩,⟨Z399,(R u85 Z1159 85),(R u110 (R u106 Z2161 106) 110),Z3917⟩,⟨Z545,(R u85 Z1482 85),Z2426,Z3992⟩,⟨Z775,Z1589,(R u121 Z2942 121),(R Z4079 u36 36)⟩⟩,⟨⟨Z141,Z985,(R u37 Z1908 37),Z3505⟩,⟨(R u65 Z450 65),Z1219,(R u110 (R u101 Z2304 101) 110),Z3934⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1516,(R (R Z2588 u116 116) u122 122),Z4016⟩,⟨Z792,Z1640,Z3158,(R Z4104 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4140,(R u1 Z9 1),(R u1 Z9 1)⟩,Z819,(R u101 (R u65 Z1704 65) 101),(R Z3258 u123 123)⟩,⟨Z188,(R u21 Z1077 21),(R u101 Z1996 101),Z3668⟩,⟨(R u106 Z498 106),Z1288,(R u110 Z2379 110),Z3960⟩,⟨(R Z666 u69 69),Z1545,(R u56 Z2767 56),Z4041⟩⟩,⟨⟨(R u1 Z37 1),Z883,Z1800,Z3321⟩,⟨Z334,Z1128,(R Z2058 u120 120),(R Z3900 u20 20)⟩,⟨Z522,Z1384,Z2409,Z3980⟩,⟨Z734,Z1573,(R Z2856 u120 120),Z4064⟩⟩,⟨⟨(R u1 Z102 1),Z936,(R u37 Z1879 37),Z3424⟩,⟨Z403,(R u85 Z1169 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3921⟩,⟨Z550,Z1496,Z2435,Z3998⟩,⟨Z780,Z1596,Z3105,Z4085⟩⟩,⟨⟨Z172,(R (R Z1037 u92 92) u116 116),(R u101 Z1934 101),Z3521⟩,⟨Z462,(R Z1230 u120 120),(R u101 Z2316 101),Z3940⟩,⟨Z596,Z1521,(R (R Z2593 u116 116) u122 122),(R Z4020 u20 20)⟩,⟨Z796,Z1648,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R Z4108 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4146 u50 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z823,(R u106 Z1752 106),(R Z3263 u123 123)⟩,⟨Z262,(R u21 Z1083 21),Z2009,Z3756⟩,⟨Z502,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2386,Z3964⟩,⟨Z671,Z1554,Z2798,Z4048⟩⟩,⟨⟨(R u65 Z62 65),Z922,Z1811,Z3327⟩,⟨(R Z352 u69 69),(R u21 Z1133 21),(R u57 Z2080 57),Z3904⟩,⟨Z533,(R (R Z1392 u92 92) u123 123),Z2415,Z3984⟩,⟨(R Z748 u143 143),Z1580,(R u56 (R u52 Z2878 52) 56),Z4069⟩⟩,⟨⟨(R u65 Z116 65),Z968,(R u101 Z1890 101),Z3473⟩,⟨(R u65 Z434 65),Z1182,Z2214,Z3925⟩,⟨Z556,Z1504,(R (R (R Z2459 u46 46) u64 64) u176 176),(R Z4002 u50 50)⟩,⟨Z784,Z1603,(R u57 Z3118 57),(R Z4089 u51 51)⟩⟩,⟨⟨Z176,(R (R Z1041 u92 92) u116 116),(R u110 (R u101 Z1940 101) 110),Z3598⟩,⟨Z473,(R u57 Z1239 57),(R u110 Z2358 110),Z3944⟩,⟨(R (R Z615 u92 92) u108 108),Z1530,(R (R Z2644 u116 116) u123 123),(R Z4025 u20 20)⟩,⟨Z805,(R Z1655 u92 92),(R u110 Z3200 110),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4153 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z836 1) 21),(R u106 Z1758 106),Z3306⟩,⟨Z288,(R u85 Z1105 85),(R u56 Z2027 56),Z3865⟩,⟨Z506,(R Z1339 u122 122),Z2390,Z3968⟩,⟨(R (R Z695 u46 46) u142 142),Z1560,(R u56 Z2814 56),Z4052⟩⟩,⟨⟨(R u65 Z66 65),Z926,Z1848,Z3372⟩,⟨Z369,(R u21 Z1144 21),(R u121 (R u106 Z2100 106) 121),Z3909⟩,⟨Z541,(R u21 Z1456 21),Z2420,Z3988⟩,⟨Z771,Z1585,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4073⟩⟩,⟨⟨(R u65 Z128 65),Z972,(R u101 Z1898 101),Z3496⟩,⟨(R u65 Z443 65),(R u56 Z1202 56),(R (R Z2221 u108 108) u123 123),Z3930⟩,⟨Z564,Z1512,(R Z2486 u108 108),Z4008⟩,⟨Z788,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z3138 121),Z4099⟩⟩,⟨⟨Z180,(R u21 Z1053 21),(R u37 Z1969 37),Z3610⟩,⟨(R Z484 u42 42),(R u57 Z1251 57),(R u110 (R u106 Z2366 106) 110),Z3948⟩,⟨Z622,Z1537,(R u37 (R u21 Z2716 21) 37),(R Z4032 u20 20)⟩,⟨Z809,Z1659,Z3227,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4135,(R u1 Z5 1),(R u1 Z5 1)⟩,Z815,(R u101 (R u65 Z1692 65) 101),Z3245⟩,⟨Z185,(R u85 Z1066 85),(R u101 Z1987 101),Z3651⟩,⟨(R u106 Z495 106),(R u121 Z1277 121),(R u110 (R u106 Z2372 106) 110),(R Z3954 u51 51)⟩,⟨Z656,Z1542,(R u101 (R u85 Z2745 85) 101),Z4037⟩⟩,⟨⟨(R u65 Z32 65),(R u85 (R u65 Z868 65) 85),Z1797,Z3317⟩,⟨(R Z323 u5 5),(R u85 Z1110 85),Z2048,Z3896⟩,⟨Z519,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2399,(R Z3974 u51 51)⟩,⟨Z718,Z1570,Z2852,(R Z4058 u51 51)⟩⟩,⟨⟨(R u1 Z90 1),Z932,(R (R Z1870 u108 108) u116 116),Z3415⟩,⟨Z400,(R u85 Z1166 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3918⟩,⟨Z546,(R u85 Z1487 85),Z2427,(R Z3993 u36 36)⟩,⟨Z776,Z1591,(R u121 Z2943 121),(R Z4080 u36 36)⟩⟩,⟨⟨Z146,Z1018,(R (R Z1931 u46 46) u166 166),Z3506⟩,⟨Z455,Z1220,(R u110 (R u101 Z2307 101) 110),Z3935⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1517,(R (R Z2589 u116 116) u122 122),(R Z4017 u20 20)⟩,⟨Z793,Z1641,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R Z4105 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4141 u50 50) u51 51),(R u1 Z11 1),(R u1 Z11 1)⟩,Z820,(R (R (R Z1736 u36 36) u42 42) u50 50),(R Z3259 u123 123)⟩,⟨Z189,(R u21 Z1078 21),(R u101 Z1998 101),Z3670⟩,⟨Z499,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2382,Z3961⟩,⟨(R Z668 u69 69),Z1546,(R u56 Z2768 56),(R Z4042 u50 50)⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z906 u20 20) u50 50),Z1801,Z3322⟩,⟨Z335,(R u21 Z1130 21),(R Z2061 u120 120),Z3901⟩,⟨Z528,(R (R Z1389 u92 92) u123 123),Z2411,(R Z3981 u20 20)⟩,⟨Z743,Z1574,(R u56 Z2862 56),Z4065⟩⟩,⟨⟨(R u1 Z103 1),Z953,(R u37 Z1882 37),Z3425⟩,⟨Z404,(R u85 Z1170 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3922 u20 20)⟩,⟨Z551,Z1500,Z2444,Z3999⟩,⟨Z781,Z1597,(R u57 Z3106 57),Z4086⟩⟩,⟨⟨Z173,(R Z1038 u116 116),(R u110 (R u101 Z1936 101) 110),Z3522⟩,⟨Z465,(R Z1231 u120 120),(R u101 Z2317 101),Z3941⟩,⟨(R Z612 u92 92),Z1524,Z2632,(R Z4021 u20 20)⟩,⟨Z797,Z1652,Z3193,(R Z4109 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4147 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,Z827,(R u106 Z1753 106),Z3293⟩,⟨(R Z270 u5 5),(R u21 Z1085 21),Z2011,Z3774⟩,⟨(R u106 Z503 106),(R (R Z1336 u92 92) u122 122),Z2387,Z3965⟩,⟨Z683,Z1556,(R Z2802 u120 120),Z4049⟩⟩,⟨⟨(R u65 Z63 65),Z923,Z1813,Z3328⟩,⟨Z359,(R u21 Z1140 21),(R Z2086 u42 42),Z3905⟩,⟨Z534,(R Z1393 u123 123),Z2416,Z3985⟩,⟨Z751,Z1582,(R u57 Z2924 57),Z4070⟩⟩,⟨⟨(R u65 Z117 65),Z969,(R u101 Z1891 101),Z3488⟩,⟨(R u65 Z437 65),(R u56 Z1191 56),(R (R Z2217 u108 108) u123 123),Z3926⟩,⟨Z557,Z1506,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4003 u51 51)⟩,⟨Z785,Z1605,Z3129,(R Z4090 u51 51)⟩⟩,⟨⟨Z177,(R u21 Z1045 21),Z1958,Z3601⟩,⟨Z476,(R u57 Z1242 57),(R u110 (R u106 Z2361 106) 110),Z3945⟩,⟨(R (R Z616 u92 92) u108 108),Z1532,(R (R Z2645 u116 116) u123 123),(R (R Z4026 u20 20) u50 50)⟩,⟨Z806,Z1656,(R u110 Z3204 110),(R Z4125 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z842 1) 21),Z1761,(R (R Z3311 u120 120) u124 124)⟩,⟨Z289,(R u85 Z1106 85),(R u56 Z2031 56),Z3866⟩,⟨Z512,(R (R Z1340 u92 92) u122 122),Z2391,(R Z3969 u36 36)⟩,⟨Z699,Z1561,(R u56 Z2815 56),(R Z4053 u36 36)⟩⟩,⟨⟨(R u65 Z69 65),Z927,(R (R Z1865 u108 108) u116 116),Z3375⟩,⟨(R Z376 u136 136),(R u85 Z1156 85),(R u121 Z2102 121),(R Z3910 u50 50)⟩,⟨Z542,(R Z1470 u157 157),Z2421,Z3989⟩,⟨Z772,Z1586,(R u121 Z2939 121),Z4074⟩⟩,⟨⟨(R u65 Z129 65),Z980,(R u101 Z1901 101),Z3500⟩,⟨(R u65 Z446 65),Z1213,(R Z2222 u123 123),Z3931⟩,⟨Z565,Z1513,(R (R Z2511 u50 50) u51 51),Z4013⟩,⟨Z789,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3143 121),Z4100⟩⟩,⟨⟨Z181,(R u21 Z1057 21),(R u37 Z1970 37),Z3613⟩,⟨Z488,(R u121 Z1265 121),(R u110 (R u106 Z2367 106) 110),(R Z3949 u36 36)⟩,⟨(R Z640 u5 5),Z1538,(R u37 (R u21 Z2719 21) 37),(R Z4033 u20 20)⟩,⟨Z810,(R u37 (R u1 Z1666 1) 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4136,(R u1 Z6 1),(R u1 Z6 1)⟩,Z816,(R u101 (R u65 Z1698 65) 101),Z3252⟩,⟨Z186,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),Z3661⟩,⟨Z496,(R u121 Z1280 121),(R u110 (R u106 Z2373 106) 110),Z3955⟩,⟨Z657,Z1543,(R u101 (R u85 Z2746 85) 101),(R Z4038 u36 36)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 (R u65 Z873 65) 85),Z1798,Z3318⟩,⟨(R Z326 u5 5),(R u85 Z1111 85),Z2050,Z3897⟩,⟨Z520,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2400,Z3975⟩,⟨Z724,Z1571,(R Z2853 u120 120),Z4059⟩⟩,⟨⟨(R u1 Z91 1),Z933,(R u37 Z1874 37),Z3417⟩,⟨Z401,(R u85 Z1167 85),Z2170,Z3919⟩,⟨Z547,(R u85 Z1490 85),Z2428,(R Z3994 u36 36)⟩,⟨Z777,Z1592,(R u121 Z2944 121),Z4083⟩⟩,⟨⟨Z152,Z1027,(R u101 Z1932 101),Z3517⟩,⟨Z459,Z1222,(R u110 (R u101 Z2310 101) 110),Z3938⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1518,(R (R Z2591 u116 116) u122 122),(R Z4018 u20 20)⟩,⟨Z794,Z1646,(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z4106 u36 36) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4142 u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,Z821,(R u106 Z1749 106),(R Z3260 u123 123)⟩,⟨Z190,(R u21 Z1080 21),(R u101 Z1999 101),Z3701⟩,⟨(R u106 Z500 106),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2383,Z3962⟩,⟨(R Z669 u69 69),Z1550,Z2796,(R Z4043 u51 51)⟩⟩,⟨⟨(R u1 Z41 1),Z920,Z1808,Z3323⟩,⟨Z336,(R u21 Z1131 21),Z2064,Z3902⟩,⟨Z531,(R (R Z1390 u92 92) u123 123),Z2413,(R Z3982 u20 20)⟩,⟨(R Z745 u143 143),Z1577,(R u56 Z2863 56),Z4066⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z959 u20 20) u51 51),(R u37 (R Z1888 u5 5) 37),Z3427⟩,⟨Z405,(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3923⟩,⟨Z554,Z1501,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z4000⟩,⟨Z782,Z1598,(R u57 Z3111 57),(R Z4087 u50 50)⟩⟩,⟨⟨Z174,(R (R Z1039 u92 92) u116 116),(R u101 Z1937 101),Z3524⟩,⟨Z470,(R Z1232 u120 120),(R u101 Z2322 101),Z3942⟩,⟨(R Z613 u108 108),Z1527,(R (R Z2641 u116 116) u123 123),(R (R Z4022 u20 20) u36 36)⟩,⟨Z801,(R Z1653 u92 92),(R u110 Z3198 110),(R Z4112 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4148 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,Z829,Z1754,Z3294⟩,⟨Z284,(R u85 Z1103 85),(R u56 Z2019 56),Z3823⟩,⟨(R u106 Z504 106),(R (R Z1337 u92 92) u122 122),Z2388,Z3966⟩,⟨(R Z692 u142 142),Z1558,(R Z2803 u120 120),Z4050⟩⟩,⟨⟨(R u65 Z64 65),Z924,Z1814,Z3351⟩,⟨Z363,(R u21 Z1142 21),(R u121 (R u106 Z2093 106) 121),(R Z3906 u36 36)⟩,⟨Z538,(R u21 Z1449 21),Z2417,Z3986⟩,⟨Z761,Z1583,(R u57 Z2925 57),(R Z4071 u50 50)⟩⟩,⟨⟨(R u65 Z118 65),Z970,(R u101 Z1894 101),Z3491⟩,⟨(R u65 Z440 65),Z1196,(R (R Z2219 u108 108) u123 123),Z3927⟩,⟨Z558,Z1507,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),(R Z4004 u51 51)⟩,⟨Z786,Z1606,(R u121 Z3132 121),Z4091⟩⟩,⟨⟨Z178,(R u21 Z1046 21),(R u37 Z1959 37),Z3608⟩,⟨(R Z481 u42 42),(R u57 Z1245 57),(R u110 (R u106 Z2362 106) 110),Z3946⟩,⟨(R (R Z617 u92 92) u108 108),Z1533,(R Z2646 u123 123),(R (R Z4027 u20 20) u51 51)⟩,⟨Z807,(R Z1657 u92 92),(R Z3206 u122 122),(R Z4126 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z847 1) 21),Z1765,(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z296 u69 69),(R u85 Z1107 85),Z2042,Z3868⟩,⟨Z515,Z1341,Z2392,Z3971⟩,⟨(R u110 Z704 110),Z1563,Z2849,Z4055⟩⟩,⟨⟨(R u65 Z71 65),Z928,(R Z1866 u108 108),Z3384⟩,⟨Z381,(R u85 Z1157 85),(R u121 Z2106 121),(R Z3911 u51 51)⟩,⟨Z543,(R u85 Z1475 85),Z2424,Z3990⟩,⟨Z773,Z1587,(R u121 Z2940 121),Z4077⟩⟩,⟨⟨(R u65 Z130 65),Z982,(R u101 (R Z1904 u69 69) 101),Z3501⟩,⟨(R u65 Z447 65),Z1214,(R u37 Z2287 37),(R Z3932 u50 50)⟩,⟨Z566,Z1514,(R u121 Z2516 121),Z4014⟩,⟨Z790,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z3144 121),Z4101⟩⟩,⟨⟨Z182,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z3641⟩,⟨(R u106 Z489 106),(R u121 Z1268 121),(R u110 (R u106 Z2368 106) 110),Z3951⟩,⟨Z645,Z1539,(R u37 (R u21 Z2720 21) 37),Z4034⟩,⟨Z811,(R u37 (R u1 Z1672 1) 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4139,(R u1 Z7 1),(R u1 Z7 1)⟩,Z817,(R u101 (R u65 Z1703 65) 101),Z3257⟩,⟨Z187,Z1076,(R u101 Z1995 101),Z3665⟩,⟨Z497,Z1282,(R u110 (R u106 Z2374 106) 110),Z3959⟩,⟨(R Z665 u69 69),Z1544,Z2753,Z4040⟩⟩,⟨⟨Z35,(R u85 (R u65 Z875 65) 85),Z1799,Z3319⟩,⟨Z331,(R u85 Z1112 85),Z2055,Z3899⟩,⟨Z521,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2401,Z3979⟩,⟨Z731,Z1572,(R Z2855 u120 120),Z4063⟩⟩,⟨⟨(R u1 Z92 1),Z934,(R u37 Z1878 37),Z3418⟩,⟨Z402,(R u85 Z1168 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3920⟩,⟨Z548,(R u85 Z1493 85),Z2430,Z3997⟩,⟨Z778,Z1595,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4084⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z1036 u92 92),(R u110 (R u101 Z1933 101) 110),Z3519⟩,⟨Z460,Z1225,(R u110 (R u101 Z2311 101) 110),Z3939⟩,⟨Z592,Z1519,(R Z2592 u122 122),(R Z4019 u20 20)⟩,⟨Z795,Z1647,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R (R Z4107 u36 36) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4143 u50 50),(R u1 Z16 1),(R u1 Z16 1)⟩,Z822,Z1750,(R Z3262 u123 123)⟩,⟨Z261,(R u21 Z1081 21),(R u101 Z2000 101),Z3703⟩,⟨(R u106 Z501 106),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2385,(R Z3963 u20 20)⟩,⟨(R Z670 u69 69),Z1553,Z2797,Z4044⟩⟩,⟨⟨(R u1 Z43 1),Z921,Z1809,Z3325⟩,⟨Z344,(R u21 Z1132 21),(R u57 Z2076 57),Z3903⟩,⟨Z532,(R (R Z1391 u92 92) u123 123),Z2414,Z3983⟩,⟨(R Z747 u143 143),Z1579,(R u56 (R u52 Z2872 52) 56),(R Z4067 u36 36)⟩⟩,⟨⟨(R u65 Z115 65),Z967,(R u101 Z1889 101),Z3445⟩,⟨(R u1 Z408 1),Z1180,(R (R Z2196 u59 59) u171 171),Z3924⟩,⟨Z555,Z1503,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R Z4001 u50 50)⟩,⟨Z783,Z1599,(R u57 Z3112 57),(R Z4088 u50 50)⟩⟩,⟨⟨Z175,(R (R Z1040 u92 92) u116 116),(R u110 (R u101 Z1939 101) 110),Z3525⟩,⟨Z471,Z1235,(R u110 (R u106 Z2356 106) 110),(R Z3943 u20 20)⟩,⟨(R (R Z614 u92 92) u108 108),Z1529,(R (R Z2642 u116 116) u123 123),(R Z4024 u20 20)⟩,⟨Z804,(R Z1654 u92 92),Z3199,(R Z4113 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4152 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,Z830,(R u106 Z1755 106),Z3300⟩,⟨Z287,(R u85 Z1104 85),(R u56 Z2025 56),Z3854⟩,⟨(R u106 Z505 106),(R (R Z1338 u92 92) u122 122),Z2389,Z3967⟩,⟨(R (R Z693 u46 46) u142 142),Z1559,Z2806,Z4051⟩⟩,⟨⟨(R u65 Z65 65),Z925,Z1817,Z3359⟩,⟨Z366,(R u21 Z1143 21),(R u121 (R u106 Z2096 106) 121),Z3908⟩,⟨Z539,(R u21 Z1452 21),Z2418,Z3987⟩,⟨Z763,Z1584,(R u57 Z2928 57),(R Z4072 u51 51)⟩⟩,⟨⟨(R u65 Z127 65),Z971,(R u101 Z1895 101),Z3495⟩,⟨(R u65 Z441 65),(R u56 Z1197 56),(R (R Z2220 u108 108) u123 123),(R Z3928 u36 36)⟩,⟨Z560,Z1511,(R u110 Z2475 110),Z4006⟩,⟨Z787,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z3137 121),Z4092⟩⟩,⟨⟨Z179,(R u21 Z1048 21),(R u37 Z1960 37),Z3609⟩,⟨(R Z483 u42 42),(R u57 Z1248 57),(R u110 Z2365 110),Z3947⟩,⟨Z618,Z1536,(R u37 (R u21 Z2710 21) 37),(R Z4028 u20 20)⟩,⟨Z808,(R Z1658 u92 92),Z3211,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4161,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z849 1) 21),(R (R Z1788 u36 36) u51 51),(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z298 u69 69),(R u85 Z1108 85),Z2044,Z3870⟩,⟨Z516,Z1353,Z2394,Z3972⟩,⟨(R u110 Z707 110),Z1566,Z2850,Z4056⟩⟩,⟨⟨Z87,Z929,(R (R Z1868 u108 108) u116 116),Z3388⟩,⟨Z387,(R u85 Z1158 85),(R u106 Z2152 106),Z3916⟩,⟨Z544,(R u85 Z1481 85),Z2425,Z3991⟩,⟨Z774,Z1588,(R u121 Z2941 121),Z4078⟩⟩,⟨⟨Z139,Z983,Z1905,Z3503⟩,⟨(R u65 Z449 65),Z1216,(R (R Z2299 u46 46) u173 173),(R Z3933 u51 51)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1515,Z2537,Z4015⟩,⟨Z791,Z1634,Z3155,Z4102⟩⟩,⟨⟨Z183,(R u85 Z1060 85),(R u101 Z1985 101),Z3644⟩,⟨Z491,(R u121 Z1271 121),(R u110 Z2369 110),Z3952⟩,⟨Z647,Z1540,(R u101 (R u85 Z2736 85) 101),Z4035⟩,⟨Z813,(R u37 (R u1 Z1677 1) 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4133 u50 50)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
