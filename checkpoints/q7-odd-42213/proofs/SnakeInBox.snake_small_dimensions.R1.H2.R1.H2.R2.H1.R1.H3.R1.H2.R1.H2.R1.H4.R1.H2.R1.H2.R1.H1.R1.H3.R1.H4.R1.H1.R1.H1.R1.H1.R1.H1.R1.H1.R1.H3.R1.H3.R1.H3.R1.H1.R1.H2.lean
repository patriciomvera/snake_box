import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2753632 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1925283) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 13960249480) (lf 2072789)) (node (node (lf 24740957921293) (lf 17047249022) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 5704933395) (lf 3522845)) (node (lf 1677910035) (lf 106115288703145) (lf 9298154428528259072156) (lf 3490133)) (node (lf 8117414157133615890572) (lf 516155) (lf 13208337187768711561254) (lf 98965710602256))) (node (node (node (lf 2483200005) (lf 11275165736) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 6241755205) (lf 1711436586065559612)) (node (node (lf 26939175837705) (lf 139652339056726) (lf 26939175837705) (lf 26939175837705)) (lf 16040583343) (lf 1540282755446358038) (lf 3309867)) (node (lf 117657945956486) (lf 4094124083) (lf 8523604047) (lf 3514795)) (node (lf 4362346513) (lf 106115691421881) (lf 1958123) (lf 98966247473176))) (node (node (node (lf 4764852231) (lf 138550545711156) (lf 4764852231) (lf 4764852231)) (lf 828755251310133384) (lf 6376005711) (lf 3187075)) (node (node (lf 84672462880915) (lf 2031723) (lf 84672462880915) (lf 84672462880915)) (lf 106114751766697) (lf 14832853147) (lf 3506487)) (node (lf 6789122479188201341064) (lf 68723839311901) (lf 12986944728738600452128) (lf 3342697)) (node (lf 106113677893777) (lf 1630403) (lf 69826438094895) (lf 98966515908636))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 3288703013) (lf 1513262256791076940) (lf 3178765)) (node (lf 83418980732527781374738436) (lf 33538661834789) (lf 68725718491165) (lf 3211591)) (node (lf 119857237680274) (lf 106115557073053) (lf 59930430972003) (lf 3187075)) (node (lf 1368227) (lf 12027664488512300269574) (lf 130857723101360) (lf 12885426211)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (lf 6912548903) (lf 1679555) (lf 1745077)) (node (node (lf 86321394720901) (lf 126458065109076) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 1744981) (lf 3522847)) (node (lf 1677910023) (lf 136901614280873) (lf 6510338139) (lf 3424599)) (node (lf 6375858199) (lf 8523341871) (lf 15973802150) (lf 116557896908816))) (node (node (node (lf 10000343173) (lf 139649252048936) (lf 10000343173) (lf 10000343173)) (lf 57727649128457) (lf 14027432133) (lf 2089087)) (node (node (lf 7674566190327676371080) (lf 16644833376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189333009) (lf 122609976533143) (lf 3211569)) (node (lf 18143619751945) (lf 104466222637210) (lf 140202833862871) (lf 3391845)) (node (lf 35736342732825) (lf 106115288670369) (lf 13429720636300764741676) (lf 116558433779736))) (node (node (node (lf 79187223900077411688054791) (lf 116561118134336) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 876591) (lf 7449731143) (lf 3293443)) (node (node (lf 29139004465171) (lf 17046683755) (lf 29139004465171) (lf 29139004465171)) (lf 11879686289) (lf 53332555817045) (lf 3350935)) (node (lf 828750302635278472) (lf 68723570745373) (lf 123710025212065) (lf 3211631)) (node (lf 123705863905425) (lf 11953868503918561476612) (lf 16040911055) (lf 116558702215196))) (node (node (node (lf 92919001325703) (lf 15301640259) (lf 92919001325703) (lf 92919001325703)) (lf 4094009381) (lf 15101206735) (lf 3358995)) (node (lf 99516339626131) (lf 1387141674136125476) (lf 139103322218715) (lf 3244363)) (node (lf 51129237069845) (lf 139100905906333) (lf 59930162274341) (lf 3416479)) (node (lf 29139809902597) (lf 14430036103) (lf 1007715) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 105564391079976) (lf 1335443) (lf 1335443)) (lf 6912532487) (lf 1925327) (lf 8389615675)) (node (node (lf 112710479093893) (lf 138552693194836) (lf 112710479093893) (lf 112710479093893)) (lf 91277957943850287122137102) (lf 1531274456545771540) (lf 3408169)) (node (lf 5838659603) (lf 136902151184537) (lf 69825498701903) (lf 3490139)) (node (lf 1318945) (lf 105565935583406) (lf 57731273498665) (lf 126453501706256))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929608) (lf 14832738501) (lf 1720444884026638398)) (node (node (lf 7674638256168252833928) (lf 15772450916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 14430027926) (lf 3424565)) (node (lf 1261021641035644936) (lf 68723839311931) (lf 1008928926708973774) (lf 3408231)) (node (lf 53330676293661) (lf 869299194036617376) (lf 15906676909) (lf 126454038577176))) (node (node (node (lf 13355786375) (lf 126456722931776) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 14966989007) (lf 3449251)) (node (node (lf 29138736029701) (lf 139654889193596) (lf 29138736029701) (lf 29138736029701)) (lf 12953460881) (lf 53332555767885) (lf 3473729)) (node (lf 3959660571) (lf 106115557187765) (lf 1013431976714698912) (lf 3482023)) (node (lf 1008894837687255184) (lf 13758931077) (lf 16040714415) (lf 126454307012636))) (node (node (node (lf 92919001325701) (lf 876611) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 123709085556881) (lf 3424537)) (node (lf 117108525703317) (lf 1387141674136010772) (lf 123709890928845) (lf 3178833)) (node (lf 88521223397525) (lf 4362592315) (lf 129757741613220) (lf 3359103)) (node (lf 55528894275589) (lf 127008023044231) (lf 811059) (lf 14362632278)))) (node (node (node (node (lf 872488965) (lf 117659019165736) (lf 872488965) (lf 872488965)) (lf 127004935774343) (lf 5436448837) (lf 2072701)) (node (node (lf 5301739535) (lf 126458199326806) (lf 5301739535) (lf 5301739535)) (lf 16040468655) (lf 121510330671253) (lf 3162411)) (node (lf 118207768879251) (lf 1116994424494424216) (lf 8523604059) (lf 3375457)) (node (lf 6509830173) (lf 1441187619047702576) (lf 909419) (lf 85772107743256))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 101716705222793) (lf 14832738445) (lf 17114710206)) (node (node (lf 82814444134824463330082835) (lf 15772467302) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 6376087635) (lf 3359031)) (node (lf 101715631349911) (lf 35738221977629) (lf 53332690051105) (lf 3539303)) (node (lf 53330676293649) (lf 581699) (lf 9298226494919463764140) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (lf 1532067) (lf 16040714383) (lf 3490055)) (node (lf 46731190509573) (lf 3557187603) (lf 68725987057693) (lf 3178821)) (node (lf 102814874558611) (lf 139100906021021) (lf 123709823778976) (lf 3506547)) (node (lf 319523) (lf 1630279) (lf 16040960209) (lf 11274616867))) (node (node (node (lf 10268844169) (lf 2031811) (lf 10268844169) (lf 10268844169)) (lf 11611185293) (lf 1712273) (lf 3293467)) (node (lf 99516339626117) (lf 170428463464470) (lf 123709890863261) (lf 3375445)) (node (lf 8117288054694580748428) (lf 8523358271) (lf 61029942616103) (lf 3506559)) (node (lf 99517413499013) (lf 114362498449544) (lf 2040037) (lf 15302156388))))) (node (node (node (node (node (lf 1106053) (lf 2031651) (lf 1106053) (lf 1106053)) (lf 3154452519) (lf 745549) (lf 2072757)) (node (node (lf 42333143965709) (lf 117661971955796) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 6107619411) (lf 3359007)) (node (lf 47830433718291) (lf 106115288703129) (lf 1826911) (lf 3539285)) (node (lf 6375858209) (lf 8523341883) (lf 13208364209366475784230) (lf 105562780467216))) (node (node (node (lf 4630683653) (lf 15771959336) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 7315497029) (lf 14020088513050138345532)) (node (node (lf 44533509398537) (lf 125359358771296) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 1540278906820018198) (lf 3326251)) (node (lf 117657878806662) (lf 12819341499) (lf 123710025195735) (lf 3539297)) (node (lf 6509830161) (lf 106115691389105) (lf 1941613) (lf 105563317338136))) (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 828759099802173576) (lf 7449747535) (lf 3195139)) (node (node (lf 1220629) (lf 2031851) (lf 1220629) (lf 1220629)) (lf 11879686313) (lf 14967070875) (lf 3522871)) (node (lf 720660063086346376) (lf 33538661785629) (lf 1585320401457250336) (lf 3178861)) (node (lf 123705863938193) (lf 1613893) (lf 13503516619794991923246) (lf 105563585773596))) (node (node (node (lf 22541666230281) (lf 14362894422) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 1513254010252525584) (lf 3293453)) (node (lf 86321931657363) (lf 33538661834773) (lf 105181121531399715726917660) (lf 3227975)) (node (lf 119859250954395) (lf 139101174472877) (lf 57731139264549) (lf 3219847)) (node (lf 1351717) (lf 12027736546106338197510) (lf 130857723101360) (lf 12886237248)))) (node (node (node (node (lf 1204359) (lf 17046683683) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 1794253) (lf 2039992)) (node (node (lf 95118293082253) (lf 14227955796) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 51132995624981) (lf 3211559)) (node (lf 47830433718279) (lf 136901614280857) (lf 53332690001999) (lf 3473751)) (node (lf 10551960982613844508694) (lf 1040447) (lf 130857387475110) (lf 117657408552976))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 10920688686960707141640) (lf 14832771277) (lf 1720444884832075870)) (node (node (lf 7674638247921714299016) (lf 138553498501216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622097) (lf 14899929286) (lf 3244337)) (node (lf 10330320810210796666888) (lf 1548349) (lf 140202833862863) (lf 3457381)) (node (lf 53328528777241) (lf 869299194305118384) (lf 13429788191944845393964) (lf 117657945423896))) (node (node (node (lf 9597689991) (lf 117660629778496) (lf 9597689991) (lf 9597689991)) (lf 10994736881380318609442) (lf 7449862223) (lf 3326211)) (node (node (lf 46732801122323) (lf 17047576702) (lf 46732801122323) (lf 46732801122323)) (lf 106114751733905) (lf 68725987057755) (lf 3375425)) (node (lf 828750302635262088) (lf 95507501207548606221221916) (lf 123710025113761) (lf 3285391)) (node (lf 123708011454617) (lf 11953940561512599404548) (lf 16040911023) (lf 117658213859356))) (node (node (node (lf 10268778631) (lf 15302418532) (lf 10268778631) (lf 10268778631)) (lf 7315234853) (lf 15101206733) (lf 3178773)) (node (lf 117108525670547) (lf 1387141674136125460) (lf 123709890977949) (lf 3260747)) (node (lf 51131384602653) (lf 9298023808194401697964) (lf 13134568226422340206660) (lf 3441021)) (node (lf 55528894308389) (lf 15503777927) (lf 1007699) (lf 14227767331)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 1794243) (lf 8523833435)) (node (node (lf 918828892453707908) (lf 139652204838996) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 1531270608053633044) (lf 3424553)) (node (lf 188423) (lf 136901614182553) (lf 8523620447) (lf 3178845)) (node (lf 2214830105) (lf 139650796044462) (lf 1621353597059760168) (lf 16644177936))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 15906480325) (lf 14093884496544365527102)) (node (node (lf 1543675923) (lf 16644866148) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 122060220711062) (lf 3473717)) (node (lf 1261025489527685128) (lf 68723570860085) (lf 1144037465621479630) (lf 3424615)) (node (lf 35736342700049) (lf 869298094524989600) (lf 16980484301) (lf 10201423896))) (node (node (node (lf 10134610055) (lf 12885778496) (lf 10134610055) (lf 10134610055)) (lf 1433763) (lf 14966972615) (lf 3514795)) (node (lf 46730922074117) (lf 7084346957107568115856) (lf 68725987057749) (lf 3506497)) (node (lf 6107144219) (lf 106115557187741) (lf 123709958095008) (lf 3359091)) (node (lf 1008911880453062800) (lf 14295801989) (lf 140203773452495) (lf 16644276252))) (node (node (node (lf 10268778629) (lf 1925187) (lf 10268778629) (lf 10268778629)) (lf 12685025453) (lf 14027432081) (lf 3473689)) (node (lf 99516071190661) (lf 846777897163456660) (lf 139103322218709) (lf 3211601)) (node (lf 121506840682651) (lf 4362592315) (lf 1892455) (lf 3383707)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 679987) (lf 15033172003)))) (node (node (node (node (lf 1409359877) (lf 123156577386536) (lf 1409359877) (lf 1409359877)) (lf 783718705347707014) (lf 6241787981) (lf 68726792364093)) (node (node (lf 5301723143) (lf 15772336214) (lf 5301723143) (lf 5301723143)) (lf 12819226791) (lf 120960574849172) (lf 3195179)) (node (lf 118207768879239) (lf 1116998273120665752) (lf 69825364418639) (lf 3408225)) (node (lf 2214797329) (lf 1441187619047702560) (lf 876643) (lf 10200834072))) (node (node (node (lf 2617319431) (lf 12080472116) (lf 2617319431) (lf 2617319431)) (lf 6789194545579406164104) (lf 15906480269) (lf 17114579134)) (node (node (lf 10134659219) (lf 16644882534) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 8255168603) (lf 3408183)) (node (lf 101715094462601) (lf 68723839311925) (lf 1585320401457348688) (lf 3211625)) (node (lf 88521223381137) (lf 680003) (lf 1957999) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 1712209) (lf 3178761)) (node (lf 46732801187861) (lf 483379) (lf 68725718556749) (lf 3227973)) (node (lf 120407060603027) (lf 106115557138605) (lf 6913040483) (lf 3539315)) (node (lf 417827) (lf 56630687948871) (lf 16040730801) (lf 11275624488))) (node (node (node (lf 11342585993) (lf 16912449603) (lf 11342585993) (lf 11342585993)) (lf 15906218149) (lf 15101206673) (lf 3326235)) (node (lf 117108525670533) (lf 170427658059798) (lf 139103322218653) (lf 3391829)) (node (lf 8117414157133615939732) (lf 4362592303) (lf 57731273252903) (lf 3539327)) (node (lf 6641602578041397330052) (lf 114362498449544) (lf 2040021) (lf 15435874339))))) (node (node (node (node (node (lf 1204357) (lf 2031779) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 12175328519692063703106) (lf 1876181)) (node (node (lf 9887797121270329483268) (lf 123159530176596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 5839151123) (lf 3440927)) (node (lf 204823) (lf 136902151184565) (lf 53332690034775) (lf 3359063)) (node (lf 4228079639) (lf 8523341883) (lf 131407143297191) (lf 9664225296))) (node (node (node (lf 4630814725) (lf 16644374568) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 7315628109) (lf 1711436585126035516)) (node (node (lf 82209907356971112272592904) (lf 126458870415456) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1450033) (lf 1540282755446259734) (lf 3457327)) (node (lf 1253401) (lf 12685107355) (lf 140202833862875) (lf 3195235)) (node (lf 6510092321) (lf 106115691389089) (lf 68726792429645) (lf 10201096216))) (node (node (node (lf 4764917767) (lf 12885450816) (lf 4764917767) (lf 4764917767)) (lf 828759099802157192) (lf 5436465167) (lf 3227907)) (node (node (lf 29138736029715) (lf 16912449643) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 122060556427418) (lf 3178813)) (node (lf 828750302635278484) (lf 68723570810925) (lf 1585320401323032608) (lf 3309933)) (node (lf 123708011454621) (lf 55531042086981) (lf 13503584176538449985582) (lf 10469531676))) (node (node (node (lf 9739988966106397196292) (lf 15033172035) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288702989) (lf 15101206735) (lf 3326221)) (node (lf 99516071190675) (lf 33538661720085) (lf 105181121517887267174711324) (lf 3162443)) (node (lf 119859250946194) (lf 139101174472861) (lf 59930430971973) (lf 3375485)) (node (lf 29140078370853) (lf 14430101703) (lf 15973613744) (lf 548899)))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 1335431) (lf 1335431)) (lf 3154436103) (lf 1925325) (lf 8523849851)) (node (node (lf 112710479126669) (lf 15772319828) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 51132995510293) (lf 3309863)) (node (lf 5838675991) (lf 106115288604825) (lf 69825498701911) (lf 3490135)) (node (lf 10551960982613844508686) (lf 140200686117051) (lf 15503769766) (lf 123154966773776))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929636) (lf 15906513101) (lf 1720444884832075838)) (node (node (lf 7674638256168252850316) (lf 139653010145376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605737) (lf 122060220711062) (lf 3375413)) (node (lf 10330320810210796666888) (lf 35738222026805) (lf 140202699612375) (lf 3539301)) (node (lf 35736342732817) (lf 869299194305118368) (lf 16980484325) (lf 123155503644696))) (node (node (node (lf 10134560903) (lf 123158187999296) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 7449731087) (lf 3350935)) (node (node (lf 29139004497941) (lf 16913465468) (lf 29139004497941) (lf 29139004497941)) (lf 12953460905) (lf 68725718605909) (lf 3408193)) (node (lf 1269787) (lf 95509714830349899919622172) (lf 123709890896033) (lf 3309935)) (node (lf 123708011454609) (lf 14295867589) (lf 17114718415) (lf 123155772080156))) (node (node (node (lf 11342520455) (lf 15435874371) (lf 11342520455) (lf 11342520455)) (lf 7315365933) (lf 1712333) (lf 3375385)) (node (lf 86321931657349) (lf 1387137825643986964) (lf 121510733455517) (lf 3293515)) (node (lf 85837127663781805736280084) (lf 9298010295745849426076) (lf 13134568226422340206628) (lf 3506557)) (node (lf 55528088969221) (lf 127008023109831) (lf 1007667) (lf 14228414548)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196615) (lf 1053962173398220994) (lf 8523833403)) (node (node (lf 1140973575) (lf 123159664394326) (lf 1140973575) (lf 1140973575)) (lf 12819243183) (lf 12544200348022960848916) (lf 3457321)) (node (lf 712727) (lf 864792845361676440) (lf 69825364451415) (lf 3277149)) (node (lf 2214830097) (lf 1581121) (lf 197919140266024) (lf 138548129792016))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 101716705222823) (lf 13758931085) (lf 140203773386943)) (node (node (lf 3422740499) (lf 138553766936676) (lf 3422740499) (lf 3422740499)) (lf 11215841098488869093392) (lf 1794139) (lf 3506485)) (node (lf 1261025489527668744) (lf 68723570860061) (lf 1144036915530088654) (lf 3457383)) (node (lf 53328528744465) (lf 1597507) (lf 16980484269) (lf 15771828248))) (node (node (node (lf 11208417415) (lf 15772155968) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 16040714439) (lf 3547567)) (node (lf 46732801155093) (lf 434227) (lf 53332555767837) (lf 3522881)) (node (lf 6107127827) (lf 139101174472891) (lf 1013431976714698912) (lf 3391859)) (node (lf 1008911880453030032) (lf 15369543813) (lf 140203773452463) (lf 138548935098396))) (node (node (node (lf 11342520453) (lf 1597547) (lf 11342520453) (lf 11342520453)) (lf 15906250925) (lf 1843409) (lf 3490073)) (node (lf 117108257235077) (lf 4228276263) (lf 123709890928797) (lf 3244369)) (node (lf 103914654638221) (lf 4362592303) (lf 57731273482279) (lf 3408255)) (node (lf 125905692598437) (lf 13356277897) (lf 1666398938913718322) (lf 15033720928)))) (node (node (node (node (lf 2483101701) (lf 125355600674856) (lf 2483101701) (lf 2483101701)) (lf 1035923583015338118) (lf 7315529805) (lf 1711436586065690716)) (node (node (lf 113261375774854) (lf 16644751446) (lf 113261375774854) (lf 113261375774854)) (lf 16040452263) (lf 1761367) (lf 3244331)) (node (lf 83573018345606) (lf 1531963) (lf 6376054863) (lf 3440993)) (node (lf 4362346521) (lf 1441187619047604256) (lf 1007723) (lf 10939990040))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 828759099802173604) (lf 8707854109071898083468) (lf 140203706269886)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 104576584825608357357961242) (lf 3424567)) (node (lf 88520954912905) (lf 35738221912093) (lf 12986944728738600452128) (lf 3228009)) (node (lf 106113677893785) (lf 811075) (lf 69826438291535) (lf 10940022812))) (node (node (node (lf 22541666164743) (lf 14227767363) (lf 22541666164743) (lf 22541666164743)) (lf 1053944579064430754) (lf 53331750412305) (lf 3211529)) (node (lf 46732801122309) (lf 417811) (lf 51132995575837) (lf 3293509)) (node (lf 120409073885339) (lf 106115557138589) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 811043) (lf 56630151012359) (lf 15973843152) (lf 12080021539))) (node (node (node (lf 11342651529) (lf 16913031292) (lf 11342651529) (lf 11342651529)) (lf 15906349229) (lf 5839167571) (lf 3440925)) (node (lf 7822230220957683957892) (lf 170428463366166) (lf 121510330736797) (lf 3424597)) (node (lf 8117414157133615939724) (lf 69823350956079) (lf 13208364209916567371846) (lf 85771570872336)) (node (lf 8412490009117514285188) (lf 13289160840) (lf 2039989) (lf 15436374118))))) (node (node (node (node (node (lf 1335429) (lf 16912449571) (lf 1335429) (lf 1335429)) (lf 2751782919) (lf 1695949) (lf 1876149)) (node (node (lf 9887797121271134789636) (lf 125358553464916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288719375) (lf 6107586579) (lf 3490079)) (node (lf 5838675991) (lf 101716973658265) (lf 69825498701915) (lf 3408215)) (node (lf 6375563287) (lf 516143) (lf 15973802182) (lf 13087408144))) (node (node (node (lf 9463472261) (lf 138549740404776) (lf 9463472261) (lf 9463472261)) (lf 57727649128487) (lf 7315496973) (lf 139104060407996)) (node (node (lf 6493974569610265067656) (lf 15033262176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622121) (lf 12617996332616565440534) (lf 3178801)) (node (lf 18143619768341) (lf 12819325083) (lf 123710025162959) (lf 3375461)) (node (lf 18143888220177) (lf 106115557171377) (lf 68726792429613) (lf 13087473688))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 6375989319) (lf 3252619)) (node (node (lf 46730922074131) (lf 16913358972) (lf 46730922074131) (lf 46730922074131)) (lf 12953460909) (lf 1810525) (lf 3277117)) (node (lf 828746454143238280) (lf 68723570810909) (lf 123710025212113) (lf 3342701)) (node (lf 106113677861009) (lf 55531042021381) (lf 17114718439) (lf 13087506460))) (node (node (node (lf 9740061023700435124228) (lf 15033983072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315267629) (lf 1712335) (lf 3457297)) (node (lf 117108257235091) (lf 11363464594523139899412) (lf 123709890978005) (lf 3195211)) (node (lf 1286173) (lf 103915996946589) (lf 57731139018789) (lf 3391869)) (node (lf 55528357437477) (lf 15503909063) (lf 15839396016) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 98967321215016) (lf 1597575) (lf 1597575)) (lf 6912598055) (lf 1794255) (lf 8389615707)) (node (node (lf 95118293049477) (lf 16644735060) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 1531274456545771588) (lf 3375401)) (node (lf 188435) (lf 136902151184553) (lf 6510338135) (lf 3539287)) (node (lf 10551960982613844475918) (lf 140200686117039) (lf 130857387475110) (lf 125353990062096))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 10920940888539839889416) (lf 14027432077) (lf 1720444884831944766)) (node (node (lf 7674638256168252850312) (lf 126459138850916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941055115281) (lf 14899929238) (lf 3391797)) (node (lf 1261025489527685140) (lf 35738222026781) (lf 140202699579599) (lf 3359079)) (node (lf 53328528777233) (lf 869299194305052832) (lf 15906676941) (lf 125354526933016))) (node (node (node (lf 11208302727) (lf 125357211287616) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 14027448519) (lf 3416479)) (node (node (lf 46731190542357) (lf 17047683198) (lf 46731190542357) (lf 46731190542357)) (lf 11879653521) (lf 68725718605853) (lf 3440961)) (node (lf 1946378259) (lf 95509714816837451367415836) (lf 123709958095056) (lf 3342703)) (node (lf 864779649611399312) (lf 15369609413) (lf 17114718383) (lf 125354795368476))) (node (node (node (lf 9731907717) (lf 15436636262) (lf 9731907717) (lf 9731907717)) (lf 7315234829) (lf 15101206733) (lf 3408153)) (node (lf 99516339658901) (lf 11363464594523139899412) (lf 139103053766813) (lf 3342667)) (node (lf 85837127663781805736230924) (lf 1564735) (lf 13134550210374361710628) (lf 3539325)) (node (lf 55528894341157) (lf 118211393151111) (lf 811091) (lf 14362001443)))) (node (node (node (node (lf 1089541) (lf 116559507521576) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 1679437) (lf 8255135803)) (node (node (lf 3154255887) (lf 125358687682646) (lf 3154255887) (lf 3154255887)) (lf 11879702671) (lf 1531274456545656852) (lf 3522857)) (node (lf 5838659591) (lf 1116998273120764072) (lf 6376087639) (lf 3318163)) (node (lf 4362346525) (lf 11806208975238779502624) (lf 893035) (lf 139647641436176))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 101716168335497) (lf 15906611405) (lf 17114710238)) (node (node (lf 5570224147) (lf 139653278580836) (lf 5570224147) (lf 5570224147)) (lf 11215908654132681342992) (lf 6376104027) (lf 3522869)) (node (lf 84122774184073) (lf 35738221977645) (lf 1843297) (lf 3506535)) (node (lf 53330676293657) (lf 565315) (lf 15906480301) (lf 16644243480))) (node (node (node (lf 13355901063) (lf 16644571200) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 16040845519) (lf 3383707)) (node (lf 29139004465157) (lf 3959857203) (lf 68725987057741) (lf 3547567)) (node (lf 10404369013426366930962) (lf 103916399665309) (lf 123709957996704) (lf 3424627)) (node (lf 303139) (lf 8412670172895966150788) (lf 9372022478413690945710) (lf 139648446742556))) (node (node (node (lf 92919001391241) (lf 2031683) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 15101206673) (lf 3522841)) (node (lf 117110136316053) (lf 170428463464486) (lf 139103322218701) (lf 3342673)) (node (lf 6936696433977169445004) (lf 532543) (lf 61029942616135) (lf 3441023)) (node (lf 99517145063557) (lf 13960265924) (lf 2072825) (lf 15301640227)))) (node (node (node (node (lf 4630585349) (lf 126455112319016) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 5436448781) (lf 1711436586065690684)) (node (node (lf 26939175854089) (lf 138552827412566) (lf 26939175854089) (lf 26939175854089)) (lf 12819226767) (lf 1540282755446358086) (lf 3260715)) (node (lf 117657945956498) (lf 4228358203) (lf 8523604055) (lf 3490145)) (node (lf 6509830169) (lf 1441187618913386528) (lf 1941739) (lf 92369177608216))) (node (node (node (lf 1543626759) (lf 16644472884) (lf 1543626759) (lf 1543626759)) (lf 792726454291169416) (lf 5436465223) (lf 3162371)) (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 14967087323) (lf 3473719)) (node (lf 101715094446217) (lf 68723839311917) (lf 1585320401457348640) (lf 3309929)) (node (lf 123705863938201) (lf 1614019) (lf 69826438291503) (lf 92369446043676))) (node (node (node (lf 13745036271621) (lf 14228676692) (lf 13745036271621) (lf 13745036271621)) (lf 1417261) (lf 53331750395921) (lf 3227913)) (node (lf 83417800140907063963435012) (lf 1482805) (lf 68725718556701) (lf 3342661)) (node (lf 102265051635858) (lf 139101174472885) (lf 1876069) (lf 3449251)) (node (lf 1351843) (lf 56630687883271) (lf 15973843120) (lf 12080930868))) (node (node (node (lf 15944059559941) (lf 17046683715) (lf 15944059559941) (lf 15944059559941)) (lf 15906218125) (lf 6107603027) (lf 3490077)) (node (lf 1237015) (lf 1396149972701069334) (lf 139103053652125) (lf 3473749)) (node (lf 8117414155484147122316) (lf 8523358271) (lf 13208364209916567371814) (lf 10939924496)) (node (lf 8412526040113556504708) (lf 13960265864) (lf 2072805) (lf 1335403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x234e0cb83770735 0x1c76338875f0e39 0x235607c81f705e5 0xe2c46bc60d0c5d) (w 0x236e23e84a091b3 0x237630e85eb091d 0x237e1c6838f04b9 0x1ca2470c5eb0c5d)) (q (w 0x1c1425248e38ed2 0x1292472c66d0cae 0x35417548e78a1e 0x14bc25548e985aa) (w 0x23b63b9870491d7 0x19b4477c7730d71 0xb5409782f911e3 0x236247ac0d511e7))) (q (q (w 0x1da43b348f78a26 0x187447dc71b11f3 0x169426b88fd8a7e 0x10d4218817e91ff) (w 0x240e086812e9203 0x5e40c0832502c9 0x241e476866c920b 0x242631785ed05f1)) (q (w 0x194432987770d82 0x1282485c7090e1a 0xb5417c490d8be6 0x1242488c115121f) (w 0x1dcc3b8491388fa 0x128a48bc765122b 0x246e23e8919822a 0x45428f890b0941)))) (q (q (q (w 0xf94256491d88fa 0x334175491f8a4e 0x239e08388e69243 0x2042491c29b0439) (w 0x2332492c8570626 0x24a62fe89278c06 0x1be22bec55b0af9 0x24b6382892b8ee6)) (q (w 0x5bc358875f0cf9 0x1da436642e785ce 0x24c61888924925f 0x1b9a499c30f0c15) (w 0xc3441249358ec6 0x153a492c9251262 0x1dcc38c493188ea 0x150c49cc771126f))) (q (q (w 0x24f649684929277 0x1d4e32b87530be9 0xc1e183830b1049 0x182a49fc75f0d61) (w 0x1d4438549418612 0x23bc35649438e6a 0x251e2e38638928b 0x1c6c4a4c7690df5)) (q (w 0x24de49b87049297 0x195c356494d893e 0x1c7e390871e929f 0x24bc35749518da6) (w 0x15024aac39712a7 0xf9c25849578e36 0x1e8c18787b692b3 0x1bf24adc9250f3e))))) (q (q (q (q (w 0xc4c41f495d8ebe 0x12b2183c307101e 0xde4317495f87d2 0x258e3b986ca92c3) (w 0x1b2a4b2c47507fd 0x24fc178496791de 0x1efa4b4c3970d9e 0x9724b5c7d30626)) (q (w 0xf3424d496d8582 0x25c635c82f692df 0xbb24b9c4750ab1 0x17dc420497585aa) (w 0x223a4bcc5fd12ef 0x19fa07bc83f01ee 0x1804447467f8ca6 0x1bb24bec5f712f7))) (q (q (w 0x92c20286a10e2e 0x180c2fb883e92ff 0x260e1f480149303 0x1a8e125864d0d45) (w 0x12c24c2c8e10929 0x238424f498787d2 0x262e2f8856e9313 0x23624c6c36f0739)) (q (w 0xffa4c7c5411272 0x1aba4c8c3fd0852 0x21e400a49938ed2 0x16cc3134879900a) (w 0x1c8435a499589fe 0xbb44ccc701132f 0x1d4437f499b8926 0x15bc249899d8e56)))) (q (q (q (w 0x258e4b18770933f 0x1c8438049a1873a 0x20d40e5882a9347 0x260e1e08982934b) (w 0x21324d3c2cd0489 0x9024d4c1bf037a 0x257a4d5c1df03c2 0x1dcc397495f8a46)) (q (w 0x18ba4d7c727135b 0x13dc2a749b18c26 0x26d62f984929367 0x90a350c6a10495) (w 0x11542eb49b78432 0x26ee21985dc9373 0x114c25f84310829 0x13124dec5570ab2))) (q (q (w 0x7cc122415b82b6 0x238425049bf8582 0xbe432786ba9383 0x3bc0a549c38d5e) (w 0xb3412149c5837a 0x6f41b283b2938f 0x272e4b3839a9393 0x1ae417d49cd85f6)) (q (w 0x24fc3b549cf8cae 0x18824e8c621127f 0x13f44b749d389b2 0x275e03c814293ab) (w 0x27661528191073d 0x188417b88ef0ec9 0xbda4edc60d06f2 0x1b2c1cd49dd86f2)))))) (q (q (q (q (q (w 0xde44e582f693bf 0x24be497876693c3 0x1da434849e38736 0x3b40a549e58d5e) (w 0x129c32a870e93cf 0x19543b749e98d86 0x11b420049eb8c42 0x14fa4f7c3cd13db)) (q (w 0x24d43a449f1834a 0x26223a4c5c3080a 0x194432987770e1a 0x143417b86bd0d82) (w 0x1d7c384493586f2 0x127c4f9c7771313 0x24d42f685f312c2 0xdfc1ce49358a1a))) (q (q (w 0x1d7c35e49f5834a 0x18bc17b86bd8eee 0x27e63ae864493ef 0x1a4a4fdc0010d3a) (w 0xdfc46b46938ebe 0x44fc86e893fb 0x1d9c31049f9880a 0x23ec31049ff8c9e)) (q (w 0x280e16a82e89403 0x1ba2502c7670c3d 0x143424f4a078eba 0x282e16a82f69413) (w 0xda61ac836904b9 0x18ba506c1eb0add 0x144c2a18a0f9272 0x19343254a1186fe)))) (q (q (q (w 0x123c2f7856a8c97 0x193632786fb0e52 0x1d9432b877111ed 0x284e0f0821a8e53) (w 0x1c843864a1580b2 0x127c50cc6c1142f 0x28760f5822c9437 0x124250fc3791415)) (q (w 0xbda510c4d501b6 0x288e10082d50716 0x288a512c5a30bb9 0x127c38686530d82) (w 0x1ea423e83d90a1a 0x17f43d04a238bf6 0xf9c3d54a239446 0x18343104a239446))) (q (q (w 0x144c1c589f6944f 0x288c3dd4a298c1a 0x23ee47d85449447 0x277a512c45b1449) (w 0x256c32b833b034a 0x86c17b821f0d72 0x1e841b7829b0c16 0x8040f085fd0c72)) (q (w 0x1d9431049df80b2 0x1e8416a89de9457 0x277e2c28a230bfa 0x254629f89510735) (w 0x277e2fb89df0f71 0xbf24a6c94d0a7d 0x127c38686530d82 0xf64419847d021a))))) (q (q (q (q (w 0x17f41f3836f0a06 0xdbc5054a238402 0x28b637c86570d72 0x23a419d89331095) (w 0xbdc35c86570d5a 0x28b424885f308fa 0xf9c06a836f09a6 0x78414d821b1446)) (q (w 0xeba35cc0590402 0x127a511c1910656 0x1ae431c4a2d88fa 0x188235cc9df0b0a) (w 0x254c1cd4a2f93c6 0x18da519c2eb1463 0x14fa35cc5850d72 0x9d42ee4a019402))) (q (q (w 0xcec4e64a358bca 0x20c4424810505aa 0x86c184830f0bf6 0x182c31c836f0536) (w 0x16410081e1033e 0x28de50c84a4939b 0x28d62ee8a350b71 0x28e614982350435)) (q (w 0x277c2c286b91399 0x2736497861e8d73 0xb540db833b13c1 0xc2418788331096) (w 0x28ee10081e10436 0x281251eca1905f5 0x30c0bf4a058c9e 0x19de32a8676947f)))) (q (q (q (w 0x804520c2d51451 0x17ec41888931487 0x28ea522c6b90bfa 0xc3c415893507ce) (w 0x16410083d90c16 0x1f0249ac5fd042e 0x24d44214a3b819e 0x25743b549358bfa)) (q (w 0x29262f58490948f 0x1dac3808a4b8c42 0x1ac435a86510ca6 0x216c19d88e90d63) (w 0x191c3228000949b 0x191e32b89708c8b 0x35452189331499 0x22da49ac4d3126a))) (q (q (w 0x290e0f589718bf2 0x134c19d86b105e2 0x194437e8490949b 0x1884175876b0be6) (w 0x18c3cb4a4f8d62 0x177c15282d10456 0x1a443b5861d0b46 0x1bec37e864f0ca2)) (q (w 0x293c2f982e10922 0xf9c45042e181aa 0x194c380849108fa 0xb8452182ed0d6a) (w 0x290c17642e181aa 0x124438086530d6a 0x216c17085eb0bda 0x16141008829149a))))))) (q (q (q (q (q (q (w 0x35435c893509a6 0x2822170ca4513be 0x194623e8491125a 0x194e14d82930755) (w 0xb8237ec5f30921 0x16e2170c2011482 0x1c062ef85e5085a 0x4a42b28569045d)) (q (w 0x1d94247853f0c3a 0x195c34786f90e32 0x14343288a090e0a 0xf9c306883308fa) (w 0x17e44078843106e 0x134c10083d90bfa 0x290603181328253 0x291449a82e10251))) (q (q (w 0x293a094c9df0d72 0x1d3a170c0d50676 0x108c30e46b98d46 0x1a5e32a8696926b) (w 0x25d2361c6550d85 0x195435b497581aa 0x1ade4fd824a8cab 0x17b4358c6b105d5)) (q (w 0xb8419d80d513f7 0x1a7634e824a85c3 0x15aa521c5f105ed 0x1ba42024a458bd2) (w 0x29361a8825c8dd3 0xd5e1b3835704b9 0x123c1b3c5eb0c41 0x1bee32786fb0ece)))) (q (q (q (w 0x19ba528c24f0721 0xbb2529c6af0ed2 0xe2c47a4a5581aa 0x35451d4a57820a) (w 0x29662f689609477 0x60252dc19f14ad 0x41417e4a5d8112 0x2986478813494bf)) (q (w 0x4ca531c5ed0c5d 0x25243374a6591e2 0x190431f800094cf 0x19061c58a5e8c7f) (w 0x17e44bc81eb1169 0x29ae47686ac94d3 0x19cc34ac7510d29 0x240c48384a294db))) (q (q (w 0x239a537c47d021a 0x28f42514a7187b2 0x29d608682d514e7 0x195c336819f1205) (w 0x25e453880d50e0a 0x195e1f389df113e 0x12444efca67025d 0x29de533849094e3)) (q (w 0x195a53cc1090265 0x1d7c33846578252 0xbf253dc6cf0ce3 0x78451c4a7d86ee) (w 0x195e2fb86569473 0xbf253fc47d1411 0x294c1764a8186de 0xb5417d4a83826a))))) (q (q (q (q (w 0x2a1e2f984a2950b 0x28ba4f5c9eb0da9 0x2242544c60d06f2 0x4a632b85f70252) (w 0x282a32bc105139d 0x17b431049cf9396 0x1abc3b38a8b85d6 0x265c175464f8c9e)) (q (w 0x17ec09447678cea 0x1db435a8a8a8253 0x2a2e3b9868e932f 0x1c02546c3130c15) (w 0x28e4547c21b049a 0x1640f0860b0626 0x17e446381290b0a 0x36c3584a918bee))) (q (q (w 0xddc50546b1868e 0x2a5651882e89527 0x2a5e1a381991401 0x17d42e181dd0d71) (w 0xccc1718443051e 0x18ac46b859704da 0x1d6430e86210a76 0x1c843b287190eee)) (q (w 0x1c2438687730ebe 0x11f453f86510e0a 0xb8e28684d30c1a 0x52a1b5c32506d5) (w 0x1946189853b80fa 0x1f0a384c2b3073d 0x1c1c2514a7f868e 0x2a6e50c84a29533)))) (q (q (q (w 0xd6c5264a9d85fe 0x2a7e546821a949b 0x4a6094805903c2 0xa4c30c85f90e01) (w 0x1614094824d04ae 0x17e454741299522 0x182c1898a390bee 0x2a7a547c1e11196)) (q (w 0x78454786390536 0xa6c31c4a8f80b2 0x86e02c81e10436 0xbf2548c94505d5) (w 0x1c0254fc39d12ce 0x17dc2fc824f04b6 0x85c18786390722 0x1642c28a390436))) (q (q (w 0x29d4421421b8c16 0x17ec44985fd08fa 0x29d61ec83e71142 0x1abc3b486bb1525) (w 0x80453a87ba8d5f 0x86e2c28a8f0436 0x16161a081a9073d 0x2582358c4df0d61)) (q (w 0x17c42b64a758a3e 0x179421685de951f 0x29965328a5e885b 0xec41d682bd1499) (w 0xecc16288de9543 0xafc1d842c5875a 0x2a9626f84909547 0x54e0a8815312fd)))))) (q (q (q (q (q (w 0x12aa553c47507f1 0x9c41794aa98a46 0x14a431d4aab8766 0x2abe28f88ce955b) (w 0x2ac646d892d0921 0x137c3b986f90921 0x11f446d8a3b0e0a 0x1c163e085fb1062)) (q (w 0xd4e1a9836104b9 0x4b2559c2c70765 0x7141d9412d94ee 0x16f42df897e94ef) (w 0x2ade2f78580956b 0x236255cc4750801 0x1cdc2c04abb8a3e 0x2a7438685f10e42))) (q (q (w 0xd6c559470d8946 0x2ace2358558953b 0x26742b54abd89ee 0x253e4a78770933b) (w 0x1cd23b8c92b0ee1 0x11a42ab47358ea2 0x11a429385569257 0x148c2758552957f)) (q (w 0x1cbe545872e9583 0x54a545c07313cd 0x25c35b4ac3812e 0x63c0a8814f012a) (w 0x123a562c1950316 0x147c4684ac78df2 0x266424a4ac9913e 0x1cae3a8872a9597)))) (q (q (q (w 0x236a55bcab70945 0xac17949f393e6 0x27cc55d40298052 0x16324f9c1150a3e) (w 0x237c5514abb80a2 0x2b362e386369547 0x1792567c2990c71 0x10ec0494ad188ea)) (q (w 0x192e325800095a7 0x5b40b7808102a5 0x25c0a98349032a 0x1a140c7818b0132) (w 0x18e20a9c1950cfa 0x156c2bf467d8b76 0x2b5629484ae8d0b 0x2c236ac6d70da9))) (q (q (w 0x2c08f4ad788f6 0x1d7c399411f8242 0x1cce28185528243 0x2b661b1835504b9) (w 0xdb256dc0db1549 0x2ac21b6c24d04aa 0x1b5c3444ab188fa 0x2b761f589648d13)) (q (w 0x18ea53ac60d14e9 0x17b417c8adf86de 0x101450386da95c3 0xdfc4d04a078796) (w 0x9e40fe49a194ea 0x175a13cc1df005e 0xf041f945d78b42 0xf5e1df83d687e7))))) (q (q (q (q (w 0x16e210ec1e10439 0x77c0fe45b98b3e 0x7ee0ef81fa83fb 0x248a0ffc1df03fd) (w 0x16844dc492383c2 0x29a62fb8a689373 0x16a22d5c5970b55 0x76410945a98b2e)) (q (w 0xf2e1db83ca8427 0xf8a1f0c3b907c1 0x16642e243e38772 0xf261db83c88b8b) (w 0x15722e1c5990b85 0xc0c4e2455d8b36 0x26de03689b6938b 0x29f24dfc301137d))) (q (q (w 0xefc4de4ae3822a 0x2a5e26c8a96937b 0x1c1255ac5991569 0x192400047058bfa) (w 0x632180008c93 0x2e2024c6590091 0x1a6412540b98cd2 0x196634d824a8c87)) (q (w 0xa42125c69f0495 0x1b9420242918d4a 0x1a6637384048cd3 0x101234dc6eb0809) (w 0x1bbc202469f8dda 0x12f638884bc880b 0x17d22aec7250ab9 0x1d5c2fa46a58eaa)))) (q (q (q (w 0x1b9e3ad85f48dcb 0x1a0a2fac7590be9 0x1dcc05c46838ee6 0x1a963b486a48173) (w 0xa42333c7510ccd 0x1d7c37242918ea2 0x19d639086748dcb 0x122343c7210d0d)) (q (w 0x1c8425e40498e42 0x1a0636b8680897b 0x19a2321c7610c85 0x1d8c00046698ec2) (w 0x19663b186588003 0x157234cc7630d31 0x1d7432f455d8ec6 0x1b5e3ae86da8cbf))) (q (q (w 0x1cf236dc75d0dc5 0x1d2c12546e38eba 0x1a6e3a5869a8497 0x19e2331c7170cc5) (w 0x1c5c36e46798e2e 0x192638b86488dbb 0x19ea34fc7170d3d 0x1b24332467b8d92)) (q (w 0xefe1df80148ccb 0x52364c8750029 0xf0400a43b5876a 0x102620480148783) (w 0x52209c4130029 0x21ac00a46eb902a 0x1bbe42f80148ddb 0x52388c8470029)))))))) (q (q (q (q (q (q (q (w 0x220400a471790fa 0x1c9643180148e43 0x5239ec86f0029 0x219c00a474b8f4e) (w 0x1d5641780148ea3 0x523abc7870029 0x4c20a40158f8e 0x1d663f484148027)) (q (w 0x1052004c0090829 0x20043ac400f801e 0x1b263ff86c8882b 0x15721dac7e70769) (w 0x1f6c375455d83ba 0x1bb63fc86ec8dd7 0x1c42377c7ed0ddd 0x202438b47118fc6))) (q (q (w 0x1c8640687208e2f 0x1cf2392c7f10e49 0x1e743a5473d8ffa 0x1d463fa87508e97) (w 0x1d5a3aac7df0ea9 0x1ef400a47578efe 0x1d660d28a10802b 0xe5a382c70512f1)) (q (w 0x1d6e1bb891112ce 0x1d760f5898b05d1 0x1f523afc06b15b9 0x1d723b0c3390676) (w 0x21e23aec99311c6 0x230c004800f0026 0x11d41ea84008ec7 0xddc08a82f88ed3)))) (q (q (q (w 0x1dfe36182f88ee7 0x14ac00747878ef6 0x9c40ff47a78a4a 0x1ef610c89b70482) (w 0x25fa3e3c38b1221 0x15bc2cb82670846 0xa841c847e78ada 0x1a7a3f4c6370c76)) (q (w 0x1f023ffc51d0a2e 0x153a400c33b0682 0x53c05c481588d2 0x2b0c0c740b985b2) (w 0x2660c780990316 0x24423adc3390eb5 0xddc417c2d51522 0x217e48588da908f))) (q (q (w 0xec2431c10505f1 0xa7c0534867871e 0x1b641e440a7852a 0xbcc13c81808db3) (w 0x120423f89f884f3 0x21be533849690d7 0xc7c4bf4875826a 0xe7423f81e70516)) (q (w 0x12441198231073e 0x19c44a486950d9e 0x21f609a866f0ce6 0x17bc17981e30add) (w 0x238c24b848f0186 0x26d417548819292 0x293a4c5c9931292 0x82c35b49b593f6))))) (q (q (q (q (w 0x4043224205840a 0x26c628389b08417 0x14fa4dbc2090d09 0xb6c35b45098a12) (w 0x404063812e93f7 0x293e49c853e9423 0x2b0e26485071362 0x40456ec2dd05f1)) (q (w 0x1324283853e8203 0x1426264850895cb 0x252448a88e10921 0x2b9e29f871b0e32) (w 0x115c574c52d0ec5 0xbe2575c6390c76 0x23bc2488aed8be6 0x4bc337866d1292))) (q (q (w 0x92c3634aef820a 0x10d4049434f869e 0x2bce104858095e3 0x1c4257ac3e511d5) (w 0x2bde004800f0026 0x1c8257cc20705f5 0x2bee4658009001e 0x1be044806f0161)) (q (w 0x29e257ec3850c5d 0x4241054a7980ba 0x82e344818a8213 0x24544844aff8ef6) (w 0x242639187190d86 0x2312580c4d30a89 0x2c0e2cb859d0c3e 0x18721a5c6c50695)))) (q (q (q (w 0x184431046c58b3a 0x18b219ac335160b 0x123a583c2850512 0x16aa584c3bb076e) (w 0x2c2e2cb86690e86 0xadc586c6430d4d 0x118c33486f0856f 0x2c461c182f6961f)) (q (w 0x16aa589c3e70955 0xb6c58845ab84ce 0xf2432586de9623 0xbf236fc3b70046) (w 0x1b1258ac2850506 0x98c31246c58b2e 0x16941e2864c962f 0x2c661988b048c9b))) (q (q (w 0x169420c8a450c39 0x2c6e0cf853e948b 0x1a1258ec0450b01 0x4d2144c2890506) (w 0x21aa58fc06101a6 0x2c242488497078a 0x2c760218b1c9643 0x16aa355c6450d55)) (q (w 0x171c2f24b23883a 0x2c9e1f38586964b 0xdc1df4b298b8e 0xcc41b9839a9657) (w 0x2cb6010822e86e7 0x2de06380b70921 0x24009800f0dd9 0x2c5e1338b16965f)))))) (q (q (q (q (q (w 0x2cc60f680610465 0xe72599c37b0739 0x19d40974b3586ee 0x29b65368232966f) (w 0x171c2c74b39826a 0x2cf6082812e9677 0x4ba595c1df1655 0x215457b41898312)) (q (w 0x31c32286f495ef 0x1740318b2108c6 0x15a430e46f59612 0x21ac374848f0976) (w 0x8c405b80430c8a 0x1b1437a81330466 0x2de2208b09163e 0x21423186650ded))) (q (q (w 0x41417d441f883e 0x19962e686368977 0x237237bc0130781 0x27e220cc419083a) (w 0x2c7c2848a791422 0x27e622d83fe883b 0x2c7c53c8a110d6d 0xa9c36a867706e6)) (q (w 0x11044bf4b3f855a 0x14fc2848b190832 0x1c0c391876f0a8a 0x134c15682a7167e) (w 0x18742d185e68833 0x14fc38e8132967f 0x12ac258850301fe 0xa9c15686a08e3b)))) (q (q (q (w 0x2400787249683 0x18ba392c89b0026 0x223a44dc6cb122a 0x230440186090832) (w 0x24bc1b9441990ee 0xdec1b9c97f1632 0x1b3c1cf839d067e 0x19621bdc41d0ce2)) (q (w 0x2574379876b1632 0x18403186f508c6 0x134c304888e883b 0x1bce20c885688c7) (w 0x1a844478a110c91 0x2c641ba833f0c12 0xe741cf8a791662 0x1b5433b869711f2))) (q (q (w 0x230440187230e36 0x80c25d46f590ee 0x17b430785a706e6 0x23e452286210c4a) (w 0x1b2c36688ef11c6 0x2cd21b9c441073e 0x11041bd864d0d9a 0x29b453c437b8a8a)) (q (w 0x34c179864503c6 0x107443e80c3018e 0x1a4c05b441d8d3a 0x1b3c4a488f90ce2) (w 0x10741ba839d0d9a 0x1824447837b0806 0xdcc1958331067e 0x200c37a85450882))))) (q (q (q (q (w 0x1bcc23188771182 0x87c18d88571166 0x106437a40b7824a 0x22cc05b84630a7e) (w 0x171c2c340b790ae 0xf9c114871c8637 0x2892114c5911176 0x18b430e85450b76)) (q (w 0x1b4c48a88f90e3e 0xdce30686cb0d9a 0xde41b982290739 0x22ec2318b29119e) (w 0x22cc44e80b70b22 0xf341fc40b790ae 0x14b4026876308da 0xfa457a84ab0962))) (q (q (w 0xdce36a839a8453 0xe6a1bdc89b0735 0x4d2201c6710d9e 0x258c318441994f6) (w 0xdfc573441d873a 0x13fc27787628de7 0x1bd61bf841c89ff 0x63a05bc0b71251)) (q (w 0x296417c471d8d0e 0x18ea3b5c8ef122a 0x237c31c487d91be 0x16ec31b489b858e) (w 0x257635f8735136e 0x140c0828adf05fa 0x233c59488bb0412 0x2ca445d8591113a)))) (q (q (q (w 0x22cc289889d119e 0x26dc2248580944b 0x1126104855b0b22 0xb6c16e83870d6d) (w 0x291608284bb05fa 0x200c030805d12ba 0x164412f88771182 0x2014461887d0412)) (q (w 0x1b0c56f82fc92bb 0xdbc5324a59820a 0x1ce44db85bb0c7a 0x1644082895d14b2) (w 0x257659488bb0412 0x15b252cc5c70859 0x29140f3822d04ce 0x1cc4361869711c6))) (q (q (w 0x12f42fa4a458e72 0x121c30784cb02aa 0x434c88cd05ba 0xf842f186e10b66) (w 0x26dc2c084490b76 0x21dc4608803148a 0x1644104855b082e 0xb4452c88bb02ab)) (q (w 0x18402e80630f26 0x226c52c43e188da 0xf7402444bd8b8e 0xa940f681550136) (w 0x1cdc34b8231045e 0x82408284490e72 0x17140f386b88093 0x26dc11782db070e))))))) (q (q (q (q (q (q (w 0x26b434a84bb05fa 0x414336867311de 0x4cc2c880490412 0x11b41f084bd1176) (w 0x14b42978763020a 0x200c40288cf12ba 0x227445988c31182 0x1a82024ca25016e)) (q (w 0x19242d383830712 0x14fa04dc61d0c5e 0x2c7c04d40b788c6 0x23e448a8a791422) (w 0x1c8c38d87190cee 0x200c3068463016e 0x14f204dc8771182 0x26c49440b788b6))) (q (q (w 0x28944598609111e 0xf9c1ff40498092 0x1d8a0aac8bb0137 0x23da0f3c46708da) (w 0xf7632082318d7a 0x289a024c19f0091 0x293c46b43e193c6 0x132e220853e88c7)) (q (w 0xe7234cc51311a1 0x2c7c32244198832 0x12c235cca791422 0x1b0c39c46e1823a) (w 0x13641a08a2e8e6f 0x27364e6839a92bb 0x141e28885070d3d 0x2bea4f1c6470d1d)))) (q (q (q (w 0x18c2512c8cb0026 0x19d40954a2f8ef6 0x293e338812a948b 0x97252cc0cf15dd) (w 0x19b2536c2c7057e 0xcac37d46578cae 0xd7417948819102 0x29ee16883b294f3)) (q (w 0x1bde1f283e90ded 0x2b7e36588ef05f1 0xe7a1e8c3d10801 0xf5c1fe492f925e) (w 0xde43b54afb9322 0x161c14e8a128ed7 0x24242a14a138b1a 0xb41fb4b1f81fe))) (q (q (w 0x8241ee402d87fe 0x2d0e1eb83f69663 0x12425a2c209153d 0x8b24a5c53f1296) (w 0x1c7c29f4b478412 0x2d2e02683f89693 0x2d362c0873705f9 0x18aa024c5fd0091)) (q (w 0x28d249cc53f1272 0x173c31c4b4f8b9a 0x1bd628986f496a3 0x2cca5a9c3d907fd) (w 0x15942474b338556 0x2d56144839c8acb 0xbe25abcb0910b9 0x2d6e0828b5986ee))))) (q (q (q (q (w 0x16a41e586dd0e89 0x16941e288dc8797 0x151246ec8f91292 0xddc0c744cb8996) (w 0x2c3415a4b5d820a 0xdd410782f6961b 0x42410882fa96bf 0x2d86350869d0c92)) (q (w 0x16c10082a50485 0x2d9629684aa96c7 0x125a53ec10514f9 0x16225b3c3c701a6) (w 0x86e31485870436 0x5925b4c33b0c3d 0x117c2a04b6b817e 0x2dbe352877496db))) (q (q (w 0x52a5b8c45307e5 0x2aaa5b9c07301e6 0x18b2555c8df06b6 0x226a5baca170ef2) (w 0x13c55d489b8b8e 0x2aee2d785e6809f 0x24de29f89370941 0x2a5e289860d152d)) (q (w 0x18345bbc9ff0ee9 0x13641a388d716f3 0x2df62da862696f7 0x2dfe54e88df0759) (w 0x2e060a2804d0295 0x280650085eb126d 0x2ac247dc8fb0c49 0x36c5584b83822a)))) (q (q (q (w 0x161c0948588970b 0x283e507853e8253 0xeaa4a1c9430b01 0x5340b64b87857e) (w 0x2e2e23a85e69713 0xe7a5c6c50311b5 0x27ea58bc33f162e 0xbf417c8101041e)) (q (w 0x2e3e23a855693f7 0x12e625b84b90921 0x21fa5c8c10d0945 0x160c28985bb0c6e) (w 0x1cd434382090316 0xc4c35f86c11026 0x6941bb811d05f2 0x2e4e07f83bd0772))) (q (q (w 0x2e4a5cac2d505d5 0x21b425780bf029a 0xb5426184ab07ce 0xbac59b86b49727) (w 0x2e5e08e84ae966f 0x154c4324b998986 0x12bc5cc81391726 0x12bc05f84c10986)) (q (w 0x2fc2574b938986 0xc445cb8b9b8986 0x2e4e2618b93108a 0x20b41858b9b1731) (w 0x21bc0974b939726 0x18ec1f0887e90df 0x154a1f0c3770682 0x65c1f04b978396)))))) (q (q (q (q (q (w 0x59c26f815f064e 0x6fc2a943e18986 0x2e4e5c9860a9733 0x15125cdc0bf0239) (w 0x134c5844b9d8356 0x2e8616a8772973f 0x4ba5d1c0cd025d 0x13044984ba5836e)) (q (w 0x135424b4ba78986 0xde44854ba9819e 0x17dc43d4bab8a1a 0x17ec42e8b9f175b) (w 0x21945c887071292 0x21841dd83b9174e 0xeec1dc8918974f 0x2ec62fd885c975f))) (q (q (w 0x24643838949173e 0x17dc43d83bb0772 0x211a48ccb9310c2 0x130c0ad87c501b6) (w 0xf843e24bb38982 0x2e5c42285fb10ba 0x2ecc5cc84c30982 0x17dc416887b0676)) (q (w 0x21945cb88450bfa 0x1e942fd885d1232 0x218426084c3174e 0xee45c843e19726) (w 0x137c58449198776 0x2e4e4cc82ea9613 0x24da5d3c5cf0c79 0x2ece08a850f0332)))) (q (q (q (w 0x3ee07d83d30935 0x1da25dac47b0aa9 0x11d42a8476980e6 0x2ee64768bae976f) (w 0x1c3a1f0c3e110ed 0x1d4c515420b8416 0xef41dd82d50676 0x24604889049457)) (q (w 0x21cc1da81610012 0xee410584a6920b 0x241da420b8776 0x2ef62348bbb8026) (w 0xbaa565cacb05d5 0x6f40b04bbf81b6 0x2f0e1b286269783 0x51a5e2c2cd1391))) (q (q (w 0xee45794bc780fa 0x11bc5de4bc9877a 0xf9c23a802c977b 0x2d0e0168b429797) (w 0x2f365c584750b66 0x242a3bfc77f0e1d 0xee40868a090a1a 0xedc5064a098776)) (q (w 0x9c0a14bcf877a 0x1cb2013c0ed0302 0x2f4e1768bd18caa 0x182a5eac5f710ed) (w 0x114c2584bd78622 0x72c0a24bd9895e 0x242429f4bdb8622 0x2f760db8377020a))))) (q (q (q (q (w 0x2f7e3a986ad05d5 0x218a5f0c47b0ab1 0x1a9435d4be385aa 0x2f9e361891097cb) (w 0xedc1dd80db1595 0x2fa62fd88769597 0x18f25f5c2d50ea5 0x2b7c1cd4bed8b9a)) (q (w 0x2fc6193863a97df 0x21fc5f88b6b095d 0x1be448a886111ee 0x217443d8865173e) (w 0x17f406a882c96d7 0x1e94082819f10de 0xedc4f8884517ae 0x2e7c4a4871b09a6))) (q (q (w 0x2dac281887b10ca 0xacc1ce4b6b90ba 0x20b41048a9297e7 0xc441858813108a) (w 0xcec4e74bf58626 0x2daa5fbc377139f 0x2f545f4887707c2 0x7ac2c8856e96d7)) (q (w 0xc4c41688691026 0x182c43685fd0bf2 0x2fe61de83b7159a 0x2dac5cf8bb90df1) (w 0x21ec4328be910ba 0x21cc5de4b6b97aa 0x6fc5f881629773 0x2ec25decbb90aae)))) (q (q (q (w 0x4a584c7c51612 0x131c2ac890508d6 0x2174249848f0186 0x252458481bf0bf6) (w 0x14a44308baf0e0e 0xeec4398bbd0a56 0x2dba482c87b076e 0xc2c41688d905aa)) (q (w 0xeec05e80bf028a 0x9a46cc60d077a 0x123c17c84c701fe 0x1d4c35286f90d76) (w 0xc942fe882d05aa 0xeec46c83b502ca 0xe2c30683bd076e 0x234a013cbb1037e))) (q (q (w 0xb541a387530d96 0x17f45ed882d108a 0x1f140b080bd017e 0x18341de83bb004e) (w 0x2ee42a740278a06 0x2f63068a2b098e 0x2f4192c5fd1059 0x2fac37c40bd804e)) (q (w 0x131c2fe8b57105a 0x2f44228b970bf6 0x241443f860d004e 0x9e43d83bd0776) (w 0x21841bb8a1b1221 0x140c1dd83b90a52 0x18345b789fc817b 0x140c05e887f076b))))))))) (q (q (q (q (q (q (q (q (w 0x2f616a83bd0776 0x9a46cc36f0761 0x2dac5ea887707c2 0xf8616a86a4804f) (w 0x129a482c3411511 0x286e1dd83b9021a 0x1b0c584c38b17c5 0xeec16a86e716df)) (q (w 0x182a5cbc60d077a 0x2e5c1924baf860a 0x2ef60e285549773 0xef41dd82d50be9) (w 0x2ee443d45f58c1a 0x21dc01387a517aa 0x2e6e5cd8ad497b7 0x2e6c430893d1231))) (q (q (w 0xeec2fd885d01aa 0x21fc01387a5076e 0x9e43b8b6b17b6 0x2f4a49ec9af1791) (w 0x20b24d7cbcf03d6 0x6740994027804e 0x21dc2fe802696d7 0x12ac02b84ae804f)) (q (w 0x11bc234800e9737 0x2f4e27c85529793 0x12b25edc06b0291 0x6941ce43ef87de) (w 0xc144164be386ee 0x2fae34386c097d3 0x2f3a5fdc3770316 0x17e44348591127a)))) (q (q (q (w 0x2d6a49ec5fd105a 0x21940db810517f6 0xc9428182d5017a 0x5240b880fc979f) (w 0xc4c03485fb028e 0x2f3c3d2811b0bfa 0x2c0a6893d1026 0x12c20b8cb9b0006)) (q (w 0x2f040a4893d80a2 0x2f06005811b0622 0x21a406a8591135d 0x26be2fd85f910ba) (w 0xc14409882d05aa 0x2f043d2860b061e 0x2e6c2618171108a 0x12c20b8c027175a))) (q (q (w 0x2f062c6830580aa 0x9c0b8886d07e2 0x17540e2839082e3 0x130431b863b0aa6) (w 0x2c5f8816502be 0xddc4224bcf804e 0x4540c881c50416 0x59419389468417)) (q (w 0x9c5e7800b0986 0x28b44968b9e864f 0x17ec2fb885d10f6 0x2b34281892d8772) (w 0x5c4430832710ca 0x17e40278afa864f 0x2f3e00183eb0bf6 0x21ec2fa8a171235))))) (q (q (q (q (w 0x17ec2fb882d10ba 0xee4193887f0bfa 0x124a193c17110c2 0x246e1db83bb01aa) (w 0x153a10dc5c70435 0x11bc0074bf18a06 0x154c2ac84c308a2 0x130c105816097f7)) (q (w 0x2fec498814d0a06 0x2184432800b10e6 0x285c2fa83248417 0x140c3d384a710fe) (w 0x21ec00784650aae 0x58427d84f902e6 0x21cc1dc820b0982 0x454432800b0776))) (q (q (w 0x9e0b8802710c2 0x1cac48c8bf90f49 0x2e7c37c86ff11da 0x17ec496885d0a06) (w 0x17d45f4884482c3 0x2e445048a1706f2 0x27da0b9c3bb0772 0x204c1bc82d50412)) (q (w 0xc2c1898845105a 0x18340b987a50622 0x58443f41738a1a 0x21ec30581730417) (w 0x21b40b888610bee 0x27f2013c027064e 0xd1c17541718a1a 0xc9e035814282e7)))) (q (q (q (w 0x17d60c58beb05f1 0xfe20b9c2d502e5 0x2e3a37fc46b079e 0x9c43b47a78a52) (w 0x7141ae817a804f 0x24b60ce839a9233 0x24643e24a0986ee 0x131c06180cf105a)) (q (w 0xeec5ab84931236 0x30248cc85d076e 0x87248dc11901ca 0x2d5e12282410576) (w 0x257e48f895f001d 0x2eea5cfc5290a9d 0xfba5ddc873001e 0x257a1f7c5270236))) (q (q (w 0x1ac08d83e90dfe 0x257e0df89728dff 0x2fa629185271775 0x2b2a515c60d1455) (w 0x2fe63e28beb868e 0x131c27b84f910f6 0x2ff603e83fe97f7 0x1f1e08a89e90f8d)) (q (w 0x2faa2c7c3e70b1d 0x1f142fe882d05aa 0x13dc27c885d10f6 0x153c4f4c4c709e2) (w 0x211405e8bac97d7 0x17f441685590396 0x24624f4cbeb13d2 0x286c38389490bf6)))))) (q (q (q (q (q (w 0x2e5c43f852910c2 0x21ec43b80270a06 0x13c45fd885c804f 0x2f401388449233) (w 0x2f5443d89190a9e 0x21dc4f487a505aa 0xc52013c877064a 0xbe205ec1bf038a)) (q (w 0x13ac5fc491986f2 0xe2c31949e9898e 0x27a42a785031437 0x21fc30686e50eee) (w 0x16ec2e485c71776 0x217443d8a3505aa 0x17ec2fb85f9105a 0xef41dd88730bfa))) (q (q (w 0x1f1e3e3887e8dcb 0x140c1dd83b90a4a 0x2eec29587c690e7 0x140c1dd83b910e6) (w 0x1f1e1928be910c2 0x3340318a610975 0x8240e687c50f0a 0x6444098315017a)) (q (w 0x2f63d2882d05aa 0xbac2fb833b10f5 0x35424a87030caa 0xc3c42285fb10ba) (w 0xedc1dd87a5017a 0x20b416a84c710ee 0xce4565885c817b 0x6fc42287c50bf6)))) (q (q (q (w 0x131c43b80bd0622 0x155c2fe882d05aa 0x1b9443687c70a9e 0x21dc3058877004e) (w 0xcec174402788ea 0x1b963618a2e817b 0x1e161f38bc11425 0x1aea3e2c93b0c61)) (q (w 0x204c2c88bf50eba 0x1e921dbc3b70626 0x2ca443683b705c2 0x21a419d8a2b10fe) (w 0x2194269860b0bf2 0x20b42fb887b004e 0x26bc43643b78bfa 0xc3c3d288130f0a))) (q (q (w 0x182c1db88450622 0x2ec42fe882d05aa 0xeec28683b4876f 0xb540138865077a) (w 0x218401388650416 0x82e5d68325076e 0x21942fb816110f5 0x9e1db8861004e)) (q (w 0x2eb40138bb910fd 0x9c5eb87a4804f 0x2c2013c20b108a 0x4c20b0c473011a) (w 0x119c2f2420b94ce 0x21c43f28b0c864b 0x9e0138876876b 0xe6a1dbc1b10735))))) (q (q (q (q (w 0x1f420043bb834a 0x1996295866488e7 0xf5a3d2c33b0735 0x1f1e1fb802d0866) (w 0x2d3a3f2c0d51205 0xbea409c40708d2 0x4c377485d921a 0x2186446800f0012)) (q (w 0xbec1b880b30d6d 0x27da432c2f716be 0x18344f089db0a72 0xae44b6453986f2) (w 0x115402883f290d3 0x23f2436c3f70802 0x192a438c4d30c1a 0x1bea439c0cb01ba))) (q (q (w 0x4c3a5487f89a6 0x23f63da8009001e 0x23bc086890d05f1 0x64c5d1493b91da) (w 0x18341a389d292db 0x274e1a28620935f 0xd14174826b0c49 0x2702135c8f91326)) (q (w 0x236a4f4c3790a1a 0x76c05e4a2b8a1e 0x285c46d40bd83ae 0x244408a8a2f8d82) (w 0xcec51880bc9597 0x2d2435a4a318fba 0x24da586c0bd09a6 0x143c0d2847d09a6)))) (q (q (q (w 0x100e201812e9693 0x10625a7c6750269 0xe6a20cc0630566 0x11e42004b97832e) (w 0x2eb61f3858c9747 0xbea5d8c0630269 0x28f42504bb9821a 0x2eee08a82fa947b)) (q (w 0xde45e0c6bd0c59 0x76c0ec8bba97ab 0x76c0ec8bb897d3 0x1834286862a83b7) (w 0x244e26989129773 0x29325f5c5c70e01 0x2a765bf8a9d1546 0x200a551c5fd1005))) (q (q (w 0x7142ac4b7f8bf6 0x1faa5fac47509ea 0x17341924b7f96fe 0x2f45eb87e0864b) (w 0x1aec4c98aa30fba 0x76a5f4c80317d2 0x1f740eb8975128a 0x2fa43cd8b7f1546)) (q (w 0x2dfe0de83ac83b7 0x200a5f4c07d0281 0x76e0ed88070bee 0x1ce25fcc5fb0fd5) (w 0x173c56c4bfb8caa 0x3006228855897ff 0x150a272c41b09c9 0x116c2a14c03833e))))))) (q (q (q (q (q (q (w 0x28c65518a30980b 0x140c2948b0d0fe5 0x1fbc518836f0c76 0x1f742fd87eb03b6) (w 0x1fae2fb88071546 0x2b5431d80ff1501 0x76c3f781d90a52 0x1fcc0d287ea9463)) (q (w 0x2f435688ef1462 0x17dc4038aa30fba 0x2e2c4ec85588fd7 0x1ab44778a1e8fe7) (w 0x2a8c3ee81d9017a 0x17dc40387eb1016 0x18343b78620817b 0x14e619d85388fd7))) (q (q (w 0x201e05e89330fc1 0xf0c02d83d907f9 0x16442b7822f0b02 0x17e43fb87850ff6) (w 0x1acc4d686950e56 0xc443cd89750d5a 0x7740eb81d90c16 0x2f43f081db0fde)) (q (w 0x2a8c3ee88070fb2 0x134c4da40bd97f2 0x76608c895883af 0x76e2d9846f0bcd) (w 0x155a05ec0bd1005 0x1e6e0e481dd88f6 0x15723ecc3651329 0x32405c43bd877a)))) (q (q (q (w 0x15760cb875a8173 0x2d723adc4db11b9 0x68459947dd833a 0x104620888128fc3) (w 0x25723dec0030f79 0x69437a47ef8362 0x10660d984188deb 0x1ef23fbc591136d)) (q (w 0x103425e47bd80da 0x12f626d864c881b 0xd61fe803515f5 0x1936412806d10f1) (w 0x1ada3fdc55b1419 0xa1418f80b3163a 0xbec11682ed05d2 0x1b0c34b86551416))) (q (q (w 0x1ade05e820905aa 0x1adc116826305d1 0x82416a86970caa 0xa3c4f1822c8d6f) (w 0x1fdc10485910512 0x2c7405986488513 0xbb42b782fb0046 0x1a3c4c988e311de)) (q (w 0x156c01382d50d22 0x2f4104859103d6 0x1adc00d82ec9007 0x1ade01382d50caa) (w 0xf2430784810dcd 0x7c21185ab0c92 0x1cb42b7856d0fce 0x8bc116803d0d6e))))) (q (q (q (q (w 0x190c36e87431006 0x160422480270d42 0xa242ad82090b22 0x1fdc2cc81eb05aa) (w 0x121c3734289817a 0x21ac37344878c2e 0x2c2c36b86110792 0xf2605e84230dd2)) (q (w 0x1b9c31f847f0db1 0xa241e48617090e 0x15bc2b6842304ce 0x112401386b70e5a) (w 0xf411687f70b32 0x8242c88581045e 0xbb21e4c0bd0ab6 0x23b442e444983e2))) (q (q (w 0xc2c305448791de 0xbb45e8856e8b57 0x1ade48388da8c2f 0x291c55246d7825e) (w 0x1b662f685f30c42 0x2f415a83b50d55 0xc7c19082f6876b 0x1b76521857e8d57)) (q (w 0x1e6a3f3c8b1165d 0x40c25048038a52 0x2c00180fc900f 0x44416e82fa81fb) (w 0x136c49a848e9017 0x37a409c8f91292 0x37e05e863f0cd6 0x217608c80e50289)))) (q (q (q (w 0x21ae289850f1141 0x1df60cc81a30ef9 0x154a29cc2d50a71 0x45c06f48dd9802) (w 0xe62483c10d0222 0x24d61bc82d515be 0x257602680510959 0xbf24dbc3e71551)) (q (w 0x12824ecc38b022a 0x2daa4f1c1070a2e 0x106c29f4a0d820e 0x2f4562441b8a86) (w 0x54e05e81529463 0x812521c0bd1569 0x2f431f4205817a 0x605e80008c7f))) (q (q (w 0x1912325c0bd0c95 0x2f43244645817a 0x1a8605e86a08c93 0x1a8a04cc0bd0131) (w 0x2f434e46a3817a 0x190e05e86428d3b 0x92a32cc0bd0cb1 0x2f4590424b817a)) (q (w 0x25fe05e897e948f 0xada540c0bd1681 0x2f41a742b7817a 0x1ae605e86b8869f) (w 0x42236fc0bd0dbd 0x2f45b04109817a 0x27ee05e89fa9547 0x21ca432c0bd10c9)))))) (q (q (q (q (q (w 0x12fc29840bd817a 0x24b61bf892c90e7 0x2aa607180ed10f1 0x144c53181a51465) (w 0x1a341094ab586fe 0xfc325468d8c92 0x5a4064818b031a 0xfc0c64ac581ae)) (q (w 0x2f40ab803f8316 0x1c4c56284e50196 0x110c20286690cf6 0x166429f85430836) (w 0x1b4c38f86cb0d06 0x139632486a0817b 0xac658782b112fd 0x2ad41cd80270179))) (q (q (w 0x235c4d8862f0c2a 0x144c1bf8631034a 0x225c0f58818817b 0x19ee2eb85e08b33) (w 0x2f41b9c3730ef5 0x178205ec1a506fe 0x196a138c27b04e2 0x196e03385e18c7e)) (q (w 0x1012389c10d0dad 0xd4c53b4ab58c96 0xbec2f8857e94ef 0x2f045054ac5935a) (w 0x2b7e10785bf0712 0xb54585c1eb05d9 0x2c765ff8638961b 0x1562590c0cd0f91)))) (q (q (q (w 0x9f40c04b2f8396 0xc0c5b94b3384fe 0x2ce05980de9683 0xbe406fc96711a5) (w 0xce45df4b5d86ee 0xf4c07a849a96c3 0xb5408682f881eb 0x1ba436d83e296d7)) (q (w 0x1b6e08d8bda87c7 0x52a5b9c601118d 0x230a5dfc1490176 0x282a5e0c3a30c16) (w 0x2fe63618bdb8412 0x290a52fc20914bd 0x146631688d70a32 0x230a5ffc19b0265))) (q (q (w 0x18e2458c8b10bf2 0xbc25e0c5a11782 0x9b41444c0183d6 0xb545ed82e90706) (w 0x1a3c4d688ef1326 0x7ac34888e30ada 0x232c136c5910ab6 0x2d1c45888231782)) (q (w 0x22c42c882a503d6 0x230c2fe883d1046 0x208e33a896c8d1f 0x7ac104826d0459) (w 0x1a3e166868e9163 0x2f3c2c48a390c15 0x1a3e34788b90b42 0xba245cc1cd0ab1))))) (q (q (q (q (w 0x7ac16a823313ca 0x1a3e34788c293cb 0x2d1e17d85f31721 0x241a5e0c1110941) (w 0xf02483c48f0046 0x6ec0a180ed01c6 0x2dce19d8b72980f 0x189a576caed1721)) (q (w 0xe4431c4c0989f6 0x96c12b85a11817 0xcdc351425b8d1e 0x254c1cc4c0d865a) (w 0x20f419d88e912a7 0xa942fb85fd118e 0x24d2463c68f10aa 0xa9441e8b73020a))) (q (q (w 0x22344a0868f10aa 0x232c42a8379118e 0x96e34788c304b6 0x230c12d8a8d0f69) (w 0x1ed62c888b084b7 0xb8241ec07907fd 0x11e42ee485589a6 0x944169859f0b42)) (q (w 0x94612d82570d1e 0x2ada12bc5e100c9 0xe7212dc3df022e 0x133430e42d3836e) (w 0x16418245e18c1e 0x2a4a347c21d060b 0x1a12446c6cb11de 0x2daa342ca1d0e5e)))) (q (q (q (w 0x16842ef472f9396 0x18c2128c2510b3e 0xde45d5890d0f0e 0x2f22cfc50d021a) (w 0x3544c545a18676 0x1e1e48687869163 0x4344fe88c39216 0x251417448c786f2)) (q (w 0x272e0f582e89197 0x297a465c1eb1195 0xb5c1744a1d86de 0x2ade16d82f685af) (w 0x15ba5b9c6430e85 0x1a8a0f6c1ed078e 0x81c322456f851a 0x42c3254c0f8d3a))) (q (q (w 0xec5a341038206 0x192a5a3c10d007a 0x19643454c11808e 0x11f44094c138426) (w 0x30561c58bda9027 0x2e8260bc3f50ae1 0x1f44b24c198d86 0x178e23d85e29837)) (q (w 0x1dca2bfc5e90afd 0x23b42878115121a 0xe641108a0a983b 0x96e108825a8443) (w 0x307e3f0845d12fd 0x8fa610c1b917e5 0x3743224c2383fe 0x309e0d98066984b)))))))) (q (q (q (q (q (q (q (w 0x138e34d871509c5 0x123a34dc5a70c3d 0x13e457b4715878a 0xa941d74af789d6) (w 0x30ae1bc862c9853 0x4c4223801f140d 0x108446d84b90946 0x12e623e84910926)) (q (w 0x30b60f5833905e1 0x92e1a6824b0d8d 0xd3619b81ef05e1 0x1a6a363c03d184d) (w 0x11d41fb469b867e 0x3bc1ae8278984f 0x16b42f342798606 0x9e60de82788b5b))) (q (q (w 0x1d4a596c01b1659 0x1a723a9c59d0b36 0x185457e42a98552 0x184e30984048c2b) (w 0x2bf626d84cd0dd1 0x8ba154c2af0551 0x1a74154828304ae 0xb5a157c0270c8a)) (q (w 0xabc11642d78666 0x1fda102c027040a 0x17b430e422d8b8a 0x171618182f2855f) (w 0x257a617c50f1155 0x26a45c74c3189f6 0x26a63d187c3109a 0xeb256ec11115b9)))) (q (q (q (w 0x94418181cb1556 0x237e12888de9557 0x26f212ec25104b9 0x94438049bd84a2) (w 0xda612883688e03 0x29321abc25106ad 0x9441a94a4d84a2 0x28d61288a3486a7)) (q (w 0x2a8256cc25115b1 0x9440044aa184a2 0xb1612882c48013 0x4a007c251001d) (w 0x94443e401384a2 0x29b61288a6c90fb 0x226a54ec2511539 0x94437b489b84a2))) (q (q (w 0x1bfe12886fe8def 0x2f22434c25110d1 0x9445f54bc984a2 0x29de1288a7697d7) (w 0xaa2128c2511639 0x191412b82251622 0x243aa4225804e 0xaa61ba86a084af)) (q (w 0x25fa1a5c6430695 0x4c38b4b118702 0x11945e48009163b 0x11ac2328a249867) (w 0x26fc21985b8944b 0xb3423a85e707f6 0x26fc1ec84a2937f 0xecc1ad88de937f))))) (q (q (q (q (w 0x237c1d64c358762 0x30d415c82c1149a 0xecc1b088de986b 0x2ae261bc2cd0762) (w 0x3c12b4c3980fa 0x237a61dc01304af 0xb061d683b30582 0x30f600480130dd5)) (q (w 0xd5446f88690761 0x15b2434c2c106c6 0xcec3124c3f8ab6 0x2b7460884a29883) (w 0x10141bb811515c6 0x310e28e85171823 0x2c76004800f1639 0x311619683370d41))) (q (q (w 0x310a29dc1bf0a75 0x1e82623c6c311da 0x312651d879901b6 0x90a625c1c51869) (w 0xf40334c4d859e 0x128c098819b078e 0x197c083812f0972 0x19e23e849315fa)) (q (w 0x972588c3451621 0x313e11f82bb0586 0x31460e581bf0f85 0x18da629c71f13e1) (w 0x31561f9845308aa 0xf5a62bc5cf0bc9 0xa944c64c59811a 0xcdc0f782e8931b)))) (q (q (q (w 0x30f60078c3c98b7 0x106c081843f0809 0x49c069854315ca 0x192a081c3b90a1a) (w 0x170a093c0c701a6 0x2c1c1cc428f851e 0x32c06e84e4887f 0x14ee077853a8b87)) (q (w 0x2b963e980cf0f6d 0x1eda583c50f1151 0x40c24f4be997d2 0x11f450b871f11b6) (w 0x127e0d289368207 0x3132210c42109c5 0x13ac3b144e380f6 0x154c5e98469189b))) (q (q (w 0x3a43264c5d8aae 0x235410f82f30482 0x173c15d870098bf 0x2f4c2088c4c98c3) (w 0x13e43b14c63976e 0x1564632c52b0a4a 0x299c4814c5d98ba 0x299e23e84931207)) (q (w 0x23b449d84bd1885 0x1b2c36680d311de 0x43423e8a090806 0x1b42201c19d06ee) (w 0x1f8410780970522 0x17744bf82a50b76 0xddc2d185a51716 0xf0c1fe409788ea)))))) (q (q (q (q (q (w 0x874533864d00b2 0xbcc62f80c301d2 0xa4646a87b7043e 0x1a74108805f0c89) (w 0x1f845718add141a 0x1cb436a86c30cee 0x25c14881e30ada 0xddc01388bb0ab6)) (q (w 0x2b3429d87b7033a 0x145c63181c30f26 0x18642af85030a3a 0x17e4028c4b10ae) (w 0xe745068b6315c5 0x1c3c365866d0d86 0xddc08688db1276 0x9346304097833a))) (q (q (w 0x18642af809700be 0x1edc4028c4b10ae 0xcac198833f0a76 0x215c29d87b70806) (w 0x233c40280271896 0xb2c3c9405f93e6 0xa4608a8a2a812f 0x127a29dc9431721)) (q (w 0x2d24454449f8a1e 0x6f454e46d181fe 0x20143688857023e 0x45424f411f893a) (w 0x6440cf8be8893f 0x143c55889370186 0x22a4269811f022a 0x27cc467847d00be)))) (q (q (q (w 0x47e4ef8aa480bf 0x6a448146d18352 0x11f457287b7154a 0x220454c47e18fa6) (w 0x30e44b283c307b2 0x1f8408a807d08fa 0x26fa3f0c7d309be 0x4b437c805b11da)) (q (w 0x45457287b7154a 0x215c61a81910396 0x157c402847d0fc2 0x137c4f988cf0c32) (w 0x22a23f0c05f0fa6 0x1f4c26f87e11766 0x236a02fc47d00be 0x24da3f0c50d1756))) (q (q (w 0x17c4934881833e 0x19d450b84b880bf 0x12e635d86c11292 0x2d2246ac6071165) (w 0x17c46a4903822a 0x23562ff88b280bf 0x17a49bc4d51765 0x49c202405f8c16)) (q (w 0x4c43638b909287 0x43433a8a17025e 0x23bc4768c108d8f 0xf7c108870c937f) (w 0x1b1c36081008e1b 0xde448e46c78c96 0x277e4768b90923b 0x282627584f90025))))) (q (q (q (q (w 0x20fa4cec99d091d 0x17e02f8a2b8c16 0x82a440c50f1101 0xf1c4cf8493003a) (w 0x101432f81270d8e 0x1c342ad84db15fa 0x215a00ec47d021a 0x17c1848301123a)) (q (w 0x2b4411a85888417 0x169c4fd42358b8e 0x238c249856b01a6 0x1c3c38386c31292) (w 0x1c3400e83db1722 0x156c266810d08fa 0xf6c2468a6e8cbf 0x6741bb801d0cbe))) (q (q (w 0x87c26682351176 0x22cc3db830110ae 0x24a418488cf1152 0x1cd43658b54803b) (w 0x192435f88ef0d42 0x1c3406380d313f6 0xddc5778331067e 0x8d445d8403033a)) (q (w 0x215c00e88cf1152 0x22cc3db810d0602 0x82c494847d0612 0x17c10f8307004e) (w 0x11f42698880803b 0x87c18387b7021a 0x7600e805f0612 0x268c2f4876d0c39)))) (q (q (q (w 0x16941e2848f133a 0xc2400e89268417 0x162c45d401d80be 0x4c400f8492846b) (w 0x76303801c8d8f 0x140c41a84c71261 0xec346470d803a 0xe7409982fd162a)) (q (w 0x1c3c365866d0d86 0x67438688db1276 0x31c069848d0cbe 0xc1c3d0810d004e) (w 0x20fc187882b043e 0x26fa246c01d00be 0x299c3368447078e 0x6740978a6f0e26))) (q (q (w 0x11f426d84cd091a 0xc1c3d0810d004e 0x20fc187882b043e 0x123600e883700be) (w 0x6440d981dd0f01 0x1c0c62386f88cbf 0x1c3623e820b091e 0x2ae4106805b14c9)) (q (w 0xcfc202897f024e 0x100c28b851d0662 0x140c32f870d0786 0x11f4105830f1056) (w 0xc1c3d0810d01a6 0x20d410f802700be 0x3152105c01d107e 0xfdc20080510436))))))) (q (q (q (q (q (q (w 0x1be424784750786 0x82c463893b1086 0xc1c3d0849d08fa 0x20fc187882b043e) (w 0x82e00e883500be 0x29c455885030cbd 0x43423e848d0416 0x20ac10f83070f42)) (q (w 0x20d402f883f061e 0x20fc4bc801d106e 0xc3c4158377003a 0x17e400e805f107e) (w 0x25e2105c01d107e 0x7441f820b09a6 0x434105847d1102 0x87c02f83070f42))) (q (q (w 0x11d44de401d803a 0x17e61c8c1b0396 0x15c2105c4f91899 0x1d8a106c5af079e) (w 0x1c02201c5250a56 0x12361a983610b9e 0x95e2758a0904ad 0x15c627484f71875)) (q (w 0xfca21fc37d087d 0xfce1fe8401089e 0x36c32881bf0fad 0x11ac3b145af8186) (w 0xba42b48c408ca3 0xcec4c988f910fe 0x127a32fc2d509a6 0x143c4f8470d89a6)))) (q (q (q (w 0x19e22380669103 0x87248ec99916c1 0xddc56542938526 0x22ac4cec50f124f) (w 0x136c266897e933f 0x27ee5b985a8937f 0x247616a891d15b5 0x11d460d89bd1871)) (q (w 0x215c48e87d3037e 0x22a423e801d119a 0x245c0b84a998f6e 0x240c4664917944e) (w 0x29254cc8571532 0x10401e808708c2 0x1984378834d0f26 0x19a450381c30c8a))) (q (q (w 0x14742518bb715fa 0x9448682d90a06 0x23b433382f105d6 0x136c26689931316) (w 0x19bc3368673098e 0x1f4c0ce812f14e2 0xcec43b847d0da2 0x7408388a901aa)) (q (w 0x215442b8a99119a 0x233400e88571532 0x1edc02f88a8807b 0xbfc0de88d880bf) (w 0x1c3c06d86c30fa6 0xb5408a88db1562 0x80402f84d30a1e 0x256c166807d138e))))) (q (q (q (q (w 0x743db8395043e 0x1e4a043c03d119a 0x64c53840a58336 0xd363e982ff89be) (w 0x236c50b87791435 0x233c30681070a3e 0x2edc31a83ae88c3 0x173c402820b06a6)) (q (w 0xb3406a847d069a 0x47c3e9434d820e 0x41c1a68191038a 0x2b442dd8461064a) (w 0x47e16680d508fa 0x27e21a6c46d0bcd 0x4b429e83d900b6 0x41c287819f11ce))) (q (q (w 0x1be44a488ed0e36 0x22a4269812d8922 0xf4466847d023e 0xf600e808701aa) (w 0x29c4381818317cd 0x35423e84911562 0x14943b14087820e 0x236c0338490823f)) (q (w 0x23b433a89a31722 0x2e3a033c6ad0d6a 0x4543608a17171a 0x1e8c230c2d50ee6) (w 0x198601e8a8d003a 0x198404384c712e5 0x1f1c5c54661803a 0xe5c1ec82a50ccf)))) (q (q (q (w 0x285c36585f90946 0x45436088ef08ea 0xcec16a877306ee 0x7423e84890f46) (w 0x19840c8803d151a 0x1f9452988e88cd3 0x1b460868a708ce7 0x1bc600e833b0ce5)) (q (w 0xe1c28e8b110ce5 0x23d438984db099a 0x1bc4422810714e2 0x19840c8866901aa) (w 0x2d82330c01d08fa 0x23bc5d046699326 0x674097866d0ce7 0x1ee4378c0d5020e))) (q (q (w 0x74546866110b2 0x11f40334661807a 0xddc47a4067821a 0x1c6c44048d9833a) (w 0x1c3454687ac9103 0x23a24c5c03d08fa 0xcec4c580d500ce 0x9c330801d043e)) (q (w 0x87c4ad860a80cf 0x21c033803d1317 0x74033884d09a6 0x19844cf40678cc2) (w 0x19e033801d10b2 0xb02330c1c5186d 0x24cc03342c186a6 0xd4c1d9403d807a)))))) (q (q (q (q (q (w 0x23b41484067837a 0x6f4160499f8df2 0xe3c15c83b08583 0x2a343dc42b98582) (w 0x4340cf86d68583 0xae2503c0d513f3 0x143c50342b9837a 0xf7c1ed8ab4940f)) (q (w 0x19a633486ba9437 0x236a517ca2f0ee5 0x13ec5cc477f8efe 0x2d72552c7d31533) (w 0xb5454c87d30672 0x140c3db803d003a 0x13dc3b14a999152 0x21a45574ab589d2))) (q (q (w 0x87c42b895b0396 0x2a62434c7b7100a 0xf44548869022a 0x8441ef8a7290d3) (w 0x21a628788689533 0x28ba48cc2d51231 0x21a6434801d05aa 0x1f4a517cabd1151)) (q (w 0x17c42b4aaf978a 0x2aba434c11510d2 0x236c38389491442 0xdc41544a2188fa) (w 0x21a44ce801c8553 0x143408a8a20955f 0xae640282b9119e 0x36c26a850f1705)))) (q (q (q (w 0x215c4ad82b90fa6 0x87c3db8869155e 0x108215cc03d003a 0xae2210c5170a3a) (w 0x23a2434c01d0de2 0x2945334a218686 0x59c0e28421176a 0x131c28188a910ee)) (q (w 0x264c51086a0814b 0x19bc3ff8381070e 0x64c4b684dd11ea 0x186404380a50fa6) (w 0x21e08680d510ee 0x5ac18f82690495 0xbec47489750516 0x1dfc38786c30caa))) (q (q (w 0x21c38988db1562 0xf430c82d5021a 0x215c00e82b901aa 0x6ac53840a590d2) (w 0x25c1d7416b89aa 0x1dfc0c881b506de 0x1f4c1b2850f0e26 0x29416a810d02d6)) (q (w 0xae406a886910ae 0x25e01e801d08fa 0xf2052c503124d 0xf2201ec0970bee) (w 0x1ab41e3816b935a 0x156c13682ed0c2e 0x89215cc2d503d6 0x9b411783c90e6e))))) (q (q (q (q (w 0x82416a81eb0f6a 0x108608a8a3c844b 0x1dfa26ec1171531 0xf64539477f8716) (w 0x1ffe2c485870402 0x5aa434c5030841 0x15b439687270d2e 0x5ae16a855b03d6)) (q (w 0x1e04393c1b51481 0x29060da8bb09443 0x12e44c981eb12e9 0x4345b58a678d76) (w 0x64c36b4a9981aa 0x1dfa557c1070a3e 0x143c4fc477f8a3e 0xb5453382fa93f3))) (q (q (w 0x16ec0944a67821a 0x299e06a8a669597 0x237a588c3d707f5 0x159c24945b58b6a) (w 0x1c1c32a894912ea 0x11f408688db0e1e 0x4543bf449381aa 0x81c51e456785aa)) (q (w 0x30c43e9477f822e 0x16d42ef4b4981b6 0x233c44d85c7128e 0x22ec40285670b6b) (w 0x11f449b4b558bee 0x1ac43c49378fa6 0x2dce301883e96c7 0x18e25aac5f716aa)))) (q (q (q (w 0x1f44d545d58baa 0x2e0e3ce89ab861a 0x179405bc719016d 0x7b41e44bab91da) (w 0x1afc47186950e6a 0xb540f5855b0d76 0xb541048bbb1763 0x20942ff88b316e6)) (q (w 0x23525dac8c1012e 0x272449b4bc58b22 0x256c3db805f059a 0x2d545da8bc5104a) (w 0x27e4454405f8bee 0x2abc3e94937838a 0xc6249bc0d5126e 0x17dc18cc2df043e))) (q (q (w 0x2a624fcc05f024a 0x230449b83ad06de 0x17c4fc85b510ee 0x16d62fb88bb100a) (w 0x22cc249850f010d 0x2094043c0970bfe 0x17dc460805f0b6a 0x28ec55740979302)) (q (w 0x25c1af83650fa6 0x1752249c05f0bee 0x16d656c836311be 0x25c2da8493119d) (w 0x25e2fb88bb100a 0x17c41f820914cd 0x124e2fb88771182 0x124a2dac05b07f1)))))))))) (q (q (q (q (q (w 0x230404344938c06 0x17c249882516e6 0x16b202fc0970bee 0x130c194408788ea) (w 0x166c1f0883a812f 0x17dc42b44938b3a 0x1f1c2f3405f80be 0x17560398b628b5b)) (q (w 0x2f6a0aec15d0989 0x16440b549379762 0x2d844a28bda82d7 0x30ea4fcc2d506f2) (w 0x164461f4a6788ce 0x2abe4b18a629533 0x2d561bc89e10736 0x20924cec99d00bd))) (q (q (w 0x267441f4b638bee 0x164415c499d9152 0x18c0d98b388573 0x2dce1ec8a129673) (w 0x156250cca190941 0xb545b04bb5837e 0x47e08f8552978b 0x5f25f3c1e505d1)) (q (w 0x3b452e417d84fe 0x2abe5578a3294bb 0x24544c98a6305d5 0x2fa61cc86cb0d9a) (w 0x12ca578c03115e1 0x16443fd44b38a5a 0x278e24189e28ff7 0x1b62059c0270165)))) (q (q (q (w 0xee41f146d989be 0xee61dc8a1a87c7 0x2f3246cc10511b1 0x16443424087810e) (w 0xf260f583c88d0b 0x2ec204cc1950131 0xd942464a1b8b22 0x6442818712891b)) (q (w 0x2e3a5d8c5590a9e 0x1cca5e6c1910a06 0x17442f247338322 0x1a541e445d188ce) (w 0x1af44884c11935a 0x1edc378805e8d7b 0x267260dc5f7107e 0x140c552499d8bee))) (q (q (w 0x267442389270672 0x17c2fb883f1836 0x2a9602d8b5280bf 0x225a9c19d0f6d) (w 0x1602232c46b08ca 0x180c02f4c1b8e6e 0x7a60f482ec80bf 0x47a618caa90289)) (q (w 0x14ac495411f91ba 0x28bc08f8ab51257 0x2abc1cd411f9152 0x14ec2f88a72945f) (w 0x28644ec453b821a 0x2766104851f022a 0xb4c49dc93b0d95 0x19c45a3813285a7))))) (q (q (q (q (w 0x1b2c36788ef11da 0x16fc3728b5e9433 0x180c4ce46e586f2 0x2abe1bc8630933b) (w 0x3543db8b491339 0x17dc41f85f700be 0x173c2ee405f8c06 0x2d2619c80bc933b)) (q (w 0x2a0a61ac37f145d 0x23940974a8383d6 0x30de23b879291cb 0x1a8214ac29504b9) (w 0x100261fc32f067a 0x3ac43c447788ee 0xbc4130839e81d7 0x6743974261866e))) (q (q (w 0xd54536472f86ee 0x310e02f897c86ab 0x150a4f4c10d13d1 0x7941154c478e46) (w 0x8ae16a8b5a83cb 0x312e203840b0a61 0x382241c4830941 0x386013863f0cd6)) (q (w 0x282a31fc4851781 0x2be2335c3890406 0x13cc4b94af9822e 0x1b2c47789109783) (w 0x272a626c3390736 0xb544e5495392a6 0x232e465891098bf 0xec41d9829b15b1)))) (w 0x537 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,6235476935654773530676),(19,67),(20,846777897163235461),(22,13960265861),(26,1026937276561793160),(30,761166618121920597),(31,10551960982613844508679),(36,8412530502476195242009),(39,15503270023),(47,16979255381),(51,58337459990954185596313753),(55,7674638256169058181253),(67,1139534415011561648),(72,544759511306622050728527675525),(75,1004423126179086523),(76,47522051017484428944849675546773340177),(77,127008023117960),(82,1004350551364214837),(83,7047444454062500708488),(89,15717068780757343856017412),(91,15201058422391413899296),(92,15237379929192538488851),(94,572010483352567861),(111,170978420686877),(112,25388475337673277540712452),(117,9150544413602230616196),(122,120960574496901),(123,1116976830227316788),(125,120960574529669),(126,954862087519248519),(128,170428463259667),(129,8701468188776658409987367395074069),(132,1787965337627713540),(143,1148557009844699232),(144,3449191),(147,15089819494548301324294),(148,136905171460193),(150,29319845718424222372667412),(169,4683326650489069047411050351887271777408286737),(170,1117010919047626854),(173,999920078253432979),(174,999920078253678749),(176,7563957791726800871560),(181,3984960646211776618500),(184,14093884498192760496193),(185,1387177408263856148),(190,71636972226331059244212378),(196,10330604557878713065492),(235,4612122914324513988628),(236,127008022667411),(237,139103322087600),(238,123709957603473),(242,89462466222551896017911816),(243,16644784337),(244,11363433067675876753413),(246,107598235323386772274356229),(253,810742502202318980),(254,1026915284316102788),(255,1026919682631049348),(258,3300654586388159879863221498903696558469988356),(261,1117016417478754461),(262,15369609380),(265,10847144907794660253702),(269,17114800359),(270,126455515504774),(272,792375319292019495444523851813),(274,172881056776406534529909273248010262855684),(276,1148554258851471495),(277,170428664815641),(278,906280312266797303404293373993),(280,170982581968993),(282,1117023562760503398),(293,307041168638452088749129302044),(296,9408978994413220372642),(299,68010231742057156204273716),(301,13209409045030117236743),(302,102266259734690),(304,96725429056282854917668884),(309,15385147558008279416877),(310,10957937993567776972841),(312,130855843766437),(316,68916889154720540321357977),(324,108202661339683947062591529),(327,1648378493358686271),(328,188022998622293),(329,126455716831366),(330,860289795288826018),(333,76471679362596846855012512),(340,1819512527936544812),(343,1711436585126035507),(344,17614096561584327188230061121174118446),(347,32038895664264827462058000),(348,38387195256953955630260244),(352,1135044006637436952),(354,77076142290422957662797969),(361,29319919505389520752607257),(363,1387177408666705956),(368,4612100396326712680473),(369,314474552673922235021151223861),(371,1866130252360779871084523250941964),(383,37782068178760806374227988),(386,14429773959),(387,101715093651496),(396,1116994422614433833),(397,17114652870),(402,17114456240),(403,720660063086346375),(410,1711436584052023325),(421,262462633392378466706752110620),(422,15839371440),(423,307041168527758110209454997532),(425,869298643609600157),(426,1139516821281841314),(427,851279847053607069),(435,1711436584052219964),(436,1139514621251829917),(437,9298023808193998979227),(438,1135011022027219100),(441,1724914395572043808),(445,38387896201692564689485856),(474,1176501089039917271056484411686916),(475,11806353092076257116189),(476,262474421489161483201370275844),(477,1441205211435089980),(478,216060880781411),(479,887298196832829572),(480,896305396087570564),(484,886454532439467931273647169540),(485,4021840609817492029444),(488,114362967720069),(491,1026937276964839556),(494,572025878662660121),(496,1878068121400131637),(497,32040297760945562395926534),(503,1013428127551135879),(505,1035945575193837702),(513,1148554259522642124),(514,15053020595190753755202),(516,923326993851793540),(518,1148544912331382946),(520,1148556458747240655),(521,986377388634980484),(522,119860593524899),(524,2398355975300804935697),(525,1585320401457225760),(526,38387453479834795660148768),(527,2988723844902211919876),(528,423386199231971366),(534,15973589168),(543,115464222261428487545389103),(548,11363649242107861958661),(560,8301755456944138100789),(561,38388006895683750760792096),(562,123709689569413),(569,114362364010649),(571,123708212650120),(577,1540282755714834454),(579,1860038328989302806),(582,77077433585028865186873501),(585,229260254863442),(591,436899747228958785),(601,1148538315932745878),(604,6308091860250353609142682482032660),(605,170427658059801),(606,15385147564608570695757),(613,1585320401323024416),(622,463918595878305799),(625,101166412513425),(626,262463237744553761983627837444),(639,1139547059999326365),(643,122408425186410819356295234),(644,1585320401255964704),(652,63473212974271282552515532387802103852),(668,4686035998006323879974),(669,31435871731117794965897241),(686,391848905266298909),(690,102762716530385040918093906),(691,69824827531317),(695,15089936610131060293671),(696,9335065932723052249140),(702,13208364209916567396422),(703,13208422760010325221414),(706,11806479192864883712025),(711,130857387614374),(716,8412679160296561352741),(719,4685968444013389815833),(720,572025878662881333),(724,1639370194458083372),(725,16711590041),(726,1026937277233283248),(727,5152348601475401448999324421103637),(730,114362498449417),(732,1135037413527748780),(737,2150145887743171664255145149112326),(738,7121289988698641997972),(744,13892976815),(746,136349710696585),(747,1144045712428351662),(752,1711436585126027349),(753,1071986468787191953),(762,3468267136524231065622),(777,123315119627687931564097602),(778,210015244501051),(779,257522057164172478927826354196),(799,188022797295635),(800,170432825442329),(801,1751958533056086060),(802,1787965337157812228),(803,227053312294950),(804,1823994134176776196),(805,1842008532686258180),(806,1116972981131706408),(807,15385147558008749203476),(808,1117016417277452494),(809,869298094524981415),(810,3547445),(811,154484739457049),(812,1769972931565568044),(813,19948751844240868136501252),(815,126035128835760413234176053),(816,77077322904561673680732317),(817,3318029),(818,17114603727),(819,8412728724089906708656),(820,11474257655553352679453),(821,1396185707030372393),(824,3449113),(825,227054990139445),(826,3514649),(827,3547417),(828,3318043),(829,76775497444674020832575662),(830,17114316911),(831,3514653),(832,3547421),(833,3383583),(834,33249260523574189116170278),(835,3514655),(836,3547423),(838,252559716987521837668862312452),(839,126458267025575),(841,3449129),(842,3481897),(843,3547433),(844,1144052852139499615),(845,14020088513049668362285),(846,1783483730447679532),(847,14942340130748496445506),(848,1819512527466643500),(849,1842030525603495980),(850,1878068121400131634),(853,170428396429350),(855,169878909001766),(856,562996686222671901),(859,1265563178176782358),(860,119996218156275477900427289),(862,210562315698229),(865,3547447),(866,208915598762076),(867,841883854657747412419073966085),(868,80273342496875),(872,27808503967456346931142676),(874,3547457),(875,28412966877236173258014740),(876,4612068857384486019092),(877,968375085693083783),(878,108210298332288151586324518),(879,3099395315889445421062),(880,968382781737549958),(881,3252585),(882,4685936917165254262831),(883,1945622115810689074),(884,14610298737421724516418),(885,756685010740740136),(886,1026900988382969956),(887,954843394345042004),(888,391859901187923993),(889,314466089898014508338584485908),(890,572017632325673008),(891,8043748802220791185540),(893,15385147558010427047996),(894,1531274456545517588),(895,1031448024155627655),(896,1135037963283333292),(898,75261388078547860724064278),(900,11806208974137992675345),(902,4612122915425703575617),(904,864771401797632064),(905,3468379745756368805908),(906,12544240884268099321933),(907,1134987379439861884),(910,15827729787694776238094),(911,3514721),(912,1143994578694602878),(914,981902380337037398),(915,10330613552982870114321),(916,209465488941153),(917,3481957),(919,391848905736101913),(921,123709822853153),(922,3481959),(923,2941239),(926,1035908187637710950),(932,274854729019115366590001463342),(933,684627416702812184),(936,1008886589873487968),(937,227056332455986),(938,810728206269186100),(939,657604719426961424),(940,572024229395562561),(941,1878069770868924493),(942,126034354072493372836585513),(943,127008693756039),(944,1134992872366907445),(945,136354073264332),(947,1265544484197122068),(948,125909182128261),(949,1860056471401144342),(952,3137877),(953,170430141308978),(958,85771571437601),(959,3468379744108309454855),(962,15503909032),(963,14131746243216962732054),(973,123709957546129),(978,11806479192865823432736),(979,140202833797280),(986,4685936921012739637289),(990,8523422683936004055175),(994,38387453493361538668937248),(995,1067478470241157318),(1004,139101979811997),(1006,1288081174836748302),(1008,4685909891720541642774),(1010,10330568541177731350553),(1011,1026940575633997924),(1012,140202632282298),(1013,1945624866401779772),(1015,4612235510912603635741),(1017,96722773445804001281450044),(1019,1612349146651205673),(1021,13134545706772720951337),(1023,8781690558433928298518),(1024,810733703222796349),(1025,1148541614467260561),(1027,12617996332616565071891),(1029,170430141087763),(1033,15385147574503235821645),(1034,123709958095055),(1041,1932073379146440726),(1047,391847256468660244),(1054,114362498097297),(1059,391848905736101908),(1066,4612122914324849532953),(1070,7932928713543084351635),(1071,4685896380921659506710),(1072,981901280825409620),(1073,170428463464473),(1074,421967749342159461738097653846165642330116),(1075,9408708773486836179104),(1076,1004350551162765350),(1077,139652338819167),(1078,1076486769141743812),(1079,27808430103891370167156756),(1080,38388006945224996063715360),(1081,1008928926910300366),(1082,27808430103891370167140360),(1084,136349240836228),(1086,1148539963723579554),(1087,15385147560759206117436),(1088,1873550777474801729),(1094,176475978768422),(1101,1148544911525945506),(1112,15384967400829514850329),(1116,1013430876397641873),(1121,14130777969297078075414),(1123,4686035996358532931609),(1125,30528586957994377926295593),(1129,175926223011869),(1130,16980574308),(1131,1720444885033271358),(1132,46733606690841),(1133,1540282755446382614),(1134,123709823770784),(1135,1148524020670759074),(1136,1720444882952806462),(1137,3416421),(1138,28412966809682178847457300),(1139,1540284404713701401),(1140,1387155418501259289),(1141,140202162643142),(1142,3383639),(1143,3383607),(1144,2547993),(1145,2287634973514098982932),(1146,3136225744846726570006),(1147,210015244755041),(1148,3416445),(1149,37782916796576829731733536),(1150,981897982155882520),(1151,37783433323428041827393568),(1152,7564052382712138514580),(1153,563003285574426689),(1154,4686035995257544638493),(1155,56494056017969720086977076164397555733),(1156,1589840493758890006),(1157,1544804497485185046),(1158,1540282755446104086),(1159,170428463489046),(1160,170430141284405),(1161,12544348973408069525524),(1162,3383679),(1163,38388006895682650913644604),(1164,1396185707835727894),(1165,968373436022988947),(1166,4612068869480053645341),(1167,123709488226454),(1168,11363464594523139842073),(1169,126456656355462),(1170,101715093749800),(1171,423386199433420853),(1172,1482876),(1173,140202833731744),(1174,1441221704109490201),(1175,1715907196182986784),(1176,15101313244),(1177,16711688361),(1178,4685765761686911189014),(1179,31435871794169838479777833),(1180,38387896273767753061204000),(1181,1445707163271413785),(1182,118207567437959),(1183,3121461),(1184,16711590057),(1185,2150158272886700134584116373004294),(1186,2548021),(1187,17114652862),(1188,3416405),(1189,29319919527918515347783700),(1190,29319919527919614859722784),(1191,3137845),(1192,29319919527907518889558048),(1193,250083535267882063511752671273),(1194,11400380605617169367072),(1195,15348127970173423058976),(1196,15503909014),(1197,101709120864280),(1198,122060220211335),(1199,123709823361177),(1200,1720444884831944769),(1201,3137857),(1202,15101116552),(1203,2629943),(1204,160950945671151468505186172948),(1205,833251703238492188),(1206,1261037034668236822),(1207,120960574922900),(1208,139654687866980),(1209,15101296800),(1210,1387155418031357977),(1211,136901278269492),(1212,16711122996),(1213,16980574292),(1214,2072660),(1215,262470492037476332793191841836),(1216,2072628),(1217,968383332164452484),(1218,7748722306208515335563014614532116),(1219,14429634695),(1220,3449175),(1221,136900539580440),(1222,1441256895997812768),(1223,38388006895683750760939552),(1224,13758939272),(1225,3416373),(1226,139101979771037),(1227,15790975927630359339028),(1228,2793781),(1229,25692699239112873404039188),(1230,140203571937455),(1231,187473242808405),(1232,4686035992508765700128),(1233,3514709),(1234,6641553030194527731764),(1235,869295894495002760),(1236,8191219112636349382680),(1237,106114214813849),(1238,3383655),(1239,14020097521897922011165),(1240,1720444883154198590),(1241,1139534415682732237),(1242,4612100396326377136148),(1243,127008694296791),(1244,1144045712428294318),(1245,130855844028613),(1246,1013424278723928224),(1247,2535563671855448907461402672087084),(1248,115465033918152339079282710),(1249,169878707650582),(1250,869294244422164616),(1251,869295894495019144),(1252,9334921797191997825177),(1253,11363649245956354228265),(1254,37783433354935644885319712),(1255,4611978786491584528416),(1256,1391681012522254396),(1257,14020088513049064284205),(1258,117111746961556),(1259,720660063086346385),(1260,572013783364026409),(1261,38388006873149807557754918),(1262,1396185707835703334),(1263,1860034480363323417),(1264,4685765761686709780512),(1265,188022595969049),(1266,31435797822528365793714184),(1267,6789122481387425824901),(1268,115465033918153988346748953),(1269,1445724208050700348),(1270,13758922888),(1271,14295867528),(1272,1585320401457348673),(1273,69827377684565),(1274,1441221706257014832),(1275,4686022485557972975654),(1276,38387195184885366476054557),(1277,32947139744644019507281964),(1278,1720444885033271361),(1279,1878069772278267964),(1280,309514329740872988338164072470),(1281,169328817643556),(1282,1878069772278399036),(1283,436896998315434009),(1284,1013431426018943123),(1285,170428463489062),(1286,1261055728781828104),(1287,38387896215219308503482400),(1288,1261054627055607827),(1289,127006881939590),(1290,109413085282471),(1291,3514711),(1292,11843201526082977316871),(1293,11474338740140002156585),(1294,1396220894757855257),(1295,1396185707835727910),(1296,693300828974794783238631137302),(1297,869299193498804257),(1298,1144038015041675390),(1299,1711437685778513980),(1300,572025878662758438),(1301,12349505588),(1302,1540282755446382662),(1303,314465182133603519358027694100),(1304,47522051017481406482645613344060481540),(1305,19647332235247982129446932),(1306,1135037963283595468),(1307,1400671166997774358),(1308,101716705206406),(1309,810733700538114069),(1310,3468379744108309430294),(1311,8117414155484147056661),(1312,10330613552982870097937),(1313,314470321470415540720478142508),(1314,15827450544176243048456),(1315,6896281739058667973788143892611076),(1316,1531291499445788692),(1317,114860497212360430753120276),(1318,869298644079460514),(1319,15532302638996890222600),(1320,105565935485101),(1321,2531609),(1322,11363577184513824161817),(1323,572003885477265433),(1324,3394583749617892171801),(1325,572010484694687769),(1326,66497856775238581711151237),(1327,1396172513494769689),(1328,1400637077976154120),(1329,1720444882952634419),(1330,2287567419519688425480),(1331,981899631423553588),(1332,136897519493157),(1333,2810165),(1334,106115355779234),(1335,3210116313278843133972),(1336,27808430166941764950343700),(1337,3210102802481169088534),(1338,1720444885033214017),(1339,68009198625294443101831325),(1340,7121271974300132548756),(1341,869298094524858513),(1342,170428664692761),(1343,7084252354570109820981),(1344,14905446628855839596585),(1345,250079908047615781915729231880),(1346,170427859386390),(1347,1540278906014556182),(1348,4686035995257544867872),(1349,828750302903738501),(1350,16711491737),(1351,13134568226422339821604),(1352,1400652473018236948),(1353,170428664815654),(1354,19647332235247982129479712),(1355,572025878662783005),(1356,13134568225872583925796),(1357,1400667318371532822),(1358,9408708773487171616928),(1359,2398355979149968146454),(1360,58337681387915715420618897),(1361,421967749342159459622477478531062644752388),(1362,13959225353),(1363,123708347285640),(1364,1116979029519540358),(1365,631417429234187251788138356884),(1366,140202833797310),(1367,1720444884026638401),(1368,3468402264857574031380),(1369,123709823754400),(1370,1139547060267884750),(1371,170428463538214),(1372,15101100168),(1373,125908041703600),(1374,139103322087584),(1375,123709488226464),(1376,1013430327111319709),(1377,4685909893919564873760),(1378,124833028351989302738337814),(1379,1855533629716447300),(1380,1144052858179518559),(1381,136904700715105),(1382,17114652894),(1383,140200484675759),(1384,15973753008),(1385,1067447680156934276),(1386,140202833797270),(1387,8301827554674377588872),(1388,1139516821281816738),(1389,12544348966810663952413),(1390,170430141284371),(1391,572024229797994543),(1392,1396256087116570646),(1393,170430141308966),(1394,1116978479696093205),(1395,314466089898014508338383159316),(1396,9408956492909435797708),(1397,1148554258851397822),(1398,103374594950228149008539670),(1399,3394583749617892139028),(1400,108313439338637),(1401,13208337187768711561257),(1402,17114521807),(1403,8302030241949530955840),(1404,1396163716596441095),(1405,1026937276561686660),(1406,119688268305299409180672066),(1407,14130629332913497522198),(1408,12987070831176964505632),(1409,208924121587772),(1410,1711436584052031547),(1411,136354475008087),(1412,170432825565209),(1413,11363649242107862130708),(1414,1387164214124421140),(1415,32039854998555396720312336),(1416,68916594074382001775902852),(1417,15503966423),(1418,170427591024662),(1419,114859759342597481028755488),(1420,1711436584052072507),(1421,1585320401457348633),(1422,1135026966690889852),(1423,45641635600347819841929248),(1424,7822122094977765023765),(1425,1639378441399312433),(1426,140203236393136),(1427,15973802199),(1428,17114652887),(1429,108312969494662),(1430,10920940888539839766533),(1431,1013430876397641881),(1432,4686036001307006148633),(1433,8744747577974843482260),(1434,175926222913568),(1435,18135842874288826065534996),(1436,257511174986999933356833144849),(1437,140203236311206),(1438,153933775577108),(1439,14020462341507165143132),(1440,869294244623491205),(1441,1026937277233332422),(1442,31132238211055851418157078),(1443,12618969110132251762695),(1444,572010483352510493),(1445,936857587298787463),(1446,31435871780650793260335126),(1447,1932061834005872648),(1448,17114316975),(1449,136349642924065),(1450,4685896368825353682976),(1451,8486331029157569429638),(1452,170428664791062),(1453,170428664791065),(1454,292766964483596310),(1455,1396172513696170031),(1456,11363577191111095369757),(1457,16979918888),(1458,140202431144134),(1459,12544240884268098854917),(1460,14020088513050138124341),(1461,1396163717401845785),(1462,106389051217826614702506001),(1463,238052790673433),(1464,1035950524204638342),(1465,127004868395079),(1466,1544804499364626494),(1467,1724947384947671100),(1468,1724948484660625468),(1469,38388006895683748747452445),(1470,139102986404013),(1471,7121298999747529646233),(1472,828750302635262087),(1473,106114214813720),(1474,28413151353713248545513494),(1475,869299194305118383),(1476,85839452097665674579779604),(1477,15839535280),(1478,1540353673946374166),(1479,15101313184),(1480,1540278906820018201),(1481,1535760461839351828),(1482,169328817643540),(1483,1441187619047702557),(1484,1013431976714281113),(1485,14899929223),(1486,12986944727638283100185),(1487,1148541614803312848),(1488,170430141308981),(1489,13154525320),(1490,10330613566177009647636),(1491,140202632265903),(1492,12544222866020157857817),(1493,103674170474820404517765152),(1494,15503909030),(1495,16711688373),(1496,68010194857511880233263124),(1497,436899747228958749),(1498,1013430876397346969),(1499,123709958095008),(1500,14093884498193632993367),(1501,170430141186086),(1502,8302034753246813757597),(1503,828750302635253896),(1504,139103322153120),(1505,1139540462862344349),(1506,1387155418836803613),(1507,828755250437603476),(1508,123709689569415),(1509,127008694263941),(1510,15100272673),(1511,16711999623),(1512,2924853),(1513,1013431975707672733),(1514,1400689311288770625),(1515,16711688345),(1516,14430101654),(1517,1396172513494868009),(1518,4685909895569302102041),(1519,36875853429412795251048468),(1520,123709823385745),(1521,175928370536496),(1522,1400686560898859058),(1523,11363464594523139973161),(1524,314465182133603519358027825172),(1525,9408974511706863960236),(1526,140202632405182),(1527,2398355985747843219478),(1528,123709823778911),(1529,11806208975237504303121),(1530,123709353894045),(1531,562985691106295840),(1532,1950115267661439017),(1533,2941237),(1534,114362498228377),(1535,1261021641035620360),(1536,11363649245956354154516),(1537,1585320401457250329),(1538,1585381974309847072),(1539,492749102924242514252317917318),(1540,1139540463197847709),(1541,1148548759749607598),(1542,15089914069593136472110),(1543,2150098843603384418182525842767876),(1544,1052373858783932616013489971204),(1545,262474118076930293647676858374),(1546,1396185710385864745),(1547,1062975419496824969),(1548,238050106417205),(1549,11474343244840013709350),(1550,1860157076916592705),(1551,435579043897361968613270922097335309008913),(1552,11806353092076256960529),(1553,564555066070044689668406050948),(1554,119989023840511190087385094),(1555,15101116612),(1556,869299194304921649),(1557,1720444884832075841),(1558,93091014645392451370721300),(1559,1135030259721953367),(1560,74960189938588396257722502),(1561,9298172442926567227516),(1562,38386863053417298377572372),(1563,136354543050768),(1564,123708212846745),(1565,981897982156111924),(1566,981897982156013608),(1567,14905446628856040898589),(1568,14020088505352482988085),(1569,2072663),(1570,14905446628856040955950),(1571,1945608371646890016),(1572,810733705034899477),(1573,123160269340877),(1574,3210026236889658556445),(1575,6862949995027451101320),(1576,1013398437112578076),(1577,1932097572764876865),(1578,1148544363179597958),(1579,140201692627119),(1580,68916594024816563794845828),(1581,11363649248705133297709),(1582,9408956494008477286557),(1583,1387164214594281513),(1586,9408956494009484419229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753632,get4 s2753632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3186188830b1055 0x1b7a631c0d70891 0x121a16cc2f105b2 0x35c1e446df8412) (w 0x264c34a87351616 0x319e16a86bb0d7e 0x294e0978a531729 0x31a6166830d0755)) (q (w 0x264c476890d05d5 0x2436097866f0cda 0x1b0236fc1150dbd 0x208e08a8b6b1046) (w 0xb5408a8a370ee5 0x28de08687268ee7 0xe4a60ec8ef1839 0x9421c9c24d049e))) (q (q (w 0x2aa128c36311be 0x9345284c6b8126 0x19545968b0a94a3 0x5ac54c872d0d2e) (w 0x82416a859103d6 0x1a5e32a89ca82d7 0xce406687671749 0x17bc60d476785aa)) (q (w 0x1ff2596ca7305f6 0x17cc5964c1b8436 0x1cdc3fb453b8a76 0xbc2636c2fd165b) (w 0x14945664bd197a2 0x2bc657880aa98df 0x334638c10d14a5 0x31d6083890c98e7)))) (q (q (q (w 0x14ee104810d0a75 0xe5a548ca9116d5 0x1ce263bc2b30d9a 0xb5446546978d2e) (w 0x23b41ec8aec8e73 0x804336858b11de 0x232e0868a650266 0xe7239cc3770e71)) (q (w 0x1e1c4e04aed854e 0x1e1e1c581151216 0xfe21bec37d15d9 0xb643ae490b80f2) (w 0xe7a16cc1eb1396 0x18aa3aec33d055a 0x6441d8428f851e 0x344062864a8c57))) (q (q (w 0x121c2bd84a48c97 0x43448c49c191da 0x31e628f878695db 0x225cbc339172d) (w 0x129263dc46708da 0x201a085c10b07be 0x190c35343df890a 0x31e446744a5856a)) (q (w 0x196419682e88d4f 0x84c346868b03e2 0x2b7417c811718b6 0xb5436186551416) (w 0x1a2e2e485868427 0x622346c1c50aa5 0x35409741838306 0x11b42eb82708313))))) (q (q (q (q (w 0x2f2138c24d080e 0x80c60748078ec2 0x2bf426780e095bb 0x303e01386450dd2) (w 0x161a042c4270109 0x188a50ac589142a 0x36c26f82eb127e 0x2e4c56d4c7d868e)) (q (w 0x25144744adb81b6 0xb5433489189727 0x13a6274893098ff 0x32060ce819b0f05) (w 0x20ca5bec36316f9 0x2272641c83100be 0xf942554c859886 0x20562938814990f))) (q (q (w 0x2ffa643c527190d 0x1bdc6134bff80c6 0x3c0098009077e 0x322e2378c3a9913) (w 0x13a2597c46f165d 0x10546444c8d8a46 0x323455e8abf1913 0x4744ac4c8f8396)) (q (w 0x1bdc64786e09923 0x25741ff46e1991a 0x1b845e4800f0a4e 0x247a370cc8d0dee) (w 0x1b840068415023a 0x2642370cc8d191e 0xfa425883e9009a 0x23a4134809892bb)))) (q (q (q (w 0x1b044c9868714aa 0x1d5416a8b090d76 0x54082838b0c06 0x1b2439086ef0eae) (w 0x714281895d0e96 0x2af4235854f039a 0x1b8420b84f70c02 0x4c0048c8f004e)) (q (w 0x174c1f68586802b 0x4cc00d812e84d3 0x180e58c869c8ba7 0xe45234687962e) (w 0x1b265b3812f026a 0x2f9a370cc61107d 0xaac5874721868a 0x25761e084aa8eaf))) (q (q (w 0x22424a7c94f0c59 0x168444949918b42 0x101c214867a948f 0x2a4616a8a908cf7) (w 0x16325e4cacd11a1 0x2f9e3f883e703c2 0x324e297852d1875 0x1fd264ac191171d)) (q (w 0x14e44fb89e1179a 0xcec306837905aa 0x17f42fb87551012 0x14e600680070022) (w 0x96612c82531815 0x1e1439e82090a71 0x1c00883130dd6 0x964406860b001a)))))) (q (q (q (q (q (w 0x1c00887110b76 0x1a5c3fb4259801a 0xcec39e85f90dda 0x1bac3aa878505aa) (w 0x1c00883130616 0x182c2fb8809001a 0x1c008871104b2 0x2fec1444259801a)) (q (w 0xdc419d85a71406 0x7ac02f89371012 0x343aa816b0b22 0x1bba29cc011000e) (w 0x1bac29c86978bf6 0x1fc4388860b0626 0x1c00685fd04b2 0x4434b45398022))) (q (q (w 0x1fd6402800d000e 0xcec306894f1405 0x7ac3fa805f1012 0x16ec30583130dd6) (w 0x306c406858906f2 0x1c440f085390ffa 0x17f43aa82590fe2 0x44003800d100a)) (q (w 0x9642fc87f884b3 0x309212cc79d100a 0x120424845398196 0x1fd64d587da8dd7) (w 0x21e23fcc4f11565 0x3400880070c16 0x1ff418888788ffb 0x34008879d04b2)))) (q (q (q (w 0x2a3c22447fd800e 0x20360f8899311c6 0xb543568c110d65 0x29ae5358b90929f) (w 0x154a547c4f50935 0x29e2559c52309ce 0x1e7412c830301de 0xcec5f74a7983be)) (q (w 0x34c3244bfb85aa 0x67c0c440c7818e 0x302e2938b9a81a7 0x2682608c5231735) (w 0x11ec45c49a18342 0x22e6082872688f7 0x13ac449892b10c1 0x23a260dc4f909ea))) (q (q (w 0x1892612c47d14d6 0x1c2264bc6cd11f2 0xd1c56d47098372 0x32664778ae295b7) (w 0x2a121f6c3ed0d15 0xcec54a468b8412 0x2a5663d8400950b 0x326e27e84ed0011)) (q (w 0x102c64ec533095d 0x156c30b4c9f880e 0x2ec05f81769943 0x3341a382f09947) (w 0x6042608164994b 0x13061998adc82cb 0x602223c44707c5 0x27aa0bcc17906d6))))) (q (q (q (q (w 0x6b41cf41818bda 0x7ac650436b8682 0x328629184ae93d7 0x2d5a613c3e7184d) (w 0x2a3a182c241060a 0x17dc46a4a8f81e2 0x6a40668a32994f 0x112c3164ca985aa)) (q (w 0x10c48a8c0f13fa 0x138436580210192 0xe6c5428a3317de 0x183416a89e11512) (w 0x10e1a083791952 0xd325f9c1a117e5 0xf9400445b78b6e 0x10ac61d46f78dee))) (q (q (w 0x27f2228c4bf08a2 0x32a6630880116f2 0x12b2370c6e10c15 0x23742a78139089e) (w 0x13e40484cab8a4e 0x3b40a140918816 0x2b5409c8b8e995b 0xa8c04e4caf8a52)) (q (w 0x32c626f89048547 0xe5c1048c990d95 0xd0410d83771072 0x1e0415985f71082) (w 0x1f040c889a50392 0x11bc4078bb50ab2 0x20cc4218537151a 0x177410d886c9933)))) (q (q (q (w 0x32642288431086e 0x1494294852b1876 0x236c4184c999086 0x1ddc27a81151312) (w 0x131c28189fd1952 0x182c5eb882b1932 0x21042798c829313 0x182a4c4c49d1312)) (q (w 0x131c2818c991952 0x30ec27c85711082 0x262441984bf0a4e 0x26260e48be08ae3) (w 0x20cc37082b31341 0x23742378c3b0a46 0x2a344078c990ab2 0x2f862b889890f02))) (q (q (w 0x26944fe896317e5 0x140c29b838b17c2 0x1e04546880f1932 0x15c64bc85711312) (w 0x1d524d2c139095d 0x8246364be18232 0x2b3431b88390b76 0x203c2b885f9106e)) (q (w 0x4546308377151a 0x13cc4984bf38c16 0x26844208c8309e7 0xacc24e8bf31086) (w 0x1e6c3c0860b18c2 0x2686546880f0ae2 0x268441989a5171d 0x2f822b8c5710c16))))))) (q (q (q (q (q (q (w 0x24242a049a18236 0x202c2428be4934b 0xa8412e448585ba 0x2f962168c9297c3) (w 0x1b725f9c9091809 0x29ea36ec6c30242 0x11a46454a7b8382 0x31b627c8c3a980b)) (q (w 0x2afc5e982570aa5 0x15642918c0484af 0x148c6364bd38aa6 0x71455f825717a6) (w 0x3016294863684af 0xdbc41c8b2d14bd 0x15c43d0863b0f0a 0x20dc60285bb0a52))) (q (q (w 0x2cb62fc8933101e 0x19d42c08aa50255 0x41435f86c10e6a 0x312423a81930c82) (w 0x8242c882570f82 0x20c4305830f101e 0x17e441b855b0bf6 0x95e2b887a11072)) (q (w 0x203c418847d13b1 0x20cc41c85fb1266 0x9f45f0425784ae 0x9f619185e70bca) (w 0xafe2ee82bf0bad 0x173453680970a61 0x25e31c863b0756 0x111404a83c51285)))) (q (q (q (w 0x1c640c7848f0a7a 0x1c1c47686891292 0x2ac446d84b50e1e 0x16dc08383251876) (w 0xdbc1c688df14da 0x29ec3c081b5012e 0x20d43ef883b105a 0x2d4204ac83308fa)) (q (w 0x134c04a4097871e 0x17e441b8977106a 0x20c43ef809706a6 0x1e0204ac7a10bf6) (w 0x71440782c517fe 0x1c3c33b80950cc2 0x25c1a9883111b6 0x41c41f85fb0fbe))) (q (q (w 0x29da04ac8330f42 0x18ec41a838d14da 0x25c04a85030a1e 0x29b204ac7df1066) (w 0x6f403383ad071a 0x1f7c04b8353012a 0x25e1a983ae812b 0x15620c7c2db15b9)) (q (w 0x11d4295852518da 0x25a162c1c5171e 0x1e0431c82d10b9e 0x19b43618727143a) (w 0x143c46d84870e1e 0x82441a810d0fbe 0x86c41c85fb1062 0xc443d08833058a))))) (q (q (q (q (w 0x20fc04a830f101e 0x7043368a20891f 0x824287848f090e 0xb1441a821b1072) (w 0xc4440787a1021a 0x20fc4198095061e 0x1fdc2fc8836812b 0x18e42dd85c71072)) (q (w 0x2994336836f135a 0x1e0408280630e4e 0x2cb441a81910382 0x1fda162c83f012a) (w 0x23bc4d68a1d0cfa 0x2c462c8400891f 0x16c168847900de 0x19b439381330f02))) (q (q (w 0x20e42fc8837091e 0x67c16285fb0436 0x2540828b2d106a 0x226c5f242c5907e) (w 0x14c63ef85c7159a 0x14c441c82090589 0x24cc4074095812a 0x19a04ac83f012a)) (q (w 0x1b843d0406790ce 0x25641f8395012a 0x20fa033c1bd00cd 0xf0c5d142c58bf6) (w 0x29045d4805b0f02 0x123c33686f9026a 0x20c462485f9106e 0x6ac187880f058a)))) (q (q (q (w 0xc443d080950f82 0x20e459688351456 0x1c12298c83f0a62 0xc443d0810d0a1e) (w 0x20cc41f80950c16 0x123c37c45818a62 0x312440788370922 0xc3c2fc84df08fa)) (q (w 0x1e842fd860b1062 0x20e42c088350ae2 0x1f0441f89770436 0x2562988833012a) (w 0x187431085a70695 0x40c1c183890eda 0x59c2698ab110be 0x17ec38288371062))) (q (q (w 0x20ec286810d0bf2 0x1e844bb860d072a 0x254421883f0622 0xd2e59888388207) (w 0xd2a15fc2bf0bcd 0xc3c40789770f0a 0x25442183110f42 0x40e41f81031066)) (q (w 0x18b43bd86dd0eed 0x40e0818a2a8697 0x210a1c4c8c311ad 0x28e2247c0950f0e) (w 0x14c62c3858900b2 0x95c2c0c9330f09 0x2544218103106a 0x147c2474103907e)))))) (q (q (q (q (q (w 0x25442181031066 0x40e2368aba812b 0xa8a12bcc93095d 0x144c4c742a388b2) (w 0x11442a68b8e88b3 0x113e22788ea891f 0x1592247c48f1069 0xbe430e857d0be6)) (q (w 0x252447c89ad15c2 0x1c8c38d87190d86 0x1e0441b81b90a8a 0x17ec23c88310bf2) (w 0x131c22d83e71072 0x2544158977091e 0x18dc2dd863b06de 0x20fc22884af01fe))) (q (q (w 0x20fa2b2cb6507b2 0xaac35145cd8436 0x10141ce8b19162e 0xaae36a88f90eb6) (w 0x2534391871b0a16 0x142e23e81b90a8a 0x20b428584790f01 0x25dc263845b1076)) (q (w 0x12d424780951056 0x114441f863b06de 0x1c6a285c5651066 0x6e42a287230556) (w 0x20e41ed84790f02 0x20ec416850b0b9a 0x20ac24784c708b6 0x18ec1b784b5012a)))) (q (q (q (w 0x25dc2b2883308a2 0x17ec41842ab907e 0x17e441b883f0556 0x116c3ac42ab907e) (w 0x183404a882b091e 0x20fc4bb82ab1086 0x2aba155c42b14ce 0x144c60144518a26)) (q (w 0x12b637b84ac891f 0x18ba285cb2b07f9 0xaac2a9428f851e 0xfc425845458aae) (w 0x159616885e287e3 0x30ea2e6c5131635 0x24c22f1c5230a4e 0xa7c04e46418a52))) (q (q (w 0x19f61bc8c208cc3 0x6fc00280ed0121 0x1f41f38afa8123 0x209c18987b88dbb) (w 0x7641f3850a8dc3 0xc8c13982948a17 0x1eac06687ca84e7 0x17c3d542959066)) (q (w 0x17c40c43238f52 0x36c36c4705902e 0x11f456d46b18d62 0x223c02f889c8db3) (w 0x139c2788c3c8eb3 0xdae159836a8edb 0x1e1e1e083bf07f9 0xcfc1cc82670c3d))))) (q (q (q (q (w 0x1f0629185568733 0x219e27384f10ec5 0x11f40868a9b05f9 0x250e2fb8c849187) (w 0x2124a6cb8304b1 0x6ec52e408584de 0x7860f0829a84df 0x1ac2139c27304f9)) (q (w 0xb541e4427d868e 0xf26219867a8537 0x2ce233dc59113d5 0x9243ab46b18566) (w 0xb664c982d88493 0x1a1a124c2490561 0xa5c04e42b18d8a 0x2c92054c0b10152))) (q (q (w 0x354420429788ea 0x12e417d46878f72 0x72c5c744b985aa 0x1d5c25f89728eaf) (w 0xc9447e498f8396 0xf0c2da49d98f76 0x26ee4dd8a348b6b 0xa3a4f5c89b1649)) (q (w 0x184c3a784050a2a 0x26dc1e78c88851f 0x24b21f6cc2707da 0x2482309ca7512c6) (w 0xc7c17c474f868e 0x3cc2e2431f8642 0x24862758b988643 0x253c00f801b0c2d)))) (q (q (q (w 0x8241368a03045e 0x6e0f5855b05aa 0x30aa4b1c5291735 0xdce0d4837906e6) (w 0x136c2668209088d 0x2be417d8b910942 0x252447788ed0922 0x43423e866f0cda)) (q (w 0x128250ec0d505aa 0x4345c88447888e 0x15e45ba8b909443 0x278c37445798af6) (w 0x12f433a8a170d72 0xdea25ec6bb0d82 0x288c4744a2b86fe 0x35433686ad025e))) (q (q (w 0xc445b088589447 0x29762378b1c9473 0x2242532c3150c15 0x2b72533c5fb11b2) (w 0x25a417e814f04ca 0x23bc33f816d05ce 0x1ad43b08197063a 0x7ac42c83910d5a)) (q (w 0x231437083111472 0x36c3dc82d510f6 0x5c305836f0faa 0x17e420982a1116a) (w 0x3fc08c86370c76 0x2c7449084af1736 0x155c263842b089e 0x224429488090aa6)))))))) (q (q (q (q (q (q (q (w 0x209a150c7b90bf6 0x1b341cb82b3151a 0xddc18ecb611326 0x1f5442c87950ec2) (w 0x6440df81cb0392 0x1ee42fd88910542 0x291435a42a185aa 0x29a449988268723)) (q (w 0x25b4337899312ea 0x1f545338859020a 0x2c7422785568827 0x1a3427584f9038a) (w 0x17ec448444f8a52 0x216422784130d1b 0xa844bc441394ce 0xa8420989788543))) (q (q (w 0x155c0c88a588543 0x104e15088d106f2 0xb543b0831d0f29 0x104c3dc89790392) (w 0x1f5415088d106f2 0x210218ec5570322 0x72c2fe87b914ae 0xa84468831d10b2)) (q (w 0x216218ec5570322 0x209c370830f11b2 0x182c2fd889112f2 0x113e16a8a328827) (w 0x22d450d821b1179 0xc4442c8ba10bf2 0x227c4bc84130c16 0xa862fd88910542)))) (q (q (q (w 0x2b2408a838b10bd 0x1a3415088d1113e 0x6fc2a4831c8d1b 0x131c2fd88910d1a) (w 0xe5c15285e6863b 0x2d840cb89930d9a 0x13e421b87d50ec2 0x155c3e08527163a)) (q (w 0xe2c1888859063a 0x1a3416a82a111a2 0xc2c42085fb1122 0x264c63b431d8c16) (w 0x6440e48b610f2a 0x2ed42ac87d50ec2 0xc4442c8413063a 0xb5415088d10716))) (q (q (w 0x2244305830b1082 0x328452e431d8bf6 0x148c52e45498272 0x182c65585490aa6) (w 0xbe22a4c31d0d1a 0x2b0407f87d50cd2 0x153461982d5095e 0xc742a485470856)) (q (w 0xe2c34685fb1122 0xc4418588591082 0xa8615088d10c16 0x2d0a18ec0731959) (w 0xa6a1fbc3f70862 0x1aec4c98b0b01a2 0x10ae35f87350d2a 0x25e416a854785f6))))) (q (q (q (q (w 0xa843dc85f9116a 0x1ee408284130412 0x11f44ef45498542 0x25d41ec889f0d5a) (w 0x29a44488a130f0a 0x87c2fd8bcf12f2 0x22f415087b90826 0x26f455c42a18a92)) (q (w 0x1b0c36a82208a93 0x153610486848443 0x12e2334c2a11199 0x30ba25cc10d0412) (w 0x17e445a46858cd2 0x4c411189748d1b 0x28f438786770caa 0x11f408680d511b6))) (q (q (w 0xf1c4a7422385aa 0x233450d868c8f83 0x8245dd8841104e 0x1a3642082d5104e) (w 0x14341ec8b3b11a1 0x202c31f84a30402 0xbb435688ef11da 0x22ac23e81110196)) (q (w 0x2f22088c2d50cd2 0x19a445585030a1a 0x28b41ec858c8c7f 0xb5417686ad11da) (w 0x2dfa404c8bd0c7e 0xcac62288590622 0x195417c82e906de 0x45446d870f0d86)))) (q (q (q (w 0x36c06e87d50c92 0x81c10188090d0e 0x233443d88c50402 0x22f4088863f05aa) (w 0xb5423e84211082 0x210434688bd0c7e 0x209c4668a69104e 0x171c09441119252)) (q (w 0xc4606a87128407 0xb0646682c10221 0x138c3ca44218de2 0x1c4c51e81b50402) (w 0xc3c16a810d0d0a 0xb0406a842110b2 0x233433488ab08fa 0x44646689790222))) (q (q (w 0x20f2160c5ab1199 0x46438b442187ce 0x19a445544e38236 0xfe663d83f88c7f) (w 0x9142edc5db164d 0x2d5a334cb57005a 0x58a334c66907ce 0x2a72342c4af0986)) (q (w 0x46456a468d8606 0x202616288308e27 0xcfc2d38c97073d 0x3c40a5439f855a) (w 0x9fc21d85b89083 0x217e2818b1a8877 0x202243dc1b71601 0x1834615492189a6)))))) (q (q (q (q (q (w 0x2cec2c588430b76 0x1c1c3ba84a307b2 0x162e04a882b12ee 0x254092821f14c9) (w 0xcc416d8bee92d3 0x277e0868a1892f3 0x23bc4768a8705f1 0x15dc3bd8c2a9433)) (q (w 0x15e417e88c30d86 0x15de1bc810d08fa 0x204c34f873f0b29 0xf8a2bcc60d0d76) (w 0x804023858b1026 0x87c416857905fa 0x146c1bc810d08fa 0x15dc41c88c70a2a))) (q (q (w 0x20ec00e89770c1a 0x15ba023c0951056 0xbe41478c2b05b6 0x1b0c40987790732) (w 0x1c1c50b86cb0eca 0x128c50c88c30e1e 0xde428d8577008e 0x25dc416860d118e)) (q (w 0x17ec418801d08fa 0x43404a882b1076 0x210a023c5710f42 0x1b1a023c0470436) (w 0x1a743508645018e 0xb7416d82f50732 0x84410785750d4a 0x2d62147c8f91292)))) (q (q (q (w 0x20e453e828f0bda 0x1b543618677008e 0x20b45c8870f0e0e 0x20c400e847d12ee) (w 0x254415883b0bf6 0x762b887a1021a 0x1f1c023c2391715 0x182c2fc847512ca)) (q (w 0x7600e83d90bf6 0x203c2b889690f41 0x28d200ec01d051f 0x30ec25585f908aa) (w 0x153c4bb861909d6 0xb6e00e88330bc6 0x73c2dc82cf1715 0x2a24421863b14a2))) (q (q (w 0xb6c400828f0bf2 0x15142a78191098e 0x20ac4bb86190bc6 0x744198571012a) (w 0x10dc0238ab8851f 0x17840ab40478862 0x2e2c35085a30cf2 0x1a6c1528b150682)) (q (w 0xe741cd81010316 0x1b54361868911f2 0x4144bc877b0eea 0x210c306837f13fa) (w 0x153c0c885030a52 0x25dc41d804717a6 0x15c43d080951056 0x20dc2fd8831051e))))) (q (q (q (q (w 0x74419860b0bf2 0x11d42b8809514ca 0x40606386a0803b 0x10020abc07507a1) (w 0x16e415585e70472 0x2fc1eb8a51098a 0x95c2fd85f90c76 0x186404a860b1926)) (q (w 0x144c484428f92ee 0x3fc4d087a10b9a 0x134c04a882b06f2 0x20d44bb82c51062) (w 0x69450742ab803a 0x134c15584af0a06 0x183416283791062 0x1f7c37b828f1086))) (q (q (w 0x20ac4bb801d106a 0xa3e1f48755012a 0x7442182ab193d 0x53406042db851e) (w 0x2bbc344818b0186 0x217c3918377020a 0x25dc26985030952 0x20d404a882b036e)) (q (w 0x10ec651418b803a 0x1ec11c81d50bce 0x2bbc51d89010802 0x2ec05f836f04e6) (w 0x6dc0c584af0c76 0x2a3426985f90f42 0x11b416d88090c16 0x1f7c1f48755051e)))) (q (q (q (w 0x25441589770c32 0x16b20c5c01d106a 0x2bec649823908da 0x182c2fd85f90956) (w 0x210c15584b083ab 0x11620c5c18b03aa 0x116c23c87810372 0x134c04a882b005a)) (q (w 0x20d44bb82c51062 0x140c50741b9803a 0x25441583790c1a 0x25dc162883109a6) (w 0x11ca0eac01d106a 0xc1401b845908b6 0xb1441884d30626 0xf9c00e883512ee))) (q (q (w 0x6e60c580750372 0x472139c20f0b05 0xc00284af0372 0x55a0dcc18b03aa) (w 0x6e20eac00918f6 0x20d404a882b034a 0x47412b41b9803a 0x2a3457a81d50816)) (q (w 0x1400181b91086 0x24844bb418b8316 0x7b20dcc01d106a 0x16a432488310b22) (w 0x2d41578113058a 0x82417b82fd0be2 0x190c10d87431072 0x23e41ce8a81054e))))))) (q (q (q (q (q (q (w 0xcfc36a86c311c6 0x2544391871b0662 0x25dc416883b13e2 0x6940c5880f0372) (w 0x20ac1bb801d106a 0x140c6498417012a 0x27f46298778816b 0x7441a80b51086)) (q (w 0x6e404a882b12ee 0x16c52740b58a06 0xfa403c8c068373 0x16441048b4c83ab) (w 0xf641f388390ab6 0x12bc07f83770956 0x25441585f9106e 0x2d605a818b101e))) (q (q (w 0xcfc156892f0d35 0x25424f882a8317 0x7441a897709a6 0x20c405a883308fa) (w 0xde41db401d858a 0x2d626c8b9c812b 0x1da41388c3903f5 0xee212bc20d079e)) (q (w 0x239c08383df0ba6 0x20fa138c50f033e 0x9fc569401d803a 0xaae20a86f6851f) (w 0x29c057842f0125 0x2e52049c24d057a 0x1a3400e40af81b6 0x5ce06d8172857b)))) (q (q (q (w 0x27aa162ca4d0039 0x255417542db88ea 0xbd606d82d50672 0x3a182c35f0039) (w 0x3821afcc111816 0x2fbc010810f0226 0xddc16a8a851466 0x19541108a0281c3)) (q (w 0xe662978ae88443 0x63a1dbc11b07e1 0x444448418f85ba 0x2ebc00e42dd913e) (w 0x2c2c3e0867a87a3 0x18c15b43e385aa 0xfc62698490856f 0x12820ebc0d503ad))) (q (q (w 0x11f40868b6b0306 0x23b438186770d86 0x60e06a89130df2 0x24cc4ba85f90b31) (w 0xb4423c8b3e885f 0x12443c584558bd6 0x19d44d1876f1482 0x206421786b50caa)) (q (w 0x35449984d30306 0x1ab44778b08885f 0x10bc2fb82dc88e7 0x14561048546885f) (w 0x28da2a2cc791105 0x8243c482fb11e2 0x80c1d7888905a2 0x22c3c44547821a))))) (q (q (q (q (w 0x53439380c302ee 0x17d433a812f0f92 0x1b040cf850f1046 0x151c1b788df16d6) (w 0xb5449988170fda 0x11e462b408b821a 0x1c9c3e4878906a6 0x1b044c986750e9e)) (q (w 0x222410482fb0d76 0xb7404583a70406 0x4342a288930bee 0x1fb4441881705aa) (w 0x17ec3058933085e 0x1aac15b408b87a2 0x8bc2cb82670cd6 0x1ed4136842b0036))) (q (q (w 0xb540f5859102d6 0xf7445a42678412 0xade1ca820904ce 0x22dc1a9c0d507c5) (w 0xa942a643dd9126 0x82432b88b8885f 0xb44217878f05aa 0x21841a987e6885f)) (q (w 0x16ec21785e708da 0x17ec31d86390a5a 0x2f6a217caf50bf2 0x23d22a3c2d50856) (w 0x151c443878f036a 0x18d423c84af01fe 0xdbc1d185df0bce 0x6d62fc85fb085e)))) (q (q (q (w 0x1f1c05880510545 0xb4423c80ad0bca 0x1b0433a8a410f1e 0xb5410480d50976) (w 0x168c21d816b110e 0x17dc15b83dd036a 0x6d630585f90bf6 0x29041f884550f21)) (q (w 0x195433a89a30ede 0xb542698b0b0d6a 0x222445788bd01aa 0x17e42fd85f7036a) (w 0x2a8a0dac9330f0a 0x264c47788e9068a 0x12041e3866f0cda 0x21bc0c483870702))) (q (q (w 0x67c0828aef14e2 0xade26980d505aa 0x205c40e881f104e 0x17e43c281b51042) (w 0x9c04585f70bf6 0x12ea045c3d11266 0x6d616a82090856 0x17ec44487851105)) (q (w 0x1c8449f89d288ab 0x4542878a3c8a8f 0x1eba2b7c7b10412 0x2f5c04585718bf2) (w 0x15de2fd87a88aeb 0x121406e83830409 0x16441f1826d13ee 0xb540f582090ab6)))))) (q (q (q (q (q (w 0xb8c5e78b72890b 0x14343bf84850f62 0x134c2a387b308fa 0xb542fb87b90c1a) (w 0xe411242e38f3e 0x32c06e82fb045e 0x16441f18a1b04da 0x1eac3c287b10412)) (q (w 0x1e7c0f587b305c6 0x30a42a6403985aa 0x18e44e585bb0656 0x24dc06e836f129e) (w 0x86c3d8859107c6 0x1e7c16a80390f76 0x2eea01cc5771266 0x89616a82091436))) (q (q (w 0x2f5c04580390ae9 0x15844f2403987a2 0xd1c63e82a517be 0x16c3cc8c490bce) (w 0x23f455c84f9086e 0x157c1fb8453137a 0x11d42ac84bf05be 0x18342b887a905aa)) (q (w 0x1ea4191847d0542 0x22e3d58b8f0f3e 0x160447e8437057d 0x12fc314808b157e) (w 0x17ec5c784750ab2 0x8943d7408b9266 0x27ac2fc87ab0f62 0x1ea404587bb0a52)))) (q (q (q (w 0x11d45c7879f0bf6 0x22e3ce87ad1266 0x26f45b880511571 0x88c450405188ea) (w 0x14410d88931052 0x17e41fb8b8f0a06 0x22fa136c4750ab2 0xf9c294882907ba)) (q (w 0x15642fc83f704da 0x228a136c475171e 0x3542fc88a507c6 0x22b4442881b0436) (w 0x17ec045893304da 0x9b65eb83d10072 0x28d2171c0d51561 0xb8c43084570bf2))) (q (q (w 0x156425f84c70a06 0x250c0868b8f08ea 0xe443a744858bf6 0x1e243e480cd034e) (w 0x179c02d82d105c6 0x10c421b82a11572 0x121455e84f109f2 0x2e3c28182d5021a)) (q (w 0xb8e23a8559098e 0x19fc0d38b890651 0xe9c53686b50f16 0xd1c3a783a305a2) (w 0xa843e582950bce 0xb7c55e84f9086e 0x11d42ac84c70c16 0x66c09541a78fe2))))) (q (q (q (q (w 0x1b043c586750337 0x41458482d100b6 0x220c2f283ff01aa 0x1c942fd845708a6) (w 0x12fc16a82e3034e 0x69e5c784750ab2 0xfdc15f84370555 0x2afc2fc85810bf6)) (q (w 0x2e3c2ac84bf034e 0x22920d3c62908ea 0x17e445182670f0a 0x228a14ac81b072a) (w 0xbec21582bf8bf2 0x43440d82d50412 0xf645358b0a85c7 0x228c50980d508fa))) (q (q (w 0x17ec2fc8bcf110a 0xa5444a82e3114a 0x24cc0d3881b05aa 0x2f5c1e880390116) (w 0x144c573403984da 0x69e1188b088117 0x206c40c8183102d 0x134c23e86d08463)) (q (w 0x31f2136c19101aa 0x124c50e42958b46 0x35423e812f0cde 0xb8e08382df0322) (w 0x3341a3838b1521 0x221444981c50f92 0x151444942e385c6 0x9b601c82e304da)))) (q (q (q (w 0x2264584821b1141 0x35435683e311de 0x225c44182d514aa 0x1d4c50e42e38b32) (w 0xe8e16a847d0fca 0x224c16d82031109 0x19b21d3c7ed1112 0x1e221d1c7e50746)) (q (w 0x7140e08885146e 0x19b4356874f0f92 0x18a413641c185aa 0x23bc17d8209074e) (w 0xb5408683a30382 0x17dc16e82e30322 0xf720e0c0390bf2 0x5ac13385a3085e))) (q (q (w 0x4145114267872a 0x99c44384bb11de 0x182c1d283a90412 0x4140c4426785aa) (w 0x35458586b50cea 0x6441338455115e 0x62616a8785093a 0x1ad408280631489)) (q (w 0x3540e68b0b0f22 0x64422a88af114a 0x251425d426785aa 0x228c0e287cf0e9e) (w 0x6241338209036a 0x62616a8785093a 0x224445a83531179 0x17dc0e087850312))))))))) (q (q (q (q (q (q (q (q (w 0xada0c4c5f90072 0x6d641388171042 0x31f43068aad1051 0x7145c587bf0b46) (w 0xea41d281b51036 0xb5441388170c16 0x2b6c0e287be836b 0x205c40c847d0462)) (q (w 0x1e1440f41c185aa 0x207441381c1036a 0xe42fb80270312 0x62649985fb0bf2) (w 0x7143d682030add 0x11f416a8adb0f32 0x17ec3d489330f3e 0x168c1a689d8836b))) (q (q (w 0x1ec431d816b0a5a 0x1eec2fc821b0f5e 0xc8c0da81108383 0x17ec3d481c10f56) (w 0x6d6499879f0f76 0x7145c582950f31 0xe942b381b48383 0xe40c4860b0752)) (q (w 0x2f5c0c4857717ae 0x8c62fb87b88407 0x1eb43d882091451 0x1ea430681c10f0a) (w 0x1eac2fb85fb0f72 0xe9416a81b50406 0x24cc3cf860b0752 0xf4401c8bd70312)))) (q (q (q (w 0x62616a85148073 0x56e296815b1305 0x12ba0dac4230795 0x13c44b741c18a5a) (w 0x99e26586c88407 0x9b60728119178d 0xb214ac4370b71 0x28ec59042e387ce)) (q (w 0xb1c2db43a7803a 0x155c25f8558858f 0xf2e29189308753 0x23c1b0816502ed) (w 0x7e4190408f849e 0x134c26c87c882cb 0x7e62d087ba82ef 0x184a190c2a11155))) (q (q (w 0x24fc5b443618676 0xf76238855887a3 0x2fa2215c33f0d45 0x12400e442f86fe) (w 0x11564ff87068093 0x11c627c84eb0011 0x1fca242c4750a91 0x289c5b484c70b46)) (q (w 0x264c32a86cd0ede 0x124e19d860d08ea 0x2ee225fc19d1869 0x216c42589130ee2) (w 0x1eea265c85501aa 0x2d1c09844f1940e 0x23bc47686751442 0x1ab435a84db099a))))) (q (q (q (q (w 0x43406a88e905c2 0x17c088833b08fa 0x216c54687bb0a1b 0x7446485731266) (w 0x1e5a28ac5fd1142 0x4c40c8806303ba 0x22b42818a1d0746 0x43406a84f10446)) (q (w 0x17c08888c90f76 0x20a42fe801d1142 0x244c08841dd8a2a 0x272c4b8422380be) (w 0x1ab21d1c2d51052 0x216c19d83a30ce6 0x77400e88a117ae 0x17c08885150bfa))) (q (q (w 0x17f400e41dd9142 0x17dc42a88d08747 0x17f400e893310b6 0x1ef4285866889e3) (w 0x1eec189807d0dba 0x7742fe848909e2 0x1ad40d98b4e89e3 0x1ec47480d50f2e)) (q (w 0xffc19d87bb00b6 0x289442d88d117fa 0x22b44db89330bee 0xf9c2fe801d09e2) (w 0x17e40ee878503ba 0x7762fd88928367 0x141424141b38366 0x13c610d81b28907)))) (q (q (q (w 0x25e2282c33b1729 0x2f40d9451586e2 0x3822a2c33b0436 0x30aa070c33b034a) (w 0x80448a85890b76 0x183451389db0eca 0x182c18985768a8f 0x45c01086488a93)) (q (w 0xba41758c5b0552 0x195450582fb1016 0x45e16a80270d86 0x84a2a6ca8d0f55) (w 0x1b9c3668775087e 0x11f416a802707c2 0x84e1bc860d0676 0x158c2b083d11405))) (q (q (w 0x84e19d860d0426 0x27f2052c0a51599 0x2bf41f0851b0eea 0x1cec3718547077a) (w 0x6cc30682130b26 0x1e8c01e833b014a 0x9c2b98a8d0f66 0x17f400e82d5043e)) (q (w 0xe42a6854908fa 0x84e4f981b2814b 0xc821dec37717dd 0x29605283d18bee) (w 0x244a21fc91709e1 0xcec4a487e1120e 0x9c0b889170eea 0x59c27884d308fa)))))) (q (q (q (q (q (w 0x1ee43d580390f46 0x15242448a8d0646 0xd0421f4171814a 0x1ee426981710f32) (w 0x2a343d183230f56 0x15242448039014a 0x15242698230814b 0x278439989f682e3)) (q (w 0x18341bc8bad0402 0x17dc190833b098e 0xb540b887ad014a 0x29627885fd003a) (w 0xb5410d85470365 0x2942fe801d0676 0x5c636a83ba814b 0x262c54680a50461))) (q (q (w 0x182c2fe8314814b 0xc8e01c80a50463 0x9c17c818f05f9 0x86c1c581b2831f) (w 0xa9c4a985a88777 0x1a7c3a48745048e 0x18b425b84250896 0x289c123c61f13fa)) (q (w 0xb54110876f0ef6 0x9c2b985fd003a 0x29440d88a70776 0x6cc01c884d0c1a) (w 0xcec1d144258436 0x109601c884d084a 0xf4221fc2070b85 0x2c0c1234425884a)))) (q (q (q (w 0x8843b7877b144e 0xcec16a80270c1a 0x17dc19084f1048f 0x2062225c5730776) (w 0x27f4291877b1832 0x154c2378503187a 0x25ac0df8bb511ba 0x205c2a384df098e)) (q (w 0x182c10d85fb0366 0xc8416a833b0896 0x29419184250bee 0x934380444b8746) (w 0x10fa25bc531142a 0x282c585872105ae 0x9c36186550cd6 0x154a16bc1eb05aa))) (q (q (w 0x10fe3e18c5115ee 0x3fc25786d91095 0x272c35688ef05f2 0x18cc281843f068e) (w 0x16ec2e482d70ef6 0x17ec0d98849096e 0xeec2af860b0436 0x204416a861910a6)) (q (w 0xc8c21280a50896 0x17e442742d78072 0xb5e01c844b05ae 0xb5e16b860d09e1) (w 0xc8c16b8c610c15 0x17dc42c42d78896 0xe422582d70647 0xeee304801c85af))))) (q (q (q (q (w 0x109601383450981 0x742fd85671091 0x212c10d85fd0366 0x10fe01c80a50f0a) (w 0x109606580dd0849 0x2a12123c379048d 0x1864123444b83d6 0x17f42a2801c848f)) (q (w 0xb7216bc43f05ae 0x17ec16b80a50f0a 0x28241e040a58bee 0x119401642d788e2) (w 0xfac02783fc887f 0xf760e183dc809f 0x99e0d584d504cd 0x1d9a1f5c0391095))) (q (q (w 0x24242474465820a 0x11c608285130716 0x2132247cb6f0ef5 0x221444a88a70a1a) (w 0x220c2cf8848896f 0xb7405281b30996 0x6ce10d83a30bee 0x12da260c4b71596)) (q (w 0xe8c05285730366 0x24cc5e78a12896f 0xc1eb804e8997 0x163411b860a809f) (w 0x17ec0278a13046f 0x324425b451b8bf2 0x132c28d8afb000a 0x29409285870b76)))) (q (q (q (w 0x13e2fc85fb009e 0xe8c05285730981 0x43423e87fe896f 0xb540948895110a) (w 0x304a094c0a50746 0x4c4585828b0076 0x1b0c33b8655121e 0x29cc1a283330e1e)) (q (w 0x35423e8c250946 0x229c4518885021a 0x6ca01dc2d5112a 0x4a609485bb072a) (w 0x60c09480391091 0xf9c2fb82dd0076 0x2941d185f907b2 0x21541f541298ae6))) (q (q (w 0xb7401d81291106 0x17ec02783d907ce 0x17dc05283a30ae6 0x86c299403b8bf2) (w 0x17ec25b83e70956 0xe401d840b080e 0x18345ea89188077 0x212c10d8212809f)) (q (w 0x17dc01d82a11092 0x16ec1528ad08253 0x294086804f126a 0xe8c2fb82a10676) (w 0x220c24988e8809f 0xe8c19d80a5009e 0x13c42fb803b0542 0x16742cd8bde809f))))))) (q (q (q (q (q (q (w 0xb5406a850d08fa 0x17ec0278128814b 0x2bec11b8784809f 0x17e44db843f0bf6) (w 0xe401d804f07ce 0x1ad433a8b3c8077 0xddc5fd404f8e9e 0x4c60c98a528253)) (q (w 0x8fa0c1c8f11611 0x1f1c1fa8c5500b2 0xa945688b8b10da 0x1b2c174839703c6) (w 0xddc35d88ef1326 0x127416a819d1742 0x17dc150833b08ea 0x17ec01d88490bf2))) (q (q (w 0x6ce01c85fd003a 0x29417d857b0079 0x309435688ef0ea6 0x43416a833b11d2) (w 0xf623e805f0222 0x156428181910dad 0x11d42088af70a9e 0x2b6c01e87c30bf2)) (q (w 0x35402f811108fa 0xb5401c810d0366 0x31aa01ec5fd003a 0x274002807b059e) (w 0x2bdc08e81cf14a2 0x173c31d896315aa 0x153c31b8411008e 0x14a42fc8475171e)))) (q (q (q (w 0x29601c8a8d1096 0x23a435688ef16b5 0xb5430c80a50676 0x6ce2fe801d007a) (w 0xdbc07f89c31729 0xb5c31d8ad5074e 0x12ac1f489310822 0x220c3f685290bf2)) (q (w 0xa8405281b30676 0x17ec16a803d0bee 0x308a01ec5fd003a 0x2944002807b059e) (w 0xb5c08e8923039e 0xfa456a89310c76 0x1629484ab171e 0x11c1eb800318a9))) (q (q (w 0x18dc2a7886d07ee 0xee425340a588ea 0x1b041f08a170c1e 0x105c06580dd0d76) (w 0x23f408a88471742 0x29423e85030a4a 0xcec2ad80050f56 0x17e43dc87af0822)) (q (w 0x256c3d987a90bee 0xec01e87b1129a 0x742fd8a8d043e 0x1630580390bfa) (w 0x1eea01ec3090039 0xb5447482eb0b5e 0x6ce4a2822a814b 0x2b42052c005014a))))) (q (q (q (q (w 0x114c22b89650472 0x105437b80508427 0x15641d4804707ee 0x2e2a028c21308ea) (w 0x26e414c824d0b72 0x86e23a8b43146a 0x8de30683771399 0x8dc3dd80a51125)) (q (w 0x17dc1508a8d0676 0x6444a0801d000a 0xec30585f900a2 0x3545308b08814b) (w 0x29442d87a31092 0x7fc2d18c4f00b6 0x93412982551716 0x2a344dc8299053a))) (q (q (w 0x1440c88941003a 0x17e410d81570c16 0xec00280390bee 0x8e455c405188ea) (w 0x29623a85e51376 0x175c14c80510ccd 0xec10985f9014a 0x142fb84750c16)) (q (w 0x11c10d40518bf6 0x182c2fb85f91262 0x1600280510076 0x2fea023c6d51259) (w 0x17ec002405186f2 0x29623f897e800b 0xf720abc5fb102d 0xf4c1f9421389f2)))) (q (q (q (w 0x11ac2918c3c846f 0x8e655f85590aa6 0x282a129c35d0039 0x16ac00e42558d86) (w 0xf1c0f886168517 0xa662f5893883e3 0x155c2ac852b0ed9 0x30f4292855285af)) (q (w 0x1fe416b84690eda 0x83c108810085af 0xba601c88248203 0xbae1d883550759) (w 0x2092184c1970085 0x12141fb43558bf6 0xb5c2fc897308ea 0x4ee30581390276))) (q (q (w 0x26ca118c0390461 0x140c25742d788de 0xddc5f7895101fe 0x7419d82d5034a) (w 0x134c01c88110bfa 0xe424f881086bb 0x721d3c4d308fa 0xcec4da40ef81de)) (q (w 0x209c1ae8816875b 0xe9c0ab435d8bf6 0x55e413835d1032 0x1fbc0d885ed1465) (w 0xc0c00e435d8672 0x1c0c3b78a4a8607 0xe9c340816e874f 0x7cc00e43a789be)))))) (q (q (q (q (q (w 0xc2e185801c83e7 0x721a8c3510039 0xbcc00e435b86b6 0x3e607c801c85e7) (w 0x72074c0e90039 0x3cc00e40e581ca 0xec6303801c81e7 0x72180c3010039)) (q (w 0xb7c18a41f783ee 0xc5e16f8316862b 0x7fa0fdc2df03f5 0x24a400e41ff85be) (w 0xfce4e2801c87bb 0x721abc3570039 0x2a8400e40298052 0xdb616f836c87eb))) (q (q (w 0x72229ca9d0039 0x217400e449f9236 0x3f616f80fc8947 0x72253cb410039) (w 0x9e400e44b79556 0x130616f8c4884f3 0x5e2265c5c50039 0x29e400e417985be)) (q (w 0x143616f868689e3 0x7212bc2df04ad 0x59400e42c18582 0x76136801c82cb) (w 0x9b6447803b1111 0x1a82094c1150251 0xb7e3248381070e 0x1f4a0f4c0d103d1)))) (q (q (q (w 0xd1c417451b838a 0x19442ac453181b6 0x14ce55f820b1582 0x3aa198c3310855) (w 0x72c25340eb81f6 0xfa45a584b08857 0x39c3fe83c08a8b 0x10222a3c12501ea)) (q (w 0x49407a80e70ffa 0xb54239874e8813 0x1edc46780eb0fa6 0xeec2fd8601119a) (w 0xf342a284090c82 0x12c2101c20308d6 0xd7c08e8ca10556 0x4a08ec203190e))) (q (q (w 0x80c05d891f1942 0x4dc55340bb823a 0xd7c2a383bf0962 0x1ff407380f50406) (w 0x21e205dc0bb024a 0xd7c24d83d30bf6 0x131205dc2030176 0x4c29184af017e)) (q (w 0x2ee1018c870176 0x219a073c60d0a31 0x2ee05d85fb190e 0x26b417b85f115e5) (w 0x4de1f48afa823b 0x18da101c1c70579 0x305c25542ab8a5a 0x2fe05f890086bf))))) (q (q (q (q (w 0x1f4a088c05f0221 0x614505427984f2 0x81c08982fa879b 0xb541e682fa840f) (w 0x103c28088dc879b 0x2ad42ac43d3880e 0x46c0a14409957e 0xc7c1a7446b80d6)) (q (w 0x1b54361839b1232 0x302444f431f86f2 0xcac19c833b0f96 0xb543578b60869f) (w 0x1fea280c20908e7 0x1cac00fc22f003e 0x317c359894f0d2a 0x8240b585a3069e))) (q (q (w 0x226440c85990b22 0x227454688970076 0x22741f5889d0516 0xd3e01c889c845f) (w 0x234a28cc7350afd 0xde41a54545911a 0x17e4117434b8412 0x1ca4513422f913a)) (q (w 0x1526546889c8a8f 0xa6a1e4c3c907ad 0xb5458587fb0046 0x282c1b882888537) (w 0x169c35688ef135a 0x1536104816b18be 0x227401d8899112e 0x250c44f833b1032)))) (q (q (q (w 0xa2c44e85f90a92 0xd3c4254549913a 0x2ddc47b434f8a92 0x146628c86be8a93) (w 0x193a2b0c0ef0295 0x4aa2b1c34709b2 0x143c44e4185830a 0xa3e14780aa8adf)) (q (w 0x8d610082090469 0x15ce0d5834718e5 0x2092138c9e304e1 0x18522bac81b02ae) (w 0xddc62645798a26 0x55e2fb81568af7 0x20922bfc1911455 0x55c41245818bf2))) (q (q (w 0x13ac55f8c3c8b07 0x6fc11c81bf09f2 0x26544ce83688473 0x206a236c46d0b66) (w 0x2fc211cc2390b06 0xcec10d84bf09f2 0x209401d83a301aa 0x1e7c1aa88170b02)) (q (w 0x11d417488110472 0x2d8c41385831036 0x1bdc47542399052 0x13e42758c3d05d3) (w 0x11d411c85290a9e 0x8e63ed85831036 0x30f401d84110435 0x86c292854e897f)))))))) (q (q (q (q (q (q (q (w 0x102e23a840b09d6 0x12fe2c08355097d 0x12fc27c895f0461 0xec38285810816) (w 0x15d411c8355104a 0x8e61aa82390e0a 0x444412827d0745 0x8e43df8355102e)) (q (w 0x8c409d8ad484fb 0x9f440c81571036 0x20a42498bc48277 0x206c41383a30276) (w 0xe440881570bee 0x8e43df8355102e 0x17dc467413b904a 0x3c004895c82af))) (q (q (w 0x2bd44d98013082a 0x323423a81570a52 0x8e601c88ce82af 0x8ba0abc1571285) (w 0x1eda117c97d00be 0x15f2117c22f0072 0x17dc3db427d8242 0x52117c22f191e)) (q (w 0x60c0954015991a 0x321c00a418380b6 0xd560ab86290b66 0x23a41c5894510c5) (w 0xc142fb82d5111e 0x5427b86270656 0x18a405d8355190e 0x1d6200ac22f02ae)))) (q (q (q (w 0x5630080150072 0x4ea0abc6a71139 0x148c3b1422f861a 0x102e0cb857a86ab) (w 0x23ca20ac3811221 0x12fe0cf81050716 0x23ea186c30d134d 0xa644a541af835e)) (q (w 0x13de06a8b368533 0x18ba291c6890ef5 0x24f40a3457595fe 0x15f61d188a88af7) (w 0xfe6254852d07f1 0x15f2122c2450275 0x128c43c442b8856 0xc0c1d181cb0947))) (q (q (w 0x10ae1a7842b0afa 0x1b6a166c2cd0275 0x10ac2be83030396 0x6f415e442b869e) (w 0x592254c12509e2 0x2f9c3c3416586b6 0x7dc4c18afa89e3 0x1f44d5830d0762)) (q (w 0xeec1a78303003a 0xc3639b8af2803b 0x22ca251c6db0945 0x13642a4457d8762) (w 0x183419582530fa6 0xe2c1a480988a93 0x15043c9862108be 0x3fc34488f90e3e))))) (q (q (q (q (w 0x1de40c881c70fa6 0xfcc0a3877b0eea 0x134c28988f7094e 0x15241dd8029111e) (w 0x10ac18180270c1a 0xd261ee80f31182 0x46c40289830961 0xbcc1f9c0e510f2)) (q (w 0xd3a253c34f0606 0xfce467834907e6 0x152608c811b10f1 0x152418183f3028d) (w 0xfce4678349069e 0x9e626384d504f1 0x6f443c8685093d 0x93c1f984a300d6))) (q (q (w 0x152418184a703fa 0x157c1a788cf0692 0xb02035c01d0afa 0x1ac19583050a8e) (w 0x233c1dd888f04f2 0x10ac00e857d0abe 0x2d44162401d8746 0xe8c402835b11be)) (q (w 0x31a40fe406b803a 0x58c1d8824f071a 0x152443c81c1093e 0x51a0b1c3a30952) (w 0xa401b887d07f2 0xc0c265816302ca 0x21e2014c3a3100a 0xe8c01480f301ca)))) (q (q (q (w 0x260c0f383fe8053 0x704001800b100a 0x1ac014813d0236 0x741d18805057a) (w 0xa408d857b069e 0xc0c1a7801d00d6 0x1b342f68a04803b 0xeaa014c39b17de)) (q (w 0xde46f825d159e 0x1c3c06c86891461 0xdbc08a82911562 0x29b401b83ab04be) (w 0x1d8a01bc50f1182 0x18e462584c308ae 0xdc1c683290c76 0x80c0de87930fa6))) (q (q (w 0x22a444784d3057a 0x26041d183bb0582 0xc0c00e849d004e 0xde26581df096e) (w 0xe22035c50f1109 0x31e400e40d9822a 0x7463c88ac827b 0x2f5c09e88ce82c7)) (q (w 0xf4c29a4037806e 0x48c00883bb057a 0x94c182801d093a 0x5144c787570396) (w 0xc0c0e58b81006e 0x140c5d582908247 0xaf42e78ba70322 0x5dc16288df14da)))))) (q (q (q (q (q (w 0x94c00e88a9100a 0xc14160835106b6 0x48c01b83a30912 0x5de302888e82cb) (w 0xd6c16285cf0e02 0xe8c0b28037060a 0xd4409287fd14da 0xeec3f64165806e)) (q (w 0x1f340ca878c83bf 0x36446741fd8efa 0x58c1b7886b0516 0x127418181df07ea) (w 0xdc18282c1003a 0x3660e381650246 0x22b43eb84d31765 0xb0412989f308fa))) (q (q (w 0x5940918037060a 0x280206cc01d01b2 0x4f43eb84d9022a 0xcac00e849d10d6) (w 0x58c18282c104a6 0x48c06c81fd02ca 0x22ca01bc03704a6 0xaf411c40d98c0a)) (q (w 0x4f40e581250ffa 0x22a44cf82228247 0x48c5eb80370186 0xdc5eb80f7003a) (w 0xde034813a803b 0x2cba034ca8d0275 0x136431240f789f2 0x90409d4123868e)))) (q (q (q (w 0x58e4e3813a827b 0x59624e81d909e1 0x10b20efc115090d 0x1b020fec639131a) (w 0x143c48881150e3a 0x6f436d8aa88407 0x6743d6422397ae 0x6a43db4241834a)) (q (w 0x11e4485425f8fa6 0xa2e2fb887884f3 0x4941df82311009 0xaf62fc88788463) (w 0x20143fe80050461 0x21541d14005877e 0x143a885f70e2e 0xefc01c87e30ffa))) (q (q (w 0x20142fd88790dde 0xa2c38b4005877e 0x14e02986608463 0x2e1a145c5f70825) (w 0xf5454a42c1871e 0xc162cb89fa8607 0x21a194c19d1669 0xa7c04940878176)) (q (w 0x7c606e81f08127 0x6a14fc5310221 0x9c16f401b8b22 0xc4e189813a85bf) (w 0x4ea161c2c30275 0xb2c09d41f383e6 0xc3e187813a8597 0x4ea180c3010275))))) (q (q (q (q (w 0xaec09d42cf859e 0x1de03b813a8577 0x4ea03dc07b0275 0x1c409d407d80fa) (w 0x1b6036813a80e3 0x4ea0fbc1f70275 0x85c09d4215842a 0x86610c813a842f)) (q (w 0x4ea0fac1f50275 0xf409d407580ea 0x8f611e813a807b 0x4ea11dc23b0275) (w 0x8fc09d42438486 0x7ee10f81fa8277 0xc5a11fc21f0629 0x33c133421f843e))) (q (q (w 0x99e1178066819f 0x6ba18ac07d07f9 0x9620d7c34709b2 0xc5212cc1250fea) (w 0x1600282590782 0x17e419d854d0dd9 0xec39e82310616 0x1443c8bd70e22)) (q (w 0x1d2a002c8790c16 0x1bb2118c00506a6 0x21e2118c231057a 0x8c6118873d0076) (w 0x182c18788d90e21 0x21e411880050e96 0x8c619d8a88800b 0x1643c80050d2d)))) (q (q (q (w 0x2b5a12cc8790746 0x22604482cf0386 0x9120e1c77b1361 0x11d404d42bd859a) (w 0x31c3758648862f 0x230401c88528693 0xd4e01c832286a3 0xb54631899916cd)) (q (w 0xe3618083aa8713 0x21421c7c51317b9 0xefe01d87b117ae 0xb0e16182bb04b9) (w 0x103c20388050959 0xfce2698c408783 0xffa11bc003046d 0x149c1aa43f580fa))) (q (q (w 0x3fc64a805086ab 0xa2c4fe8503095e 0x12c056428b8746 0x38c12c404b8162) (w 0x3ee64d80fa8163 0x3ec5b284ed02b5 0x56406040fb95ea 0x5661bb844e8183)) (q (w 0x238c34a87350535 0x56e35d86bf1326 0x1d603a806d04b1 0x27b21fcc4811545) (w 0xa4c09e43cf879e 0x7b4442413d848a 0x45c4a7872d0bf6 0x824453833b18be))))))) (q (w 0xec45285910ab6 0xa4c4a188aa8527 0x182c18585f91146 0x1a45eb884d093a) (w 0x527 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(2,80273342496821),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,16980385985),(13,4685936921013209440297),(14,12953264180),(15,59156649663194098976360092661241380869),(19,67),(20,37782916652445147639054358),(22,13960265861),(26,1026937276561793160),(27,84121834545192),(28,2040001),(29,2040039),(30,136901613223976),(31,10551960982613844508679),(33,38388006936200201871032349),(35,1950128462002356249),(36,8412152194057900466201),(37,7674638256168252833927),(39,37780887443026550422970388),(40,4686035980413332357142),(41,113262516691087),(47,16979255381),(51,77076142272404161106780313),(52,16711360552),(53,1008922871139590228),(54,9195020328),(55,7674638256169058181253),(56,84121834528808),(58,9799016488),(59,84122371432488),(61,9731907624),(62,10268778536),(66,1207024624592855044),(67,1139534415212888240),(68,8301741978034516303912),(69,38386973855492675073212436),(71,58337054090517623159799941),(72,1013422626637553797),(73,477902587829124472164515381380),(74,11806488217657465602077),(75,58337681351883070110957725),(76,47522051017484428944849675546773340177),(77,127008023117960),(82,2150145892881844370974055009206316),(83,7047444454062500708488),(84,62871743399174749788635270),(87,1387155418501259293),(88,707149264137011332),(89,15717068780757343856017412),(90,12987070831176628543513),(91,15201058422391413899296),(92,15237379929192538488851),(93,15101255893),(94,572010483352567861),(95,61964717119177838510112915),(96,842259452048605331),(99,14942245541958624911366),(103,7140250064340820585500926894383129),(105,10330613577174004998166),(108,16644743268),(111,170978420686877),(112,37782510909645567746605080),(114,84122639949876),(115,7748194943147648823083879971110956),(116,86321663205428),(117,9150575969586484781190),(119,86321931657268),(121,84122639835188),(122,120960574496901),(123,1013422629053505689),(124,86321663090740),(125,9408825884122060963997),(126,954848892909838389),(128,2150190459327278751536607739977749),(129,15369609392),(132,1787965337627713540),(133,12618036868861837647879),(136,8322211925),(139,1072088114281993257530836820006),(142,1022632168038130917407990292518),(143,1148557009844699232),(144,3449191),(145,14020088505352818434077),(147,15089819494548301324294),(148,562997786539630624),(150,29319845718424222372667412),(152,2213847995569993334804),(155,8412683688088800649348),(157,792724804889280552),(158,8486331026406911295528),(169,4683326650489069047411050351887271777408286737),(170,1117010919047626854),(171,17047683286),(172,292766964684947476),(173,1400676115739484201),(174,999920078253678749),(176,7563957791726800871560),(177,869295894293446696),(178,8523364120095464931460),(181,486445391383273513),(184,1950111969327956028),(185,1387177410411536413),(187,16644874324),(188,5111711971772292256281481385705525),(190,71636972226331059244212378),(192,1445724206037172275),(193,41410395033504145574379540),(194,84627131806907362793652232),(196,3800484171886341857302),(197,37783433323410446352719904),(199,93695662009124756369096708),(205,10330289283364003389448),(211,572025878662783001),(215,37782916796570230849773585),(217,169878909001753),(218,490947339595644932),(220,15532775520806256164884),(224,140202431144086),(225,1945624864522723390),(234,64987105338097116107686033),(235,4612122914324513988633),(236,127008022667411),(237,139103322087600),(238,139654687866964),(239,227055460081702),(240,9334921797191997907104),(242,89462466222551896017911816),(243,16644784337),(244,11363433067675876794373),(246,107598235323386772274356229),(248,31435797993682744155455493),(249,95118829191208),(250,125905692565544),(251,90718635196456),(252,76772397918730644395302936),(253,774709854475821097),(254,11807064755934734065696),(255,1026915284114505781),(257,3579060197555651739662),(258,3300654586388159879863221498903696558469988356),(259,170427658084359),(261,1117016417478754461),(262,15369609380),(265,123708816728209),(266,96218475716648),(267,127005338427432),(268,127004801294376),(269,76776087740495375929868492),(270,126455515504774),(271,1116998273119723561),(272,15975173135897138208809),(273,7932969247588796801173),(274,3800484190580992548905),(276,1148554258851471495),(277,170428664815641),(278,906280312266797303404293373993),(279,106115288473640),(280,4686035995257544810528),(282,1117023562759479335),(283,1035945576334688389),(284,17047232638),(285,6789194543930004275240),(286,828759099600830504),(287,864792843481686057),(288,123155503390753),(289,828759099600601128),(290,828759099466383400),(291,4686036000755102949417),(292,2150158271677774314969489882955825),(293,307041168638452088749129302044),(296,1148557006153949346),(297,106115556941876),(298,238048428597286),(299,76775276079250882472124469),(300,9798992004),(301,13209409045030117236743),(302,102266259734690),(303,1116978479695929377),(304,96725429056282854917668884),(307,77076142236367667170844712),(308,140203236450511),(309,15385147558008279416877),(310,14227914836),(311,8117414155484079988869),(312,846835615589746799793427546137),(313,13208364209366475784239),(316,108864805740689),(318,15532653963203970900038),(324,108202661339683947062591529),(325,115461603265173915722850344),(327,586846449257846766231025156228),(328,188022998622293),(329,1121519462786007127),(330,1135037413527888044),(331,140203236532400),(332,314470019017617731374547206164),(333,886472673890805450350734516265),(335,391859900986597405),(336,138555177050236),(337,16040190086),(340,1819512527936544812),(341,140203706245335),(343,1711436585126035507),(344,980563370873363775201135149088),(347,2535563674878353837887173131935769),(348,38387195256953955630260244),(349,11879702568),(350,869295894159228968),(351,136904230862944),(352,1148524020469530799),(353,102266460979240),(354,869298643609600052),(355,13758898349),(357,106114751537192),(358,12953460776),(359,11879456808),(361,29319919505389520752607257),(363,139103322226893),(364,8458022326779394266463513256206342),(365,1148544913673560226),(366,138552828133500),(367,3910993494593413103620),(368,4612100396326712680473),(369,127008023117957),(371,1866130252360779871084523250941964),(372,9408821380522031284386),(373,9334921800491069620384),(377,846777896022474804),(378,25692072022792769380810781),(383,37782068178760806374227988),(384,106115287646248),(385,125908712226949),(386,4021840609816753848364),(387,101715093651496),(388,4686036002954126204957),(390,11474343244840013709353),(391,136902151184424),(392,3468379745757778149401),(393,136901614051368),(394,108864805740584),(395,127008694263944),(396,1116994422614433833),(397,17114652870),(398,720662262310944901),(399,71947041444919404058340413643203772438),(400,138555176222816),(401,136902083575872),(402,17114456240),(403,720660063086346375),(404,175926222913561),(408,15089999660526313381934),(410,1711436584052023325),(420,1002834193910409017964586123268),(421,38387896273771601955659817),(422,15839371440),(423,14362550358),(424,876608),(425,16711123008),(426,1117016417613045964),(427,851275997957562420),(429,106115557072948),(430,37782510824075525559132180),(431,8707894649165796638857),(432,4686035992508765741081),(435,1711436584052219964),(436,1139514621251829917),(437,11806479192864413949969),(438,1135011021691519029),(441,38387896273750158592942105),(445,38387896201692564689485856),(446,11806488200064071442464),(452,30528771529014056549818373),(454,7121298999746991915048),(455,572010485164548121),(456,11400231966485950660616),(457,17047216301),(460,1148554259388358860),(463,37782658519626953905217568),(465,2039860),(467,37782068079683264107937804),(468,123709756670112),(470,4612100396326712680468),(472,1876020),(474,1176501089039917271056484411686916),(475,127008022667399),(476,262474421489161483201370275844),(477,1744948),(478,292766964483620886),(479,136896043286552),(480,1117014767808667798),(484,628943061604271189872566714500),(485,123709823869143),(486,170427859386395),(487,15369609352),(488,16711123040),(489,9298172439627897766044),(491,1026937276964839556),(494,1015860),(495,1540282755445891091),(496,1878068121400131637),(497,3800484189479333339156),(501,136903559659584),(502,127008962781399),(503,1013428127551135879),(504,12544348973407935283220),(505,114852565035850290759737397),(506,114362498097192),(507,1026942225304125638),(508,3456759802611355720911642996160883358651588612),(513,1148554259522642124),(514,15053020595190753755202),(516,9335169517714109235360),(517,47833118318621),(518,1148544912331382946),(520,1148556458747240655),(522,170430141259829),(524,2398355975300804935697),(525,1585320401457225760),(526,38387453479834795660148768),(527,2988723844902211919876),(528,1040449725382467729),(530,309517049491786097645614063637),(534,15973589168),(535,38386863053417298377703444),(541,138554371768461),(543,123709689479301),(547,56826647007790112698964401252586405894),(548,11363649242107861958661),(549,309515537596646320010994982944),(552,1720444884026662977),(553,9408708773485896532020),(554,1544803399852851260),(556,4686035998008136040480),(560,8301755456944138100789),(561,38388006895683750760792096),(562,436884901539848217),(565,968361891083747463),(566,1148557006959034525),(568,69825498578969),(569,382841706011475997),(571,123708212650120),(573,123709823656081),(577,1540284404982276118),(578,123708414099592),(582,77077433585028865186873501),(583,210564999979033),(585,11401101217296038764597),(594,32038674262801896899411984),(601,1148538315932745878),(604,17614360279953616567925542525811761172),(605,170427658059801),(606,3467936037169352932579636176921313463501062169),(607,572010482546974740),(608,702645110458195989),(622,463918595878305799),(625,9298127371192272715900),(626,262463237744553761983627837444),(628,139103322226907),(633,139103322226901),(635,25691887514817985297719318),(639,1139547059999326365),(640,3800412120890179133469),(642,1387177409069359124),(643,122408425186410819356295234),(644,1585320401255964704),(645,8523364126693675565190),(646,9297843628468399939605),(650,562985691508899862),(652,11474428817081627369510),(653,1117016415599337500),(657,3137823),(665,1117016417075724445),(668,14647097636781151133702),(669,3837386685926659661849),(674,292766964684996637),(676,1117010915356762244),(686,391848905266298909),(688,6789122481387425824820),(689,15385147560757058314260),(690,1071986468787331217),(691,69824827531317),(695,136353803935839),(696,136899399024664),(697,4612122915423555657753),(698,38387896201690913408499734),(699,136899398893592),(700,210015244525627),(703,5940423615963669733436),(706,11806479192864883712025),(711,130857387614374),(720,572025878662881333),(730,114362497409033),(732,1135037413527748780),(744,13892976815),(745,1261025489527685125),(746,136349710696585),(747,1144045712428351662),(749,127008023126193),(762,3468267136524231065622),(769,980563363679048018061489979436),(789,869299194036617249),(799,16912449632),(800,140202833838295),(802,1787965337157812228),(803,227053312294950),(804,1823994134176776196),(805,15089733919008555704326),(806,1116972981131706408),(809,869298094524981415),(810,3547445),(812,1769972931565568044),(813,19948751844240868136501252),(815,126035128835760413234176053),(817,3318029),(818,17114603727),(824,3449113),(826,3514649),(827,3547417),(830,11806488217657465446417),(831,3514653),(833,3383583),(837,1396172512890789910),(839,126458267025575),(841,3449129),(842,3481897),(844,1144052852139499615),(846,1783483730447679532),(847,14942340130748496445506),(848,1819512527466643500),(849,1842030525603495980),(856,31434469571377318393446417),(859,1265563178176782358),(860,119996218156275477900427289),(862,210562315698229),(865,3547447),(866,208915598762076),(874,3547457),(875,28412966877236173258014740),(876,4612077878327770497053),(877,968375085693083783),(879,1860043277261791273),(880,9298280511169976664088),(882,4685936917165254262831),(884,14610298737421724516418),(888,391859901187923993),(889,314466089898014508338584485908),(890,572017632325673008),(891,981902929958592674),(893,15385147558010427047996),(894,1531274456545517588),(895,1031448024155627655),(900,11806353092076122742801),(902,4612122915425703575617),(905,1148541614467260563),(906,12544240884268099321933),(911,3514721),(912,11363757328498919055401),(917,3481957),(919,391848905736101913),(922,3481959),(923,2941239),(924,3726634151795065528361),(937,227056332455986),(940,139104865665236),(941,1878069770868924493),(942,11806208965891655467037),(943,127008693756039),(944,1134992872366907445),(945,136354073264332),(948,125909182128261),(949,1860056471401144342),(953,423386198426787893),(973,123709957546129),(978,11806479192865823432736),(979,140202833797280),(986,4685936921012739637289),(994,38387453493361538668937248),(995,1067478470241157318),(1004,139101979811997),(1006,1288081174836748302),(1012,140202632282298),(1013,1945624866401779772),(1015,4612235510912603635741),(1019,1612349146651205673),(1020,123709353992352),(1021,13134545706772720951337),(1025,1148541614467260561),(1027,9297861644516982267957),(1030,126034501659974902866935813),(1034,123709823836367),(1054,114362498097297),(1056,7859141725703172726920),(1059,391848905736101908),(1066,4612122914324849532953),(1074,421967749342159461738097653846165642330116),(1076,1004350551162765350),(1080,38388006945224996063715360),(1081,1008928926910300366),(1082,27808430103891370167140360),(1084,136349240836228),(1085,106390084249001693230407705),(1086,1148539963723579554),(1087,15385147560759206117436),(1088,1873550777474801729),(1101,1148544911525945506),(1112,15384967400829514850329),(1121,3210116313280856506393),(1125,71939609054679744297246728),(1129,175926223011869),(1130,16980574308),(1131,1720444885033271358),(1132,46733606690841),(1133,1540282755446382614),(1134,123709823770784),(1135,1148524020670759074),(1136,1720444882952806462),(1137,3416421),(1138,28412966809682178847457300),(1139,1540284404713701401),(1140,1387155418501259289),(1142,3383639),(1143,3383607),(1145,2287634973514098982932),(1147,210015244755041),(1148,3416445),(1151,37783433323428041827393568),(1153,563003285574426689),(1154,4686035995257544638493),(1156,1589840493758890006),(1158,232759023736076107084845989908),(1162,3383679),(1166,4612068869480053645341),(1167,123709488226454),(1169,126456656355462),(1170,101715093749800),(1171,423386199433420853),(1173,140202833731744),(1174,1441221704109490201),(1176,15101313244),(1179,31435871794169838479777833),(1181,1445707163271413785),(1186,2548021),(1187,17114652862),(1188,3416405),(1189,29319919527918515347783700),(1191,11400551763843016368132),(1195,15348127970173423058976),(1196,15503909014),(1197,101709120864280),(1199,123709823361177),(1200,1720444884831944769),(1202,15101116552),(1203,2629943),(1206,1261037034668236822),(1213,16980574292),(1214,2072660),(1215,262470492037476332793191841836),(1216,2072628),(1217,968383332164452484),(1218,7748722306208515335563014614532116),(1219,14429634695),(1220,123709823328401),(1223,123709756547225),(1224,76170148627219375484051509),(1225,3416373),(1226,139101979771037),(1227,15790975927630359339028),(1229,25692699239112873404039188),(1230,140203571937455),(1233,3514709),(1234,314466089898014505589604089878),(1236,8191219112636349382680),(1238,3383655),(1239,14020097521897922011165),(1240,1720444883154198590),(1243,127008694296791),(1245,1135037963283595461),(1247,2535563671855448907461402672087084),(1248,15237483539476121313302),(1252,9334921797191997825177),(1254,37783433354935644885319712),(1255,4611978786491584528416),(1256,1391681012522254396),(1257,14020088513049064284205),(1258,117111746961556),(1259,720660063086346385),(1262,1396185707835703334),(1263,1445703311289425927),(1265,188022595969049),(1267,6789122481387425824901),(1268,115465033918153988346748953),(1271,14295867528),(1274,1441221706257014832),(1275,4686022485557972975654),(1276,38387195184885366476054557),(1278,1720444885033271361),(1281,169328817643556),(1283,436896998315434009),(1286,1261055728781828104),(1288,1261054627055607827),(1291,3514711),(1292,1860034479557951510),(1293,11474338740140002156585),(1295,1396185707835727910),(1299,1711437685778513980),(1300,572025878662758438),(1301,4686022485558174384160),(1303,314465182133603519358027694100),(1305,19647332235247982129446932),(1306,1135037963283595468),(1310,3468379744108309430294),(1311,8117414155484147056661),(1313,314470321470415540720478142508),(1315,76774611528019490816663605),(1316,1531291499445788692),(1320,12886466733),(1321,2213847997219260776468),(1323,572003885477265433),(1325,572010484694687769),(1327,1396172513494769689),(1329,1720444882952634419),(1331,9298280477630912700441),(1334,106115355779234),(1335,3210116313278843133972),(1336,27808430166941764950343700),(1338,1720444885033214017),(1341,869298094524833937),(1342,170428664692761),(1343,7084252354570109820981),(1344,14905446628855839596585),(1345,250079908047615781915729231880),(1346,37781330218939061262123040),(1348,4686035995257544867872),(1349,828750302903738501),(1351,1013427027301343385),(1352,3210012724991264759828),(1353,170428664815654),(1355,572025878662783005),(1356,13134568225872583925796),(1359,2398355979149968146454),(1361,421967749342159459622477478531062644752388),(1364,1116979029519540358),(1366,140202833797310),(1368,3468402264857574031380),(1369,1013430327111753888),(1370,1139547060267884750),(1371,170428463538214),(1372,15101100168),(1375,123709488226464),(1376,1013430327111319709),(1377,4685909893919564873760),(1378,124833028351989302738337814),(1379,1855533629716447300),(1382,17114652894),(1384,15973753008),(1386,140202833797270),(1388,1139516821281816738),(1390,262463237744544753136515039236),(1391,572024229797994543),(1393,170430141308966),(1394,1116978479696093205),(1395,314466089898014508338383159316),(1397,1148554258851397822),(1398,11437553330685716373529),(1399,3394583749617892139028),(1400,515042602433362833698198765704),(1402,17114521807),(1403,8302030241949530955840),(1405,1026937276561686660),(1406,119688268305299409180672066),(1410,1711436584052031547),(1411,136354475008087),(1413,11363649242107862130708),(1414,1387164214124421140),(1415,32039854998555396720312336),(1416,68916594074382001775902852),(1417,15503966423),(1420,1711436584052072507),(1423,45641635600347819841929248),(1425,1639378441399312433),(1426,140203236393136),(1427,15973802199),(1428,17114652887),(1429,108312969494662),(1433,8744747577974843482260),(1437,140203236311206),(1441,1026937277233332422),(1442,31132238211055851418157078),(1444,572010483352510493),(1449,136349642924065),(1450,4685896368825353682976),(1453,170428664791065),(1454,292766964483596310),(1455,1396172513696170031),(1461,1396163717401845785),(1462,106389051217826614702506001),(1468,1724948484660625468),(1469,38388006895683748747452445),(1470,139102986444973),(1474,28413151353713248545513494),(1477,15839535280),(1478,1540353673946374166),(1479,15101313184),(1481,1400666217383370777),(1482,169328817643540),(1483,1441187619047645213),(1487,1148541614803312848),(1488,170430141308981),(1490,10330613566177009647636),(1494,15503909030),(1496,68010194857511880233263124),(1498,1013430876397346969),(1499,123709958095008),(1502,8302034753246813757597),(1503,828750302635253896),(1504,139103322153120),(1505,1139540462862344349),(1506,1387155418836803613),(1509,127008694263941),(1510,15100272673),(1512,1607818055877165076),(1515,16711688345),(1516,14430101654),(1517,1396172513494868009),(1521,175928370536496),(1525,9408974511706863960236),(1526,140202632405182),(1528,123709823778911),(1529,63171059984759941666963478),(1530,123709353894045),(1531,562985691106295840),(1532,1950115267661439017),(1533,4611978786491584479254),(1536,11363649245956354154516),(1542,15089914069593136472110),(1543,20771337599837721755763337266649415684),(1546,1396185710385864745),(1549,8302030216658414452820),(1550,227055661408321),(1551,435579043897361968613270922097335309008913),(1552,11806353092076256960529),(1555,127008694264004),(1558,93091014645392451370721300),(1560,74960189938588396257722502),(1563,136354543050768),(1567,14905446628856040898589),(1569,2072663),(1570,14905446628856040955950),(1571,1945608371646890016),(1578,1148544363179597958),(1582,9408956494008477286557),(1583,1387164214594281513),(1586,9408956494009484419229),(1587,11474338740137854574621),(1591,140203236532443),(1592,3210003713942310035476),(1594,28412966764657727915630612),(1596,1040471),(1598,37783433354946639397535773),(1599,4685855836428237512726),(1600,105562780213273),(1603,15101255887),(1606,139103322202327),(1607,1139534415212847257),(1614,9371954915622180733078),(1618,11363757328497979400217),(1619,2072676),(1623,1148541614467522713),(1624,4686035991409253941277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab454082a9156d 0xa4e14988a88553 0xab62d381ef0ad9 0x23e42b682e50c45) (w 0xb962f785eb11c6 0x8be166822f1391 0x14b4277815d0fd1 0xc2e32a8c5e82bb)) (q (w 0x2c421fec45d0a79 0x12cc43e804d0b62 0xc4c1800f0a5a 0x77a026c5d90016) (w 0xdb4160440f8a1e 0xd8c1c983aa8583 0x172c10b858e86c7 0x3c0098258842f))) (q (q (w 0xaec2eb40098012 0x962007c34d0bba 0x4f2009c7690dfe 0x2ae459584af0272) (w 0x14a41fa807d07d2 0x25a09cc71308ea 0x14942aa4097838a 0x11a400442bb89ce)) (q (w 0xb34592842d06db 0x12209c5c718de 0x10ae0088007001a 0x2afc55987f90011) (w 0x2b0407b8008889f 0x2207bc1cb157e 0x11d415d85570a56 0x10dc00442bb8ff2)))) (q (q (q (w 0x10de55f83a90ab2 0x2ab410e83a50479 0x21f4163827b009a 0x2e2c21582db0a52) (w 0xb342f285cf064a 0x115c29a404d88ea 0x1fe42ab83a9146a 0xdc03880048753)) (q (w 0x9d413d8244800b 0x9d616b8008806f 0x96213dc4f90011 0x1e0088007001a) (w 0x22006c1bd13cd 0x4657a815d08da 0x14a423a81390aad 0x13ac17480088273))) (q (q (w 0x14a4498800709f2 0x10ae0df856085d3 0x252447c836707e1 0xc1c215436789a6) (w 0x1ec12243f180fa 0xd7c12242cb8596 0x14b443e81f50b62 0xb3419281030012)) (q (w 0x8f4036821c8207 0x41406941f5848a 0x13602687a681a7 0x1f40e5848512c9) (w 0x2b4423c81d086bf 0x114c16285cf0bca 0x592129c253003a 0xf9c03e831507aa))))) (q (q (q (q (w 0x220b2cbad0432 0x9a400442c588de 0x10b4134c5c70556 0x12ba155c2cd0b8e) (w 0x6d41f9442b81fe 0x108c182445784d6 0x189401181b4860b 0x134c47c836710fe)) (q (w 0x108e33b86b88047 0x1c82234c0c302f1 0x13a413a446d85aa 0x4a13ac5290cca) (w 0x2c6418240138e26 0x23e426983f310fe 0xccc58243058676 0x108623c842087e7))) (q (q (w 0x88213dc4eb04f5 0x1f44f742218676 0x121e19d8a7e8903 0x1b9420e845d0949) (w 0x127e1bc85110f8a 0x10743bd828304a9 0xde428885c10c62 0x83c28c8ade84ab)) (q (w 0xa0e16a8a4316be 0x127a20ec10f0c89 0x116c58f449f9486 0x127c45d809b12b2) (w 0x2304622897f0a0e 0x1f41bc82d510ee 0x130c25544a3866e 0xd40f3803102fe)))) (q (q (q (w 0x59404d831515f6 0x22ea018c07d07ce 0xcb401884a30506 0x69405e832b066e) (w 0x21dc2448a5b0f6e 0x131c26484d10bee 0x140c0b88c468063 0x1fa422d81a506ee)) (q (w 0xcac1b48359133a 0x5743b185b3132a 0xe5401888cf15ea 0x1652018c0070bee) (w 0x30344bf8741093e 0x21dc46084d10992 0x2f4196833705aa 0x165428986e482bb))) (q (q (w 0x57412a869f0e7e 0x132400882d5119e 0x69443b88c109a2 0x17dc00383950062) (w 0x13544bd403192fa 0x17dc018815d8fa6 0x59607088cc8063 0xb540b8c1050779)) (q (w 0x59412ac1b70676 0xc446684d309b2 0x3ac4ea876282cb 0x1c1148af501f6) (w 0x95403487a881d7 0xa0e26981650bf6 0xa0c53386e10c15 0x1fea018c03102ca)))))) (q (q (q (q (q (w 0x3820b2c1eb17a2 0x38626984d904aa 0x38412ac6011199 0x4600380108507) (w 0x298c4cd85b51505 0x6dc0f5848f11c2 0x11e4653837f01aa 0x3541bf84190f26)) (q (w 0xe5400888cf07ce 0x4446785131176 0x223c26a87d3072a 0xc407088cd0506) (w 0x1dec211869c86d3 0x290c37a8451054e 0x6dc05e8337065a 0xc41ca8011119e))) (q (q (w 0x38446688771182 0x13543e984d10992 0xa0e1b48283111e 0xa9e0708255111d) (w 0x96407f8bf30059 0xf9c0ec83b70962 0x233c0d2851306fe 0x38446683950022)) (q (w 0x13543e982830f6e 0x275a016c8bb054e 0x2fe43bd42838376 0xcdc1968a4308a2) (w 0x233c43b80bd06fe 0x233401883950022 0x1f4c26884c901c2 0xb601682a709aa)))) (q (q (q (w 0x384153c5f71179 0x22421b4c02d0076 0x38401685fb0bee 0xc2e185872c877b) (w 0x82420cca1b1525 0x17dc2fc88b50847 0x3840168369077a 0xf2c162402d8062)) (q (w 0x2214018c815176a 0x41402840e18bf6 0x84c5cf8c811126 0x20541e5800908de) (w 0x3842fd88850f52 0xcec21740e1872a 0x17dc070832086d3 0x1eb2070c02d098e))) (q (q (w 0xb407083bd91b2 0x2a4c50d82be885f 0x1a401d88a50412 0x10be070802d085e) (w 0x123e19d860d1455 0x354358449f8a06 0x1e5c3dd859103d6 0x64424f88bf116e)) (q (w 0x84c5cf854f0ab2 0x20541e5800908de 0xc8401d84c70bf2 0x10bc070802d0bee) (w 0x127e21784c70062 0x123c3dd8b930455 0x153c2ac85030322 0xf2c004846f173e))))) (q (q (q (q (w 0x1412247c33b102a 0x1dd432a83e10916 0x2efc12c448b8ef6 0x128e03e8a8b0db6) (w 0x127c24781bf0626 0x3842fb8321085e 0x224a070c02d098e 0x242378b9f0086)) (q (w 0x6a444588150796 0xf4444287c90f52 0x124c600442f8bf6 0x137c19d85f90f9e) (w 0x13041e884df0fae 0x123e26383bd0c82 0x1f3c2ad848b0515 0x183401d87d10bf2))) (q (q (w 0x131c32084df0fae 0x10bc1de848f07a2 0xef6070802d098e 0x15fa217c5fb1109) (w 0x11bc2a785590a06 0x183440a83cb0012 0x122e2fb83210ec2 0x10bc32081dd085e)) (q (w 0x1f3426f83d083bb 0xf44263848a87a3 0x1f5c28088be8917 0xf44320803b0916) (w 0xef40ee8069098e 0x38601684c701c2 0x22a40eec0bb111d 0x1b321dec02d01c2)))) (q (q (q (w 0x10f41cb83c31162 0x10243c981750566 0x16cc23782130656 0x2d4c3b1837f132a) (w 0x5d63db8c8d102a 0x16cc1ac82c30699 0x323440a8763132a 0x5d60ba8213800e)) (q (w 0x3841de88d90f6d 0x1e4c0d0837a8587 0x154c2378354869b 0x9340bc43598812) (w 0x12c056813f013a 0xda204ec08d02c2 0xe5415282c908d2 0x12c04e8c30815b))) (q (q (w 0x23341ca808d015a 0x18341bf8549069a 0xd54467809108de 0xcec28185270a52) (w 0x154c0df8359119a 0x22a4161804b837e 0x23607084c7005a 0xb5c64688150011)) (q (w 0x179c15282f48123 0x3fc63f409d8b66 0xdfc04e81dc815b 0xd641aa81910a96) (w 0x131c048c7d30122 0xb407088a9011a 0x18c42268c0e813b 0x1a0c48a818d007e))))))) (q (q (q (q (q (q (w 0x32406b81690d96 0x65c1bf8a2f172e 0x49419c88c10a06 0x27446684e10586) (w 0xfe070808d0fa6 0x6440d68c370aa1 0x2304263803f0086 0x274466802d1152)) (q (w 0xfe070808d0fa6 0x22a401f8641119d 0xb6263802d01c2 0xfe42684d310b1) (w 0x10e016861906a5 0x17ec046c03f1091 0x10e01680430072 0x18044478a5b0f6d))) (q (q (w 0x21f204ec0431152 0x1c5be87d90732 0x1f4c04e88cf0193 0x131c300888f09aa) (w 0x10c01688571152 0x23340d388a8813b 0x38602187b7013a 0x23cc199838712fd)) (q (w 0x414202864b14a6 0x192c1a28a5282c3 0x586082840502c2 0x223c26c80eb0fa5) (w 0x22a404e88cd09a6 0x10c07088cf098e 0x276290897e8087 0x223c2ac84df0a35)))) (q (q (q (w 0x233426380bb08ea 0x10c0168857002a 0x21220b4c03901c3 0x216c3d185fb14ae) (w 0x11bc2ac819102d2 0x190440a83cb0012 0xb4263804301c2 0x386117815c8087)) (q (w 0x2f6425784c30ec5 0x9bc0d1879282bb 0x57407f85490bea 0xedc554817b029a) (w 0x144c16a816b1176 0x3242d188cf0716 0xd943ec8bc3037a 0x22cc4be84d50fa6))) (q (q (w 0x131c46680e10bfe 0x22a401688570086 0x51408c80048193 0x10c01689250296) (w 0x1fec30d830a81c3 0x15244ac414b82d6 0x3840a588bb01ea 0x126c30283c31166)) (q (w 0x223c3e980f1037a 0x22a406484d309b2 0xb442b8043098e 0x137c227888e8193) (w 0x10c64788cd0396 0x386064802d10ae 0x32407080f70fa5 0x326021802d10ae))))) (q (q (q (q (w 0x232070c5fb1091 0x3245eb85fb0bee 0x6a046c02d0086 0x17dc42782a1090e) (w 0x216c09283bf0bf2 0x1a45eb84c70c82 0x10c064808d0062 0x29c2016c4c7005a)) (q (w 0xe041a188ef07f2 0x13dc3368389070e 0x25b4459888f11e6 0xb42ff8601020a) (w 0x3340d588771182 0x2332018c2d50fa6 0x3340d58031009e 0x22a445d82d50fa6))) (q (q (w 0x12fc45440318f6e 0x233c3db87d3019a 0x2baa018c0310556 0x12fc47988cf06de) (w 0x25ea021c105033e 0x1f64021404f81aa 0x1edc4548031009e 0x13e4e88b948087)) (q (w 0x23627e84ed0011 0x2bd407d84fd0011 0xd22004c00701d6 0x16c4478875004a) (w 0x804108813b0012 0x1a8417684bb03c6 0xe1c4c9894911de 0xccc1a2866f0cda)))) (q (q (q (w 0xb4529812f11e6 0xb5416688771182 0xaac45d8105033e 0x223a012c1a7119e) (w 0x233c01280d50012 0xc445487b7034e 0x22a012c043119a 0x119442b403186fe)) (q (w 0x215c016838e8087 0x10c3e98009119e 0x4401888ce8117 0x223c06a8855119a) (w 0x215c0db802d0116 0x22a43db80430fa6 0x1bf45854025804a 0x1ba2018c9931292))) (q (q (w 0x4ac084818707fa 0x10e0d5806300fe 0x1e4c23c82d10bcd 0x21dc46088570086) (w 0x21403081848087 0xdac2c28a810cc6 0x168c307804306ba 0xcd40918621084e)) (q (w 0x19fc3b7816d02de 0x1b34337871b0caa 0xd1c2b18ca5132e 0x22cc0f58601119a) (w 0x1f4c0d580cd0c0a 0x22a43db88c1005a 0x69c4664043804a 0x1edc00488cf0c02)))))) (q (q (q (q (q (w 0x34a021c0431152 0x17fc45980310cde 0x6d2030c0d5005a 0x125c30e85f303d2) (w 0x264c4a488f90922 0x3544a48a4901aa 0xd14069866f0062 0xb403088cd03ae)) (q (w 0x223c06a88a9004a 0x2fb2012c7b70086 0xe445ca40318a5e 0x237a021c347019a) (w 0x1c12e4061800e 0x22e0038356810b 0x1032064c00715b1 0x1c43e40d3800e))) (q (q (w 0x3d60038a6c81d7 0x226a07dc00708a5 0x1c37b4109800e 0x52e003848c8247) (w 0x752033c00700cd 0x1c16d415d800e 0x5e600382ea82d3 0x40a0bdc0071305)) (q (w 0x1c1294103800e 0x25e0038096830b 0x9420c3c00704cd 0x18c0cd4007800e) (w 0x10e0828042831b 0xb54467860d18f9 0x223c00a88cd009a 0x7143e985a30176)))) (q (q (q (w 0x11d41668b8b086e 0x1a2a026c02510ae 0x66e0828173128a 0x10c0cd805b02a9) (w 0x23343e980438326 0x215c23a804d002a 0x1edc01280bb111e 0x5560e28532809b)) (q (w 0x1360128857009a 0x1dba027c60d009d 0x21a023ca27008e 0x21e64681db0246) (w 0x102404382cf039d 0x94026839508ea 0x23340d98504810f 0x2ec44780d5010e))) (q (q (w 0x21e02687b7004a 0x21c01284fb0425 0x11e19d80468247 0x233c091819b919a) (w 0x134016808705d2 0x22ea043c7b7004a 0x223c02683ed13f2 0x233c3e980870176)) (q (w 0x1eda091c02504ea 0x1ab4477804d0456 0x35409188b3185a 0x1edc01280bb111e) (w 0x48e02687d3010e 0x1edc05d8043111d 0x233423a87d3010e 0x5d2021c0250246))))) (q (q (q (q (w 0x2ec447804d09f6 0x9402182e9119e 0x10c17488cf0336 0xb43db8025009a) (w 0x10e29783c0804b 0x8ec06480330125 0x7840bc83b30282 0xce16681c700ee)) (q (w 0x8ec064802f014d 0x7840bc83b30a92 0xb340e380770066 0x20403f8adc805f) (w 0x184413584e48067 0x43c10786cd01ae 0x234c0ac87ef0226 0xb41bb8b5d0a8a))) (q (q (w 0xb5419c88771182 0x1363e982550362 0x242043c3091199 0x65c5444091956a) (w 0x1a84140821c8127 0x5440a3864901fa 0x5b407f8113021e 0x1fc341867f0132)) (q (w 0x1ab435a80810106 0x20616a82ef05ce 0xeac0ff80031245 0x1e4c040832b0bfe) (w 0xbc1b1848901b6 0xe2c5bd88cd12fa 0x90c4608877005a 0x664166824503c6)))) (q (q (q (w 0x1f446785130fa6 0x194c347402f804a 0x8a409b4007800e 0x1c160821d0006) (w 0x1f4121802f0206 0x94092895b059a 0x319c60a400790ae 0xbe3e986051166)) (q (w 0x223c06d82b911a9 0x22ec46787d3005e 0x223a017c8a9000e 0x22cc32a8605015e) (w 0xd1c4d7801b0ede 0x22ec3e9802f119a 0xbe46788a9000e 0xb641c087310511))) (q (q (w 0x16942d38bdb040e 0x5ac6338591068e 0x181430088b3119a 0x20616a87d30912) (w 0x8341e7802b03f5 0xc40e08763058e 0x2f6c345836f01fe 0x23340b986ad11de)) (q (w 0x36c1f188b30bfe 0x1c0178081111e 0x22ec45487d310ae 0x191403f82b4800f) (w 0x99432c869d0d52 0x5440a78211072e 0x2d7c19c83cd06ee 0x1b340b6816f05aa)))))))) (q (q (q (q (q (q (q (w 0x1ad44c988ef0cfe 0x223c06d8bc50d5a 0x230443b802d009a 0x22ec3e981b10672) (w 0x223a015c8a9000e 0x1f4c104804d08e6 0x22a445d80070056 0x90c10c850a800f)) (q (w 0x256c166807d048a 0x3fc258402b824a 0x1ab4477802f85f2 0x17fc06d88b3161a) (w 0x2dec4668601111e 0x144c3e982d50716 0xac45483e7119e 0x2d24012800710ae))) (q (q (w 0xc6c45487d3119e 0x22ca003c00707ce 0xd7c12b802b87c6 0x72c4c78abf0ec6) (w 0x2ec44780db004a 0xc645d87d3000e 0x1f4c056891f0121 0x21c00380bb111e)) (q (w 0x2304467803110ae 0x4c01540318fa6 0x9445d80310272 0x1c05d888f01b6) (w 0xb8c43c40138fa6 0x11d400981d90ebe 0x12003c025000e 0x4e0a4814501c6)))) (q (q (q (w 0x4642a480050019 0x9400381bd0026 0x3604780ea800b 0x83c135865f0609) (w 0xddc1cd89cf0d9a 0x4e19d81a505aa 0x94092895b0009 0xe0c125400590ae)) (q (w 0x24dc00d828504c6 0x17fc45987b50b22 0x23044668601111e 0x28a4002800702ce) (w 0x82416a88a9119e 0x22ca00dc8bb000a 0x88c09f83e3079e 0xae01280070186))) (q (q (w 0x10b416385cf0109 0x11ac43c80c101ea 0x70418e87630056 0x6f400288bb0086) (w 0x244478857004a 0x32015c0070036 0x286c45983030a5a 0x15243458aa900e6)) (q (w 0xac07f81190236 0x6f400d8009111e 0x22ec0038857000a 0x17fc57d4009804a) (w 0x1f407180ed02f6 0xf941fa400d8c02 0x44c20e401b88ce 0x1b2c22f8c1e8057))))) (q (q (q (q (w 0x694484876b0a82 0x2612018c51306f2 0x1ab435a89151346 0x14e46538449078e) (w 0x12d401881130056 0xde416a88c110ee 0x2f419683370a26 0x1e4c64e85a1119a)) (q (w 0x1804447802d0506 0x1684466801b001a 0x22a44678025000e 0x117c4d88c1e801b) (w 0x1504365877b0f26 0x24243b5831f04de 0x13fc00680ff0a92 0xcdc19688cd0d3a))) (q (q (w 0x2f42d086e50656 0xb446783790a26 0xb540b388c110ee 0x6c4548007034a) (w 0x9ac301400d804a 0x83c366802b11f2 0x2fec3d28a330042 0x233419d8a85139e)) (q (w 0x69400683770022 0x230443b802d05aa 0x361ca88a9000e 0x2efc1ff8a8b02f5) (w 0x1e4c03c84790376 0x277447786cb0cfa 0x1c16a8209043e 0x22a44678395004a)))) (q (q (q (w 0x6e00488bb001a 0x860d2820917ed 0x3400d8011119a 0x1c4548009072a) (w 0xcec02740099176 0xfbc1058359119a 0xb40a180c31552 0x360128007037e)) (q (w 0x32008c4fb06b1 0x1e4c03b80890a92 0x1401682310342 0x940df8011119a) (w 0x3dc42b4005800e 0x3601280070012 0x241748005119d 0x87c5454005800e))) (q (q (w 0x12c105891f0a92 0x6fc0068395000a 0x1600380250012 0x2c9a004c5131349) (w 0x79c2778bc30bb2 0x18043ec85ff1686 0x1b0c017400d87ce 0xe2c1f388f70ef6)) (q (w 0x2422d82e28023 0x69425880ff0a92 0x44466800d10ae 0xb446782d50716) (w 0x9400283e7000e 0x10fc43c40079152 0x2ca400389b70ebe 0x9400281d907ce)))))) (q (q (q (q (q (w 0x144c0cf8298800b 0xcec11087ea800f 0xce404a400986f2 0x4603d8476801b) (w 0x5c200dc28b1109 0xb540db88910676 0x2212017c8d9004b 0x17e4002404391b2)) (q (w 0x1362fd80048097 0x16fc2d383850149 0x23fc573894b0b7a 0x144c0cf800710e2) (w 0x213c026884901aa 0x21141a8802d0096 0x216c01d88510c1a 0x1e00283530072))) (q (q (w 0x64455c81050305 0x216c00784370866 0x17e42fb821b08ea 0x2ec42480d50076) (w 0x182c11f8c870072 0x1401c8007109a 0x143434c86f2800f 0x12e0db889111a2)) (q (w 0x17ec0258855148d 0x2de400d404b8bee 0x17ec19d82e11126 0x6e2fb804b0642) (w 0x2ec45682411511 0x1362fb83210676 0x2e2a027c2e11109 0x16c2d18233054a)))) (q (q (q (w 0x1a543958ab91532 0xbc40b286b30786 0x224c0f5859101aa 0x17e402388bf116e) (w 0xc8419d804d009e 0xb4003801b0096 0x1e00285f70076 0x1e8c2fb81f90f71)) (q (w 0x2f3446b401b8072 0x6c3d6837f1512 0xcec3108765122a 0x1e8c3dd87b90c1a) (w 0xe42fb802d000e 0xadc4274007800a 0xd4c42288511092 0x17ec01c803b06a2))) (q (q (w 0x17dc01780050bf2 0x4200dc0050bf6 0x294403d82cf15e2 0x18ec0e7823f00a6) (w 0x11d429487a715aa 0x2bd4305803905d2 0x6c021884c805f 0x1c01785fb0072)) (q (w 0x4c3d4401b800a 0x1eb43d887a30f72 0x1c2fd802f0036 0xec01685f70072) (w 0x28a41914007800a 0xec42882d50412 0xbe12388bc8037 0xb541bb81a50895))))) (q (q (q (q (w 0x2a4a021c8bd115e 0x8410488b502b6 0x2a5c3e140438086 0x25fc5218272808f) (w 0xf641f989d308fe 0xfd447c83e10242 0x117422f87750eee 0x116447b878308b6)) (q (w 0x11c25181910376 0x21443068853004e 0x216c424884f0ab6 0x2f5c01d835310a2) (w 0x11e18985fb0bf2 0x12e45f85a11179 0xc2026c9911125 0xc61bc831f0386))) (q (q (w 0x261c0a380170161 0x1a7401880ff0056 0x1e5419b832d0dca 0x128c0dd80bd0d32) (w 0x23144038167034a 0x12c16a802711a2 0x4c03e83130076 0x17dc01d804b009a)) (q (w 0x6c009c0470bf6 0x138a00dcbd710b6 0x20f4200815d07aa 0x1e543ea807908f2) (w 0xa6c33e800d116a 0x238c34a87350d96 0x1aec35f88ef1326 0x22f44688209143e)))) (q (q (q (w 0x2401088be801b 0x6c2fb803b001a 0xe2c49b400d8026 0x1a4424884f0b22) (w 0x216c42680bb0bf2 0x4e5eb803b10a2 0x17e44498419116d 0x22fc45682090176)) (q (w 0x17dc190803b0012 0x36034800d0026 0x7c42d380cb05bd 0xf8c16a8207126e) (w 0x16442ad816b1436 0x2144429884f1092 0x2212009c03b06a6 0x32bc45282bf0846))) (q (q (w 0x1a42fd80130086 0x17dc006860b0bf2 0x1401d800717ae 0x3340984005805a) (w 0x2334088897c800f 0x4e002800d913a 0x11d430282bb0751 0x2edc4768b8c8037)) (q (w 0x1744474820b0d5a 0x4341d780970656 0xb5436c87d3059a 0x1444e801b111e) (w 0x6e00a88cd0f6e 0x2a8c2d280d11019 0x83c15683db02c2 0x239c12d89e307be))))))) (q (q (q (q (q (q (w 0x26b40ef89c1082a 0x19b447188ef11da 0x143c0cf81070cde 0x255a010c55b05aa) (w 0x169432d82e508be 0x9c412d84a109ae 0x143c47689ad1382 0x4bc06285d30266)) (q (w 0xb60cf81070042 0x42c26b8b6d0cb5 0x174c099850f04e2 0x280a018c19f020e) (w 0xe1c551834503de 0x1c3c361841516d6 0xb435687190062 0x8409785d3018a))) (q (q (w 0x223c30288b30026 0x230443b82d5140e 0x22ec3db819f020e 0x23ca010c005113a) (w 0x2b341b784c3147e 0x177c046827f128e 0xc945f5814b0ec6 0x1f4c30280d30b8e)) (q (w 0x69c2b9888f119e 0x1edc0cf8107140e 0x310c4668857059a 0x86002889d0042) (w 0x223c30281891165 0x67c08388bb0622 0x1444e850f0f6e 0x18c465402d8042)))) (q (q (q (w 0x29ec1d5879306de 0x181408485c70296 0x15cc44788cf0fa6 0x215c18c8a07034e) (w 0x233401087b7033e 0x1444e802d1886 0x1e1a380068043 0xc9431a820b1779)) (q (w 0x11d4166801b0bca 0x844548857038a 0x6c0c484b88037 0x223c06a8567119e) (w 0x21dc00387d317ea 0x1444e81071182 0x22a400a88cd0f6e 0x1e45d88570042))) (q (q (w 0x3340c983471219 0x159c447401b820e 0x147c00d87d317ea 0x22740038169119e) (w 0x5446687b7000a 0x1e42b80211152 0x6e58384f30eb1 0x14010cc711139)) (q (w 0x1edc06680070672 0xb600387d304be 0x140c44e801b1199 0xc6002856e8037) (w 0x6c19d80210f6d 0x24c2010c007000a 0x354010404389ea 0x22a4021888f0f6e))))) (q (q (q (q (w 0x86281802d0062 0x6442aa84c705c1 0x11d400380050036 0xc44548043111e) (w 0x843db8503005a 0x22745a98c748037 0xcec00d87b7000a 0x25f200dc0070026)) (q (w 0x6e3db801b01aa 0x233419d872f0f6d 0x1444e80070036 0x6e1668186800f) (w 0x86269845511b5 0xb64678a970fa5 0x6f44208021111d 0x143c467860d005a))) (q (q (w 0x1444e800700fa 0x2fac01b85de8043 0x1312016c2cd0b8e 0x57c0a383150932) (w 0x874005805500b2 0x9dc2ef83ab0c6a 0x8dc0ff824f006e 0x18142408763005a)) (q (w 0x1f41228243000a 0x6c16082cd064a 0x2e14447400b800e 0x6c3e984d90016) (w 0x2274492850f0042 0x186442b8007000a 0x140ab400b8026 0x22cc01181768043)))) (q (q (q (w 0x1aec4c98c5f08da 0x223a011c8bb0d16 0x5f43e9402d81b2 0xe841d288730986) (w 0x251c56681af00c2 0x116c23c85a30f26 0x2c9419285df0ec6 0x233c2e3810901a6)) (q (w 0x1444e802318f2 0x11f401640238a6e 0x8243568a3d18be 0xb54002889d0dbe) (w 0x1f4c0d78792805b 0x19c22d84790b46 0x171c0848b250bbe 0xb445d4037800e))) (q (q (w 0xc40118021006e 0x45442b80130016 0x28f2005c005113a 0x1a2a011cab1084a) (w 0x23da016c2890e6e 0x1444e838b0d7a 0x2cca018c8cf0026 0x2fac2ef8325011a)) (q (w 0xb445d85c70212 0x181407888b3022a 0x1c0de801b113a 0x454011402d800a) (w 0xb4447847d09a6 0xc400d850f05aa 0xd1c19983450fa6 0x215c00580130c32)))))) (q (q (q (q (q (w 0x1c002889d1182 0x2274094800c8017 0x2c0d2800b000a 0x1bec32f84568017) (w 0xeb406e833b11f2 0x240c088400d89a6 0x22a41af80068027 0x100a00dc8570016)) (q (w 0x8e2a985590852 0x6c002840b1139 0x29d401188ce805b 0x23345d086c30ef6) (w 0x6fc27a8a8f1782 0x1444e802d0fa6 0x6c00588a9000e 0x1f4c0df84848047))) (q (q (w 0xddc011888f053e 0x6c23a807d07ea 0x22a40038005113a 0x100c3cd401b8016) (w 0x5ba011c1c90ff2 0x2e433f82fb0066 0x1ab435a838111de 0x36c26f8173053e)) (q (w 0xaec1a3888f08fa 0x215c0e58015119a 0x21dc16a81150aba 0x1c002889d1182) (w 0x8400588a90036 0x215c1598015832a 0x22a4003801b0396 0x22ea016c7d30016)))) (q (q (q (w 0x1ab414b88ef0d16 0x5408a8173054a 0x8400d8005113a 0x2334447800b1152) (w 0x84016811f0576 0x563e9800b1152 0x9e407e8057064d 0x100c21c84310152)) (q (w 0x26243cd811f07a6 0x1e4c03c81c90046 0x840038475002a 0x2e3a00ac00b1152) (w 0x6e0df895f18ca 0x2c4548021002a 0x2f5c4274007800e 0xd3c3d5400b8f5e))) (q (q (w 0x862fb889e802b 0x8e003800507d5 0x2194154806503c9 0x1aec348865d0e12) (w 0x3432480010d9a 0x11f416a84dd0412 0x37406588550676 0x362fd80068003)) (q (w 0x182a016c0051106 0x23640114031847e 0x4344794023805a 0x1c01c80e0805b) (w 0x31c41b7862a8067 0xdbc47940379522 0xcac1d983ab0322 0xc3c08380d5006e))))) (q (q (q (q (w 0xde0118007059a 0x17c01f812d1099 0xdc01180d508fa 0x2bdc5d8403f8066) (w 0x216c23a85f90822 0xb5436c87c30ace 0x8c06a811100be 0xfc0198037000e)) (q (w 0x1dec4f4842e8067 0x2bb436086c3142e 0xde0118033000e 0xfe003803b054d) (w 0x23941b785030c75 0x8c08681b7005a 0x140c20d897e8087 0x1c8c31d848304c2))) (q (q (w 0xdd44c988ed0da6 0x19dc1ed836f06e2 0xb4337866d0cea 0x4340138ba50086) (w 0x4ca016c1b70046 0x10414383b5013e 0x19b419b832d0ee6 0x30740b8820305a6)) (q (w 0x344062806b06ee 0x221444981b7005a 0xcc01f800d1116 0x8c01b810d05aa) (w 0x340128884805b 0x96019802d0c32 0x9400385f70541 0x4ec02c8c54805b)))) (q (q (q (w 0x78c02d82a507fe 0x1b2c5018a0d072e 0x1b0447789930cea 0x224c5ad83770d76) (w 0xb5401d800500a2 0xcc19d8023021a 0xb40068475000e 0x306c3e44037804a)) (q (w 0x6440d4855906c2 0xb40068475006e 0x1bc401280230066 0xc2011c0230066) (w 0x8c09280070072 0x1c03485768047 0xbc45f40258046 0x1a5400f402d8076))) (q (q (w 0x45c359894f0e5a 0x7ac2c8833b1406 0x17e42fb888705ba 0x2124444888b0412) (w 0xec01c8025001a 0x140118015000e 0xec39c88ae801b 0x140118015000e)) (q (w 0x131c5f889f6803f 0xb541bc80090c1a 0x2ed446e82c48013 0x9ec0df85530a4a) (w 0x15c2012c1bf1256 0x2202017c0070046 0xc608884d30cbe 0x252457e87150dd1))))))))) (q (q (q (q (q (q (q (w 0x145c28e86bb0a72 0x13744938ba1108e 0x1ec423e802705aa 0x1e8c19d87b30076) (w 0x3408880070072 0xbc0028023002a 0x1c2fc800a805f 0x1a4003400b8046)) (q (w 0x17e44574033805e 0x1d9436240378076 0xdc16a80010ea6 0x1c0058033075a) (w 0xa4c269847d004e 0x8c00a8111005e 0xca000c00d000a 0x1c00683bf044a))) (q (q (w 0x40028023002a 0xa4c01880008017 0x8c00a800d005e 0x26a2000c00b000a) (w 0xb5410486d910d2 0x3423e8111077e 0xe40028023002a 0x1c01780690a6e)) (q (w 0x17c016400b8002 0x140118015001a 0x2c003802f00d2 0x1f5c0df8460805b) (w 0x3423e8111123a 0x2c0028023002a 0x22018c02f0002 0xb423a80310412)))) (q (q (q (w 0x8c00a800d0222 0xbc0008069000a 0x1a2004c00b000e 0x444005833b003e) (w 0x140118015001a 0x7e01780070bf2 0x9448e84230f9d 0x2c00485f9003e)) (q (w 0x11f4017800100d2 0x54003800d0222 0xdb2000c0050046 0xb342f2400588de) (w 0x2600083a2800f 0x472005c3410125 0x37c53e400d91de 0x8e4778ac4803f))) (q (q (w 0x4f2012c0010761 0x191a016c25900e2 0x234c3f786cb0bda 0xffa017c34106ee) (w 0x84454f403182f6 0x2bbc2028249024e 0x4141bb85090a2a 0x6dc29f887b0882)) (q (w 0x8608880208067 0xbca01bc00106b5 0x4072403b8002 0x10600080f2807f) (w 0xeea021c0011301 0x41ee40478002 0x136000808a8097 0x3ea024c0010091))))) (q (q (q (q (w 0x4059404f8002 0x14e00080e880a3 0x3e202ac00101dd 0x401e40578002) (w 0x76000801c807b 0xc0202cc001060d 0x40fb405f8002 0x19600081f280c7)) (q (w 0xfc2033c0010719 0x40c240698002 0xf601e860a8003 0x32005c4df0015) (w 0xac0c7400d8412 0x24b44b38a5e8057 0x16f4202833106f2 0x1ae26d84cd0b7e))) (q (q (w 0x15c029864d0061 0x1f4c12f8cb08063 0x1c602188cc80af 0x83c08089bf14e1) (w 0x7d414e823c80e7 0x1de02f82cd000e 0x22ea03cc0090f6d 0x843ac407f8012)) (q (w 0xf6c537402185ba 0x11f4088810100e6 0x2b9417f4073821a 0x11f401081250fa6) (w 0x11c4474081913a 0x1040bd80348107 0x9403e8147007e 0x9142ed809a807f)))) (q (q (q (w 0x4642a48063005a 0x16403e803f0236 0xa0c00b8548805b 0xdf415887930056) (w 0x1b5436188f90cfa 0x23dc0c5877b0eea 0x154025860d09a6 0xde445488c1004e)) (q (w 0x12243db802d1166 0x2c8c2b54017804a 0xf143a3854113ea 0x1a8c471871f0d96) (w 0x1aec36088ef0d3e 0x2d544ee8c3f067a 0x144c10485bf0b7a 0x2a7a01fc4d50016))) (q (q (w 0xd4159814301fe 0x1e4c0e985d5046a 0x22ec21081d907ce 0x298c2dd85e9007e) (w 0x26c4228857912c2 0xde445988c1004e 0x22a42898489005a 0x7b201ac0250fa6)) (q (w 0x108401588bb0ab6 0x1d7419787930d3a 0x238c1cd867d06fa 0x1dec3ba86d50d86) (w 0x9c00b87d3006a 0x22a41bc88b31182 0x9424487b7005a 0x1b2c07f876a802f)))))) (q (q (q (q (q (w 0x1e4c289867d0962 0x164445d842107ce 0x22cc244802d002e 0x9445487b7034a) (w 0x148c3ee40178106 0xe7405181328057 0x2424365866d0a86 0xd60db83790ed6)) (q (w 0x110c222802b0c61 0x4142388035161e 0x134428988c106f2 0xde40db8ac3004e) (w 0x33a015c8a9071e 0x1b4c4a486710e3e 0x5a01ac6cd0d9e 0x227442b80830056))) (q (q (w 0xae02f8162802f 0xaa01fc06d042a 0x20a015c06d0432 0x144c1c5846309a6) (w 0x22a400e87b7033e 0xf241fd4041919a 0x1b41f4802b007e 0xe01282cd0006)) (q (w 0x5e0218041002d 0x179c03182a3051d 0x11e416585e50006 0xe166805f00f6) (w 0xbf200bc009002d 0x12ac07f83d9061a 0x5a015c209095e 0x24459401798f2)))) (q (q (q (w 0x24299403f804a 0x223c00587d3037e 0x12c00b8009008e 0x1a005c01500f2) (w 0xe4c033400788ea 0x2442b4015806e 0x2e0058079003a 0x5c29b80430c7d)) (q (w 0xcac0a6817e806f 0x10ec28189cd0aea 0x13e400789310b46 0x1864314821b080e) (w 0x5c23a80bb0c1a 0x13405f400f804a 0x85c3268b430962 0x2f2c1f38317184e))) (q (q (w 0x9423a80310176 0x18742d280e68083 0x2d4c082800e8097 0x10423a803106f2) (w 0x49405d888f00ae 0x1dec025404d802e 0x1aec361806b11f2 0x9c3068a5f0696)) (q (w 0x28fc095404b86f2 0x15d4195866d029a 0x10d4281837b0ed6 0xf5c1fb805b1626) (w 0x2f2c1f38317184e 0x62c28a804b1176 0x23043068b53020a 0x223c02b837908ea))))) (q (q (q (q (w 0x13409280170176 0x9f40a9404b804a 0xf641f385031176 0x16e43e38931082e) (w 0x2e2c2dd8793052a 0xb340038003002a 0x230401386190c52 0x5543e984df08ea)) (q (w 0x5c1c580bb111e 0x10dc2b24007804a 0x6342dd8793039a 0x1b0439a86750fee) (w 0x2b9423a8a5f0d7e 0x49405d888f02aa 0x19c40a9404d820a 0x11ec09585030f26))) (q (q (w 0x16c5898057882e 0xf9c18b8b4307ee 0xe2c003804d00fe 0x2b9426f8193020a) (w 0x12c42b81550fa6 0x5c05d8475111e 0x944608027024a 0x169c146809c800f)) (q (w 0xdcc1bd84e1099e 0xda025c9cd003e 0x2401f800b000e 0x104018800e800f) (w 0x5c082838b08ea 0x29f2007c12516a6 0x1b2c3618329044e 0x140c4fe876b0ef6)))) (q (q (q (w 0x3c2c888bb1626 0x4140038037007e 0x5c0aa88570016 0x241428a804a801f) (w 0x4140c9860d0682 0x6e40a940318716 0x105c21985031572 0x2b9426f87930a9e)) (q (w 0x223c00182950b72 0x18a405d84751716 0x21dc4608619024a 0xb3400b87d30326) (w 0x18a41668015004a 0xc442b838b020a 0xe46088770fa6 0x2c4c57284df00ad))) (q (q (w 0x223c1eb83f700b6 0x2f2c1f38317184e 0x164403f80bb08ea 0xe2c01888570006) (w 0x23040928017020a 0x943e9819310ee 0xfc01b800b001e 0x2272001c009000e)) (q (w 0xe63c80030012 0x31a003c6b70265 0x1e00386d700ba 0x2e42b801d0f6d) (w 0xb2007c0251165 0x5644e87b7008e 0x1b043ad871f0065 0xa200bc4d30d76))))))) (q (q (q (q (q (q (w 0x404014c5a7067e 0x2bbc28a801714fa 0x134c0db810506ee 0x11c44788c1004e) (w 0x5e0078071002a 0x233c00b82e91151 0x107a00bc003113a 0x99405080190882)) (q (w 0x161409a80b50a7e 0xe9c01a866f0e36 0x2b9412f88c106ce 0x1f4c26f8341024a) (w 0x10ec0554019911e 0xb3c4dd85e70546 0x11d40e7807b0022 0xfdc3d383e9004a))) (q (q (w 0x22a401284750c82 0xe5402380170032 0x49400780710c32 0xc44e88cf002a) (w 0x1c448188a88023 0x560088047111e 0xf641e18a19158d 0xfd4200811506ee)) (q (w 0x1a43e984df08ea 0x11c447847d002a 0x1edc008807100fa 0x28444f183b8802b) (w 0x1d6c33a8a170ba6 0x2b8c46186bb0d82 0x43428a802900e6 0x9c00bc377033a)))) (q (q (q (w 0x44023888f1182 0x4600a800f00e2 0x22ea00ac3d91675 0x233c00880199652) (w 0x82014c003113a 0x9b423e849d0e1a 0xb60088029008e 0x144dd807d1571)) (q (w 0x233c45d85c718de 0x1d64008802d1152 0x1edc014849d008e 0x24ea018c003004a) (w 0x28d431b81fd0a06 0x31bc002837716a6 0x22a446788bb0b8e 0x49424e8759005a))) (q (q (w 0xa400880470062 0x111a002c003004a 0x23b450c875b13c6 0x11f436586cd13be) (w 0xf40024011821a 0x1d402f82bc800b 0xb600188ce8053 0x742018c06500c1)) (q (w 0xa4165803b00a6 0x41d5806100ca 0x17c027800b024a 0xb40028857059a) (w 0x1dc01883aa8017 0xb3402f84750002 0x1442b800b0826 0x22ea000c03d005a))))) (q (q (q (q (w 0x1b7c4738201002a 0x4476850f081e 0x11c004888e800b 0x9402488a88017) (w 0x1bc2a440158002 0x1e4c14181bb08f2 0xddc5f18c21054a 0x1252014c00100aa)) (q (w 0xabc02882050ad2 0x2c64022810f0be6 0x1a4c17e82f703da 0x344a488e311f2) (w 0x1b2c36686cf11de 0xddc01787d30052 0xe7c104855b1182 0x22cc3db81a509a6))) (q (q (w 0x233401280010016 0x215c59488bb0086 0x62006c89d005a 0x227400a800d0b22) (w 0x401688a91166 0x22a442b8013004a 0x10ac5a2400d8016 0x200c3c982b306ee)) (q (w 0x2ca445d87a70322 0x1eda009c0010a52 0xd041048013003e 0x2ca43e9863f1176) (w 0x429b82e904ea 0x4e016800d10ae 0x65c1cd818116b9 0xddc08a834109be)))) (q (q (q (w 0x8444e801b0fa6 0xca200cc0470016 0x22ec0088297054a 0x22cc460819d002e) (w 0xddc012800b10ee 0x8444e80190f6e 0x202008c00b008e 0x11c005889d020e)) (q (w 0x340098010802f 0x12f2006c02d10ae 0x164429d8a5f07b6 0x32008c0010016) (w 0xdbc01540098012 0x8b2006c0010c7a 0x1c1c387350e9a 0x143c0cf80110e16))) (q (q (w 0x14ec1ed810d0522 0x2c00080030b22 0x4600e8008800f 0x1e4c011866d0319) (w 0x340e681050b76 0xba429487a715ca 0x8243db889d002a 0x233c007855b0b22)) (q (w 0x2c00480010072 0x1a000c0030022 0x3c08888c1004e 0x2401c87b70002) (w 0x233a003c0110016 0xc00481c518ba 0xe400388a908ea 0x424e80170012)))))) (q (q (w 0x4400480390f6e 0x2400182388003 0x8426980b68007 0x1794287819f000a) (w 0x171c13488a9002a 0x22ec06981690212 0xe43db80010006 0x4400480470016)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h15 h27 h28 h44 h58 h59 h60 h64 h91 h100 h108 h116 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753632 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z261,Z4102,Z261,Z261⟩,Z1129,(R u57 Z2074 57),Z3458⟩,⟨(R u27 Z515 27),Z1431,Z2380,Z3713⟩,⟨Z723,(R u27 (R u15 Z1565 15) 27),(R Z2618 u59 59),Z3901⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4028,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,(R u37 Z1910 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z365,Z4132,Z365,Z365⟩,(R u85 Z1170 85),(R (R Z2193 u44 44) u59 59),Z3524⟩,⟨(R (R Z563 u79 79) u91 91),(R u21 Z1452 21),(R u15 Z2402 15),Z3763⟩,⟨(R u15 Z785 15),Z1633,(R u101 (R u85 Z2742 85) 101),Z3923⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1039 u116 116),(R u37 Z1960 37),Z3318⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4156 u60 60),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1219,(R u101 Z2311 101),Z3578⟩,⟨Z612,Z1516,(R Z2459 u64 64),Z3800⟩,⟨Z817,(R u101 (R u65 Z1698 65) 101),Z2826,Z3944⟩⟩,⟨⟨⟨Z155,Z4083,Z155,Z155⟩,(R u21 Z1077 21),(R (R Z2032 u36 36) u56 56),Z3372⟩,⟨Z481,Z1293,Z2349,Z3644⟩,⟨(R (R Z666 u69 69) u79 79),Z1540,Z2542,Z3866⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1787 u36 36),(R u120 (R Z2908 u116 116) 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z945 27),(R u101 Z1890 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z284,Z4117,Z284,Z284⟩,(R u21 Z1133 21),Z2117,Z3467⟩,⟨(R u27 Z520 27),Z1435,(R u15 Z2386 15),Z3719⟩,⟨(R u15 Z743 15),(R u27 Z1571 27),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3907⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4033,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1008,(R u101 Z1932 101),Z3211⟩,⟨⟨Z401,(R Z4138 u60 60),Z401,Z401⟩,Z1188,Z2214,Z3546⟩,⟨Z576,(R (R Z1496 u89 89) u125 125),Z2414,Z3776⟩,⟨Z789,Z1649,(R Z2776 u56 56),Z3929⟩⟩,⟨⟨⟨Z113,Z4068,Z113,Z113⟩,(R u21 Z1052 21),(R u37 Z1970 37),Z3325⟩,⟨⟨Z465,Z4160,Z465,Z465⟩,(R u120 Z1224 120),Z2330,Z3613⟩,⟨(R Z616 u108 108),Z1520,Z2465,Z3820⟩,⟨Z821,(R Z1734 u36 36),(R u120 Z2838 120),Z3950⟩⟩,⟨⟨⟨Z175,Z4087,Z175,Z175⟩,(R u21 Z1081 21),(R u120 Z2045 120),Z3401⟩,⟨Z491,(R (R Z1310 u28 28) u58 58),Z2358,Z3665⟩,⟨Z678,Z1546,Z2560,Z3875⟩,⟨Z897,(R u100 Z1800 100),(R u57 Z2923 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4019,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z956 27),(R u101 Z1896 101),(R u57 Z3112 57)⟩,⟨⟨Z291,Z4122,Z291,Z291⟩,Z1154,(R (R Z2140 u44 44) u58 58),Z3509⟩,⟨(R u27 Z528 27),Z1439,Z2390,Z3739⟩,⟨Z777,(R (R Z1600 u79 79) u91 91),Z2651,Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1014 u28 28),(R u101 Z1936 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,Z1196,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3566⟩,⟨(R (R Z589 u28 28) u44 44),Z1504,(R Z2430 u79 79),Z3786⟩,⟨Z793,(R Z1657 u128 128),(R u120 Z2792 120),Z3933⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4072,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R u101 Z1986 101),Z3333⟩,⟨⟨Z473,Z4167,Z473,Z473⟩,(R u120 Z1228 120),Z2340,Z3617⟩,⟨(R u15 Z621 15),Z1527,(R Z2483 u108 108),Z3830⟩,⟨(R Z825 u79 79),(R u100 Z1751 100),(R u120 Z2842 120),Z3954⟩⟩,⟨⟨⟨Z181,Z4091,Z181,Z181⟩,(R u85 Z1103 85),Z2052,Z3434⟩,⟨Z498,(R (R Z1314 u28 28) u58 58),Z2366,Z3689⟩,⟨Z698,(R u27 Z1554 27),(R (R Z2590 u113 113) u116 116),Z3880⟩,⟨Z903,Z1811,(R u57 Z2927 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4024,(R u1 Z36 1),(R u1 Z36 1)⟩,Z972,(R u37 Z1906 37),Z3158⟩,⟨⟨(R u15 Z309 15),Z4126,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1159 85),Z2161,Z3517⟩,⟨Z542,(R Z1444 u91 91),(R u15 Z2398 15),Z3758⟩,⟨(R u15 Z781 15),(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3918⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1032,(R u101 Z1940 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z429,Z4149,Z429,Z429⟩,Z1213,(R u37 Z2287 37),Z3572⟩,⟨Z597,Z1512,Z2439,Z3792⟩,⟨Z797,(R u37 (R u1 Z1672 1) 37),Z2804,Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4077,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1069 85),(R u101 Z2000 101),Z3347⟩,⟨Z477,(R u57 Z1245 57),Z2345,Z3632⟩,⟨Z650,Z1536,(R (R Z2487 u108 108) u128 128),Z3840⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R u120 Z2888 120),Z3981⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4098 u60 60),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1108 85),(R u120 (R u100 Z2056 100) 120),Z3447⟩,⟨Z502,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2370,Z3707⟩,⟨Z719,(R u27 Z1560 27),Z2601,Z3885⟩,⟨Z926,(R (R u100 Z1866 100) u108 108),(R u122 (R u121 Z2974 121) 122),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4011 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z941 27),(R u37 Z1875 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z262,Z4114,Z262,Z262⟩,(R u21 Z1130 21),(R u57 Z2076 57),Z3460⟩,⟨Z516,Z1432,Z2382,Z3715⟩,⟨(R u15 Z734 15),(R u27 Z1566 27),(R Z2620 u59 59),Z3903⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4029,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,(R u37 Z1911 37),(R Z3183 u58 58)⟩,⟨⟨Z372,Z4133,Z372,Z372⟩,(R u85 Z1171 85),(R (R Z2194 u44 44) u59 59),Z3525⟩,⟨(R (R Z564 u79 79) u91 91),(R u85 Z1475 85),Z2409,Z3764⟩,⟨(R u15 Z786 15),Z1637,Z2753,Z3925⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1040 u116 116),(R u37 Z1961 37),Z3319⟩,⟨⟨Z459,(R Z4157 u60 60),Z459,Z459⟩,(R u120 Z1221 120),(R u101 Z2317 101),Z3579⟩,⟨(R Z613 u108 108),Z1517,(R (R Z2460 u44 44) u64 64),Z3810⟩,⟨Z818,Z1712,(R Z2829 u56 56),Z3946⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,(R u21 Z1078 21),(R (R Z2034 u36 36) u56 56),Z3378⟩,⟨Z486,Z1294,Z2353,Z3645⟩,⟨(R (R Z668 u69 69) u79 79),Z1541,Z2545,Z3868⟩,⟨Z883,(R Z1788 u36 36),(R (R u120 Z2909 120) u128 128),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,(R u101 Z1891 101),(R (R (R (R Z3103 u108 108) u116 116) u123 123) u128 128)⟩,⟨⟨Z287,Z4118,Z287,Z287⟩,(R u21 Z1140 21),Z2124,Z3500⟩,⟨Z521,Z1436,Z2387,Z3721⟩,⟨(R u15 Z747 15),(R u27 (R u15 Z1572 15) 27),(R (R Z2643 u113 113) u116 116),Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1010 u28 28),(R u101 Z1933 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,Z1190,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3547⟩,⟨(R Z586 u28 28),Z1500,Z2416,Z3780⟩,⟨Z790,(R Z1654 u128 128),(R Z2777 u56 56),Z3930⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4069,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z3327⟩,⟨⟨Z469,Z4161,Z469,Z469⟩,Z1225,Z2332,Z3614⟩,⟨(R Z617 u108 108),Z1521,Z2470,Z3823⟩,⟨Z822,(R Z1735 u36 36),(R u120 Z2839 120),Z3951⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4088,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1083 21),(R u100 Z2048 100),Z3412⟩,⟨Z492,(R (R Z1311 u28 28) u58 58),Z2359,Z3666⟩,⟨Z687,Z1548,(R Z2562 u58 58),Z3876⟩,⟨Z898,(R u100 Z1801 100),(R u57 Z2924 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,(R u101 Z1898 101),(R u57 Z3117 57)⟩,⟨⟨(R Z298 u69 69),Z4123,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),Z3510⟩,⟨(R u27 (R u15 Z529 15) 27),Z1440,(R u15 Z2392 15),Z3742⟩,⟨(R u15 Z778 15),(R (R Z1605 u79 79) u91 91),(R (R Z2669 u56 56) u60 60),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1015 u28 28),(R u101 Z1937 101),(R Z3237 u59 59)⟩,⟨⟨(R u1 Z408 1),(R Z4145 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,(R (R Z2222 u105 105) u123 123),Z3568⟩,⟨(R (R Z590 u28 28) u44 44),Z1507,(R Z2432 u79 79),Z3787⟩,⟨Z794,(R Z1658 u128 128),(R u120 Z2793 120),Z3934⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4073,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1065 85),(R u101 Z1995 101),Z3337⟩,⟨Z474,Z1229,Z2341,Z3618⟩,⟨(R u15 Z622 15),Z1529,(R (R Z2484 u108 108) u128 128),Z3833⟩,⟨(R Z827 u79 79),(R u100 Z1753 100),Z2849,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4092,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1104 85),(R u120 Z2053 120),Z3436⟩,⟨Z499,(R Z1335 u89 89),Z2367,Z3690⟩,⟨Z701,(R u15 Z1556 15),Z2594,Z3881⟩,⟨Z920,Z1817,(R u57 Z2928 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4025,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z983 u91 91),(R u37 Z1907 37),Z3178⟩,⟨⟨(R u15 Z318 15),Z4128,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u85 Z1166 85),(R (R Z2165 u105 105) u108 108),Z3519⟩,⟨Z547,(R Z1445 u91 91),Z2399,Z3759⟩,⟨(R u15 Z782 15),(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3920⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1036,(R u101 Z1941 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4151 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1215 120),(R u37 Z2290 37),Z3574⟩,⟨Z599,Z1513,(R (R Z2456 u44 44) u64 64),Z3794⟩,⟨Z814,(R u37 (R u1 Z1677 1) 37),Z2806,Z3939⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,(R u85 Z1073 85),Z2011,Z3351⟩,⟨Z478,(R u57 (R u27 Z1248 27) 57),Z2346,Z3635⟩,⟨Z651,Z1537,(R u57 Z2490 57),Z3841⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R u120 Z2895 120),Z3982⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4099,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1109 85),(R u120 Z2057 120),Z3449⟩,⟨Z503,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2371,Z3708⟩,⟨Z720,(R u15 Z1561 15),Z2604,Z3886⟩,⟨Z930,(R (R u100 Z1867 100) u116 116),(R u122 (R u121 Z2975 121) 122),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4012 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z270 u5 5),Z4115,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1131 21),(R u57 Z2080 57),Z3463⟩,⟨(R u27 (R u15 Z518 15) 27),Z1433,Z2383,Z3716⟩,⟨(R u15 Z736 15),(R u15 Z1569 15),Z2639,Z3904⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4031 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,(R u37 Z1913 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z375,Z4134,Z375,Z375⟩,Z1182,(R (R Z2195 u44 44) u59 59),Z3540⟩,⟨Z565,(R u85 Z1481 85),Z2411,Z3767⟩,⟨(R u15 Z787 15),Z1638,Z2770,Z3926⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4065,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1041 u116 116),(R u37 Z1962 37),Z3321⟩,⟨⟨Z462,Z4158,Z462,Z462⟩,Z1222,(R (R Z2325 u105 105) u125 125),Z3598⟩,⟨(R Z614 u108 108),Z1518,(R (R Z2461 u44 44) u64 64),Z3816⟩,⟨Z819,Z1729,(R Z2830 u56 56),Z3947⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4085,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1079 21),(R u100 Z2042 100),Z3380⟩,⟨Z488,Z1305,Z2354,Z3661⟩,⟨(R (R Z670 u69 69) u79 79),Z1542,Z2553,Z3873⟩,⟨Z894,(R u100 Z1796 100),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z953 27),(R u101 Z1892 101),(R u57 Z3106 57)⟩,⟨⟨Z288,Z4119,Z288,Z288⟩,(R u21 Z1142 21),Z2135,Z3505⟩,⟨(R u27 Z522 27),Z1437,Z2388,Z3722⟩,⟨(R u15 Z748 15),Z1583,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1011 u28 28),(R u101 Z1934 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z403,Z4140,Z403,Z403⟩,Z1193,(R (R Z2218 u105 105) u108 108),Z3563⟩,⟨(R Z587 u44 44),Z1501,Z2420,Z3783⟩,⟨Z791,(R Z1655 u128 128),(R u120 Z2790 120),Z3931⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4070,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),(R u37 Z1974 37),Z3328⟩,⟨⟨Z471,(R Z4165 u60 60),Z471,Z471⟩,(R u120 Z1226 120),Z2335,Z3615⟩,⟨Z618,Z1524,Z2476,Z3824⟩,⟨Z823,(R u100 Z1749 100),(R u120 Z2840 120),Z3952⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4089,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1085 21),(R u120 (R u100 Z2049 100) 120),Z3432⟩,⟨Z496,(R (R Z1312 u28 28) u58 58),Z2362,Z3668⟩,⟨Z694,Z1551,(R Z2563 u58 58),Z3878⟩,⟨Z899,Z1808,(R u57 Z2925 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z968,(R u101 (R Z1904 u69 69) 101),(R u57 Z3118 57)⟩,⟨⟨(R u15 Z305 15),Z4124,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1157 85),(R Z2142 u58 58),Z3512⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z1441 u91 91),Z2394,Z3746⟩,⟨(R u15 Z779 15),Z1606,(R (R (R Z2672 u36 36) u56 56) u60 60),Z3916⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1020,(R u101 Z1938 101),Z3257⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1205 u56 56),Z2276,Z3569⟩,⟨(R (R Z591 u28 28) u44 44),Z1510,(R Z2434 u79 79),Z3789⟩,⟨Z795,Z1659,(R u120 Z2794 120),Z3935⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z3339⟩,⟨Z475,(R u57 (R u27 Z1239 27) 57),Z2342,Z3619⟩,⟨(R u15 Z631 15),Z1530,(R Z2485 u128 128),Z3835⟩,⟨(R Z828 u79 79),(R u100 Z1754 100),Z2850,Z3959⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4093,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1106 85),(R u120 (R u100 Z2054 100) 120),Z3437⟩,⟨Z500,(R u27 Z1352 27),Z2368,Z3691⟩,⟨Z711,(R u27 Z1558 27),Z2598,Z3882⟩,⟨Z922,(R u100 Z1848 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4026,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z988 u91 91),(R u37 Z1908 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4130 u60 60),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1168 85),Z2170,Z3521⟩,⟨(R (R Z559 u79 79) u91 91),Z1447,(R u15 Z2400 15),Z3760⟩,⟨(R u15 Z783 15),(R (R Z1631 u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3921⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1037 u116 116),Z1957,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,Z2299,Z3575⟩,⟨Z602,Z1514,(R Z2457 u44 44),Z3795⟩,⟨Z815,(R u37 (R u1 Z1678 1) 37),Z2823,Z3942⟩⟩,⟨⟨⟨Z149,Z4081,Z149,Z149⟩,(R u85 (R Z1075 u69 69) 85),Z2020,Z3352⟩,⟨Z479,(R u57 (R u27 Z1251 27) 57),Z2347,Z3639⟩,⟨Z654,Z1538,Z2511,Z3854⟩,⟨(R u21 (R u1 Z849 1) 21),Z1784,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3983⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4100,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1111 85),(R u57 Z2067 57),Z3454⟩,⟨Z510,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2373,Z3710⟩,⟨Z721,Z1562,(R Z2615 u59 59),Z3896⟩,⟨Z932,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u122 (R u121 Z2976 121) 122),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z944 27),(R u101 Z1889 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R Z272 u5 5),Z4116,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1132 21),(R u57 Z2083 57),Z3465⟩,⟨(R u15 Z519 15),Z1434,Z2385,Z3718⟩,⟨(R u15 Z737 15),(R u27 (R u15 Z1570 15) 27),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3905⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R u65 Z62 65),(R u65 Z62 65)⟩,Z996,(R u37 Z1915 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z400,Z4135,Z400,Z400⟩,Z1187,(R Z2196 u59 59),Z3545⟩,⟨Z566,(R u85 Z1487 85),Z2413,Z3775⟩,⟨Z788,Z1643,Z2771,Z3927⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4066,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),(R u37 Z1969 37),Z3322⟩,⟨⟨Z463,Z4159,Z463,Z463⟩,(R u120 Z1223 120),Z2329,Z3602⟩,⟨(R Z615 u108 108),Z1519,Z2463,Z3817⟩,⟨Z820,Z1732,(R u120 Z2837 120),Z3948⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4086,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1080 21),(R u120 (R u100 Z2043 100) 120),Z3395⟩,⟨Z489,(R Z1309 u28 28),Z2356,Z3663⟩,⟨Z671,Z1543,Z2557,Z3874⟩,⟨Z896,(R u100 Z1799 100),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z954 27),(R u101 Z1895 101),(R u57 Z3111 57)⟩,⟨⟨Z290,(R Z4121 u60 60),Z290,Z290⟩,(R u21 Z1144 21),(R (R Z2138 u44 44) u58 58),Z3508⟩,⟨(R u27 (R u15 Z524 15) 27),Z1438,(R u15 Z2389 15),Z3724⟩,⟨(R u15 Z749 15),Z1588,(R (R Z2645 u116 116) u123 123),Z3910⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1013 u28 28),(R u101 Z1935 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z404,Z4141,Z404,Z404⟩,Z1194,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3564⟩,⟨(R (R Z588 u28 28) u44 44),Z1503,Z2425,Z3784⟩,⟨Z792,(R Z1656 u128 128),(R u120 Z2791 120),Z3932⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4071,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z3331⟩,⟨⟨Z472,(R Z4166 u60 60),Z472,Z472⟩,(R u120 Z1227 120),Z2339,Z3616⟩,⟨(R u15 Z619 15),Z1525,(R (R Z2482 u108 108) u128 128),Z3825⟩,⟨(R Z824 u79 79),(R u100 Z1750 100),(R u120 Z2841 120),Z3953⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4090,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1086 21),(R u120 Z2051 120),Z3433⟩,⟨Z497,(R Z1313 u58 58),Z2365,Z3670⟩,⟨Z697,Z1553,(R Z2565 u58 58),Z3879⟩,⟨Z901,Z1809,(R u57 Z2926 57),Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,Z4023,Z35,Z35⟩,Z969,Z1905,(R u57 Z3124 57)⟩,⟨⟨(R u15 Z308 15),Z4125,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1158 85),(R (R Z2143 u44 44) u58 58),Z3515⟩,⟨(R u27 Z532 27),(R Z1442 u91 91),(R u15 Z2395 15),Z3756⟩,⟨(R u15 Z780 15),(R Z1627 u28 28),(R u37 (R u21 Z2710 21) 37),Z3917⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u101 Z1939 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1206 u56 56),(R u37 Z2278 37),Z3570⟩,⟨Z593,Z1511,Z2435,Z3791⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),(R u120 Z2795 120),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4076 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),(R u101 Z1998 101),Z3341⟩,⟨Z476,(R u57 Z1242 57),Z2343,Z3620⟩,⟨(R Z643 u5 5),Z1532,(R (R Z2486 u108 108) u128 128),Z3837⟩,⟨(R u21 (R u1 Z836 1) 21),Z1763,Z2858,Z3960⟩⟩,⟨⟨⟨Z184,(R Z4097 u60 60),Z184,Z184⟩,(R u85 Z1107 85),(R u100 Z2055 100),Z3439⟩,⟨Z501,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2369,Z3696⟩,⟨Z718,(R u27 (R u15 Z1559 15) 27),Z2600,Z3883⟩,⟨Z923,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u122 (R u121 Z2973 121) 122),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4027,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,(R u37 Z1909 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z359,Z4131,Z359,Z359⟩,(R u85 Z1169 85),(R (R Z2191 u44 44) u59 59),Z3522⟩,⟨(R (R Z561 u79 79) u91 91),(R u21 Z1449 21),(R u15 Z2401 15),Z3762⟩,⟨(R u15 Z784 15),(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3922⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4047 u60 60),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1038 u116 116),(R u37 Z1959 37),Z3317⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1217 120),(R u101 Z2304 101),Z3577⟩,⟨Z605,Z1515,(R (R Z2458 u44 44) u64 64),Z3799⟩,⟨Z816,(R u101 (R u65 Z1692 65) 101),Z2824,Z3943⟩⟩,⟨⟨⟨Z152,Z4082,Z152,Z152⟩,Z1076,Z2026,Z3353⟩,⟨Z480,Z1288,Z2348,Z3641⟩,⟨(R (R Z665 u69 69) u79 79),Z1539,Z2541,Z3861⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3984⟩⟩,⟨⟨⟨Z258,Z4101,Z258,Z258⟩,(R u85 Z1112 85),(R u57 Z2070 57),Z3456⟩,⟨Z512,(R (R u27 Z1367 27) u59 59),Z2375,Z3712⟩,⟨Z722,(R u15 Z1563 15),(R Z2616 u59 59),Z3899⟩,⟨Z934,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u122 (R u121 Z2977 121) 122),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
