import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (lf 95119098552453) (lf 125908377182341) (lf 16980484325)) (node (node (lf 95117487743109) (lf 138548935098396) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 15906513101) (lf 2056315)) (node (node (lf 10256632915856606773254) (lf 15772074038) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 30239992635415) (lf 1108004270019068054) (lf 3522833)) (node (node (lf 52229017165847) (lf 16913358972) (lf 52229017165847) (lf 52229017165847)) (lf 139101174472877) (lf 15101198496) (lf 3440961))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (lf 95668787273862) (lf 927851487757353094) (lf 16040960209)) (node (node (lf 783713206245908614) (lf 12080021539) (lf 783713206245908614) (lf 783713206245908614)) (lf 16040583343) (lf 16040714439) (lf 68727731888189)) (node (node (lf 1319063) (lf 14227767363) (lf 1319063) (lf 1319063)) (lf 2039991) (lf 136903762026697) (lf 3490079)) (node (lf 855771900802154638) (lf 11732417495893935505438) (lf 9003074085041039229124) (lf 3195211))) (node (node (node (lf 79187223900077411688054791) (lf 3342721) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 385069) (lf 8560226109437932765320) (lf 2056437)) (node (node (lf 3422740499) (lf 13087604776) (lf 3422740499) (lf 3422740499)) (lf 11879686313) (lf 123709085556881) (lf 16779165886)) (node (node (lf 120407194837147) (lf 117661166649416) (lf 120407194837147) (lf 120407194837147)) (lf 3959840795) (lf 53332555817045) (lf 3195179)) (node (lf 106113677910173) (lf 4362575921) (lf 8121032777) (lf 3408215))) (node (node (node (lf 11342520455) (lf 138548129792016) (lf 11342520455) (lf 11342520455)) (lf 4094009381) (lf 1695939) (lf 16712114389)) (node (node (lf 10537312403) (lf 117659824472116) (lf 10537312403) (lf 10537312403)) (lf 12148170899) (lf 1531274456545656852) (lf 3293443)) (node (node (lf 33537050976269) (lf 14362173526) (lf 33537050976269) (lf 33537050976269)) (lf 35738221977629) (lf 53332690001951) (lf 3473717)) (node (lf 8265006124671624773776) (lf 46734412161093) (lf 136904835670185) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 8412670172895966150788) (lf 16980484269)) (node (node (lf 112710479093893) (lf 100066161770526) (lf 112710479093893) (lf 112710479093893)) (lf 7449468967) (lf 5436465223) (lf 13946297033705294348346)) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (lf 1396146124410372118) (lf 123709622509781) (lf 3227925)) (node (lf 52231030431771) (lf 139100905906333) (lf 827491) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 40136939708425) (lf 16040730801)) (node (node (lf 44531361882121) (lf 13422362659) (lf 44531361882121) (lf 44531361882121)) (lf 26941189333009) (lf 53331750412361) (lf 68726792364093)) (node (node (lf 1777813) (lf 15033172035) (lf 1777813) (lf 1777813)) (lf 2039989) (lf 15101272265) (lf 3178789)) (node (lf 53328528793629) (lf 12953575599) (lf 9003074083391570215076) (lf 3342667))) (node (node (node (lf 11208417415) (lf 92368640737296) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 647245) (lf 2056439)) (node (node (lf 14161240211) (lf 123156577386536) (lf 14161240211) (lf 14161240211)) (lf 11879653521) (lf 15101206673) (lf 8389599297)) (node (node (lf 120409073901723) (lf 15772221512) (lf 120409073901723) (lf 120409073901723)) (lf 12685107355) (lf 53332555767885) (lf 3326251)) (node (lf 15100813471) (lf 12953559217) (lf 66527500738601) (lf 3539287))) (node (node (node (lf 13490004101) (lf 98966515908636) (lf 13490004101) (lf 13490004101)) (lf 7315365933) (lf 1925339) (lf 16980549813)) (node (node (lf 14295474325) (lf 15772057652) (lf 14295474325) (lf 14295474325)) (lf 29140480991253) (lf 1098997070630109332) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 125359358771296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33538661785629) (lf 1843297) (lf 3408183)) (node (lf 811043) (lf 55531042086981) (lf 909419) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 5839069255) (lf 139104127393965)) (node (node (lf 25840603766799) (lf 116558836432926) (lf 25840603766799) (lf 25840603766799)) (lf 91277957943850287122137102) (lf 6375989319) (lf 2056411)) (node (node (lf 14429905047) (lf 123158187999296) (lf 14429905047) (lf 14429905047)) (lf 12819292311) (lf 136904298930391) (lf 3326231)) (node (lf 52231030431759) (lf 35738356244535) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 1105927) (lf 3309947) (lf 1105927) (lf 1105927)) (lf 10920940892388331929608) (lf 12101532530700077006856) (lf 130857723101360)) (node (node (lf 82209907429036952849072140) (lf 15301640227) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605713) (lf 12396644407632502292552) (lf 1139548161054703804)) (node (node (lf 17044376608787) (lf 1925187) (lf 17044376608787) (lf 17044376608787)) (lf 1116998272919437480) (lf 1794139) (lf 3326245)) (node (lf 35736342732817) (lf 12819292335) (lf 1612349146718289958) (lf 3342673))) (node (node (node (lf 40133315338247) (lf 9664225296) (lf 40133315338247) (lf 40133315338247)) (lf 1532079) (lf 745551) (lf 2056419)) (node (node (lf 46731190509587) (lf 136350717116456) (lf 46731190509587) (lf 46731190509587)) (lf 3691421747) (lf 14698602707) (lf 211114555015232)) (node (node (lf 981886983818403986) (lf 123159530176596) (lf 981886983818403986) (lf 981886983818403986)) (lf 9224227824150620029082) (lf 68725718556749) (lf 3522863)) (node (lf 12953329821) (lf 565315) (lf 15638241481) (lf 3244381))) (node (node (node (lf 13490266249) (lf 13087506460) (lf 13490266249) (lf 13490266249)) (lf 11879686285) (lf 6241787981) (lf 2040055)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 1761367) (lf 3178761)) (node (node (lf 103914654638229) (lf 138553498501216) (lf 103914654638229) (lf 103914654638229)) (lf 95509714830349899919622172) (lf 6510338081) (lf 3391803)) (node (lf 29139809902597) (lf 117111747322053) (lf 1958123) (lf 3506533)))) (node (node (node (node (lf 1409359877) (lf 3539315) (lf 1409359877) (lf 1409359877)) (lf 3691323431) (lf 5839052807) (lf 1958095)) (node (node (lf 87420906365063) (lf 15771877406) (lf 87420906365063) (lf 87420906365063)) (lf 12819226791) (lf 6375989263) (lf 8389615709)) (node (node (lf 100615985488007) (lf 136352327729216) (lf 100615985488007) (lf 100615985488007)) (lf 1499317) (lf 16711885015) (lf 3440925)) (node (lf 88521357615255) (lf 35738356146207) (lf 13134550210374361710628) (lf 3457353))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (lf 11879653541) (lf 114912455598217) (lf 1007667)) (node (node (lf 7674638256168252850316) (lf 98967321215016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702697) (lf 15101206735) (lf 139104597409980)) (node (node (lf 10404369013426366930962) (lf 16644595832) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8254890043) (lf 12765696389844770185242) (lf 3457321)) (node (lf 10625756967207516225564) (lf 1581121) (lf 1908841) (lf 3473749))) (node (node (node (lf 40134926016521) (lf 117657408552976) (lf 40134926016521) (lf 40134926016521)) (lf 3288703013) (lf 1695949) (lf 1728691)) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (lf 3691405331) (lf 51132995510293) (lf 3195139)) (node (node (lf 51129237069845) (lf 136353669906516) (lf 51129237069845) (lf 51129237069845)) (lf 33539064504349) (lf 105181121531399715726917660) (lf 3277107)) (node (lf 123708011454621) (lf 1630403) (lf 128108474212521) (lf 3211615))) (node (node (node (lf 42333143965709) (lf 123155772080156) (lf 42333143965709) (lf 42333143965709)) (lf 15906218149) (lf 5167947789) (lf 16577650871)) (node (node (lf 30238650327047) (lf 117659958689846) (lf 30238650327047) (lf 30238650327047)) (lf 12148056213) (lf 188022327394326) (lf 3211535)) (node (node (lf 846764701413228684) (lf 138553766936676) (lf 846764701413228684) (lf 846764701413228684)) (lf 139100906021045) (lf 123709622460577) (lf 3277119)) (node (lf 55528894275589) (lf 117111478853765) (lf 68726792429645) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (lf 125905692598437) (lf 7822338331541218279556) (lf 15906676941)) (node (node (lf 95118293082253) (lf 10603487262) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 15906480325) (lf 8389615707)) (node (node (lf 10256777031044682629126) (lf 136351656640566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638307581975) (lf 9076770979996205891734) (lf 3490067)) (node (node (lf 52231030448159) (lf 138555109113976) (lf 52231030448159) (lf 52231030448159)) (lf 139101174472861) (lf 123709555343520) (lf 3473729))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (lf 100067236438150) (lf 963880284776317062) (lf 16040960177)) (node (node (lf 927837190414786694) (lf 12214255651) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452239) (lf 16040714383) (lf 8389501021)) (node (node (lf 1777815) (lf 14228676692) (lf 1777815) (lf 1777815)) (lf 1581237) (lf 14564368585) (lf 3522847)) (node (lf 1318945) (lf 12953575611) (lf 9003074085041039229092) (lf 3244363))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 8560262138234951729288) (lf 2007267)) (node (node (lf 10109040946669330530323) (lf 109962437656616) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 106114751766673) (lf 14027432081) (lf 16510730430)) (node (node (lf 120407060603027) (lf 123158724870216) (lf 120407060603027) (lf 120407060603027)) (lf 8254873627) (lf 68725718605909) (lf 3244331)) (node (lf 123705863954589) (lf 11806208975238779502624) (lf 8121032745) (lf 3424599))) (node (node (node (lf 13490004103) (lf 86871887822876) (lf 13490004103) (lf 13490004103)) (lf 3020201997) (lf 1794255) (lf 16712114357)) (node (node (lf 14295408787) (lf 123157382692916) (lf 14295408787) (lf 14295408787)) (lf 12550856883) (lf 1531274456545656852) (lf 3326211)) (node (node (lf 51131384569877) (lf 15772336214) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311925) (lf 52232909938719) (lf 3506485)) (node (lf 303139) (lf 55530505183301) (lf 1117020815994978472) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 1204357) (lf 1204357)) (lf 810742502202318980) (lf 1630279) (lf 15906480301)) (node (node (lf 112711552966797) (lf 105563719991326) (lf 112711552966797) (lf 112711552966797)) (lf 4228243471) (lf 6376005711) (lf 2072827)) (node (node (lf 12282224791) (lf 109964048269376) (lf 12282224791) (lf 12282224791)) (lf 1396149973036613654) (lf 136903762043093) (lf 3211543)) (node (lf 34636696838159) (lf 7084401006900703232156) (lf 128658163130562) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 12101532530700077023300) (lf 15906709681)) (node (node (lf 26940249612297) (lf 14227767331) (lf 26940249612297) (lf 26940249612297)) (lf 35737416622097) (lf 53331750395977) (lf 14020088513050138345532)) (node (node (lf 1777801) (lf 15033983072) (lf 1777801) (lf 1777801)) (lf 1581225) (lf 16711950553) (lf 3195173)) (node (lf 35736342749201) (lf 12953575583) (lf 9003074085041038983332) (lf 3391821))) (node (node (node (lf 13355901063) (lf 98965710602256) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 630851) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 125355600674856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460881) (lf 14430150867) (lf 8389402689)) (node (node (lf 837756402579759250) (lf 136352864600136) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325107) (lf 68725987057749) (lf 3391789)) (node (lf 106113677910161) (lf 12953559201) (lf 57731139051561) (lf 3359067))) (node (node (node (lf 110512261111941) (lf 100066027552796) (lf 110512261111941) (lf 110512261111941)) (lf 7315234829) (lf 1053962173398220994) (lf 16443547861)) (node (node (lf 14295408773) (lf 136351522422836) (lf 14295408773) (lf 14295408773)) (lf 33538661720085) (lf 9002984002601856041108) (lf 3547567)) (node (node (lf 88521223397525) (lf 15033262176) (lf 88521223397525) (lf 88521223397525)) (lf 68723570810925) (lf 53332690051153) (lf 3473719)) (node (lf 1351717) (lf 55531042021381) (lf 876643) (lf 3375461)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 25841275035655) (lf 47833655336967) (lf 9298226494919463764140)) (node (node (lf 43432789811215) (lf 117658348077086) (lf 43432789811215) (lf 43432789811215)) (lf 12819243183) (lf 7449731143) (lf 2056379)) (node (node (lf 100615985488019) (lf 125357211287616) (lf 100615985488019) (lf 100615985488019)) (lf 16577388711) (lf 15101272279) (lf 3244315)) (node (lf 86441664369572614550798358) (lf 35738356244511) (lf 59930162274341) (lf 3375433))) (node (node (node (lf 1543577607) (lf 3342715) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331913224) (lf 114912455614661) (lf 130857454665904)) (node (node (lf 82209907429036952849072136) (lf 1925155) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416572945) (lf 12396576851988690042896) (lf 139105000128700)) (node (node (lf 32437673631771) (lf 1597547) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 6376104027) (lf 3375401)) (node (lf 53328528777233) (lf 12819292319) (lf 1612345847780524070) (lf 3375445))) (node (node (node (lf 40134925950983) (lf 13087408144) (lf 40134925950983) (lf 40134925950983)) (lf 1925295) (lf 876623) (lf 2056403)) (node (node (lf 46732801122323) (lf 138549740404776) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 14430134419) (lf 211114554818624)) (node (node (lf 981886983952621714) (lf 125358553464916) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548349) (lf 51132995575837) (lf 3178801)) (node (lf 15100813469) (lf 581699) (lf 15638241449) (lf 3277149))) (node (node (node (lf 7379454313395251101828) (lf 109961632350236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906250925) (lf 7315529805) (lf 16712130775)) (node (node (lf 30238650327059) (lf 13087719478) (lf 30238650327059) (lf 30238650327059)) (lf 11363464594523139899412) (lf 52232641372183) (lf 3211529)) (node (node (lf 6936696433977169445004) (lf 15301697636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 95509714816837451367415836) (lf 6510321745) (lf 3178813)) (node (lf 55528894308389) (lf 125907840344261) (lf 1925347) (lf 3539301)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 2751782919) (lf 118211393167559) (lf 1958063)) (node (node (lf 96217938927759) (lf 136350046027806) (lf 96217938927759) (lf 96217938927759)) (lf 11745419407) (lf 14027448519) (lf 8389615677)) (node (node (lf 118208171532423) (lf 138551351017536) (lf 118208171532423) (lf 118208171532423)) (lf 1581239) (lf 123709622493385) (lf 3490077)) (node (lf 7010483411371519295630) (lf 34638576148511) (lf 13134568226422339960868) (lf 3490121))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (lf 11342749833) (lf 128106595131529) (lf 811059)) (node (node (lf 7674638256168252850312) (lf 100066832859176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783057) (lf 123709085556937) (lf 16779231470)) (node (node (lf 10404369013426501148690) (lf 16912449603) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341811) (lf 14698569883) (lf 3506473)) (node (lf 10625756967207516209168) (lf 35738356260913) (lf 8121032805) (lf 3490133))) (node (node (node (lf 9740205138888510980100) (lf 125353990062096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4094042157) (lf 1679555) (lf 9224480056518695862450)) (node (node (lf 46732801122309) (lf 13087703092) (lf 46732801122309) (lf 46732801122309)) (lf 92484965266054652776169490) (lf 186923151433796) (lf 3227907)) (node (node (lf 51131384569883) (lf 138552693194836) (lf 51131384569883) (lf 51131384569883)) (lf 68723570860085) (lf 53332690034775) (lf 3309875)) (node (lf 12953329809) (lf 1728707) (lf 16712016073) (lf 3277151))) (node (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 7315628109) (lf 2039929)) (node (node (lf 47830836371463) (lf 123157516910646) (lf 47830836371463) (lf 47830836371463)) (lf 9002857884217955877012) (lf 1540282755446259734) (lf 3244303)) (node (node (lf 846763051944411276) (lf 16643981419) (lf 846763051944411276) (lf 846763051944411276)) (lf 139100906021021) (lf 15101264080) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 125907571875973) (lf 68726792429613) (lf 3506535))))) (node (node (node (node (node (lf 548869) (lf 3342701) (lf 548869) (lf 548869)) (lf 125906229469349) (lf 8412634141899923931268) (lf 15906676909)) (node (node (lf 112710479126669) (lf 92369580261406) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 13758931085) (lf 8389615675)) (node (node (lf 10671546515) (lf 138550679928886) (lf 10671546515) (lf 10671546515)) (lf 1396149973036711974) (lf 1108004270018969750) (lf 3522835)) (node (lf 34636696870935) (lf 139100905971885) (lf 123709555343520) (lf 3522881))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 963883583311200390) (lf 16040927441)) (node (node (lf 927837191354310790) (lf 12885426211) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450033) (lf 1071971074416623758) (lf 8389500989)) (node (node (lf 1319061) (lf 14362001475) (lf 1319061) (lf 1319061)) (lf 16711688373) (lf 16711885013) (lf 3178785)) (node (lf 18144022470673) (lf 12953575607) (lf 8707908163813707907236) (lf 3260747))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 483375) (lf 8560262142083443769480) (lf 2007251)) (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 15101206729) (lf 137455464202430)) (node (node (lf 120409073885339) (lf 125357748158536) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665754) (lf 51133398294557) (lf 3260715)) (node (lf 10805829777) (lf 12953575613) (lf 7047028777) (lf 3473751))) (node (node (node (lf 9731907717) (lf 10469269532) (lf 9731907717) (lf 9731907717)) (lf 7315234853) (lf 1925327) (lf 16980549861)) (node (node (lf 10537312389) (lf 125356405981236) (lf 10537312389) (lf 10537312389)) (lf 1482805) (lf 1098997070630109380) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 136353804124246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221912093) (lf 52232641437727) (lf 3522869)) (node (lf 319523) (lf 55531042054213) (lf 1925227) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 1026915284316102788) (lf 47834058006599) (lf 139104127590605)) (node (node (lf 918828891648401540) (lf 10603749406) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 7449747535) (lf 16980599003)) (node (node (lf 14429708439) (lf 116561118134336) (lf 14429708439) (lf 14429708439)) (lf 11437260579116744491030) (lf 14564384981) (lf 3227927)) (node (lf 52228882882575) (lf 9298023808194401697964) (lf 1876069) (lf 3260741))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 12101532526851584983048) (lf 130857723298000)) (node (node (lf 44533509398537) (lf 14362001443) (lf 44533509398537) (lf 44533509398537)) (lf 35737416605737) (lf 44535388905489) (lf 139105067180221)) (node (node (lf 972865490509791368) (lf 15301640259) (lf 972865490509791368) (lf 972865490509791368)) (lf 2040001) (lf 16711885001) (lf 3227941)) (node (lf 53328528793617) (lf 12819325111) (lf 6644359207) (lf 3211601))) (node (node (node (lf 13356032135) (lf 100065222246416) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 745549) (lf 2023635)) (node (node (lf 1220629) (lf 11275165736) (lf 1220629) (lf 1220629)) (lf 7084346957107568115856) (lf 14698586323) (lf 8120967233)) (node (node (lf 981871590655615122) (lf 138551887888456) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325083) (lf 53332555767837) (lf 3457325)) (node (lf 123708011454623) (lf 869299194305052832) (lf 66527500509225) (lf 3391835))) (node (node (node (lf 11342585993) (lf 105563585773596) (lf 11342585993) (lf 11342585993)) (lf 90673421238059478307602444) (lf 1679437) (lf 16443547829)) (node (node (lf 14295670933) (lf 138550545711156) (lf 14295670933) (lf 14295670933)) (lf 1387141674136125476) (lf 1098995421161226388) (lf 3383707)) (node (node (lf 103914654638235) (lf 15772418144) (lf 103914654638235) (lf 103914654638235)) (lf 68723570810909) (lf 6510338141) (lf 3506487)) (node (lf 29140078370853) (lf 97926681079912863791333380) (lf 1007723) (lf 3391845)))) (node (node (node (node (lf 106662426886276) (lf 3359091) (lf 106662426886276) (lf 106662426886276)) (lf 3154452519) (lf 4899528711) (lf 1957999)) (node (node (lf 9961593105863934074886) (lf 123155906297886) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702671) (lf 5302181903) (lf 2072701)) (node (node (lf 118208171532435) (lf 12885778496) (lf 118208171532435) (lf 118208171532435)) (lf 9076653868811560468630) (lf 136903762043081) (lf 3277083)) (node (lf 86441664369572614550798350) (lf 35738356211759) (lf 13134568226422340206660) (lf 3408201))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (lf 97318121824421) (lf 128106595147973) (lf 129757943038128)) (node (node (lf 6493974569610265067656) (lf 16643981347) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11215841098488869093392) (lf 12396644407632502292496) (lf 139105000063164)) (node (node (lf 50029859676187) (lf 1925315) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 8255152219) (lf 3408169)) (node (lf 53330676293661) (lf 12819226783) (lf 1612349146718060582) (lf 3391829))) (node (node (node (lf 40133315338245) (lf 109960827043856) (lf 40133315338245) (lf 40133315338245)) (lf 128655344124076) (lf 876635) (lf 2056371)) (node (node (lf 29139004465157) (lf 100067638165556) (lf 29139004465157) (lf 29139004465157)) (lf 3557187603) (lf 14698569875) (lf 3162371)) (node (node (lf 1286173) (lf 14227955796) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 68725718556701) (lf 3211569)) (node (lf 106113677893777) (lf 811075) (lf 136904835899593) (lf 3293533))) (node (node (node (lf 15944059559941) (lf 116558702215196) (lf 15944059559941) (lf 15944059559941)) (lf 12684992677) (lf 6241755205) (lf 2023639)) (node (node (lf 47830836371475) (lf 109963377180726) (lf 47830836371475) (lf 47830836371475)) (lf 1387141674136010772) (lf 188022797295686) (lf 3178765)) (node (node (lf 720662262378037388) (lf 15772450916) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115557187741) (lf 6510321697) (lf 3309885)) (node (lf 55528088969221) (lf 112713432342661) (lf 2056427) (lf 3359079)))) (node (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (lf 3691372583) (lf 118210990497927) (lf 16040714415)) (node (node (lf 113810124972175) (lf 138549069316126) (lf 113810124972175) (lf 113810124972175)) (lf 16040452263) (lf 16040730831) (lf 68727732019293)) (node (node (lf 118209782145159) (lf 13422362691) (lf 118209782145159) (lf 118209782145159)) (lf 1499305) (lf 136904298930389) (lf 3522845)) (node (lf 720663361889681550) (lf 34638307647519) (lf 130307766132933) (lf 3539273))) (node (node (node (lf 4764917767) (lf 3178881) (lf 4764917767) (lf 4764917767)) (lf 15637749925) (lf 8560262142083443769540) (lf 203417839222834)) (node (node (lf 7674638256168252833928) (lf 105564391079976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 14027432137) (lf 137455464202430)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 4228341787) (lf 16846119067) (lf 3522857)) (node (lf 10805829789) (lf 4362592317) (lf 7047258185) (lf 3539285))) (node (node (node (lf 9740205152082650513412) (lf 15771762704) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 3288702989) (lf 1794253) (lf 16980582645)) (node (node (lf 10182836931262867980292) (lf 109963242962996) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12282405043) (lf 186923151433748) (lf 3252619)) (node (node (lf 33537319477269) (lf 123159664394326) (lf 33537319477269) (lf 33537319477269)) (lf 68723570860061) (lf 53332690034719) (lf 3375413)) (node (lf 15100813457) (lf 1859779) (lf 16712016041) (lf 3318163))) (node (node (node (lf 9887797121271134789636) (lf 10469859356) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906349229) (lf 100344827939109294114897932) (lf 25233924200)) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 1108004270019068102) (lf 3293455)) (node (node (lf 846764701413179532) (lf 16644923512) (lf 846764701413179532) (lf 846764701413179532)) (lf 139101174472885) (lf 123709555343520) (lf 3375425)) (node (lf 88255274378863047984037892) (lf 125908377247941) (lf 13429720636300764741676) (lf 3539303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 8412670170696942895236) (lf 16980484301)) (node (node (lf 95118293049477) (lf 98966650126366) (lf 95118293049477) (lf 95118293049477)) (lf 3154436111) (lf 1695823) (lf 8255135803)) (node (node (lf 14429642899) (lf 12885450816) (lf 14429642899) (lf 14429642899)) (lf 1396149973036711958) (lf 1108003719927611542) (lf 3178773)) (node (lf 52228882915351) (lf 139100905971869) (lf 1859683) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 1646665) (lf 16040927409)) (node (node (lf 1187857) (lf 1597475) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 1712209) (lf 8389369917)) (node (node (lf 1220745) (lf 14362894422) (lf 1220745) (lf 1220745)) (lf 1482921) (lf 136904298930377) (lf 3244321)) (node (lf 35736342749213) (lf 106115691307167) (lf 9003056068993060733092) (lf 3293515))) (node (node (node (lf 11208351879) (lf 9663963152) (lf 11208351879) (lf 11208351879)) (lf 876603) (lf 8560262142083443753096) (lf 2007219)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 12953460905) (lf 123709085524113) (lf 8389599329)) (node (node (lf 120407194820755) (lf 13422649416) (lf 120407194820755) (lf 120407194820755)) (lf 12819341499) (lf 68725718605853) (lf 3309867)) (node (lf 12953329823) (lf 12953575601) (lf 66527500738633) (lf 3490135))) (node (node (node (lf 11342520453) (lf 92369446043676) (lf 11342520453) (lf 11342520453)) (lf 4094009357) (lf 1794243) (lf 16980549845)) (node (node (lf 12147990677) (lf 12080472116) (lf 12147990677) (lf 12147990677)) (lf 33538661834773) (lf 972894631594852500) (lf 3416479)) (node (node (lf 85837127663781805736280076) (lf 138552827412566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311901) (lf 12913153249393756454942) (lf 3359031)) (node (lf 417827) (lf 46734143692805) (lf 893035) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 5302198343) (lf 139104127590573)) (node (node (lf 17043571204103) (lf 109961766567966) (lf 17043571204103) (lf 17043571204103)) (lf 7449468943) (lf 5436465167) (lf 16980598971)) (node (node (lf 14429642887) (lf 117660629778496) (lf 14429642887) (lf 14429642887)) (lf 12819292327) (lf 123709622509769) (lf 3277079)) (node (lf 52231030431767) (lf 1564735) (lf 59930162520133) (lf 3293509))) (node (node (node (lf 13221798021) (lf 3277179) (lf 13221798021) (lf 13221798021)) (lf 10920940888539839889416) (lf 12101532530700077023240) (lf 130857723297968)) (node (node (lf 82209907356971112272592904) (lf 15033172003) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 26941055115281) (lf 53331750363153) (lf 139105000128748)) (node (node (lf 1269787) (lf 15302418532) (lf 1269787) (lf 1269787)) (lf 2039977) (lf 9150593986187843240136) (lf 3309861)) (node (lf 53330676293663) (lf 12819325087) (lf 1612349146718289990) (lf 3244369))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 876621) (lf 2023603)) (node (node (lf 29139004465171) (lf 15771959336) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 14295916691) (lf 211114555015264)) (node (node (lf 981886983952629915) (lf 117661971955796) (lf 981886983952629915) (lf 981886983952629915)) (lf 16845856923) (lf 68725987057693) (lf 3522861)) (node (lf 10805813393) (lf 1597507) (lf 16712016101) (lf 3178845))) (node (node (node (lf 13490069641) (lf 10469531676) (lf 13490069641) (lf 13490069641)) (lf 12685025453) (lf 5436448837) (lf 16443416757)) (node (node (lf 117110136348821) (lf 105565330604086) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136125460) (lf 1098997070629994644) (lf 3457287)) (node (node (lf 103914386186381) (lf 136354475212896) (lf 103914386186381) (lf 103914386186381)) (lf 68723570745373) (lf 6510338129) (lf 3522871)) (node (lf 55528357437477) (lf 97926681115943859833552900) (lf 1941739) (lf 3457381)))) (node (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (lf 30239321546759) (lf 5839118407) (lf 1648378493627121710)) (node (node (lf 9961593105864873598982) (lf 125354929586206) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040468655) (lf 7449862223) (lf 8389615725)) (node (node (lf 118209782145171) (lf 15772155968) (lf 118209782145171) (lf 118209782145171)) (lf 12953510069) (lf 14564384969) (lf 3326235)) (node (lf 86441664369572614550765582) (lf 35738356211743) (lf 13134568226422340206628) (lf 3424585))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (lf 11342766245) (lf 119311039013061) (lf 1007715)) (node (node (lf 7674566190327676371080) (lf 16912449571) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215908654132681342992) (lf 14027448521) (lf 1139548161054703804)) (node (node (lf 10404369013426501156891) (lf 16643981379) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094124083) (lf 8255168603) (lf 3424553)) (node (lf 10625612834976808796176) (lf 7084410014100092207262) (lf 1612349146315407398) (lf 3424597))) (node (node (node (lf 40134925950981) (lf 116557896908816) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 12175328519692063703106) (lf 1859795)) (node (node (lf 46731190509573) (lf 105565196386356) (lf 46731190509573) (lf 46731190509573)) (lf 3959873587) (lf 1744981) (lf 3187075)) (node (node (lf 33537051025429) (lf 15772319828) (lf 33537051025429) (lf 33537051025429)) (lf 35738222026781) (lf 68725718491165) (lf 3244337)) (node (lf 123705863938193) (lf 1614019) (lf 136904835899561) (lf 3342685))) (node (node (node (lf 24740957921293) (lf 117658213859356) (lf 24740957921293) (lf 24740957921293)) (lf 11611185293) (lf 7315497029) (lf 2023607)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 12685058213) (lf 188022797295638) (lf 3244301)) (node (node (lf 846764701413228692) (lf 136354743648356) (lf 846764701413228692) (lf 846764701413228692)) (lf 139101174472891) (lf 12986944728738600452128) (lf 3244351)) (node (lf 55528894341157) (lf 125908377215173) (lf 1941613) (lf 3408231)))) (node (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (lf 3691307015) (lf 118211393151111) (lf 16040960233)) (node (node (lf 96217938911367) (lf 11274616867) (lf 96217938911367) (lf 96217938911367)) (lf 12819226767) (lf 14027448463) (lf 68727732019261)) (node (node (lf 7896026205551422750854) (lf 13423370312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711606441) (lf 15101272277) (lf 3440927)) (node (lf 855771900802187414) (lf 11732417495893935570990) (lf 130307497435301) (lf 3162443))) (node (node (node (lf 4765048839) (lf 3211649) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 2023669)) (node (node (lf 1543675923) (lf 11274838056) (lf 1543675923) (lf 1543675923)) (lf 11879702673) (lf 15101206733) (lf 16779231422)) (node (node (lf 102815008792731) (lf 116561655005256) (lf 102815008792731) (lf 102815008792731)) (lf 8254906427) (lf 137453652033690) (lf 3162411)) (node (lf 88521357631633) (lf 4362592305) (lf 7047258153) (lf 3359063))) (node (node (node (lf 9731907719) (lf 136349106503696) (lf 9731907719) (lf 9731907719)) (lf 7315267629) (lf 1925325) (lf 16712114405)) (node (node (lf 10182981046450943836164) (lf 116560312827956) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12550840499) (lf 186922681532436) (lf 3260675)) (node (node (lf 51129505521685) (lf 125358687682646) (lf 51129505521685) (lf 51129505521685)) (lf 35738221977645) (lf 53332690001999) (lf 3391797)) (node (lf 15101075617) (lf 1613893) (lf 15638012073) (lf 3342687))) (node (node (node (lf 86321394720901) (lf 136349911810076) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 14027432133) (lf 1121531563521933528)) (node (node (lf 47832446984199) (lf 12214689846) (lf 47832446984199) (lf 47832446984199)) (lf 34638307680279) (lf 972895731106496662) (lf 3326223)) (node (node (lf 1302559) (lf 16912449643) (lf 1302559) (lf 1302559)) (lf 106115557073053) (lf 15101264032) (lf 3408193)) (node (lf 88255274414894044026257412) (lf 125907840311429) (lf 13429788191944845393964) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d2344c5ed0d11 0x157c27a49858822 0xea412a4987882e 0x20e43f643a38746) (w 0x1ae432086b48fdb 0x1ae633a84fc8d6b 0x1e4c4c4c83b0f7d 0x263641d87669317)) (q (w 0xc5241bc839106d 0x9541d886bd053a 0x263e35a837b0712 0x16962d286430b55) (w 0x1aea2d5c2a30145 0x1012321c64d0ca6 0x13942748601005a 0x1334333868d0d5e))) (q (q (w 0x5ac062814a9323 0x5f41a4815282d7 0x1914273499382ea 0x194c27444e789de) (w 0xc1a277c6670d5e 0x265e07e899585a2 0x199c4ccc68b0d5d 0x267633a85009337)) (q (w 0x3f427c499f821a 0x13fc32685049343 0xa64187822289ff 0x246419788bc861f) (w 0x266632e89989347 0x2696476860111c9 0x269e33186691305 0x22f24d4c6490d5d)))) (q (q (q (w 0x16ba4d5c3270646 0x148446f49ad8b12 0x24fa4d7c8eb11ba 0x25624d8c5250a5a) (w 0x26c64d8894b0a46 0x26ce296852b1285 0x26cc4b785291295 0x237429188de936b)) (q (w 0x26e634586b2936f 0x1eca4ddc0ed09d1 0x1dfa4dec7bf1076 0xcb44d149bf9072) (w 0x270419588d09383 0x71c44a49a39346 0x13142bd49c383be 0x231428f88c8938b))) (q (q (w 0x272633489b8938f 0x205431e49cb86fa 0x197433f48158dda 0x273e330867e939b) (w 0x2746193832911a1 0x274e34583850d65 0x25424eac3b504a9 0x24fa4ebc9430a46)) (q (w 0x275e4eb85290a3e 0x27663fc88130f89 0x1ed24edc98d0eb9 0x277e3f189dd9072) (w 0x24324f0c6010b41 0x16824f1c90b0a46 0xc7447749e58bb2 0xcac45d49e7917a))))) (q (q (q (q (w 0x1f924f4c9e70636 0x26fc3af47e58fce 0x208c3db49bf8786 0x27ae0b484e10e32) (w 0x24424efc9df0aed 0x23aa4f6c90b0a52 0x27464e888b9065e 0x14124f7c68b0d61)) (q (w 0x26ea282c675083a 0x16ec4b449bb8cde 0x27ce0e8886293e3 0x1df2385c70b0201) (w 0x14b447549f5931a 0xcac43349f791ba 0x181c4cd49f990da 0x27f61f884e693f7))) (q (q (w 0xc120cec1bd0339 0x13142c247678ece 0x21cc294887893ff 0x280e16882f09403) (w 0x2816331865d11d9 0x281e47580ed12b1 0x1c6a504c6010d69 0x199c4ac46e98dd2)) (q (w 0xcac45c471b8cba 0x1e9a505c9ab11ae 0x92422b87470fba 0x283e30d8254941b) (w 0x199c3594a118be2 0x19a41be86b29427 0x285e1a986b2942b 0x1d2612486e50e91)))) (q (q (q (w 0x28663af8839103d 0x68250dc4cb09d1 0x18ec2cc4a1d8756 0xe1c33486b2943f) (w 0x288e07e88849443 0x13a2386c81b0e19 0xc7446a4a258cce 0xc6445d4a279172)) (q (w 0x21aa513ca27064e 0x1c42514c867063a 0x20e43af47118dca 0x24e649c80149457) (w 0x28b6466831d11fd 0x28be18e832f1205 0x1d8a518c6070d69 0xbc4519c7bb0fce))) (q (q (w 0xb4451bc4df146b 0x145c29689649473 0x252c28c89409477 0x204c3dc4a3b9476) (w 0x166426f8a3d8fde 0x29063458a20947f 0x27321d6c3ad04a9 0x1f9c3dd4a438ce2)) (q (w 0x238c0ef88d68f77 0x25740ef890e948b 0x292632c8502948f 0x292e0e981d11221) (w 0x29360e981bd1129 0x2082527c5f70d69 0x277440f48219046 0x15fa529c4df14a3)))))) (q (q (q (q (q (w 0x20ec3fa4a558392 0x18b252cc7eb14af 0x1a3429f4a5b8c02 0x1d1e3a3824894bb) (w 0x160a52fc6671371 0x120c3164a618392 0x263c32386ae94c7 0x13540a1853e931f)) (q (w 0x1824160863489ab 0x7360e68a1c94cb 0x1da250ec6410d7d 0xb443af83070dce) (w 0xca446f4a679406 0xc8419488d494d3 0x29b619088f694d7 0x1d7e3af88390e69))) (q (q (w 0x208c3c04a6f845a 0x12f42234a718e6e 0x29d6290867e94e7 0x1e5a53bc1eb0459) (w 0x1a2c35d47979046 0x1d0c40d86da94f3 0xe1412a4a7b800e 0x1cde4118736870b)) (q (w 0x8ba1bcc3790709 0xb4417643858046 0x29fe40d87a294fb 0xc12540c1410a7d) (w 0xe2412a4a8385a2 0x7cc2cc4a8586f6 0x1b8e37286e2950f 0x1b9637387b509b5)))) (q (q (q (w 0x1f1a373c27504a9 0x2a2e3b68a898fce 0x196a546c1f30459 0x36426e4a8f8d1a) (w 0x172c2cc4a918a9a 0xf944854a9383e6 0x9cc3164a959226 0x142c33f42738c66)) (q (w 0x2a2c27d4a978cc2 0x18b413986129533 0x2a6e349825484e7 0x1e6a54eca8b0611) (w 0x10bc39d8a9f8fce 0xf9426d473b8462 0x1b7436d80069543 0x1b7637687668db7))) (q (q (w 0x21ca376c65f0b41 0x67a3b3c87b07ca 0xf944724aa3827e 0xf9447a4aa591ba) (w 0x1bac39e4aa791fa 0x1dba554c2310e7b 0x1bac3b2476f8dd6 0x1d9653d82488dd7)) (q (w 0xc123a1c7430491 0x1e8c22b4a7b8c76 0x2aae3488a808f47 0x1e52556c2750415) (w 0x204c3cc4aaf8fda 0x2ac630785a28f33 0x1a559c54909b5 0x25e236ac6d70daa))))) (q (q (q (q (w 0x1b5e32f8a0503e6 0x13e239cc8130e71 0xe9435e4ab5953a 0x2a6e2fa8a9a956f) (w 0x1af255cc3970615 0xb441844abb8d16 0x2afe06684e8957b 0x2b060f985cb045d)) (q (w 0x1cca561c0cd09d9 0x146433f4ac59076 0x2b26296867e958f 0x2a0a565c0f10611) (w 0x132c2804acd872e 0x2b461b6886c959f 0xc361868a8b09f1 0xbba569c525139d))) (q (q (w 0xf7c2734ad593b6 0x2b6624d857c95af 0x13aa56dc73d0459 0x20ec3f54add8996) (w 0xbc431d859695bf 0x2b8e2aa84dc95c3 0x2b9609981351419 0x140a573c4d109f9)) (q (w 0x45e33c811709a6 0x2ba627b89bd09b9 0x952575c7e70ff5 0x16a21bac37506fe) (w 0x2bac3cd4aed87be 0x2bae41c87f68f37 0x10b2577c4c5088d 0x26f427c4af19316)))) (q (q (q (w 0x16ca579c41109ba 0x1f1c31d87e70ff6 0x16123e3c4f9061a 0x28f42ca44bb8976) (w 0x2bde2fb86b095eb 0x1ed23fcc8130ff1 0x16242d98aeb95d6 0x2a9426f4af989ba)) (q (w 0x12e42c14afb884e 0x2bfe25f858495fb 0x24fa3facac50fe9 0x2445724ac58bb6) (w 0x23c04887649603 0x64c0cb81330262 0x1a8c2cd4b03834a 0x1fbe40987ee960b))) (q (q (w 0x2c1e27d89891039 0xd42584c40b0b65 0x14245674b0b827e 0x2c3e30086b0961b) (w 0x13e42cc8adf0f7d 0x2b7e2c4841107ca 0x3340738ae310fd 0x2c4e07684ea9623)) (q (w 0x10c2371c6e3000d 0x10443e34b1580b2 0x13d40c38164962f 0x20e441187c10e32) (w 0xeb20c3c7b50f6e 0x5640c943ad8762 0x1ecc38f84df09b6 0x1efc3e1883b1046))))))) (q (q (q (q (q (q (w 0x16c20acc3e509ee 0x2408f47198b12 0x1e1c3c2411f8016 0x1e162c485b28e3f) (w 0x2a6c35e47b58822 0xe041bb82548f6f 0x1efe06c8ae286ef 0x1c8a3e1c2bd06ed)) (q (w 0x1b2444e47238f0e 0x1afc30d8a9a9047 0x29fc3c54b198d86 0x2c6253fc3ed08ae) (w 0x3f448249d593aa 0x19442d44b1b913a 0xebc35f4b1d8d5e 0x1b0a58fca9b04aa))) (q (q (w 0x25e2360c6c10c92 0x832361c94d07ca 0x16aa13bc02904ee 0xf6421244a38946) (w 0x10861ec8420884b 0x10222c5c3dd0b15 0xf5c201440987ae 0x10161eb84048807)) (q (w 0x108a203c3d7080d 0x17bc309442387b2 0x184e3398a968b57 0x17fa36bc65d0dad) (w 0x179c2fe45ff8bce 0xb6e0f382da8bfb 0xfb21f7c3d107dd 0x78c0fd43ed87a2)))) (q (q (q (w 0x185e2f4861683f7 0x7fa0fec1e303f9 0x19a44e941ff83c6 0x46e08d850493a7) (w 0x2c4a54bc6651561 0x16f43da4ab18cde 0x270633d89c08f6b 0x2c7255cc0fd1571)) (q (w 0x119c4c84b138cca 0x263e345898e9323 0x1a58ec9010745 0x1b6400346e18dc2) (w 0x1e36f80068db3 0x30a020c6ef0081 0x1c1406146df8e06 0x1bbe39f82488187))) (q (q (w 0x922381c7410491 0x1d2c13642498e8a 0x1cfe3a6826c8e0b 0xa42136c74f04d9) (w 0x1d6416d42918ea2 0xb6e3ad82da8e83 0x115a1a2c7710689 0x1e8422b47458f3e)) (q (w 0x1d363d284568e97 0x115a3a7c7a708ad 0x1eac23e44578f52 0x1d463e5853888fb) (w 0x18f229cc7cd0a71 0x206431e4759902e 0x1d6e41786888c7b 0x1a223b8c8330d11))))) (q (q (q (q (w 0x20ec3a846899062 0x1c1641c87048ea3 0x11f21a2c8390689 0x20e429c447d9072) (w 0x1d6641c87588a73 0x1cfa020c8130081 0x1f9c390473f9026 0x1b7e3f386de8e43)) (q (w 0x1c0238ec7870e39 0x1e1c06147018f0e 0x9b63c3826c8187 0x1bba148c7870521) (w 0x20ac3a246ef9056 0x1cae416872a8e8b 0x1c0a36cc82d0db1 0x20b43a54703905a))) (q (q (w 0x1c2640d87088e97 0x1e2a396c81b0e59 0x203440547879036 0x1e36406878c8f17) (w 0x922003c80d000d 0x20343a64249901a 0x1bf63ee86fc8e9b 0x1f523c7c7dd0f1d)) (q (w 0x1f74370479f8fba 0x1d3e3ee874e8dc3 0x1cc237fc77b0dfd 0x1dec38b47318ef6) (w 0x1dee49a80148e2f 0x52230c4610029 0xf5c00a43db87b6 0x1e86453801487af)))) (q (q (q (w 0x523d2c9330029 0xf6400a43cf879e 0xf761ee801487b3 0x5222dc45b0029) (w 0x230400a446788ce 0x1ea649780148f4f 0x523d5c91f0029 0x242400a47cb9246)) (q (w 0x1f5649e80148f9b 0x523eec9270029 0x24ac00a47e791e6 0x203646d80149017) (w 0x52409c8530029 0x4c235401590e2 0x36006846a8027 0x2642008c01108d5))) (q (q (w 0x19dc4c7445d88ba 0x205e2de8ade88d7 0xf6a40cc1f315c1 0x190c30c8011001a) (w 0x27d41e1481b899e 0x166a415c397132e 0x287c176482d83e6 0x181c40d482f83e6)) (q (w 0x13a427784cd0bde 0xd8c440481b8cce 0xfdc223483186c2 0x20e626288338ba2) (w 0x20be51587ed105d 0x3400880131271 0xfec223483b92fa 0xc1a429c5d1098a)))))) (q (q (q (q (q (w 0xc1a438c39701fa 0x61c57948a78ede 0x104406c836d0f7e 0x12fc31641878aaa) (w 0x9f435948c18c06 0x364529867c91b7 0x13142ef844491e7 0x97c23b8a0c9213)) (q (w 0x247e2cb85990bce 0xeda491c41111b9 0x1a2c53c86bf0542 0x1e4256847c924f) (w 0xf8e2fc855707c6 0x27aa23ec4b90af5 0x1652256c3eb00ea 0x2c040cb455787be))) (q (q (w 0x17e60cb80930326 0x265a415c3611055 0xe5c495c2d115aa 0x24ce1ef84ec925f) (w 0x1d9249ac9dd09bd 0x1afa49ec2150436 0xaec12a498f8d16 0x194c28142bb8586)) (q (w 0x27d610c87189323 0x287e0f281e30459 0x294e34684d11501 0x75642681d510d5) (w 0x2092540c2d9060d 0x19d44c74ad58e72 0x2b862c8875895bf 0x2c061d283ab1111)))) (q (q (q (w 0x16ca590c68f0d65 0x4c3e64b238432 0xc22592c00d0022 0xeac1e64b27842e) (w 0x7a42cb88b09653 0xf7c5614b2b83c6 0xe8412487789587 0x19d43624249866a)) (q (w 0x2cb61e884da8ef3 0xe8c597c60913dd 0x2cce0e08b289663 0x179c3a287ff0bfd) (w 0x2cde12f85fe966b 0x165a59cc3b3131d 0x18ec2d94b3b8bd6 0xa0c140830a967b))) (q (q (w 0x2d061418304967f 0x2d0e0f281e3045d 0x2ca25a2c3e90dc9 0xf42d941cb8396) (w 0xa141408718968f 0x2d2e3f788249693 0x2d362c4867d0b2e 0x2d1a5a7c4970b5d)) (q (w 0x207c33e4b478076 0x2d4e1c7830496a3 0x6525aac5890b29 0xde417d4b578272) (w 0x208433e4b598cd2 0x1ce4412867c9043 0x11d423d859a96b7 0xbec32a86b296bb))))) (q (q (q (q (w 0x2cdc3a4880496bf 0x272c48a4b618bce 0x11ec2ca4b6392fe 0x2d7e3348b5e96cb) (w 0x2cea5b3c5f70d5d 0xbc1eb4b3b8bce 0x2dae00f822e96d3 0x3400980110f51)) (q (w 0x2dbe54f882696db 0x9525b8cb5b0465 0x1ec0b34b73857a 0x2c9648b8b2480f7) (w 0x2dd636686c71235 0x2dde2f385eb0b29 0x20925bcc61914f1 0xc52412c67d0ff2))) (q (q (w 0x4c1ec4b7b841e 0x2c6416283cc96fb 0x13b25bfc3ab0382 0xab43a345578aae) (w 0x443ee4b81854e 0x2e0e4b18013001a 0x1afa5c2c6cb1231 0x2e1e34589d3075a)) (q (w 0x2c625c4c1570ea1 0x1fd41184b8b8746 0x165c31b86aa971b 0x1fb412f825904b6) (w 0xe8c3db4b8f906e 0x1ad23dbc2c5057a 0x1a3441d4b918c12 0x27d424985b29727)))) (q (q (q (w 0x2e5610c85890b7e 0x2e5e25b84bd1075 0x2c7a5ccc68f0d61 0x274c56f8a790542) (w 0x2e76365894c9737 0x1ac25cfc6cb12f1 0x2e8612a83790c12 0x2da25d1c6cb1209)) (q (w 0x342024b698022 0x2e9e3b787fc974b 0x141a5d4c3b51631 0x1b743994b099612) (w 0x29c653883c28dbb 0xe1c5af4bab8462 0x132c28584e4975b 0x132c28584e8975f))) (q (q (w 0x8645c685b29763 0x2dca5c6c5bf0b12 0x17d435d4b73858a 0x152c4824bb38be2) (w 0x106c20e8b7c976b 0xfd61fa844696fb 0xc2a2c5c5f30b15 0x28844354bb781e2)) (q (w 0x2bde1a98af69773 0x259a5ddc61904e5 0x26c05c4bbd8d96 0xed435e40b9857e) (w 0x19c433f42bf8c36 0xb8617082fa977f 0x24825e0c40f169d 0x1eec26d4bc3965a)))))))) (q (q (q (q (q (q (q (w 0x88c11f4bc58fe2 0xe5410e8304978f 0x2f2e10f83089793 0x123624684890b5d) (w 0x24725e6c8070c2d 0x2f3e1e983d10856 0x54a5e8c4a10841 0x1c3c0804bd3818e)) (q (w 0x19dc55d4bd5800e 0x2f6630086ae97af 0x1eec2704bdb8cca 0x2f761f2842c89c3) (w 0x2f7e289810d0a01 0x14025f0c6030c69 0x26c0cd4be38222 0x66e03183da8137))) (q (q (w 0x19cc5f2c4d30a01 0x2fa607e84f697cf 0xfb25f5c5c11185 0x2a825f6c6d50f12) (w 0x140a5f7c985137a 0xe0c4dc4bf18996 0x2fd61328b3497e7 0x263a5fbc3df09c9)) (q (w 0xf9451f4bf98ce2 0x2ff64e588d297f7 0x10ba5ffc98909f1 0x131431a4c018f26) (w 0x2bd657a84de9807 0x138a5f8c11d17e1 0x143c4ff4c0587ca 0x302629984dc980f)))) (q (q (q (w 0x302e0f281e70609 0x13f2606c98d1039 0x24dc3398c0f8842 0x185435d4c118d9a) (w 0x22fc3fc82190b6e 0xe5c183832f0ed6 0x23c407883d507a6 0x305616882ee9827)) (q (w 0x14f4609810d1119 0x145429d86730a02 0x24a2609c8f105a2 0x14040908c110afe) (w 0x14ec2318c130ce6 0xb42744c118a32 0x241a609c66109ca 0x2362608cc11065a))) (q (q (w 0x30466088c178652 0x15fa60cc1df0afd 0x152c5964c1b83a6 0x307e2538580983b) (w 0x22fa610c0c5079d 0xf4c2dc85dd1646 0x2232611c7f907aa 0xe2c168814110e2)) (q (w 0xcb4194890711b2 0x9f43e4876f0692 0x14f432e86b30d5e 0x3f415f888c984b) (w 0xd2412a8c2509f2 0x197435786b304fa 0x309629e893107a6 0x24ec19686cb120d))))) (q (q (q (q (w 0x30444928c25184f 0xacc4154c2591e2 0x774446886f10a2 0x22fc0d181c903a6) (w 0xcbc2bf890711b2 0x3094494832d0652 0x30464788c11124a 0x30442958c251251)) (q (w 0x3096295857e9823 0xbba608c6711821 0x3645488c299466 0x30b630d86c09857) (w 0xa8c0d043a98752 0x3ac61042a38d82 0x30be1d483769843 0x24ec29e86b31262))) (q (q (w 0x1ad43048b8a9863 0x1ef437582ef06a6 0x30ce1e8893109be 0x21c49883a904a9) (w 0x5141c1817d079e 0x36443781d10286 0x23641688c33019a 0x18fc33386691242)) (q (w 0x22fa618c93b1862 0x1b1c6184c358656 0x1b0426484a29863 0x3c444681cd0756) (w 0xf4c4c484f91342 0x30de2e68c348947 0x129c25187930856 0x14a4492891d0b02)))) (q (q (q (w 0xf441e9857f0a26 0x24dc618892903be 0x26ea251c8f11822 0x207433e49bb8a3e) (w 0x15ea61cc9891863 0x2472287c4c50a1e 0x171c2ca4c3b87ee 0xf442fb8601125a)) (q (w 0x2d2c2ca4c3d87aa 0xf442dd8c3f8cfa 0x17dc300892d07aa 0x310e29e8c418d5e) (w 0x13242c04c459276 0x3c42898500988f 0xe5c4388307124a 0x21bc0a289269893))) (q (q (w 0x1da44ee84df01b2 0x14ec1e8888d1892 0x312647882d1120e 0x23cc29485c71239) (w 0x5040e4886f0afe 0x2472624c3d11892 0x312446c4c4b898a 0x19943348921125a)) (q (w 0x24a4622863f0cce 0x304449b893b0d9a 0x214a622c4a3120e 0xf4c4d0485380d2) (w 0x241c3648c44989b 0x128e60889370946 0x241a608c5c90b31 0x1b344944c458d9a)))))) (q (q (q (q (q (w 0x14344cf4c4f920e 0x1b2449d4c518996 0x315661e86ae98a7 0x53400680891325) (w 0x31c56c8931079e 0x2f7c289899d09fa 0x31c4ce40898cea 0x2f7c04481d3029a)) (q (w 0x532044c6750a26 0x2b662bf81d30392 0x226289808909a6 0x144c04480c515b1) (w 0x23644e4893a8113 0xe5c3b789970d92 0x315c3e484f898af 0x53c446834901fa))) (q (q (w 0x24941e981d30392 0x173445f40898112 0xf4c0278067085a 0x12e40064c5787a2) (w 0x2244988581097e 0x128c4788c4f120e 0x12fc25c801298b3 0x31641e789310b02)) (q (w 0x128c4838c4f0112 0x1864360408991e2 0x4c00683ce989f 0x2c3a62dc4b918b3) (w 0x3641774b0f8cca 0x317e2e18c3498bb 0x318649486c71275 0x5360e881c70299)))) (q (q (q (w 0x173462b8b6f0cf9 0x5340968069123a 0x1734216414d879e 0x304262bc3d107a6) (w 0x30461ea83d103e6 0x318e60887ed16a1 0x30ea632c2790415 0x32402784eb18ae)) (q (w 0x19ac0e3814d025a 0x13e4496888d01e2 0x262454f8c11189a 0x207c40e88270fda) (w 0xc8c46c8c2107a6 0x30ee30a85ae829b 0x173444683ab0d82 0x148c492891d189a))) (q (q (w 0x26241ea83d30a1a 0x14ba633c81d14ae 0x1ad2634c67b0b02 0x21bc61e8c6b8706) (w 0x24a460e854d1276 0x21440ed8c690a26 0x10ac21684a700b2 0xf441e984270b9a)) (q (w 0x24844138a9f0fda 0x207c4ee8c671786 0x31b631f86b298d3 0x1a2c1d5898f0706) (w 0x313449d886f111a 0x24a44928c1d0a9a 0x31a448e85290a2e 0x277463389211786))))) (q (q (q (q (w 0x30d440e8989103e 0x5360a68c3498cf 0x19ac4968c111869 0x53449284cb09d2) (w 0x2364610881f0fda 0x2f0a0a6cc670646 0x744494886f0a9a 0x2c8a5e1c92103be)) (q (w 0x1aca610c3d507a6 0x21bc634c6650706 0x24a460e8a911276 0x1d6449686810afe) (w 0x236445f82d11822 0x1fb41ea83230656 0x5345e1892118ce 0x207c4ee88f10946))) (q (q (w 0x1a2c62a414d8112 0x171c49d892d0cca 0x145c494891d0d8e 0x147c2bf4bc38a26) (w 0x26e2637c1df18ab 0x1b1c49d8667185e 0x31c64988c6f1252 0xcac45f85cd1895)) (q (w 0x316a625c1df0b0a 0x30dc48e4c5b897e 0x26e261bcc4b0a52 0xea461983770c7e) (w 0x24ec4e588d91262 0x16ec4964c338d8e 0x21bc1c18a091897 0x23641688c3301b2)))) (q (q (q (w 0x24a4363893b1396 0x19f46388921186e 0x22604488f1029a 0x53636389cb1275) (w 0x13aa2cfc59f09d9 0x199c35b4c3387ee 0x1a2c1c086b0986f 0x1aca638c60f0cca)) (q (w 0xd244dc4c738692 0x229e45387c898eb 0x54263bc6070d5d 0x31ce345865d18e6) (w 0x2a1a63ccc230f71 0x205263dc3d507a2 0x4b263ec3d50d02 0x96072817d004a))) (q (q (w 0x24dc63fc65d1371 0x1a2c15f4c818112 0x2a140a986711907 0x24c46398c810692) (w 0x31ce2518089126e 0x13e2640c6eb0fe5 0x142c2804c8587a6 0x176c5df4c878ce6)) (q (w 0x20543ae82ee9913 0xb441b080d91917 0x14942744c8d87aa 0x31606480c50cba) (w 0x248464686810d5d 0xca446c865d018a 0x21bc194838b04fa 0x3164838349027a))))))) (q (q (q (q (q (q (w 0x21c43b68a891899 0x53c1c388d905a2 0x241c1a480c5111a 0x31c28c8be6818b) (w 0x31fc19680c5124a 0x24dc25188f118e6 0x309c49440c58112 0x3160448937018a)) (q (w 0x952064c5c51841 0x24c44ea4c27857e 0xd3c1a686be93ab 0x31ce19788be869f) (w 0x22fc0f985bf0b31 0x197c19788d9125a 0xf442ed8bbf0652 0x24c462d4c8d87aa))) (q (q (w 0x74c1a7814e98b7 0x19c462d858314c2 0x22449b84a30a56 0x29646104089818a) (w 0x53e3308bb0818b 0x1402251c5cf0cfd 0x3072647c4fd0096 0x2b644944c7998f2)) (q (w 0x3c64784d118f2 0x24ec49085190ce6 0x31e42658c8e98f3 0x19cc04488f10a32) (w 0x19741a486b098f3 0x5441c386b69923 0x17dc32984d11922 0x31ec2ca8c8f11b2)))) (q (q (q (w 0xf541e8892d0a32 0x19742dc8673001e 0x107c27f46b7917e 0x1fb42e786b6883f) (w 0x16e445f8c210fee 0x2244788c790bba 0x2b1e3398ac68d6f 0x24b42df80c518f5)) (q (w 0xca456388d90cbe 0x19cc33f40c598e6 0x3144784ac78cba 0x100c2d340c58d6e) (w 0x30860e1857e8d6f 0x24b263cc52b1251 0x32461c18c7b9412 0x13d4215856b09b5))) (q (q (w 0x1fc44c48a9f0f76 0xf4c54985cb0fd6 0x168a649c3d507a2 0x19c458c42f785ee) (w 0x74c0a5824d069a 0x24a40078a550afe 0x13145304c7998f2 0x31e663c8088992b)) (q (w 0x30743dc87ef1919 0x32365df86611242 0x290a64bc93b0bb6 0x31e464b8c998bb6) (w 0x9c44ea4c978a5a 0x71405b80bb069e 0x223442886710132 0x313425384af009e))))) (q (q (q (q (w 0x2a7c544842b085a 0xf4c2e280c90ff6 0x325c48e8c7307a2 0x23c406289250112) (w 0x19ac61940b798f2 0x1a3c29e81508177 0x199c07484e8818b 0x30ce265850d0a7b)) (q (w 0x324263cc36d05dd 0x22fc43788d91822 0x2cb4195854d029a 0x1b1c49d89dd0fda) (w 0x21bc2e48c909823 0x2cb4195854d117e 0x2472648c6c71276 0x191461e8503083a))) (q (q (w 0x43c5e186b30d6a 0xb44615886e9787 0x2f0c46c83530706 0x32443dc87ef029a) (w 0x1a2c608881f0cfa 0x53633a86c71276 0x2484265850d1339 0x224622810f029a)) (q (w 0x53647880b7126e 0x18244dc863f1715 0x1ad449886cd120e 0x1b3462f89069787) (w 0x15b427a4c118cfa 0x20744ee8989165a 0x24941e98c11103e 0x188c1e64b2d926e)))) (q (q (q (w 0x199c1bb86c113de 0x24ec0e383a90756 0x24c436686c7120e 0x173433e43a99242) (w 0x2fcc63a814a9823 0x241c363893b0cce 0x2cb449083a90d9a 0x24dc044800f029a)) (q (w 0x310c0a8414d816e 0x199c06286b30692 0x2dc49b8089001e 0x4241da81a082a3) (w 0xde40a5809f0392 0x236400789310692 0x1acc437892101b2 0x31406c88d90cd2))) (q (q (w 0x24a4490886f001e 0x310c332892c813f 0x12fc48e80110b8e 0x7242c084b9098a) (w 0x207c626867d111a 0x137c3d989dd1312 0x24c40a88921013e 0x2dc49b808907a2)) (q (w 0x27e0a6892911e2 0x275431083890d69 0xd3c35d858102a6 0x199446c892d1892) (w 0x3c31f86410cd2 0x24a404f81d30112 0x2dc49b83b9029a 0x3143458c40818b)))))) (q (q (q (q (q (w 0x15fa062c0b7126e 0x172463d415198ce 0x544195867d117e 0x24dc06289070706) (w 0x27c0e988f1016e 0x2482062c14d1252 0x27c0e980c518aa 0x1aca04fc14d1252)) (q (w 0x19d45cd40c58ca6 0x19243298c8e82a3 0x144c0078ad88753 0x275429d899c93ab) (w 0x27c4928513021e 0x27e0a689290112 0x14ee05b893718a6 0x173433e8b6f18ad))) (q (q (w 0x13c03088bf13ab 0x3a41b6886e95b3 0x236449082d105de 0x4b4066832309be) (w 0x32144924b2d87a2 0x2cb25b7c0f1021e 0x27744c48b6f18ce 0x20a440f881d0dd6)) (q (w 0x2cb60ef85cd0cfa 0x30d25b7c2d118f1 0x306256ccad9165a 0x2b6448e8b2d8a52) (w 0x27c49d853b120e 0x24dc044814d1252 0x1602044c8f1016e 0x2f3c44684a70392)))) (q (q (q (w 0x209c4c48a9f1342 0x24941e9867d103a 0x27e47885290a26 0x7ac63e875d05d9) (w 0x18041a985a30d5e 0x2de1688a090cca 0x14a448e85c1013d 0x77c3648906813f)) (q (w 0x300c14b862c829b 0x24ec504860106f2 0xa5e49884c5029a 0xa5c48e805913a9) (w 0xc9c45f81dd10a2 0x14ee3458bd8852f 0x139a4eac01118b5 0x15fa56cc0ed07ee))) (q (q (w 0x161214bc09f052e 0x164253885103ba 0x214648e8c57179e 0x22fc06487fb153e) (w 0x16e42e885d3123a 0xa5e04f88f1052e 0x223662681c91119 0x13a25cdc5c90cf9)) (q (w 0x27c4e24bd9899e 0x20140a685fe986b 0x7ea0a6c44b0e62 0x129c2c2814d10a2) (w 0x16642ca8bcf04ca 0x207c41387ed153e 0x30d448e85c70cfa 0xf440028297125a))))) (q (q (q (q (w 0x16172809f07aa 0x2e620a6c01118b1 0x24c44ea42978c02 0x24c40a6444b8972) (w 0x21461498630829b 0x141220fc10f083d 0x3340964505821e 0x2e6626780ba93ab)) (q (w 0x4b2528ca510cf9 0x2c3c6254c35809e 0xd4c34d893b187b 0x207c17786810cfa) (w 0x1ecc4ee86eb102a 0xf4406684df0f7a 0x248446c82d107aa 0x310e0e981769883))) (q (q (w 0x30f2622c0d910de 0x277440f867d18fa 0xf4462284df0f66 0x248446c82d10112) (w 0x30f647880051882 0xf44620cc2909bd 0x36460d886e988b 0x27c61e8353188a)) (q (w 0x1446c88f105a2 0x306448340059242 0x27c002893b0d92 0x21be3338bf2800b) (w 0x13345f9c6910a7d 0x15ea002c0050112 0x11f40a68c3d897e 0x1b02002c09f000a)))) (q (q (q (w 0x32448e409f893a 0x1344647414d8bb6 0x31262dc867e988b 0x15fa625c08917e5) (w 0x2f3c3c98989111a 0x312462584d1124a 0x129c002893711e2 0x112c2bd84c50af6)) (q (w 0x193429f488d8af6 0x312e04486491893 0x223432086450a7d 0x15ec044844b1896) (w 0x112e3cb87808113 0x14ac2bd84bf0111 0xbb2002c005126e 0x14b4646408986c6))) (q (q (w 0x1e5e2ed80051252 0x24ec446c52d1931 0x2a4c60b47978f2e 0x23c40a687f70fda) (w 0x22fc1ea8797123a 0xf442e7892d0bba 0x19840748bb0982f 0x312e649892c9763)) (q (w 0x2b4c33f89210cbe 0xcbc45f832911b2 0x24a43cb891d182e 0x2a4a626c671000a) (w 0x24ec4968c1d147a 0x19fc490865d0cbe 0x313449286730c26 0xca419788d9117e))))))))) (q (q (q (q (q (q (q (q (w 0x24a41ea83d1182e 0xf563cb891d000a 0x198c32f8c4b11b1 0x1e5c48e80051252) (w 0x14944908519124a 0x295c064466387aa 0x1e5c48e8c1d0f66 0x1449485251242)) (q (w 0x2da064c8f107aa 0x24ec30086af0ca2 0x2364649892d0192 0x24843cb891d0652) (w 0x24a428c89250a4a 0x198c47883d5000a 0x2a7c2b58bce816f 0x1f143fd89851542))) (q (q (w 0x308c0a6892d0f72 0x24a405b85b90b9e 0x24843cb891d000a 0xf5428c89250a4a) (w 0x2f205bcc7311e2 0x2822042c4c3010a 0x12dc31940c9870e 0xf5633a8c82829b)) (q (w 0x2b62331c61d0c5d 0x1463047978a46 0x2f0c478c0b7126e 0x2dc49b80051252) (w 0x24c43668907185e 0x2dc49b80051252 0x143450d400591e2 0x134428040b781da)))) (q (q (q (w 0x247632b85a091e3 0x195c2d38c650b41 0x38c5cc49218c8a 0x28f630285a49437) (w 0x14ea4f0c66513c1 0x2d9c2ca453b8cca 0x2d9e33384e495b3 0x2ce25ccc679159d)) (q (w 0xacc1e14b398cee 0xc8463189369787 0xc6446c831d117e 0x14ec49d4bcf800a) (w 0x24dc18d89070d92 0x24b649680050642 0x17244964bcf979e 0xc7449b88bf179e))) (q (q (w 0xc52496c0050642 0x2eea5e7c6770766 0x18ba5ddc4590972 0x1f0e3008b0f0f86) (w 0x4400680130f95 0x2fc3b24c1792ae 0xc145e483090722 0x1044114842c983b)) (q (w 0x14cc22b4c238f6a 0x14744e7447b88f6 0x1b9e34786e6939f 0x9d4617c02f0415) (w 0x1abc32885a30dda 0x21b2625c6011412 0x36c3714c4d870e 0x134452e4c5381a6))))) (q (q (q (q (w 0x194c32686be98af 0x2f5e1d68bd698b3 0x9f462dc34704a9 0x2b9a62fc6b30d5e) (w 0x8c5ea4c618cea 0xbbc17a82d105aa 0x2c9c0fe4bd589b2 0x1d0c370872d01fe)) (q (w 0xfc27c472d8e8e 0x20743b789890612 0x222631c0ff1052 0x13da044c1e303ce) (w 0x3f4633c76d1512 0x1d3c3444c73932e 0x31e636588ae98eb 0x16ca63dc5db1151))) (q (q (w 0x31f60f481e50822 0x2292642c1110a05 0xf942cc4c8d8d92 0x324e0f481e31923) (w 0x229264bc6c91169 0x17dc5954c998d9a 0x32762fb85969937 0x227a64fca5109b9)) (q (w 0xe3c56f4ca18b86 0x26346184ca39816 0x16e463e8c7a9863 0x19f4606830898f7) (w 0x1e82606c1e703ca 0x1e8600680110026 0x32960ee84c90b09 0x2d6c50f82b3108e)))) (q (q (q (w 0x22d444f88a50b86 0x211e19483270646 0x19f440e8a5718f9 0xc9c44f85cd16b7) (w 0x144c45685291152 0x211e423852b116a 0x326254eca9d09ed 0x22d442388af0646)) (q (w 0xe3c60548478652 0x329e30a86c09933 0x1d62654c4830805 0x2292655c1e903ce) (w 0x152c26e4cad8d96 0x16de30a85b6995f 0x22d2658c5c30cf9 0x532659c5c9065a))) (q (q (w 0x1a6c176414d8c32 0x22840f181e70d37 0x32d65158cab108e 0x19845df86250d81) (w 0x22bc45a851f14c2 0x2efa65bc6cb0d92 0x32dc4524c7b98f6 0x220c605838f1156)) (q (w 0x1da4451830901fa 0x32de0f381e5196a 0xcb444f8cb11169 0x32d440f8cb70656) (w 0xc6c64688b4996b 0x228a646ccb50642 0x17044544cb58612 0x32b61968cac996f)))))) (q (q (q (q (q (w 0xe3c3388a1d177d 0x32b4457852b1506 0x287642388a103ca 0x22c43da8a591925) (w 0x7942ed85cf1152 0x323450e8cad8b72 0x32362948c94943b 0x3f444186c7115e)) (q (w 0x79450e88b50612 0x32dc5ad4c9583ce 0x287445a8c951152 0x28ac34d8caa943b) (w 0x78c0f38a1d0ed2 0x229234dc8471142 0x1a6c45186c90636 0x287419088b4943b))) (q (q (w 0x19fa34dc69b1146 0x2f6c4584a1d8a4e 0x325634088b716b7 0x228a5adc5c916b5) (w 0x74418d83cd1932 0xf0406c88a510ca 0xbb417882a506a6 0x20a439e86eb143e)) (q (w 0x22dc0f18b5b0cfa 0x2054340898d0d36 0x211c45081e903ce 0x228c1de8a829933) (w 0x794195831d114a 0xbb4655c8471142 0x79c33e88290dd6 0x32e642388a103c6)))) (q (q (q (w 0x22a465dc52913fd 0x14a45774cbd8b8e 0x32542e388a900e2 0x32562dc84df07be) (w 0x21940e98cbb196d 0x1b344578c9501b2 0x227c65c832b114a 0x20544c6869b1932)) (q (w 0x211c45081e903ce 0x32661a98a4e992b 0x2d6a64acc951169 0x2d6e195889f0d16) (w 0x2c3c0e98cbd1161 0x32de36688af0d16 0x32dc5adcb5b1149 0x19f406c835310ca))) (q (q (w 0x1d7440e82f105da 0x22dc0f181e7192a 0x22d442388a10d36 0x172458788b0992b) (w 0x32dc655889e996f 0x79c176867d06a6 0x32ae42388a103c6 0x1bac40a881f0d02)) (q (w 0x1ef43d989dd0ede 0x7a40f388b5192a 0x22c264ac69b116e 0xbb265bc8a91926) (w 0x1bac6058a1f0776 0x31f43fe876f0e7a 0x22840f181e70b8a 0x285c1764c7d908e))))) (q (q (q (q (w 0x211c45081e303ce 0x14b463e88a89973 0x229444f8cad177e 0x325432e832d065e) (w 0x228a63ec69b116e 0x31f664a8c7d0642 0x2b4a64ac32d1149 0x32b663e88ab0ce2)) (q (w 0x30de61b865309d9 0x30da56bc0cd15ad 0x3341a985f707be 0xbc41768b2b0b32) (w 0x1ff43fb86eb0fda 0x175c45488b10f6a 0x78c0f381e50bc2 0x199c42388a103d2))) (q (q (w 0x1a6c45b8c7d1156 0x22922ebccad0b72 0x334441812d038e 0x3c407e804f0776) (w 0x2d0c50f82f105da 0x1cf43758c0b0612 0x78c0f381e50ede 0x228c2dc88471142)) (q (w 0x175c44f8cad0642 0x175e63e88ab0a4a 0x1a6c45b866718f5 0x1ff463e88ab0a4a) (w 0x28ac5a845d78bae 0x2cae2eb88b50bc3 0xbb45a8c3531371 0x22ac33381e31656)))) (q (q (q (w 0x228434d88b718fa 0x2952595c1e7108e 0x1b344578c378a3e 0x175c45a8c7d1156) (w 0x79418480fd1106 0x186c1bb4c7b83ce 0x1a2c3e18b0f195b 0x2cac2dc87c39166)) (q (w 0x1a6c45b8c7b114a 0xa946598a1e9657 0xd4c19583cd113e 0x79c39e86eb05da) (w 0x71c42388a103c6 0x20a42dd867c9967 0x229459588b11966 0xe3c2eb88b518f6))) (q (q (w 0xc2407e88831816 0x4b2441c1e703ca 0x3142744b2b80e2 0x19f2062c6670a3e) (w 0x31445786cd16b6 0x280c17680cd06a6 0x1da44c68a2b103a 0x22ac0f181e71106)) (q (w 0x22d434d88b718fa 0x175e42388a10bae 0x21941b08c191149 0x22841a980c501d2) (w 0x263a062c51f108e 0x26e44cd827d075a 0x22dc33388b30cee 0x228c63e88ab0d36))))))) (q (q (q (q (q (q (w 0xc2c45145d78bae 0x1afc0788311071e 0x19cc0f28511133a 0x191432085d7115a) (w 0x2243ae898d18f2 0x197445b88471142 0x1a6e2e58c928113 0x220e2eb85191159)) (q (w 0x16e42e785db196d 0x1d843f788830cfe 0x2242eb88ad0ce6 0x2a0c1dd8a1e9107) (w 0x1a6c3f9876f0e7a 0x176c45188b11152 0x19fc19085b90b9e 0x79444182ed0a32))) (q (q (w 0x22b433981e303ce 0xcbc44f80890bae 0x16ca1ddc8471142 0x1fbc11785990852) (w 0x1d743b08a570e72 0x1a6e0f481e303ca 0x22a434d8abf05e1 0x16e42e785db1162)) (q (w 0x22840f181e70c26 0x142c2658089108e 0x175c45683bb1156 0x227c2ee86128113) (w 0x22b41dd88ab0112 0x22ba044cc950bae 0x22445a86cd1836 0x79c17880d910ca)))) (q (q (q (w 0x228433388ab03c6 0x2b545cd43bb908e 0x13c44f8ca11686 0x22445a812d0656) (w 0x30341958ca08d37 0x1a6c07881111146 0x22445a85d7115a 0x21941dd88a503a2)) (q (w 0x79c17880cd01b2 0x22c442388a103c6 0xeee33388ab0cca 0x324a34dc8b30f41) (w 0x1e8604488b50b8e 0x16ec044867d1169 0x32d2441c089116a 0x220a44fc0f10222))) (q (q (w 0x22c41dd8a2b103e 0x79444f48838cca 0x227e2eb88ad03ce 0x32e432486530a01) (w 0x22b250fc5d7115a 0xe3c55fc5d715be 0x1da45158a1e95ab 0x211c45081e51506)) (q (w 0x1aec52b85b69687 0x287c27f875d0816 0x2d0c45186790d16 0x175c45681e903ca) (w 0x2afa2dbcad51106 0x22cc36688a51662 0x310a50fc089116a 0x1a3c346886517a6))))) (q (q (q (q (w 0x3144558cb901b2 0x3341a98a1f115e 0x1da451582f105da 0x220c2db810d113e) (w 0x175c45681e303ce 0x32aa062c8471142 0x1fb43b786eb103e 0x1a2c45887a10fe6)) (q (w 0x22d436688a50f86 0x22ac28988af0112 0x31428b88a90a1a 0x100a2dbc5d7115a) (w 0x1b3445a47c3805e 0x326c35848838112 0x14041a98653161e 0x1fb444f82ed0776))) (q (q (w 0x20a440f876f0dd6 0x175c45681e303ce 0x16dc2dc88471142 0x16e404488b50cfa) (w 0x19d445643bb8b6e 0x2dcc1e6489f8bae 0x2194332829703a2 0xe3c06c83531162)) (q (w 0x302c17882ed0f42 0x207c3b786eb0fda 0x220c33e88a51052 0x22d40f188b303ce) (w 0x16e442388a10112 0x143445588af0b6e 0x22b406285171152 0x194c58448838bae)))) (q (q (q (w 0x1e841a988b1161e 0x1bac3f68a5705da 0x19f4414881f103a 0x79444188a30222) (w 0x22d40f481e303ce 0x16e442388a10112 0x145c454889f0b6e 0x175c456850d1156)) (q (w 0x144c1dd40c5818a 0x79606285d7115a 0x3140f4c5130afd 0x7921ddc5d7115a) (w 0x263465188a30cf2 0xbb42eb88ad0eba 0x74c452886506c2 0x79c06283bb03be))) (q (q (w 0x22dc42388a103c6 0x3140448c96818b 0x796622842083c7 0x12fc34d81e798c2) (w 0x144c603858315fa 0x22d436388af03be 0x78c45280c50112 0x2262eb88ad0cea)) (q (w 0x321a062c65d13dd 0x148c50d41e38996 0x2de33780b68777 0x1e122dbc51b1071) (w 0x16ec38c45d78b76 0x72e16581ca8d37 0x2fc214bc665052d 0x14a442947858cf2)))))) (q (q (q (q (q (w 0x11ee2f3847a8f43 0x2d32415c1a71055 0x145c28248398b76 0x211e2328bba8a0b) (w 0x312a429c677170d 0x35c25648658cbe 0x220e3348ba0895b 0x2d1244fc5bf13e9)) (q (w 0x173c43248a18aa2 0x15042a4845690cb 0x22962c48a869147 0x1ad45af86530b3d) (w 0x167e07783870d66 0x1874454c01316d1 0x8f411c84370c66 0xbc241820d080a))) (q (q (w 0x9e427484ed04aa 0x17d4329868f0d1a 0xe1c5108b5f0d6a 0x2faa017c66701de) (w 0x326441640ef8b86 0x207c11cc7ed105e 0x1d9211ec5c70cfa 0xa0c19a80bf168e)) (q (w 0xc2411682f105da 0x1dbc39e86eb1506 0x120e044821905a2 0x120c116825b05d9) (w 0x864168873d0dd6 0xa3436e822c8907 0x227c10c85bf1692 0x2d1c05f86e08c3b)))) (q (q (q (w 0xbc42cc83090042 0x1ccc51587ed131a 0xbf400282d10e6a 0x8642df81f30b12) (w 0x6417846dd8112 0x1416886eb0906 0x1a0c31e448385fa 0x165c48f8477166e)) (q (w 0x8b424187f30b32 0x1bbc3ff86dd045e 0x2e5417e80050e8e 0x18742c482190b7e) (w 0x227c2f481f305a2 0x1a1c31e461d8112 0x2cd4342863c8dbb 0x97c30e86dd08ee))) (q (q (w 0x120c3f985990b2e 0x17a45ca82fd000a 0x16fc117822d113e 0xbc236ec5890432) (w 0x2245f6476583f2 0x2c0e181529157 0x9dc106817b02fa 0x8363468a2082a7)) (q (w 0x1662456caeb0f69 0x295c3cc87ef1846 0x162455087b30f72 0x22c64c484f6915f) (w 0x228a459c4c70b09 0x22455084df18a6 0xbc46408598916b 0xcd419b8304916f))))) (q (q (q (q (w 0xa0c53d85b0866b 0x10442d7491f850a 0x23ec44f88c893eb 0x27d62c489f49437) (w 0x2c6250fc97516d9 0x29e430d827d18be 0x1a2c4ba89b90d5e 0x131428d857a94f7)) (q (w 0x2afe2898ca4950f 0x23b456ac3191209 0x2cc63ec85669613 0x104427c4b438e96) (w 0x1ed45d38308968b 0x19d42688506969b 0x115c2a184da96b7 0x3dc16c830896d3))) (q (q (w 0x1b5438380dc96db 0x122c2174b878112 0x7fa5d0c40d09ea 0x30e427b4bbb84b2) (w 0x2fae20284ec97a7 0x4400680131025 0x3fc5c3481390ba 0x12fc2c04bed81ee)) (q (w 0x302e2848b6697e3 0x5dc14f827b18b5 0x5d60cf819d02ea 0x10e021804509fd) (w 0x2b92022c0891605 0x22449e419d8112 0x1b5604486d484f7 0x1b62003c089000d)))) (q (q (q (w 0x22437146d98112 0x1b6e04486da8dc7 0x1d1a370c0890dc1 0x2242fc47478112) (w 0x1d2604487488bf3 0x1bba3a1c0890e85 0x22438146ef8112 0x24f60448a0c8e07)) (q (w 0x2d82506c0891701 0x2241244ae58112 0x2c0e0448c1c8493 0x314a5b0c08917a9) (w 0x2243964b818112 0x149428689648113 0x38407289388e5b 0x303618e890497ab))) (q (q (w 0x65260ec6e10e8d 0x7cc4634c23812a 0x2e0422b4c3992be 0x165c23b85fe9887) (w 0x312e0f98589114a 0x1d1c389828f16ad 0x1bc25abc6e10db6 0x1b8439746f18daa)) (q (w 0x19c453c4c5383fa 0x137429a8c7498b7 0x2fea63ac9dd0eb2 0x444054bfb8b12) (w 0x31e64b68013001a 0x283263dc6e308ad 0x10342154c7d8722 0x18ec2d84c878952)))))))) (q (q (q (q (q (q (q (w 0x324e3b78a570612 0x18d264ac829103a 0xbc264bc4c50c02 0x32b455d4c9b83e6) (w 0x77c28985849943 0x43c021812c8b0b 0x2e660888b988087 0xbb4177801f18a5)) (q (w 0xaec04080b49947 0x1b6438540b580ca 0x92c128838a8577 0x32ae05f8b868e17) (w 0x32b62af855b0f45 0x31722bec4810af9 0xf8463d4c5d86c2 0x3ac29184e69967))) (q (q (w 0xb1c46743f987f2 0x32de4ee84dc996b 0x17bc2f884c50c59 0x16843e185a29973) (w 0x1f0e2f985ef08be 0x8ca65ec6c71301 0x30c41824cbf83e6 0x2e6c56d88289983)) (q (w 0x330e07e87c695b7 0x330616882191981 0x8645414cc58b86 0x32d62e18cb4998f) (w 0x1bb42d18325185d 0x17bc127865f0b9e 0x1abc65e43258be6 0x119463c85ef0bea)))) (q (q (q (w 0x2bb265ec46908be 0x2a7c119843103d6 0x304441488270e7a 0x16425785f30bde) (w 0x2bb61fb894912fa 0x32f63e18cb91979 0x8c410c831b1201 0x16433e88290e7a)) (q (w 0x233c65e85d11292 0x117c23484651026 0x252402c8b70997b 0x16842d485d103d6) (w 0x204c2f985ef054a 0x117c23484650596 0x45c3bd45f392fa 0x24045c185090f0a))) (q (q (w 0x10b410c840b0822 0x209c39e8a9f0462 0x119422f867d1052 0x25b44a4805908d2) (w 0xf7c57683f70802 0x233c1528cbd0be6 0x11a423282cb1026 0xc944be8cb508be)) (q (w 0x17c42fa86bc822f 0x25d41e381170c7e 0xc962f886c0822f 0x23a222fc6710d79) (w 0xa9456d81f30646 0x1af433b89010432 0x117c4be88cf0b7e 0x45c2fa85f1078e))))) (q (q (q (q (w 0xf1e10c8230822f 0x168208bc2c7022d 0x31ea22fc5a3185e 0x2fc23885330916) (w 0x136c27a84f90856 0x24c42f283e509be 0x11a6364898088cb 0x2e1c2a285530f45)) (q (w 0x199c35745e58db6 0x25f22f9c5ef0bea 0x132c605477b8d9a 0x204e1ca893c8f0b) (w 0x24c62eb84f30615 0x2bb613082690b2d 0x17c42fa86750d75 0x25d431f87c296e3))) (q (q (w 0x2a7c21583e514f2 0x255c4a485f1104e 0x18b425385f30cfa 0x104465c85f10bde) (w 0x25242e08b7112c6 0x1b344c0896d1972 0x17ce08b89170d92 0x25f43e1c6711765)) (q (w 0xb5413d45f38be6 0x323c607498185a6 0x302e1f288a49767 0x16a607c1f10465) (w 0x3fc27c405b8de2 0x19c435d46f18832 0x245c3e1877a985f 0x174c2f9477b822e)))) (q (q (q (w 0x32e61c786c0996b 0x2cf41824cbd8be2 0x33263b78a57167b 0x86433e8829103a) (w 0x1aea65eccbd1202 0x17c42fa8cbd0cee 0x25245b889630822 0x16e465a88cf0ba2)) (q (w 0x266c23448cf8be6 0x32d608b89170bde 0x13dc26e80f113a9 0x32f60ee8cba93ab) (w 0x94c12782cd0bc6 0x119208bc67b022e 0x2d1401d842d00aa 0x217420887b507ca))) (q (q (w 0x255c2ef82c91292 0x262452b8a9f196a 0x207c40e882713ba 0x17cc2dc81170cfa) (w 0x1dec4b68b7112c6 0x25f202ac8cf12ea 0x17c42fa8055185e 0x45e08684fe80ab)) (q (w 0x2612127c27b0459 0x171445742539312 0x17bc2f8862e88cb 0x26245a2405580aa) (w 0x1dee0f582f48be7 0x21762ca8aaf0855 0x17be2f785f50d5d 0xbb2467c9db05d9)))))) (q (q (q (q (q (w 0x7cc467494983e6 0xf9426f48cf85a2 0x17d433b8ab692af 0xb4c17645f58be2) (w 0x25d613d85b292db 0x2abe0f782ad0465 0x2ade0fa83eb0b31 0x30be10d84190bad)) (q (w 0x32d63a182170db5 0x4da665c03f0dc5 0x19142804ccd867a 0x11a433485ee999f) (w 0xc8c48b87c312fa 0x29e431f85ee99a3 0x25f448b84690be2 0x265c44c44698f86))) (q (q (w 0x1dbc192838f0756 0x17d4480867d1052 0x25f466888e908d2 0x1c448443258f86) (w 0xc945b8896288d3 0xc942dc8054864b 0xc9631b85b080ab 0x1b6a2f7c059085d)) (q (w 0xe443a145f181fe 0x1f0e31f86b08beb 0xbb411682cf16f5 0x17fa44cc6eb0e7a) (w 0x1654474c6db1002 0x1624241822e9203 0x36c36d448383e6 0x13d401e8caa9213)))) (q (q (q (w 0x19f440e898917a6 0x124427c4917925a 0xfb429984da92c7 0x8824bec79108ae) (w 0xecc0d080470536 0x1d4214dc1c3179e 0x2d9426d43418682 0x1d0440a4b6587d2)) (q (w 0x29ea123c5ed048e 0x23f44bc86690cee 0x175c24986168e83 0x2cdc41c82270e32) (w 0x175e5a488051022 0x2cde3c883ed16d1 0x1c625b4c6170b61 0x2dc62f48b3b0452))) (q (q (w 0x33463a687d30ab1 0x91a669c4510ab1 0xfa426d4cd58bd6 0x2db42f48c7a99af) (w 0x313266cc219113e 0xd0416d4c4d86fa 0x2ce444543418c72 0xcec16d4cdb91de)) (q (w 0x18645f8800c8677 0x44c08c86c10f9a 0x222c0e1829b0766 0x14c4477891110da) (w 0x12443a2411380aa 0xa6e01f822e8233 0x337647e80c910d5 0x244c43680c91235))))) (q (q (q (q (w 0xf1c5dd822e99bf 0x3386370872f0432 0x8c2671c05510a5 0x2412672c22f1776) (w 0xa341d04cdd99ba 0x7421488aa99cf 0x33ae36388d299d3 0x207c3f68b7108ad)) (q (w 0x2dc61e9881d14ae 0x23544438b3911d9 0x33be1b082f499db 0x9a42ff4cf183e6) (w 0x2dca67ac2f519e7 0xe0c1e68177027e 0x33e622a855899ef 0x2dfe5bf837f1631))) (q (q (w 0x199434589a50d5d 0x24f267dc8e511da 0x8bc1198281169e 0x33fe36388ec99fb) (w 0x34061af81f705e9 0x18c13b82e10f99 0x3134012812d02fa 0x27b40e980e70cd2)) (q (w 0x2444485886d1236 0x9de18c88ee804b 0x21cc4a680e71759 0x20e465d81eb05c3) (w 0xcdc1e185ff0346 0xcec16d85d70486 0x30437086e31006 0x24b452b8589102a)))) (q (q (q (w 0x262427a803d08ea 0x21e4520897085b7 0xb8216dc2db066f 0xf0c0d183371976) (w 0x8b40f581ef06e6 0x205417f82d7141a 0x1b843ba85890432 0x24b401282db01ee)) (q (w 0x262427a803d01e2 0x14a460d40258b1a 0x238c552886905b7 0x14d42a28543004a) (w 0x1cf438f881d17a6 0xfac2c6867d1052 0x2ce4447402587ca 0x89c1e142e191ea))) (q (q (w 0x32ec38c88390346 0xcde17086170bfe 0xcdc19dc31911f5 0x90c1228357067e) (w 0x162466d881518ea 0x30407a85591612 0x1f3c3ff880701ee 0x115c3a2874b0dc6)) (q (w 0x295c414871f125a 0xf426e8475103a 0x277426f83e507d6 0x21aa122c67d103e) (w 0x1a2c51083378632 0x27b452a888a86e7 0x2f4c20b82448eeb 0x9440e898909ea))))))) (q (q (q (q (q (q (w 0x207c4ee84dd09be 0x3d467642458cfa 0x105c22b86e301ee 0xf423a892d048a) (w 0x2f4c40e898909ea 0x137426f802507d6 0x91633e881f13ba 0x1b8c06086991029)) (q (w 0xf42c4841708ae 0x1b8c20b84568d33 0x9434c8244975b 0x13d426e8475125a) (w 0xfac5e9881d1312 0x19f440f89dd09be 0x2a945228cba804b 0x163419188e3048b))) (q (q (w 0xc6c3f346998772 0x137c34c802499b7 0x9633e881f13ba 0x3040038cd9048d) (w 0x114c22a85eb102a 0x24b41f580250bda 0x11d452b88290ede 0x207c4ee84dd09be)) (q (w 0x20744c484f5007a 0xcda012cbd30cfa 0x29fc2a289b9070e 0x33b43348475082e) (w 0x22ac07b80f51612 0x104423a892d007a 0x1dd407e82768183 0x3372123c8d71222)))) (q (q (q (w 0x65219bc5450632 0x2540d3819d0726 0x1c3437f85590202 0x1e8c22b893d0f9e) (w 0xcdc20b892d0e8a 0xacc1178281007a 0x33ec10c8233055a 0x74011822f048e)) (q (w 0x2f4c060800307ce 0x11d441487230e7a 0x19f440e898909ea 0x91e13b88d68183) (w 0xe1445543378d92 0xe1667484110432 0x1a661f3840d18f5 0xcdc37fc0f70709))) (q (q (w 0x20a439e892d0182 0x277426e84df08ea 0x262427a803d103e 0x945e9867d103a) (w 0xcde18d88d48183 0x1bfe23a803d0dfd 0x1bfc19bc323066d 0x13d4414873d125a)) (q (w 0x2f4c33e881d1312 0x277426e84df0182 0x306012867d103e 0x1bfe29d86c912fd) (w 0x1bfc386c3231229 0x9406088e712e6 0x105c10a893c804b 0x337662689c88183))))) (q (q (q (q (w 0x15342a586cd1236 0x341636688d69a07 0xc0804d039a06 0x24b44518a7f0e22) (w 0x2aea388c54108ea 0x221c1d58b330c46 0x18fc18d88d517d2 0x1a2c63583830d66)) (q (w 0x262419188ed10d2 0x15342a5867d103a 0x1a2c6344c6b9a06 0x1374635802498d3) (w 0x9633e881f13ba 0x35c2a2855318f5 0x2dae00c8b6a98d7 0x340e00c801f0465))) (q (q (w 0x26e42068c6b1899 0x244448a86690eea 0x129c21889ec8eeb 0x6448885810afe) (w 0x1dd448d8555122e 0x9dc5f4888b0392 0x2fc26c892d1222 0x13d401e8827153e)) (q (w 0x2f4c33e881d1312 0x2ee63458bb88eeb 0xdce1b986c915a9 0x3354626c41718d5) (w 0x24b41b980d7000e 0x262427a803d017e 0xdce5e9867d103a 0x210c683c1c9188d)))) (q (q (q (w 0x2904421c87910c6 0x25c468388609a13 0x311c42a4d0b913a 0x17b42f588149a1b) (w 0x17b665d8d0c8bd7 0x6400f8219045d 0x20a439e89171a1b 0x2112687c67d06e6)) (q (w 0x25ca422c1c903ba 0x17b42068c6b16ee 0xacc42284d90a76 0x31325bbc03d017e) (w 0x57c1e182ff0bd6 0x57e01e80bf02c6 0x1fb45bb896b1899 0xf405f8be9103e))) (q (q (w 0x1c7c4c484f502be 0x2f4c33e881d1052 0x57c1598d0b125a 0xdcc5f48d0f0aaa) (w 0x2f4c012892d0eea 0x262427a88290e3e 0x9da0b1c67d103a 0x27b44ea43738432)) (q (w 0x277426d804f0852 0x20744c484f5103e 0x1dd615487428853 0x27560f6835f05e9) (w 0x2dde0f6825b05e9 0x14a426285d10879 0x7cc67a881897d3 0xc6c2948aa699eb)))))) (q (q (q (q (q (w 0x16a687c1df025a 0x344e1198d118162 0x99e496825b04ce 0x23ea11ec3e50479) (w 0xc6c4824d158636 0xdc62a283709a2f 0x29fa060c0c1045d 0x2a9a68cc987130a)) (q (w 0x10444554d1b8a76 0x22aa68ec47503e6 0xbd420886a719ea 0x24b437188051a3a) (w 0x11d43f688290dd6 0x207c4ee84dd09be 0x20744c484f5007a 0x225a68ecbd30cfa))) (q (q (w 0x282468fc8fd1672 0x12fc00880a29a43 0x16040d084b90992 0x1a4430d81c900aa) (w 0x19dc1d986bf0d82 0x34844b88905113a 0xbbc0f983530d4e 0x3c416a80f505e2)) (q (w 0x3043b983708147 0x2ddc14083c10dde 0x8bc11982d30d4e 0x7c400e82f105ea) (w 0x28c23a892d1a3a 0x137c40e898909ea 0x1bac40f89dd09ba 0x2f4c33e88290e7a)))) (q (q (q (w 0xc6c37f89148147 0x179c47f881912e6 0x1fb441486eb0146 0x2532051c67d103e) (w 0x10341f6437197d2 0x1f3c3e987450f1a 0x29fa37fc4750ab2 0x1dce23a8411082e)) (q (w 0x2512051c0a30049 0x21ec0e989691976 0x347629d878d92d2 0x25c444082db1299) (w 0x3640f984111a3a 0x19dc44c4d218d92 0xf0c1c78d1d120a 0x2834119805b0356))) (q (q (w 0x1cf438f82d305ce 0x348e364892d0dc2 0xf041af8355049d 0x3642088d2305da) (w 0x1bac39e80d301b6 0x93e496867d1052 0x166c679ccf3105d 0x3c4690824f16ba)) (q (w 0xaec33e881f0fda 0x2e0440280d301b6 0x1b2426c892d007a 0x93c2278cf8849f) (w 0x2e043eb80d90d92 0x2cda127c92d007a 0xc5259bc551082e 0xe0c4774cf98cee))))) (q (q (q (w 0x1545eb4d2190d6 0xeb602a83ac97af 0x104459bcb370da5 0x36c33e881f13ba) (w 0x348e4968b811082 0x34962a885430f45 0x244a693c3ad19f1 0x1dd2694c8fd0636)) (q (w 0xc6c48a4775855e 0x1aa43694d2b91fe 0x348c0f9859b105e 0x1fb426c824f1a56) (w 0x2e04420867d103e 0x1692127c92d007a 0x25e2691c6010ba2 0x104468e897106e2))) (q (q (w 0x136c1ef840b01b2 0x19f440f89dd049e 0x61429c43718d92 0x6ac20b83c316e2) (w 0xb9c506823300b6 0x1cf438f863905a6 0xf437082bb1052 0x1fb40f98b3b125a)) (w 0x539903e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,3407744426338527382975780057587732),(23,1139536064345972893),(32,128450951049373550557331463),(33,972895727750643847),(34,389300641935207681905832873525591345864708),(42,235),(45,21763099804354644795244548),(61,386605299826214757733571640212996665507844),(66,7563957791726800871560),(68,28317776298909169624835092882556359134184931999748),(77,57430433512784046031290513),(79,14027448510),(81,27916242340565821042510839920348962836),(90,579414275919322380636620177541),(91,14430150837),(92,7674633752569565028492),(93,8449581680390569533588),(96,27038962371689646328615475767188925043401734520840),(97,15975105562108967944211),(98,139104932954300),(100,139103590326429),(119,109962438058089),(137,3894663401333532925315067993636892),(139,118761685827743),(140,117571947095157761389420610),(141,972895730502197383),(143,963870386419851397),(166,127557242003632),(167,136903627808916),(168,1139539363015073951),(169,37887561961829607508515083702670434452),(172,16783410208714565355257269412828520470),(175,37728579259435194049059153573550720178993429143573),(177,2141117931408832921600797479927885924464492585),(181,837758051981418645),(186,70728064121718056527511700),(195,309511307094196971351958609949),(205,950370032092782724),(206,2150128559605231334346751075393563),(229,106115489849489),(230,1013416029701980302),(234,7121262956098378498064),(241,136903627808918),(242,74357018553099709866115271),(243,9076784491345179427016),(244,15101255840),(253,10773132750418941878276),(254,10773348923201055662084),(255,10773348927599370608644),(262,139102919237789),(284,126039851215756279643807785),(286,76469022657601429519638569),(290,564568666632746987078619234356),(291,105557411676212),(292,32038895686789422668677150),(295,1349336657928364239403100928530889993275760661),(297,227055460081737),(307,221518342828355277054510710555201892733420410266238980),(310,130870204740245898366582796),(313,76171108339870595209101516),(315,105565263495222),(317,262463237744544753136515039236),(328,130870278536229392593764366),(331,139103590383803),(333,89464347894028006462652423),(337,855780147206545558),(349,19949268407121976427069444),(351,137455463686303),(365,15101141149),(368,1139520661719793694),(379,73753182904656193364926645),(390,26296719400041920709574678),(391,12819161222),(402,1612356293946572838),(410,1396149423549374502),(411,12952453172),(413,123157449801782),(416,8377635450273033844062937831333906),(418,126035017979635242799349786),(423,16510312603),(440,11053765907194176180423637565797216351290443096085),(441,864790638552752167),(442,1053948428361777309),(443,1139539361538744494),(444,1139539361270243502),(450,3300651863464286040483400125437032221991124998),(465,128655814025388),(468,138003206561927),(470,12819292332),(477,125908377215123),(483,10920940896237092413448),(487,80273342496835),(490,139102650753183),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(497,126035128835749417312296977),(502,11953940561512800755716),(503,11953940565911115702276),(506,70125667467949770584162437),(508,14295834757),(513,954875284611965060),(514,1026932878649892996),(515,1026937276696404100),(516,1026937276964839556),(527,118761685901447),(528,113263121064070),(529,117661167575174),(530,117661570228358),(532,62643763920177891890708009513445228553),(549,2695489),(555,15053020595190753755202),(557,112709740839044),(558,1139531116745236680),(559,604186074354943536044875022504),(560,113809252466820),(562,30528771538038850943746089),(563,120406322233476),(564,1013428676904665257),(565,9335115479464235212950),(573,15053034108739421585474),(574,15101264079),(577,71951727107389222547472901801123323942),(582,1612345847780614223),(593,1121531563521908952),(598,250091696365714678103039680517),(605,1013428677173125280),(618,137453651599507),(624,1932094823381630996),(627,118761551593620),(631,1139540462594072724),(639,118761685827734),(642,14430052487),(647,15101255881),(668,11264920568237080539834568670870184314086990091025869891498258886849347588),(669,2072805),(670,1139529467276443805),(683,7221141998022214130081459254108258),(702,1067476821242126496),(706,123709488234689),(709,1868003),(719,9335151505514488570013),(722,1062977070777794724),(725,1135037413527748780),(731,1031448024021803144),(747,8276109520839174853796540109430825),(752,20737630312),(754,17614157418716658088526419101206233092),(757,27716837426),(758,123705796132880),(759,99135754491495030974652433),(760,119989097627488584571437060),(761,227054990204950),(762,119687567144360528807575596),(764,3189150858733424164177580376726053472253952017),(766,1639370194458083372),(767,1639378441399271468),(777,136904768676053),(779,201218077605934),(782,108202587359051218980012073),(798,237502699683890),(801,1949907),(817,1062977069301235887),(836,1819522427433730106),(844,144294679154210597108698960016868626284550),(845,1612355194434920486),(858,16980476092),(859,4949482416688578056024804088381572),(860,118761685926086),(864,1949886),(865,9298185943824139460677),(874,1751936540138848260),(875,1121531005711491109),(876,1769950938648330244),(877,1787965337157812228),(878,886454532365473789395949920292),(879,15827531609519291531283),(880,1823994134176776196),(881,1842008532686258180),(882,229254349103172),(883,9335183033459048562853),(884,3514653),(885,3547445),(886,9187541525778134745284),(887,1751958533056086060),(888,188022327271431),(894,3318031),(895,1382790498649770401601173323471359296974061572),(896,3547409),(897,1769972931565568044),(898,126034501461787381667758092),(900,3252501),(901,864795044384989340),(902,12147580992),(904,1182075624587667325345406371240480246419611654),(907,3350811),(908,1612349146718314534),(909,139104663568468),(910,3547421),(911,3547457),(912,3514655),(913,3547423),(917,3219749),(918,119311306784854),(920,3350821),(923,3449129),(924,3481897),(925,257515709381291302889053274120),(926,3547433),(927,128452353101016640017170444),(928,1026920229165105206),(929,1783483730447679532),(930,14352044320389790793794),(931,1819512527466643500),(932,1842030525603495980),(933,14499618272979467206722),(934,14794766178158820032578),(935,14942340130748496445506),(936,15237560095721850101786),(940,229256362475570),(941,1801508028924248122),(943,2531625),(946,11363649242107861958661),(947,8412616103304641421340),(951,3547447),(952,1837536825943212090),(953,2150183034105780252818989367443460),(954,14610298719827592028177),(956,137454927143102),(957,1387199398966370324),(962,1139534415213011140),(963,3252549),(965,3285359),(966,1026875697064902684),(967,3318085),(971,125908377215157),(972,3481929),(973,2941257),(975,3318109),(976,125909182521477),(977,14610298737421724516418),(978,80273342496875),(979,756685010740740136),(980,1026900988382969956),(981,900800198816596040),(986,1612344197774909478),(987,1108016365921902769),(989,3514709),(991,1531292598487392285),(993,1139548161256030396),(995,31435281358735246472036374),(997,954843394345042004),(998,864771401797632064),(1002,1134987379439861884),(1006,963850593599782998),(1010,3514721),(1011,819735405523927094),(1014,3416421),(1015,3481957),(1018,2941225),(1020,3481959),(1029,1008886589873487968),(1030,810728206269186100),(1033,17614096554156082120668585983862038572),(1034,227057339220018),(1035,3726634162791054082070),(1036,881506399244266231986032812052),(1037,139102718173332),(1040,28253823080),(1041,1134993975636664350),(1042,24093073512),(1045,26296534901074886576562205),(1046,107598382910851808959569961),(1047,126034354072493372836585513),(1048,1134992872366907445),(1049,8449581680390435315848),(1051,3416445),(1052,66527702065188),(1053,1117012568181407864),(1057,702614320441425936),(1058,123705862897680),(1059,1135034664748851407),(1064,1071986467646464175),(1065,139103925887157),(1070,267426484283635819374929559620),(1074,1139547610291798184),(1079,139102516682909),(1080,11437373174605322534943),(1089,9335178529859219923118),(1094,16980582601),(1100,589409937122046760968407870430560546791460),(1103,1612349146516611113),(1104,1878069770868924493),(1105,123314344747336099095494722),(1106,13134550210372348321833),(1107,1544768760739938326),(1108,8634058124478226407589),(1109,247610980104290664207699984388),(1110,1535783004109611046),(1111,257522056942897136029961584681),(1112,227055460081686),(1113,1013428676904353937),(1114,462801633332184016474497205829285567700998),(1115,257522057164172478927826354196),(1120,1071984270032773325),(1127,11474329710398745780265),(1133,1139548161054711981),(1140,307042075775561167789715668996),(1144,1108005919353659542),(1145,4464580486932766040093),(1152,3969701442674456415904330652360672586038820868),(1156,119989023840511190087385094),(1163,299612925046751734498288902148),(1166,9003074085041039106244),(1167,108210298305239612163219494),(1168,70126147096801536703266948),(1169,900818887359651892),(1171,9335160492370966266014),(1173,26296424243129542303277076),(1174,67),(1175,26296534923593984560586772),(1176,7261870197505387661078772798906406),(1177,1098995421160833093),(1178,229253879201812),(1180,1116972980930379896),(1182,262470492037476332793191841836),(1188,11363649245956354228265),(1195,1531279404348022804),(1201,1540283305202147350),(1206,1387141674538803236),(1210,487301963811341286000979146616945768546308),(1214,555397317154975466006884425784626829082628),(1216,262463237560108839246212947972),(1218,188022797295689),(1219,188022998622287),(1220,3383639),(1221,2810185),(1222,3383607),(1223,16980558014),(1224,9261373529272213880982),(1225,65892360838755939798630540),(1226,1396149973036736534),(1227,11437373172956055117855),(1228,16980582636),(1229,16980476117),(1230,118761685926038),(1231,118761685926047),(1232,1540278906014588959),(1233,8053588008),(1234,1067452076055625780),(1235,134702322122872),(1236,139104798802156),(1237,12147228712),(1238,1612349146718314566),(1239,8006697641899207491636),(1240,119305065365576),(1241,136903761068104),(1242,119305065463880),(1243,977380080823631924),(1244,16980541628),(1245,123709354033333),(1246,2810197),(1247,11400380605617169367072),(1248,16710631464),(1249,106113677393950),(1250,15101264073),(1251,977373484559269928),(1252,16980082869),(1253,16980123829),(1254,1139547611433074904),(1255,1121531562716569813),(1256,8053489704),(1257,16980025517),(1258,11363487112520941248532),(1259,119303454752840),(1260,2941271),(1261,2548021),(1262,3416405),(1263,12581116359116990316576),(1264,1139538264443338948),(1265,977386677893398592),(1266,73753182891143743537709225),(1267,105557411676200),(1268,4295409704),(1269,227806659411204209047674978316),(1270,977386678698704960),(1271,139104597409980),(1272,1026943868463816800),(1273,869283249371987996),(1274,13208364209916433064009),(1275,977380083239551028),(1276,85766202261532),(1277,16980287693),(1278,972894631259349140),(1279,123709555286176),(1280,977366887489404956),(1281,1387138925356941332),(1282,136905640345652),(1283,1116974629257904180),(1284,16980418748),(1285,4295393320),(1286,14905446628855839596585),(1287,131407344517292),(1288,16040542380),(1289,139104999874748),(1290,139104999710901),(1291,139105000128573),(1292,3088693),(1293,108207125816601831556292704),(1294,9187586568371679535305),(1295,1026940575633997924),(1296,139104999612573),(1297,6198817625339981004823),(1298,1139529467276443796),(1299,3624304680),(1300,85765531172892),(1301,3416373),(1302,7181090856),(1303,11342381110),(1304,16980222140),(1305,2793781),(1306,1535756613347213332),(1307,3136252766445698842644),(1308,3136252767545411797012),(1309,119305065381960),(1310,1044961020786090148),(1311,31435797993682745161973780),(1312,16980025501),(1313,139104932921560),(1314,810736450055700532),(1315,963858837386477632),(1316,9076770979995400429718),(1317,88521222914112),(1318,88521222914078),(1319,16980082797),(1320,22885113960),(1321,1139531116677685405),(1322,15101264031),(1323,3383655),(1324,2941285),(1325,1139541563179573456),(1326,139102919475354),(1327,16980287676),(1328,123709555343519),(1329,1071984268623323333),(1330,1139538263033618601),(1331,2287643992258964013076),(1332,136903425425460),(1333,16710549556),(1334,136903425425462),(1335,11400556238304780271652),(1336,10957658747848140128288),(1337,8560262140434176311432),(1338,9187586568371679437001),(1339,10921215642752396894246),(1340,16980558062),(1341,1139545962031382628),(1342,1387141674270367780),(1343,2150183033198643116711202311913476),(1344,1396149973036482579),(1345,1396149973036736550),(1346,1139539361270186141),(1347,15101239497),(1348,3514711),(1349,2810167),(1350,89464348029142593159110694),(1351,76473634987712128990462130),(1352,1531277205324603421),(1353,107598124629397786098835497),(1354,8412616123095850721344),(1355,9335097462319832473764),(1356,1400671166997774358),(1357,16845750444),(1358,3468379729264902455318),(1359,3514697),(1360,1531279404817883209),(1361,7010605009111549714582),(1362,8412616116498780954676),(1363,8412616117598292582454),(1364,15975348768584749072392),(1365,120410617405597),(1366,851279296895164548),(1367,89464348029149190027550728),(1368,972894631594852533),(1369,1531277205324800068),(1370,3210048751039303434262),(1371,107598235323386772274356229),(1372,11437373174605322436639),(1373,139104731644094),(1374,1396146124611698710),(1375,15101255825),(1376,89464237222577360865640456),(1377,1098995421160185877),(1378,1121524414547656776),(1379,1139547610493419735),(1380,1121531563521933513),(1381,1396198901304148006),(1382,11437274089915827929119),(1383,1108004270019092630),(1384,7084252354570109820981),(1385,136905708339413),(1386,138550612820022),(1387,118761550553109),(1388,881489781753752353368714264644),(1389,36573843420999817516859428),(1390,9002984003701568995476),(1391,16980304062),(1392,15385134052158273372197),(1393,1531292598487195668),(1394,37480722140567033904218156),(1395,1108005919353659590),(1396,3468402264857574031380),(1397,2941269),(1398,13134550210374361653293),(1399,8560302678878136598664),(1400,12654934849062871531528),(1401,3394592769464282038292),(1402,32644834507279763442794516),(1403,1139548161053663293),(1404,31435797966661147531984916),(1405,102767107193235758475804692),(1406,123709555335328),(1407,123709555318944),(1408,106115690315806),(1409,421967748591707827500592728362994609733636),(1410,107599010100150316762169380),(1411,1697908742404227094),(1412,138546787041332),(1413,75564874335441879278280861),(1414,1108009217821417622),(1415,139105000005820),(1416,102767845067537494347546709),(1417,1139540463466348708),(1418,99135754491495030840434705),(1419,31435281372246045354147862),(1420,16510337196),(1421,9297978755151536250903),(1422,869299743658180662),(1423,1108014162871943327),(1424,139104597016763),(1425,13208337185018053320745),(1426,981897982156210240),(1427,11437229051169969717255),(1428,869298093987987615),(1429,7969898756287098962068),(1430,15101141185),(1431,139104597016749),(1432,14462679751585358790686),(1433,869298093987979421),(1434,37480722203628425615786028),(1435,305336925862443217762191536137209977236717198918549508),(1436,16980041887),(1437,1603340298196131876),(1438,108210298305247859372908582),(1439,1396146124343336982),(1440,11437229051170506792998),(1441,262472306053458110236139733022),(1442,188022327418902),(1443,1612345847780139015),(1444,1612345847981678639),(1445,3088741),(1446,30528587007531224846876694),(1447,13208337185019731238982),(1448,16980541501),(1449,1396220891536703526),(1450,1603340847951945796),(1451,1753257968495126248690778603419513006452332608870556942340),(1452,76473191982101192137539732),(1453,120410953269398),(1454,13134550210374026240036),(1455,1139514071965794452),(1456,51177164312283063796289460847652298758),(1457,99514124689472),(1458,107606942200102012205047885),(1459,1139529467276443844),(1460,110629920831923588075733030),(1461,10920940888539839766533),(1462,1396163716931960851),(1463,11363757329598631878676),(1465,128655813984433),(1466,138551350992993),(1467,11363433067126389547028),(1468,16980558031),(1469,9076653868811560337447),(1470,70730204196258027646017668),(1471,1107991623957209245),(1472,15089819494550180372486),(1473,981902380337037398),(1474,1116998269093740641),(1475,19949194611137382822494212),(1476,1022575348155624620311491878933),(1477,135255635271852),(1478,3726557585103036686344),(1479,126035128849273411609174061),(1480,16980082861),(1481,9335183041156771053688),(1482,1612344197237891113),(1483,1117012568382709880),(1484,118761685950647),(1485,206716307021865),(1486,1135017063770292289),(1487,1135032457134612545),(1488,103375259109585343207776264),(1489,1135007168165584950),(1490,70730573144651400432124101),(1491,2941239),(1492,135251675676831),(1493,2109531549725444853037173026586632),(1494,2150158273491089234897137515413508),(1495,1121530462063993028),(1496,136903627808925),(1497,9076770979996205957320),(1498,9297978721614351212598),(1499,1396198901773951014),(1500,1139510773430009884),(1501,10773348927599706152964),(1502,1135024760351801409),(1503,136905574121688),(1504,13208337185019731238985),(1505,96716463925156081215733777),(1506,196269000269892),(1507,574459190847246546381306921094),(1508,1396151622304153647),(1509,1396146124410241031),(1510,215511728767022),(1511,824256599485046934),(1512,131405062922374),(1513,544992735825420310),(1514,1116979029250982008),(1515,139104194322604),(1516,1098997070629601427),(1517,16980590821),(1518,99135754586077220420763656),(1519,1108009217821393055),(1520,1044961021591658672),(1521,1108004270019068087),(1522,1108004270018576531),(1523,1121515068900688019),(1524,1031448023216472260),(1525,604183655802242451499356684420),(1526,215421516141055859897210675204),(1527,3726665691837676298313),(1528,15101173920),(1529,14698561690),(1530,37480722203628425615786021),(1531,1098997070630109253),(1532,16980582590),(1533,3837377677628094578708),(1534,869294245160124456),(1535,227054990180374),(1536,15200585535083281694728),(1537,1062977070509400240),(1538,12544240884268099248148),(1539,123709488177312),(1540,1531276106215890964),(1541,107598235323379624643567657),(1542,138549807513654),(1543,89464347812967061796225029),(1544,206716306792489),(1545,1121515068766961797),(1546,1387141674270367764),(1547,981901280825409620),(1548,15101264065),(1549,15101264029),(1550,262463237744553761983627837444),(1551,15100805201),(1552,123709554942109),(1553,389327891109150983242244042177918917541894),(1554,16711950496),(1555,9224480051018453057695),(1556,1535760461839351828),(1557,3579051189256885518365),(1558,1556655),(1559,13208413747862126796807),(1560,20871848040),(1561,139102651064477),(1562,972865490509791241),(1563,15101239455),(1564,8412679160296561352741),(1565,1612420065218281542),(1566,15101264077),(1567,4464598511778850947140),(1568,3136252770294190981140),(1569,2150158272886700134584118252052486),(1570,1108005919353659527),(1571,15100805265),(1572,137455531155610),(1573,901327947572963502293220950057),(1574,17614157423670534050382761331985104902),(1575,1695934),(1576,14430150815),(1577,247607956756593339174915981316),(1578,15101239456),(1579,139102919516314),(1580,1728702),(1581,16980582638),(1582,11363577191111095369757),(1583,9335178535359999369390),(1584,120411020517574),(1585,1697904891965882375),(1586,1067452079008948356),(1587,170980367065110),(1588,139103590424733),(1589,2150165700526935801809428260470790),(1590,139105000153276),(1591,15101239489),(1592,139103590424749),(1593,3468379733113528819743),(1594,567611593208238103180267554874140695871508),(1595,139105000128717),(1596,1008926177124515936),(1597,262470492037476332790507159556),(1598,122105418783589787157012521),(1599,16980582588),(1600,2924853),(1601,139104731127967),(1602,9076770979996205891767),(1603,99135754568063921825587268),(1604,136905573990601),(1605,4501446939737518915604),(1606,15101141151),(1607,1108004270019068039),(1608,107598235323386772274618404),(1609,130881457479341629558276118),(1610,13909340484714308616214),(1611,9335097462319765594288),(1612,16979435581),(1613,11363649242107862130708),(1614,13135149190774271000612),(1615,544992735691186196),(1616,9335160515461180276925),(1617,51177306242105847302383458256748167174),(1618,15101264017),(1619,1556591),(1620,1067469673342738564),(1621,19949194611138482535448580),(1622,119687567288493311217205314),(1623,1531292599292960788),(1624,25233924137),(1625,17614096571487847391846150224063021060),(1626,17613609726801645310645872814238875652),(1627,229254349103124),(1628,1949759),(1629,15101141152),(1630,15101141137),(1631,89464348029142593159110664),(1632,4464580474287509905449),(1633,31435281358735246472036383),(1634,544969643463712809),(1635,1396149973036736553),(1636,130881457452301340566282278),(1637,15089756444154457636868),(1638,10404369016175280226331),(1639,1108020213004820630),(1640,2515281263158786803703400460992540),(1641,105181121531399714988720156),(1642,15238812103562534223890),(1643,1531279404817883213),(1644,3992255357455292585103623394407011610741751812),(1645,869275001425002550),(1646,139100368142364),(1647,7084364944013454213148),(1648,402911604426740729721984663024306829180932),(1649,16980041909),(1650,6004316231099598000573751083728900),(1651,11732629165626513375262),(1652,247610980067397176060280905734),(1653,1134999473195065384),(1654,810716106271916062),(1655,11363487112520337170452),(1656,93091014645392451370721300),(1657,69293392384426545891881739316531470377),(1658,60487095108641116949374121985440030740),(1659,626468389160148859258366304404),(1660,855784546461073558),(1661,98964368818228),(1662,2194755117699701737642242214288658370054151524716399329288),(1663,1135006070264832052),(1664,11363649248705133256724),(1665,10920940892388331790341),(1666,864790092622602292),(1667,15100797073),(1668,9334867705608158806032),(1669,1134975282260983824),(1670,10920940896236622487557),(1671,4624946520986464764019165790511158),(1672,3033010249321970167507165673436066461463396356),(1673,1814678264449886429631382569212808288647756152155861467140),(1674,123158255108150),(1675,138551418126390),(1676,465523892247269117299078411310270165565444),(1677,9334953321283770163254),(1679,1139536056761630750),(1680,9334903781686459678748),(1681,1139536613296603300),(1682,119688268305299409180672066),(1683,824256599887757462),(1684,125351036977206),(1685,7181172790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e4176835f1895 0xdc40f983e507d2 0x1fb441486eb0d92 0x34c01e8b81100a) (w 0x93c26d892d01b6 0x2f4c40e898909ea 0xdc633e881f13ba 0x14e64b48d0f1225)) (q (w 0x2dc647a831b1215 0x102c2148be91a29 0xf7c40e898909ea 0x2dc440f89dd09b6) (w 0x8c40d1804f0a72 0x16c4146828516ae 0x1a1431b874304f6 0x1cf407886d30d56))) (q (q (w 0x295c41b88290e46 0x113469586db0576 0x277426d88ab08ee 0x24b45e9803d103e) (w 0x19f440e898909ea 0x7b41758411050b 0x210406d80d3019a 0x93c496803d1702)) (q (w 0x2f4c40e898909ea 0x14e606c83710cfa 0x34ac142835b04f5 0x9b25abc6d3125a) (w 0x11dc1168b5706d6 0x1cf420888ab08f2 0x262427a803d1052 0x136c4968bd3103a)))) (q (q (q (w 0x1b4c33e881f13ba 0x8bc3ba805a84db 0x1b6c1428b5706b6 0xf449684111a56) (w 0x20744c484f517a6 0x1b4c33e88290e7a 0x6ec611428584da 0x9041578139073e)) (q (w 0x1c8c13682850486 0x1c4c37d87770576 0x113422486db0e4e 0xf441484111156) (w 0x2f4c40e898909ea 0x19f440f89dd09b6 0x21040668539125a 0x34c06d803d1702))) (q (q (w 0x262427a824f125a 0xdc433e8bd3103a 0xe94214413981b2 0x343c47741bb99f2) (w 0x292c436426d91f6 0x226416783a50376 0x1bac5e980f105da 0x1cf4116820f0466)) (q (w 0x6ee33b867d1052 0x9b40dd86a51071 0x20a439e8233009e 0x4e40f9858d01b2) (w 0x207c4ee824f09b6 0xdc436980cd01e2 0x13d401e8b811082 0x2f4c33e881d1312))))) (q (q (q (q (w 0x8ba0ddc0a3125a 0x1d0c3ba828100b6 0x25b2136c92d0db6 0x6ec5c7826d06b6) (w 0x1cf406980db0da6 0x2e0442088290dd6 0xdc4695892d007a 0x136c09c83e503e6)) (q (w 0x20744c484f5049e 0x207c4ee80a317a6 0x58c67d41398cfa 0xf0c0c2816682c7) (w 0x2eec1b282630377 0x9ea127c1a703fe 0x62c1e1836506ae 0x8cc116805b0162))) (q (q (w 0x59a058c1a7125a 0x2c41e08a0d0266 0x1044455846f08f2 0x69c3978cd5049e) (w 0x32ac15d86e1000e 0x24b40b184db0042 0x2fc36483b90272 0x1c7439e871f0146)) (q (w 0x207c4ee88290e02 0x20744c484f5007a 0x3132058cbd30cfa 0x13d401e80bf125a) (w 0x2f4c33e881d1312 0xe4c1cc874282c7 0xa1c02d82308317 0x55c3a181950122)))) (q (q (q (w 0x62c0d383c306ae 0x1ea048c92d0db6 0xf0450682b30266 0x136c55083e90122) (w 0x69c37b8cd502c6 0xaec36d86e1000e 0x24b400f81ef1956 0x1c7c05180bf0272)) (q (w 0x20a438e87230e7a 0x13d401e881f13ba 0x2f4c33e881d1312 0x16242cc407b8162) (w 0x1fb405184d902c7 0x1ec058867d103e 0xd9403b81ba849f 0x24b4119809100b6))) (q (q (w 0x1b8c2eb81a7017e 0x841f48cab0576 0x2cec12784db1542 0x13d401e80b100f6) (w 0x27743f6898914ae 0x1c7c39e87230e3a 0x20a440f881d017e 0x24b4364867d17a6)) (q (w 0x242a03dc1390146 0x246488891317d2 0x1b4a051c337048d 0x1aaa058c6e31082) (w 0x28a0ddc68506ba 0x334a03dc07b0272 0x2bc15b41398892 0x8c2127c4b1015f)))))) (q (q (q (q (q (w 0x9b411642859a22 0xa12143c92d04f6 0x6940ca4285925a 0x1c6402d828d051e) (w 0x1d0c09a827b0462 0x1d0a147c92d0db6 0xd541aec22d0422 0xb4417683c106be)) (q (w 0x137c23a88aa86e3 0x864581439f89ba 0x7b4208839f0783 0x1cf43b7837103e6) (w 0x207c4ee88290dd6 0x19f440e82d10bd6 0xce43b843718db6 0x7cc1cf44298a6a))) (q (q (w 0x17ac59b45399406 0x1b8c420881d05a2 0x207c4ee841106e2 0x1a960f9892d0cfa) (w 0x22237bc92d0161 0x18dc34285b1051a 0x86466386f70d56 0x1a9426d88ab08ee)) (q (w 0x1dbc0f981ed05d6 0xb442f58a57106e 0x104429c8371103a 0x20a4375881f13ba) (w 0x24b407b80ff0cfa 0xd6c1b582868a73 0xb442f580b10d4b 0x104429c82ed125a)))) (q (q (q (w 0x3fc07b892d06e2 0xb4441486eb0e7a 0x280a058c67d103a 0xd721b8c0db03e2) (w 0xbb41af8355141a 0x1f4127435d85a2 0x14e61458096849f 0x1bde12d833504d9)) (q (w 0x2ba37dc92d1a25 0x1d0a057c6fb0456 0xdc4058496d8506 0x2c633e88290dd6) (w 0x25a259bcc4710b5 0x94c40e4b578a76 0x8641164b718cfa 0x1b8439781ff171f))) (q (q (w 0x59a5ddc0ff01ee 0x338409d805b0362 0x57c26d88ab089a 0x1cf438f80fd103a) (w 0x207c4ee88290e3a 0x3dc36d87130cfa 0x98c369892d01fe 0x3fc371884104c2)) (q (w 0x245c5dd824301ee 0x20a439e898909ea 0x24b45e9867d103a 0x19f4414873d171e) (w 0x90e15986d28277 0x4ec121805b19c1 0x2c401288290e7a 0x19f440e898909ea))))) (q (q (q (q (w 0x24b407b86e31082 0x2dc403d8bd301fe 0x1aac30b83248277 0x8b40ff82610482) (w 0x6ec10c805b0eea 0x1124227847719c2 0x4ec2aa84db1156 0x20dc4ee88290e7a)) (q (w 0x9448b8a57103e 0x20744c484f50162 0x1b8c40886db0cfa 0x24b407b86e10e5e) (w 0x2dc403d8bd301fe 0x1d440ab83c28277 0xf040d8863905fe 0x7bc63584570da6))) (q (q (w 0x2b6c2f48b6500b6 0x86444f8589078e 0x24b4371884114ae 0xc04148874282af) (w 0x286a0ffc2d705fe 0xf0c0d181b10bda 0xbf43b8833f0672 0x3dc49680ff0dc6)) (q (w 0x90627a849308a2 0x6c43a183570785 0x8b402d82110606 0x90440a85910466) (w 0x114c36d8a5703fe 0x4ec0ab84950926 0x3fc3b787ed16e2 0x1cf40af84db01ee)))) (q (q (q (w 0x9448b88290e3e 0x20744c484f50162 0x207c4ee892d17a6 0xf0a0abc07b0cfa) (w 0x8b402d83030362 0x55c0f78365155e 0x1c7c07f80f7125a 0x9448b88290e7a)) (q (w 0x20744c484f50162 0x2dc403d8bd30cfa 0x1b8c42086d30276 0x2f4c07b892d01fe) (w 0x185c44f415780f6 0x17b20afc6e31022 0x57c2498a1b108a 0x295c07e82fd054e))) (q (q (w 0x19f440e898909ea 0x55c121813b16e2 0x24b407f86e31082 0x55e03d8bd301ee) (w 0x7fe182833f1029 0x906488832311c5 0x1b8c42081570da5 0x2f4c07b892d01fe)) (q (w 0x2e24355415780f6 0x336456d86830b26 0x1dbc20b8a570432 0x262427a88371052) (w 0x24b45e980ff103a 0x245c2aa84db1142 0x90e33e881f13ba 0x90c20b8b4902bd))))))) (q (q (q (q (q (q (w 0x9452b813b02ae 0x20744c484f50162 0x2f4c07f80f70cfa 0x239a09dc92d00f6) (w 0xcf40b3415796c6 0x1dd416b8335060a 0x338410c805b0156 0x1b6c26c88ab08f2)) (q (w 0x343409d4243925a 0x262427a80b1004a 0x2f4c414881d0e7a 0x244a03dc07b0cfa) (w 0x25fa058c91b0a76 0x21f448a897318d2 0x22ac6748c0e8277 0xb542f58d1884c7))) (q (q (w 0x33e2148c9890006 0x30448a88ff074a 0x8bc16782d3041e 0x7c41b88b7705e2) (w 0xa444558ce904c6 0x3c449684d90d9a 0xf441486eb0e7a 0x19f440e898909ea)) (q (w 0x15242a08b7117a6 0xbfe4c388a28523 0x137c5c086cd0276 0x2774548892d0522) (w 0x262427a803d103e 0x4ee5e9867d103a 0x21ca148cd231215 0xc066918b0f0706)))) (q (q (q (w 0x2c6a192cd290522 0xc9419acb750636 0x7ac17488150d02 0x16c11882330b5a) (w 0x24b415d817f035a 0x2a44414873d103a 0xf433e881f13ba 0xce636680db017e)) (q (w 0x21ec44b8cf71225 0x1a2c180433d80aa 0x1b02148c33d0522 0x17442d284410c42) (w 0x7ac148894d12f2 0x331c027822d071e 0xce407e83c70432 0x2a44414873d0ede))) (q (q (w 0x1b341ef80cd0816 0x22ac23785770346 0x262427a803d01b6 0x137405f8b71103a) (w 0x277426d892d17a6 0x19f441387e5103e 0x2c3a180c07b0276 0xbb41678d271a42)) (q (w 0xa0415b825704b6 0xc940f5822f041e 0x16c19a8d290d16 0x3c415d817f035a) (w 0x2a4441486eb0e7a 0x1d5c33e881f13ba 0x96e366892d0db6 0x169c31f8641184d))))) (q (q (q (q (w 0x25e41e685d106fe 0x2dd458d894d1102 0x8bc2c381eb0522 0xe8405585b10666) (w 0x247c0db838f0c2e 0xbf407e8219198e 0x68c18082a504b6 0x112423785770d9a)) (q (w 0x22ac40887770e4e 0x36c5c083df0db6 0x137426d80cd017e 0x1cf43b7892d0276) (w 0x209c3f28a571052 0xf440f89dd1522 0x19f440e898909ea 0x15403d8b7117a6))) (q (q (w 0x1ea055c07b0d8e 0xc8c1b9413b8d9a 0x1cf400f822f19f6 0x245c00c867d1052) (w 0x152c09d80ab004a 0x15da09dc07b0a9a 0xaec45581a908de 0x8405f892d0822)) (q (w 0x285405841b7807a 0xc8c476425b99f6 0x15dc0d9805a8503 0x24b4455846f19c2) (w 0xf448b81b716e2 0x1f9426d84f50042 0x2fc39e89dd1312 0x20a440f881d104e)))) (q (q (q (w 0x9403d867d17a6 0x33d2055c13b0156 0xfac16a86e3100a 0xbc42a4854b0277) (w 0x7cc49684dd09be 0x1364679882c836f 0x24b45c088050a92 0x13d45e9803d036e)) (q (w 0x1bac4ee881d1312 0x19f440f87ed1052 0xade2eb82328523 0x23bc33b83ad1131) (w 0x18fc1d186be8603 0x1a2c6938d210d62 0xb3c693890500aa 0x9a410782ed0602))) (q (q (w 0x312c54685f704ae 0x6b42bb80ad1072 0x3c415d82b700b6 0x20140f986eb0e7a) (w 0x1b72056c92d007a 0x1f9452b80ad05a2 0x24b45c08a91104e 0x6dc06d80d30d9a)) (q (w 0x262427a8bd3007a 0x20a439e86eb103a 0xfa455081f30fda 0x277403d829109b6) (w 0x1b1c055867d103e 0x162455b40ad80f6 0x2ac03d854d122e 0x207c3f680ad004a)))))) (q (q (q (q (q (w 0x2bb40b341b78cfa 0x2054343828f00ee 0x16242eb8341026a 0x15dc24484570966) (w 0x295c15d8cd50352 0x1b8c3d880070dc2 0x246a09ac92d007a 0xa3e02a88d716b2)) (q (w 0xc8c44383ab0d81 0xc140f582cf051e 0x18541468adb04fe 0x175c44f821902be) (w 0x33409a80fd130e 0x1c74391873d0ede 0x1f9452b87ed1052 0x1ec3668aa1104e))) (q (q (w 0xfac371891707d2 0x207c4ee81b709b6 0x262427a803d0156 0x2fc496867d103a) (w 0x1b1c056802517a6 0x33bc2ac402580f6 0x1d3437187d303e2 0x159407a80fb08ae)) (q (w 0x1ee29d89731a3e 0x21844a684a70bdd 0x2ae6238cbb0b02 0x20c4430818f1785) (w 0x74c0ee81c91046 0x1ec4b880ab0346 0x283203dc92d09e6 0x69c1e180ad85a6)))) (q (q (q (w 0x15641c7836118ba 0x1d3433b87d3131e 0x25cc68f88fd0e9e 0x10444a641358a76) (w 0x25c44bc8be902bf 0x13e42058491026a 0x1bac38f892d00f6 0x2a7c40e89891052)) (q (w 0x137423a8c09104e 0x207c4ee84df07be 0x14ec68f407b8cfa 0x33e40238220836f) (w 0x1afc36086550c36 0x17bc43040478cee 0x25fc01880990e22 0x14bc61a428f913a))) (q (q (w 0x3941f68427085e 0x4f414787d5002e 0x6f43c3819f0342 0x227444087a30766) (w 0x13cc0db897f120a 0x24b427884d701e2 0x157c2b0856908ea 0x2b417840178ad6)) (q (w 0xc00081f104c6 0x25fc3a7841114fe 0x2a4400b84f9036e 0x19ec03d85610abe) (w 0x20a4375873d125a 0x209c54f881d1312 0x137c26e84751812 0x5e33e881f13ba))))) (q (q (q (q (w 0x28241a9877b1625 0x16459b407b8c02 0x1e3443d843103a6 0x4d4238853b12d2) (w 0x14cc0db85610aca 0x2b606c892d09b2 0x186c3108a850d69 0x19dc0e98a790b02)) (q (w 0x1544b488fd10f6 0xf842098698826b 0x29e41a38a0e84c7 0x168413a864b1632) (w 0x180433285d11a46 0xa3e02a868b161e 0x16a431885871875 0x10bc15281eb094e))) (q (q (w 0xec0198231045e 0x199449684f30576 0x14ec09a42918c02 0x2d1215bc0d9026b) (w 0xf7c14782e10522 0x136c15b85611a3e 0x36c52b8989015a 0x3ec5c040ad81a6)) (q (w 0xf84131845709f2 0x15942b1829181a6 0xecc02381a0856f 0x129c58a40478216) (w 0xadc623858110c2 0x32ec4a68047113a 0x364440897f03a6 0x42c36689708217)))) (q (q (q (w 0x1c7c49680ad120a 0x277441486eb0e7a 0x2a7c40e8989103e 0x9400b867d104e) (w 0x157c3cf8138802f 0x17fc59a83611006 0x30244ea82f516ba 0x2b60f984dd1032)) (q (w 0xc0647d8b391129 0xb6c192c1c910c5 0xcd617083011976 0x13e414dc0370535) (w 0x158c22b8b8101f6 0xfa419a83398aca 0x3640f9892d07ca 0x1fb40f98b3b0472))) (q (q (w 0xcfe61786da867b 0x8e41a0c3e9195a 0x7cc59d881d14ae 0xcf433e881f0fda) (w 0x20a439e881f125a 0x36c33e881d1312 0xcc117423981a6 0x207452b8340867b)) (q (w 0x19f440f87ed1676 0xd7c59a434192e2 0x136c416882f16ba 0x25c42af855b0682) (w 0x262411c89050216 0x7cc4138a9f103a 0x1fb405680d301b6 0x20a4375881f13ba)))))))) (q (q (q (q (q (q (q (w 0x2b649680250cfa 0xa6c27c803b0679 0x5e05680168537 0x2aa056c07b1a51) (w 0x25c40ef8cbb02be 0x2b61ef80ad1236 0x241444e81c7008d 0x2b42b081b71236)) (q (w 0x42c4b840ad89be 0x3644968135120a 0x22740e88046867b 0x6dc48d89051102) (w 0x2b406c833d0ac2 0x2d7409d40ad9312 0x7cc26e84df05e2 0x11c2b0889c8277))) (q (q (w 0x220408581d112e2 0x36411c891b120a 0x26240f9829b0276 0x209c54f8017015a) (w 0x1fb4012881d0e7a 0x20a4375881f13ba 0x263a00bc92d0cfa 0xbd2023c677074a)) (q (w 0x1b8a056c1ed06d2 0xfac23d810b85aa 0x137426f881905e2 0xaec27c413b83e6) (w 0xb5424882398aca 0x137c178813b07d6 0xa1a09dc1f3125a 0x3dc36a433d85a6)))) (q (q (q (w 0x156437f87cf09f2 0x3dc36f434188ea 0x84424b85b486af 0x1b8c044841108ae) (w 0xd640ad8357073e 0xdc452b876f104e 0x3024631881d0bd6 0x137c23a82d105de)) (q (w 0x7b440f89dd09ba 0x19f441486eb1406 0x104407b84f88113 0x157c6568a7f0db6) (w 0x302423a80890682 0x207c4ee84dd09be 0x20a437583711312 0xb44631881d0bd6))) (q (q (w 0x86418440898cfa 0xd9616880fd0683 0x331c2da828d0c2d 0x25f420883738432) (w 0x17ac52b8451089a 0x16d21d0c81105a2 0x124424b821914ae 0xe843ef85670783)) (q (w 0x1dbc49683651702 0x22440e881f13ba 0x20a43758371004a 0x5c33e82d118c6) (w 0x13cc1a04453925a 0x2044229855f06e6 0x9449680891702 0x20744148a570ede))))) (q (q (q (q (w 0x5c33e82d118c6 0x1bec115824e8113 0x1bd4258826700fa 0x8ae49686d50ea6) (w 0x93e3458c6d0d7d 0x7cc10880970455 0xf941f486d90df2 0x24b436a87250372)) (q (w 0x7cc37b8a8c812f 0x8ac3d880968457 0x25e16885eb07ca 0x1264133807d015d) (w 0x8ac10880970916 0xf941f483650372 0x3640f982d10bd6 0x1d4c39286f51702))) (q (q (w 0x1f649680d30daa 0x25e5ae85330ab1 0x7cc04b807d09b5 0x24b45c087d701b2) (w 0x32b44518cd680fb 0x1b6c1ae807d0abe 0xbb40698b810dc2 0x318c04481f31406)) (q (w 0x5c16883710bd6 0x1dbc40e8025125a 0x20a438086eb0e7a 0x19f440f87ed13ba) (w 0x1a6411c8456802f 0xb5445586e31a56 0x3d42b3407d925a 0x115c3a586e30fb2)))) (q (q (q (w 0x16d4114842e8113 0x207452b879107da 0x16d204bc827153e 0x125c04b8749042a) (w 0x1dcc27c80890916 0xbc417781ed06b6 0x152c52b807d0bd6 0x302426e85510d92)) (q (w 0x20744c489dd09be 0x19f441486eb103e 0xaa425a407d925a 0x1eb4109842f0462) (w 0x1d2c49e841300a6 0xc6c48840af94fe 0x210c52585ed11f6 0x8c41f687870eea))) (q (q (w 0x13e4019803b085e 0x2bc248848b0aca 0x7b449682d31a56 0xec2da41b98536) (w 0x2bc109c4f9092e 0x17ac177835b0ee6 0x1f414d81ed0372 0x1efc4138a9f14ae)) (q (w 0x13742a886c90a96 0x26244ee84df1812 0x1cf4375881f103a 0x1f6496867d1052) (w 0xdac69580c119f9 0xbc417a863b05a6 0x1b2403e81f1003a 0x137426f8c090aa2)))))) (q (q (q (q (q (w 0x20a4375873d125a 0x207c4ee881d14ae 0xaec5a2407d8cfa 0x11dc19c88ab015f) (w 0x18e426c86ab0bce 0x36c174829b05ce 0x258a060c92d01a6 0x1b6c19c8d250576)) (q (w 0x24b406980db0536 0x1b2469541b98aa2 0xba406084db0372 0x262441b88290e7a) (w 0x19f440f89dd103a 0xadc05740c180fa 0x34c06d8989125a 0x18142d440af8bd6))) (q (q (w 0xe9458e863f0c96 0x16c430a86c10d76 0x24b4205809104f6 0x8a65258cba842b) (w 0x8ae43689111216 0x1afa11cc92d04f5 0x32ea133c677074a 0x99c47d88f503aa)) (q (w 0x8ac11c82850eea 0x85427c8181031a 0x1aac34086370d0a 0x1b6c0f581ed05d6) (w 0xbb20c0cd29125a 0x1b1c2b381810d4a 0x1134237847708f2 0x1b2405783ed0892)))) (q (q (q (w 0x24b45c087910fbe 0x20a438086eb0e7a 0x1efc52b8989106e 0x34c06d881f13ba) (w 0x19f440e80c10bd6 0x2be03e84d907be 0x191c35f8b010225 0x17dc2d4863f0c82)) (q (w 0x14dc40a86ab0b0e 0xadc59841138ac6 0x60606d8a7f0e96 0x6040c6c4910425) (w 0x26242f58a57125a 0x23ec11488f48303 0x1a04115826710d6 0x6041f084770d56))) (q (q (w 0x1efc41b8d290226 0x7ac1ef881f13ba 0x262414d82eb0d92 0x136405788290e7a) (w 0x1f433e881d0182 0x5c3638025002e 0x159408084f8815f 0x1c22b870f0922)) (q (w 0x34c06d892d1702 0x104c029842c8203 0x3ec20c84f88227 0x1f642b389890303) (w 0x20742f5892d0e96 0x1544299854b0cfa 0x14cc2a88101031a 0x3042f580af09b6))))) (q (q (q (q (w 0x295c4c4802500fa 0x207c4ee8017103a 0x17ec19e407d8cfa 0x14dc2c48839102a) (w 0x34c0dc81011542 0x2cec14d813b01b6 0x9403e81f31142 0x277441486eb0e7a)) (q (w 0x20744c4881f0fda 0x25a03ec0170cfa 0x3dc24584970dc6 0x15443b984f90112) (w 0x137c5018c090a96 0x207c4ee898909ba 0x17ac41486eb06e2 0x19f41688c63103a))) (q (q (w 0x25e10c85b48113 0x30624880af892e 0xdc44ee876f0741 0x2245c088290dd6) (w 0x207c40e82d118c6 0x1b1c2b3413b8cfa 0xd9409d80c10fbe 0x9449680891702)) (q (w 0x20a400b8a570ede 0x19f41688c63103a 0xa0c541408980fa 0x1b843a38211151a) (w 0xbb4069835b06d6 0x318c04481f31406 0x1f416883710bd6 0x1dbc39e86eb002e)))) (q (q (q (w 0x24b433e8829103a 0x244418b88e2802f 0x3d436f407d91f6 0x1c2c37340898262) (w 0x199435a86af1626 0x4ee02a88e5134a 0x33941f6878f0e5d 0x13e4019803b085e)) (q (w 0xce00084910916 0x14c672803b09f1 0x1d3c53f872f0826 0x31aa000c0010066) (w 0xce66880d10302 0x158c2b2800118f5 0x15442988fe8077 0x2c2429d87408303))) (q (q (w 0x3234439418d99f6 0x19442d041b990c6 0x84e0688c6a83ab 0x63210ac32304ed) (w 0xb64044418d802e 0x2ae2044ca9f0076 0x20a43b782298432 0xc1c242398cfa)) (q (w 0x55c0008cd10112 0x3f42b284f90472 0x20744c488290e7a 0x11d46048827153e) (w 0x207c4ee84dd09be 0x14ec4b940038cfa 0x2a02044c0c11686 0x295c044426781ee))))))) (q (q (q (q (q (q (w 0x741174089903a 0x9de5b686e30046 0x137c23a8c090111 0x19f440f89dd09ba) (w 0x2aa044c92d0006 0x209c54f8b430922 0x25c444e81c912fe 0x11d400180890157)) (q (w 0x24b426e84df1812 0xe33e881f13ba 0x21a446e80d104c5 0x1acc60c83830a52) (w 0xe0c434408991ce 0x136c01986b30aa6 0x235c332868b0112 0x24b447188e711ca))) (q (q (w 0x15942088a7e8113 0x262407e84f90ac6 0xc8c04842838042 0x102c496828307c2) (w 0x262407e84f90112 0x19f440f89dd103a 0xc2b285630472 0x154c66f409187be)) (q (w 0x24426d80331396 0x24b411c80890e1a 0x1594001881f13ba 0x262407e84f90ac6) (w 0x246a019c67d103a 0x23b411480898646 0x19f4414876f0066 0x24601b8ce48067)))) (q (q (q (w 0x24427c4239842e 0x1cac36c80ff042e 0xa0e307820a8123 0x19ec17e83b90661) (w 0x86413b42a9831a 0x25f439882390577 0x207211cc44d08aa 0x8e433e82e78be6)) (q (w 0x1cf43b7892d09e6 0x19f440f89dd1052 0x2d4c36043398042 0x25c2d986150c76) (w 0x20a43b7833d8432 0x19f41a0c81d14ae 0x5c012833906bb 0xd9610c8b6c8673))) (q (q (w 0xce42b387d90122 0x1dbc00b8025125a 0x20744c488290e7a 0x295c06080210cfa) (w 0xcc001867d103a 0x3060128017031a 0xc2c31d839516d1 0x1f6c3c582190612)) (q (w 0x1dbc24884f30ace 0x19f440e8a571052 0xacc68443398a66 0x1f6404880d71a06) (w 0x14cc414873d0ace 0x136c19c84f9017e 0x24b4019881f13ba 0xc33e881d1312))))) (q (q (q (q (w 0x30426d8339015e 0x207452b881f13ba 0x5c0c680330cfa 0x2532001c2a9004a) (w 0x11c46858cbb162a 0x30426d85330156 0xc4b8889d0392 0x2a7c40f89dd125a)) (q (w 0x634019867d104e 0xe8a001c025002e 0x15412a403380aa 0x2be02a846a8157) (w 0xdd2060c0551509 0x154139425580aa 0xaa602a837684e7 0x2c7a19cc05506f1))) (q (q (w 0x154006437380aa 0x4602a8010801b 0x542009c0550025 0x1543db415180aa) (w 0xdde02a888286eb 0x2e921bcc0551715 0x1545b943a180aa 0xe9602a8b7c8747)) (q (w 0x5d2229c05518bd 0x154454417580aa 0x2d602a80b488ab 0x96a02ac0551941) (w 0x5c34a80030d16 0xb5c40a425b844a 0x11c638688e688d7 0xc120ffc2d703fd)))) (q (q (q (w 0x16cc30b863b051a 0xa12146c219012e 0x13cc121830b0a72 0x11e402d81b3051a) (w 0x1c7422b846f07c2 0x156c2af85610e02 0x20445c3802504b6 0x339404886f904ee)) (q (w 0x295c37886d50e52 0x1dbc5b6881d1312 0x8410c8017125a 0x63433e88290e7a) (w 0x25a0d9c2250d2a 0x6cc22785e9070a 0x24b410c8b6d0de2 0x2624414873d0ede))) (q (q (w 0x63433e881d14ae 0x3720d9c2250d2a 0x1c1c10c8b6d16d6 0x15342a481570e8a) (w 0x24b400b81b309b6 0x2774414873d0ede 0x1a540c6867d103e 0x9412d855b0abe)) (q (w 0xaec45141b3844a 0x137c2a481570002 0x24b400b81b309ba 0x2774414873d0ede) (w 0x2a7c40e8989103e 0x1a540c6867d104e 0x9412d855b0abe 0x55e12d86cd044a)))))) (q (q (q (q (q (w 0x1b1c044c08911d9 0x6361128157002e 0x8b20d9c68508d5 0x28a12dc1eb054a) (w 0xa32051c225002e 0x159a1c2c097092e 0xe1424884110472 0x24440387d9031a)) (q (w 0x2e1c2aa84db004a 0x5c496873d16d6 0x262452b86f1044a 0x1dbc10c8b6d103a) (w 0x207c4ee80a31052 0x90c14240918cfa 0x11bc23c81830322 0x3f401d830b168a))) (q (q (w 0x2a7c380871d004a 0x1cf45b58b87104e 0x1bc41128017125a 0x8645b6881d1312) (w 0x24433e88290ede 0x2dac5c3855509b6 0x28c10c8b6d0de2 0x1dbc112892d002e)) (q (w 0x207c4ee88290e7a 0x11c433e881d1312 0x5c0448225002e 0x91a044c157044a) (w 0x2d0a048c225002e 0x154460489150782 0x207c4ee84dd0a96 0x24b40ab891b0112)))) (q (q (q (w 0x19f440e8225004a 0xaec22b41838122 0x43b781830aca 0x55c48d84dd0aa2) (w 0x209c54f84df122a 0x22440f89dd1812 0x20a439e881d1312 0x9400b80910cfa)) (q (w 0x238a000c225125a 0x5c19b40918676 0x99a0c1c001044a 0x62616c83570312) (w 0x20320c6c3230001 0x50409e8191801a 0x7340cf84c10132 0x13e402c80f11096))) (q (q (w 0x121c2488ba10756 0x944968b43110e 0x209c54f881d1312 0x5c47388e30cfa) (w 0x62401d4099844a 0x14a446e83e70132 0x291443485810afe 0x15440c688e311ce)) (q (w 0x137426f8c0915c6 0x1cf44ee8989153e 0x207c40e88270ede 0x1b1c0c1867d1052) (w 0x894012892d002e 0x5c14080010112 0x60008157044a 0x201dc3950e8d))))) (q (q (q (q (w 0x2dd400140898d92 0x41dc82250112 0xcfc3d1400182ae 0x136c10a82448007) (w 0x1f433e881f13ba 0x5c000858d0d8e 0xc8c122407d844a 0x1a8c5aa40898456)) (q (w 0x19f440f87ed09b2 0x90204cc00100fa 0x137c1f280898112 0x19f440f89dd0132) (w 0x163403e854b0aaa 0x1b240008225002e 0x20a43b7836480fb 0x266000807d1736))) (q (q (w 0xc2c0f7896d0461 0x85c14d803705ae 0x3745c3870918c6 0xfac5f684f90132) (w 0x24b400b84dd09b6 0x20a439e876f044a 0x20744c4881f13ba 0x55e000807d1736)) (q (w 0x5c2c6854b0111 0x41f28157044a 0x55c3f68b048113 0x45cd881f0112) (w 0x13e408c87068307 0x60c00f8bed01ba 0x14cc04c808909be 0x24b400b802502ae)))) (q (q (q (w 0x207c45089dd044a 0x1f45cd881d1312 0x84456d40898002 0x6cc04cc26d0e86) (w 0x1cf440e858f0bf6 0x24b436d8b9b1052 0x20a439e809881bb 0x26649686db1736)) (q (w 0x26431b836f0d55 0xa6c06e81bb0b2e 0x20dc3f688290e7a 0x2e6c40e8989103e) (w 0xc2c14582848133 0xa3206ec211167e 0x58425880dd09e6 0x1e8c29b86ab02ba))) (q (q (w 0x20a4380873d0ede 0x1ebc41b859314ae 0x944508cad1012 0x6cc49686db0e86) (w 0x2640f7881d0b22 0x136c57180d101ae 0x2e6c40f89dd1542 0x411280890aaa)) (q (w 0x207452b8b9500fa 0x376000807d1736 0x2cfc00185630491 0x124401b86ab0462) (w 0x85c27c830b0c72 0x164c06e80ff18c6 0x34406b809903de 0x15545718aa109b6))))))))) (q (q (q (q (q (q (q (q (w 0x89449680250112 0x2774414873d0ede 0x262440f88a1106e 0x1f45cd881d14ae) (w 0x89400b84710002 0x339c498407d8d92 0x162444f821903fe 0x20a43b7881d14ae)) (q (w 0x158c3d140899736 0x24b43bb80890aca 0xd9452b833f07d2 0x277426d892d07d6) (w 0x20a43b7881d103e 0x9405180011736 0x84c26f4089844a 0x2d9455b8cd88133))) (q (q (w 0x24b42c48b95185e 0x1fb44ee88290ede 0x2e6c40e8a57103e 0x22429980a30002) (w 0x2263668225004a 0x89403e80171611 0x3400987e68147 0x46629489c481bb)) (q (w 0xcfa048c09105c2 0x207452b8bb901a2 0x15943d183eb09ba 0x207c4ee84db07d2) (w 0x942b180010cfa 0x24418c8225125a 0x27745508089002e 0x4112867d103e)))) (q (q (q (w 0x34400140918146 0x13142c181d310d2 0x23742b285630a52 0x5c04888e319da) (w 0x295c03e8025125a 0x2a8426e8089103a 0x277426d83e907d6 0x4112867d103e)) (q (w 0x24667188fa8007 0x16242ca8119154d 0x163434586af0bee 0x28c04883190cd2) (w 0x19f440f87ed0002 0x16245b240918112 0x3463f689dd0147 0x2a94089821315f5))) (q (q (w 0x344668811911ba 0x2444718ced0aca 0x42c6892d002e 0x2a7c40f89dd00fa) (w 0x14cc044867d104e 0xe11280250006 0x24c2044c0130fa9 0x227c10c86151972)) (q (w 0x295c414876f004a 0x19f40008003103a 0x227c0c04003844a 0x433e881d14ae) (w 0x89400b88e70bd2 0x603e800312fe 0x310a001c8251359 0xb44631401798c6))))) (q (q (q (q (w 0x207c4508016804b 0xcac469401785a2 0x230a03ec0010d8e 0x277455080919976) (w 0xcac33e88c9103e 0x1f603e89c30002 0x55e248848b0855 0x2a820aec0011355)) (q (w 0x235c06c822b14a2 0x1f45ba8c9f02ba 0x5860128b8080fb 0x2e0418d80251175) (w 0x277445084dd08ae 0x234c45c867d103e 0x2d120c0c92d0002 0xcac0c04183937a))) (q (q (w 0x1f42b1856502ba 0x1c42ef8aee8303 0x27a400b867c8313 0x235c64f8001125a) (w 0x158c0c0891b02ba 0x64200bc07d0aca 0x168203ec0130022 0x95459486230c4e)) (q (w 0x1b0431f864b0c36 0x23220c0c3ab16fe 0x22142b082b70122 0x7441ef892d0302) (w 0x57445c80d910ce 0x27744c484dd09b6 0x232c33e881f103a 0xcac00b80918002)))) (q (q (q (w 0x174c1018a3c82bb 0x14dc5e08b42831b 0x99435541918c6e 0xd420d9c2ed1946) (w 0xdcc09f83af0c9e 0x1d0c13f80ab1536 0x6cc1a9835b06d6 0xadc1f0888b0322)) (q (w 0x94436822b0db6 0x27a406c80d305a2 0xf7c010818d1416 0x20dc4c48a5709b6) (w 0x207c40e86eb13ba 0x445e89071052 0x5c5ba89131236 0xeb458c401782ba))) (q (q (w 0x5c33e415d8cee 0x11242268566802f 0x5e00b8c9e8323 0x106422b8b811415) (w 0x185426d89ad07d2 0x207436089dd14ae 0x221433e83ab103e 0x157c2b0892d0002)) (q (w 0x6ce64f832b0ab6 0x6ee00680130f4d 0x27745508b2d1185 0x4464867d103e) (w 0x27ca0d9c1b30656 0xcac04841cd838e 0xafc1b940918366 0x7fe1da8c2c8367)))))) (q (q (q (q (q (w 0x16242cb42158672 0x244c147890a8457 0xf7c22b83e907c2 0x277426e84db1702) (w 0x27a433e881f004a 0x42af855b1416 0x8e60488907002e 0x90632782df124d)) (q (w 0x1ad431f862114f1 0x90e2c0868b0d66 0x18fc59284810d5d 0x31644c7809f1556) (w 0xb9a122c68b076a 0x222c477867d01fa 0x90c4f680c1048a 0x21b452585810afe))) (q (q (w 0x207c4ee84dd01b2 0x2444505831d0cfa 0x5c04888bd0472 0x284436240178002) (w 0x5a048c65505be 0x332c27c42398d9a 0xe5c07e8ab904ce 0x222122cb4308ae)) (q (w 0x234a044c00d0022 0x5c00086c9064e 0x9962948b2a848f 0x5dc0cf83af0719) (w 0x13e404480f10282 0xee41228699090e 0x23b41688871113a 0xed41d780aa8503)))) (q (q (q (w 0x1864145c6c1050b 0x63414085310112 0x2fc465d86c3129a 0x21c40e9889d0322) (w 0x9416888810fbe 0x25c406c80d302c2 0x1b24469890511da 0x136c06683df0042)) (q (w 0x1dbc4ee898909ba 0x19f4414881f103a 0x5c0008005048e 0x1b2400b42478472) (w 0xa3629484688503 0xbf41408c0d11a5 0xce2123c001048e 0x18042d242818c36))) (q (q (w 0x104c27c42b78ba6 0x15942b182448577 0xb8608c88c285bf 0xc9c11c80011192) (w 0x14a40c442e787ca 0xb9c52884da8313 0xcde0008a2685cf 0xed4151433b85ca)) (q (w 0x2d141da8a228547 0xce4461861b0d82 0x232c3458b0f051e 0x262426d83df064e) (w 0x19f440f881d13ba 0x91c00082e70676 0x15fc2948d1a851f 0x36443581d305cf))))) (q (q (q (q (w 0x137426d88d511f6 0xa3c33e881f13ba 0x2a9219dc239048e 0x26b219fc8e305b6) (w 0x1d621b2c491092e 0xd945a185370b12 0x64440e8a5710e2 0x137400281610fbe)) (q (w 0xb44438881f13ba 0x19f4414876f0676 0x2d121b2c239002e 0x90c06082a301e2) (w 0xd944b4889707da 0x1f7c4388191149a 0xcfc0b082d10f22 0x2624414876f000a))) (q (q (w 0x137426d8021103a 0xa3c33e881f13ba 0xcec11c8247002e 0xb7c52a88868323) (w 0x2a94472852907d2 0x2a840dc433f91c6 0x364438887b10f2 0x140c8833f05a2)) (q (w 0x20744c488290ede 0x277426e84db0042 0x5c147867d103e 0xaea0c8c33b0472) (w 0xc9443c41b981fe 0x14ec0c84239949a 0x30435a4191848e 0xeb40608b90864b)))) (q (q (q (w 0x136c57589f48677 0xcfe2c68aa511ba 0xb0419f85df1805 0x238c67d83ad0c12) (w 0x185434a80011172 0xd960e98a28867f 0xcee1d8833b10f1 0x6de19a8aa1036d)) (q (w 0xfa44d684190201 0x3640db8563026a 0x262452b84dd09b6 0x19f440f881d13ba) (w 0x29e44c78615067e 0x644366867705fa 0x5e00b8247051e 0x27220c8c0c10485))) (q (q (w 0x15b400b41b7842a 0x91e0008a0a8487 0x6dc442428f8d92 0x419ac32711a6) (w 0x2ff445e433f851e 0xe16364891086df 0x137c29d83eb1195 0x154c01f82df0426)) (q (w 0x26244338ab909f2 0x2074510876f13ba 0x19f43458829103e 0x5c00088d306de) (w 0xcdc19380fd0aca 0x90c002833f051e 0xcfe364888a85bf 0x235a16fc31905bd))))))) (q (q (q (q (q (q (w 0x90c471436f8d92 0x102c14643c185be 0x20744c484f91246 0x72444380fd0cfa) (w 0x235a1f6c0011172 0xa8c44344498656 0x248c5a289a101e2 0xf9c26f444d91ba)) (q (w 0x6e429982450426 0xf9409d42458aa6 0x21a4122815707be 0x20a43b783b911b2) (w 0x209c54f881f13ba 0x112433e881d1312 0x237400088b90ad2 0x23b41f6857f0a52))) (q (q (w 0xb7c1e08017051e 0x20744c4844d0322 0xfb42bf85290cfa 0xb7c14788ed0782) (w 0x418e88b88277 0x4ee16f813b11aa 0x1a2c35f83b10321 0x2322147c677048b)) (q (w 0x5c2a580010656 0xb7e00b854b070a 0xf0615c82c10155 0xd5a1f6c5df047e) (w 0x8c36d8267199a 0xb440b082f109be 0x1bac3b78827004a 0x1c5c40f89dd1052)))) (q (q (q (w 0x7340de888a8893 0x27740518134839b 0x334433e881f0fda 0x159449680170a66) (w 0x90c16f89710602 0xb4c5a4893c8147 0xe3c62e8d010786 0x1c7c3758a5712d2)) (q (w 0x20a440e853b131e 0x24441b081a70cfa 0x28c06c8553008e 0x23ec33b83010aca) (w 0x24b409d80170a66 0x11e16f824312e2 0x11d43ef8b8109bd 0x28e2998b430ace))) (q (q (w 0x4e43eb84490fa1 0x277401285330146 0xcac4884135903e 0x24b409a88710603) (w 0x1126414876f05a2 0x1bac2248c5d0601 0x11c33e82d11052 0x416f82431192)) (q (w 0x7f2023c13b002e 0x74c43642438e52 0x44f442df83be 0x113600083648893) (w 0x28a227c6c90891 0x55c218842b006e 0x209c54f881f13ba 0x11ae68d890488d3))))) (q (q (q (q (w 0x23d423584110855 0x15fc2c08529094e 0x19f44138a9f089e 0xaea235c047089a) (w 0xf9c08542bb81f6 0xaec08084df05de 0x406496856508ae 0xc7433b824511a5)) (q (w 0x1134000846b089e 0x27d443d410b808e 0xec450084530cca 0x29e44c7857f0c2a) (w 0x19dc36488810d16 0x295c226810b10d6 0x15a4224867d103a 0x44f3410b808e))) (q (q (w 0xb82122c04703be 0xd8400088850202 0x207c4ee88290dd6 0xb8633e881d1312) (w 0x15a45a18491169d 0xc74426444d925a 0x24f41cc83c30556 0x15940808a7f1a02)) (q (w 0xb4c01182e1089a 0x295c62e82f50c76 0x1c7c37589dd1312 0x19f4414881f103a) (w 0x774122836111e6 0x11c29981a30392 0x154c09d80d9125a 0x2212080c0170216)))) (q (q (q (w 0x91646988bb1672 0x234c45d8b3905c1 0xb9c48242e18002 0x112447982e1063a) (w 0x42c2aa85530202 0x11c09d80170a66 0xf940c088ca8203 0x42e442846907be)) (q (w 0x42c0c0c0fd1689 0x160429484a71186 0x443388bd0afe 0x19f440e89890ad2) (w 0x40417e800505be 0x42e02380170276 0x90a170c32b1215 0x2d8450186d506d6))) (q (q (w 0x11a426c83e507ce 0x122c33e88290dd6 0x14cc17e80051686 0x3dc65d82e10aa2) (w 0x45a1849109f2 0x262401285690a66 0xb7c2a8867d103a 0x4ec08082fd000a)) (q (w 0x42e0858047002e 0x115c353816105dd 0x1416885330aca 0x19f441486eb05fa) (w 0x1b2408542438aa2 0x4ec08080170486 0x1dc42d688148217 0xe6c23a84df02c2)))))) (q (q (q (q (q (w 0x265c668830909f2 0x42c09a856501fa 0x11c2b480170a66 0x1dbc17e800505a2) (w 0x262440f89dd1052 0x4ec080867d103a 0x20542c881fc808f 0x1b8c36a87710e52)) (q (w 0xd640ad836906ae 0x280c17784df0046 0x277402380d90aaa 0x207c40e88270dd6) (w 0x9416880051052 0x4ec08082fd0cfa 0x5e00b85330002 0xc92023c609015d))) (q (q (w 0xe8a080c6210c36 0x219c1c183cd1546 0x234c4d588b91522 0x22140e383ab0d8e) (w 0x3c407e89dd117a 0x433e8bd3103e 0x1092085c0170892 0x10a440a4135809a)) (q (w 0x42a09dc6e30b22 0x1a2c63b415b8656 0x90e1d7835083fb 0x12f4592814102e9) (w 0x1c42ef8441096e 0x4b411d82b685cf 0x734173852f152a 0x3341ef886d0816)))) (q (q (q (w 0x137426d8a9109ea 0x207c40e89dd1312 0x3f44458a0b0cfa 0x135c5ba8bd301e2) (w 0x15a4000867b09e2 0x56c08580170892 0xbbc3b2813a8217 0xbfa09dc4df05e2)) (q (w 0x3dc058813b02c2 0x2f4c37589dd1312 0xb44414881f103a 0x337446b867d004a) (w 0x42c2a5854d1236 0x24b400b844902b6 0x1c641718b7a8217 0x2f5c30a861b0156))) (q (q (w 0x14ec02388cb075a 0x1b34085415b8cee 0x4f609e81748217 0xcd20b0c3390d65) (w 0x45e9833701fa 0x8ee00b82470d92 0x99446e8aa119f5 0x221c26e81c9019a)) (q (w 0x207c07880fd13ba 0x238c19b867d17a6 0x1b24000823b1172 0xade00b810b048e) (w 0xb8e26285df0c65 0x151420682630131 0x2640c888688133 0xa8c27a852911ba))))) (q (q (q (q (w 0x7244ee89890afe 0x19f4443881f103a 0xcdc07e80f701fe 0x238c4768bd301e2) (w 0x24b436482b70476 0x8ee0858017048e 0x1dca123c023073d 0x1a842a188150b22)) (q (w 0x137426f84f50046 0x232215bca0305de 0x23ea173c0010602 0xbfe00088c9063a) (w 0x1374178813b048d 0x42c17f424789be 0x1d64343874685ff 0x105c2c48bc908ae))) (q (q (w 0xd7c0fb82ec8603 0x16245b28300864b 0x20a4375876f064a 0x19f440f87ed13ba) (w 0xd543a3430185a2 0xcde29a8758866b 0x1b844b8830116ad 0xc064948b8101b6)) (q (w 0x3dc1808411048d 0xf436482ff05a2 0x1bac4ee898909ea 0x2f4c414881f103a) (w 0x5c49482e70cfa 0x642123c23b0216 0x9c40be42e78546 0x95409f83cd0156)))) (q (q (q (w 0x219c1d582a3033e 0xb82138c8bd110a 0x13d413882650822 0x207407880fd1312) (w 0x4224867d17a6 0x36416f80cd002e 0xada138c2470476 0x207437589dd1312)) (q (w 0xb4433e8829103e 0x24b411d80170892 0x4ec62942b784e2 0x137426f802304c2) (w 0x1bac4ee8a0305de 0x20a440f881d01ee 0xb4433e802517a6 0x413882b70892))) (q (q (w 0x96496823b002e 0x234c0adc15b10cd 0x104447a42619176 0x9841b28265063a) (w 0x207452b80f10002 0x36406686c90cfa 0x2214173886684c3 0x9940af427191a6)) (q (w 0xb9c447415f81e2 0x9c4132815f0822 0x33407880010d92 0x13d413080fd0472) (w 0x91c33e881d1312 0x36400b802517a6 0x21ca0afc10b0476 0x9c4132815f0822)))))))) (q (q (w 0x36413080fd0472 0x1b240788001019a 0x19f440e898909ea 0x91c012801717a6) (w 0x2ca085c10b0476 0x122424a87470556 0x1bcc3d18d0100ba 0x1b6437086db073e)) (q (w 0x26416982f50046 0x3d462e83610a8a 0x24b412288671092 0x137c26e8475007a) (w 0xbb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,544996035031507014),(2,1491011),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,4464589504579193462869),(18,4464589504578656575552),(23,1139536064345972893),(25,12953575596),(29,122105418783589787358388268),(32,128450951049373550557331463),(33,972895727750643847),(34,389300641935207681905832873525591345864708),(35,1139511322649796758),(42,1139545958608519357),(45,21763099804354644795244548),(46,1145924450864819254089686967665238312300885028165278381572048252231700),(61,11364333886018043682836),(62,981897982156111924),(66,7563957791726800871560),(68,1135026966690889852),(72,1107989974085951660),(75,13208364209914352427049),(76,462801633169899980844313658383171229728774),(77,57430433512784046031290513),(79,14027448510),(81,462801633230767019114191628351637750530054),(85,12483674284),(86,11363433064927097757716),(87,1139540460379021462),(88,105561438584896),(90,58337533764411983830040709),(91,14430150837),(92,7674633752569565028492),(93,8449581680390569533588),(96,139100905914525),(97,15975105562108967944211),(98,139104932954300),(100,139103590326429),(104,1878058225996832845),(110,8043708269823003770934),(119,109962438058089),(128,139104261644445),(133,4464589504578656575509),(137,99135754523020228232028167),(139,118761685827743),(140,1843401),(141,972895730502197383),(143,963870386419851397),(154,117661570228391),(156,12839492374438441771036),(157,37728802559536162911351181507737600328370181259270),(158,5903674262249538748563),(166,127557242003632),(167,136903627808916),(168,139102650802335),(169,37887561961829607508515083702670434452),(171,12101532538946816909380),(172,16783410208714565355257269412828520470),(173,886441539438687920308518977564),(174,1499308),(176,1139548161054253230),(177,1603338648727093284),(181,837758051981418645),(186,5903674262249807200404),(192,1540278906215915551),(193,187472571605014),(195,309511307094196971351958609949),(196,123708548612265),(197,14610298723676822274079),(198,125907236135081),(200,1139534412461113501),(205,950370032092782724),(206,2150128559605231334346751075393563),(217,137455463661727),(219,16980025503),(220,1540278906215915527),(221,8043708269822064246824),(229,106115489849489),(230,725165855964643356),(234,9261364533069216522436),(241,136903627808918),(242,74357018553099709866115271),(243,9076784491345179427016),(244,15101255840),(253,10773132750418941878276),(254,16980541645),(255,1433759),(262,139102919237789),(265,262471398990104467994314973190),(266,139100905971871),(276,11437373174605322461215),(277,1603340847951945764),(284,88517128732700),(285,4464589504578656575540),(286,76469022657601429519638569),(288,9334917292493194551454),(289,9224218816401005338778),(290,756672910743371806),(291,8264686338857887260757),(292,32038895686789422668677150),(295,16980099260),(297,227055460081737),(298,106115557081245),(301,10921269719486788083750),(305,2150158273491421285300415744196626),(307,1396163717401862163),(310,3300654586387531125167019565098061517612433412),(313,9298230997419579539660),(315,556753465871342752221904209435695251767302),(317,262463237744544753136515039236),(320,139104261480629),(321,76473302878739515617616004),(322,12819202207),(323,402911936814884170552430212050848497844228),(325,15973318815),(326,123708548628649),(327,1139534413065093277),(328,3813571723627890767800320986483685151341797397),(331,139103590383803),(333,103374078517964623246032903),(337,96218006151318),(340,139101174472878),(349,1540278906215718919),(351,137455463686303),(365,15101141149),(367,123705863176220),(369,1071980419862626473),(371,9335065899184793297046),(379,73753182904656193364926645),(390,26296719400041920709574678),(391,12819161222),(402,11363649248705133297709),(410,122105418783588687511142444),(411,1878054926925127730),(412,139100905971886),(413,9335061412629206269980),(414,13209264929839826526249),(415,864777998263328798),(416,1697914238821392425),(418,126035017979635242799349786),(423,16510312603),(430,544992734214545449),(439,864790092891234356),(440,11363577185613537157125),(441,135251608567967),(442,135255903707313),(443,1139548157161939118),(444,16510361772),(450,1008911878036856928),(463,6896266878941755315403101130768388),(464,8412697195593711812805),(465,12953534641),(466,8043748802220925706372),(468,138003206561927),(470,12819292332),(477,125908377215123),(480,12483698857),(483,10920940896237092413448),(487,80273342496835),(490,139102650753183),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(497,126035128835749417312296977),(502,7416428880081804624008),(503,11953940565911115702276),(506,70125667467949770584162437),(508,14295834757),(513,954875284611965060),(514,1026932878649892996),(515,1026937276696404100),(516,1026937276964839556),(527,118761685901447),(528,113263121064070),(529,117661167575174),(532,1837536825943236669),(549,2695489),(553,1139548161054335150),(554,981897982156251301),(555,15053020595190753755202),(557,112709740839044),(558,1139531116745236680),(559,604186074354943536044875022504),(560,113809252466820),(562,30528771538038850943746089),(563,120406322233476),(574,15101264079),(577,71951727107389222547472901801123323942),(582,1612345847780614223),(593,1121531563521908952),(598,250091696365714678103039680517),(605,1013428677173125280),(618,137453651599507),(624,1932094823381630996),(627,118761551593620),(631,1139540462594072724),(639,118761685827734),(642,14430052487),(647,15101255881),(669,2072805),(670,1139529467276443805),(683,7221141998022214130081459254108258),(702,1067476821242126496),(706,123709488234689),(709,1868003),(719,9335151505514488570013),(722,1062977070777794724),(725,1135037413527748780),(731,1031448024021803144),(752,20737630312),(754,17614157418716658088526419101206233092),(757,27716837426),(760,119989097627488584571437060),(762,119687567144360528807575596),(764,3189150858733424164177580376726053472253952017),(766,1639370194458083372),(767,1639378441399271468),(777,136904768676053),(779,201218077605934),(782,108202587359051218980012073),(798,237502699683890),(801,1949907),(817,1062977069301235887),(836,1819522427433730106),(845,1612355194434920486),(858,16980476092),(859,4949482416688578056024804088381572),(860,118761685926086),(864,1949886),(865,9298185943824139460677),(874,1751936540138848260),(875,1121531005711491109),(876,1769950938648330244),(877,1787965337157812228),(878,886454532365473789395949920292),(880,1823994134176776196),(881,1842008532686258180),(882,229254349103172),(884,3514653),(885,3547445),(886,9187541525778134745284),(887,1751958533056086060),(888,188022327271431),(894,3318031),(895,1382790498649770401601173323471359296974061572),(896,3547409),(897,1769972931565568044),(898,126034501461787381667758092),(901,864795044384989340),(909,139104663568468),(910,3547421),(911,3547457),(912,3514655),(913,3547423),(918,119311306784854),(923,3449129),(924,3481897),(925,257515709381291302889053274120),(926,3547433),(927,128452353101016640017170444),(929,1783483730447679532),(931,1819512527466643500),(932,1842030525603495980),(933,14499618272979467206722),(934,14794766178158820032578),(935,14942340130748496445506),(936,15237560095721850101786),(940,229256362475570),(941,1801508028924248122),(943,2531625),(946,11363649242107861958661),(947,8412616103304641421340),(951,3547447),(956,137454927143102),(962,1139534415213011140),(971,125908377215157),(972,3481929),(973,2941257),(976,125909182521477),(977,14610298737421724516418),(978,80273342496875),(980,1026900988382969956),(981,900800198816596040),(986,1612344197774909478),(989,3514709),(991,1531292598487392285),(993,1139548161256030396),(995,31435281358735246472036374),(997,954843394345042004),(998,864771401797632064),(1002,1134987379439861884),(1006,963850593599782998),(1010,3514721),(1011,819735405523927094),(1014,3416421),(1015,3481957),(1018,2941225),(1020,3481959),(1029,1008886589873487968),(1030,810728206269186100),(1033,17614096554156082120668585983862038572),(1034,227057339220018),(1035,3726634162791054082070),(1036,881506399244266231986032812052),(1037,139102718173332),(1040,28253823080),(1045,26296534901074886576562205),(1046,107598382910851808959569961),(1047,126034354072493372836585513),(1048,1134992872366907445),(1049,8449581680390435315848),(1051,3416445),(1052,66527702065188),(1053,1117012568181407864),(1059,1135034664748851407),(1064,1071986467646464175),(1070,267426484283635819374929559620),(1074,1139547610291798184),(1079,139102516682909),(1080,11437373174605322534943),(1094,16980582601),(1103,1612349146516611113),(1105,123314344747336099095494722),(1106,13134550210372348321833),(1107,1544768760739938326),(1109,247610980104290664207699984388),(1110,1535783004109611046),(1111,257522056942897136029961584681),(1112,227055460081686),(1113,1013428676904353937),(1114,462801633332184016474497205829285567700998),(1115,257522057164172478927826354196),(1120,1071984270032773325),(1127,11474329710398745780265),(1133,1139548161054711981),(1140,307042075775561167789715668996),(1144,1108005919353659542),(1145,4464580486932766040093),(1152,3969701442674456415904330652360672586038820868),(1156,119989023840511190087385094),(1166,9003074085041039106244),(1168,70126147096801536703266948),(1169,900818887359651892),(1171,9335160492370966266014),(1173,26296424243129542303277076),(1174,67),(1175,26296534923593984560586772),(1177,1098995421160833093),(1178,229253879201812),(1180,1116972980930379896),(1182,262470492037476332793191841836),(1188,11363649245956354228265),(1195,1531279404348022804),(1210,487301963811341286000979146616945768546308),(1216,262463237560108839246212947972),(1218,188022797295689),(1219,188022998622287),(1220,3383639),(1221,2810185),(1222,3383607),(1223,16980558014),(1224,9261373529272213880982),(1225,65892360838755939798630540),(1226,1396149973036736534),(1227,11437373172956055117855),(1228,16980582636),(1229,16980476117),(1230,118761685926038),(1231,118761685926047),(1232,1540278906014588959),(1233,8053588008),(1235,134702322122872),(1236,139104798802156),(1238,1612349146718314566),(1239,8006697641899207491636),(1240,119305065365576),(1241,136903761068104),(1242,119305065463880),(1243,977380080823631924),(1244,16980541628),(1245,123709354033333),(1247,11400380605617169367072),(1248,16710631464),(1250,15101264073),(1251,977373484559269928),(1252,16980082869),(1254,1139547611433074904),(1255,1121531562716569813),(1256,8053489704),(1257,16980025517),(1259,119303454752840),(1260,2941271),(1261,2548021),(1262,3416405),(1263,12581116359116990316576),(1264,1139538264443338948),(1265,977386677893398592),(1266,73753182891143743537709225),(1267,105557411676200),(1268,4295409704),(1269,227806659411204209047674978316),(1271,139104597409980),(1272,1026943868463816800),(1274,13208364209916433064009),(1275,977380083239551028),(1276,85766202261532),(1277,16980287693),(1278,972894631259349140),(1279,123709555286176),(1281,1387138925356941332),(1282,136905640345652),(1283,1116974629257904180),(1284,16980418748),(1285,4295393320),(1286,14905446628855839596585),(1289,139104999874748),(1291,139105000128573),(1292,3088693),(1294,9187586568371679535305),(1295,1026940575633997924),(1296,139104999612573),(1298,1139529467276443796),(1301,3416373),(1302,7181090856),(1303,11342381110),(1304,16980222140),(1305,2793781),(1306,1535756613347213332),(1307,3136252766445698842644),(1308,3136252767545411797012),(1309,119305065381960),(1311,31435797993682745161973780),(1312,16980025501),(1313,139104932921560),(1314,810736450055700532),(1315,963858837386477632),(1316,9076770979995400429718),(1319,16980082797),(1321,1139531116677685405),(1322,15101264031),(1323,3383655),(1324,2941285),(1325,1139541563179573456),(1326,139102919475354),(1327,16980287676),(1328,123709555343519),(1329,1071984268623323333),(1330,1139538263033618601),(1331,2287643992258964013076),(1332,136903425425460),(1333,16710549556),(1334,136903425425462),(1335,11400556238304780271652),(1336,10957658747848140128288),(1337,8560262140434176311432),(1338,9187586568371679437001),(1339,10921215642752396894246),(1340,16980558062),(1341,1139545962031382628),(1342,1387141674270367780),(1345,1396149973036736550),(1347,15101239497),(1348,3514711),(1349,2810167),(1350,89464348029142593159110694),(1351,76473634987712128990462130),(1352,1531277205324603421),(1353,107598124629397786098835497),(1354,8412616123095850721344),(1355,9335097462319832473764),(1356,1400671166997774358),(1357,16845750444),(1358,3468379729264902455318),(1359,3514697),(1360,1531279404817883209),(1361,7010605009111549714582),(1362,8412616116498780954676),(1364,15975348768584749072392),(1366,851279296895164548),(1368,972894631594852533),(1369,1531277205324800068),(1370,3210048751039303434262),(1371,107598235323386772274356229),(1372,11437373174605322436639),(1373,139104731644094),(1374,1396146124611698710),(1375,15101255825),(1376,89464237222577360865640456),(1377,1098995421160185877),(1378,1121524414547656776),(1379,1139547610493419735),(1380,1121531563521933513),(1381,1396198901304148006),(1382,11437274089915827929119),(1383,1108004270019092630),(1384,7084252354570109820981),(1385,136905708339413),(1386,138550612820022),(1387,118761550553109),(1388,881489781753752353368714264644),(1390,9002984003701568995476),(1391,16980304062),(1392,15385134052158273372197),(1393,1531292598487195668),(1394,37480722140567033904218156),(1395,1108005919353659590),(1396,3468402264857574031380),(1398,13134550210374361653293),(1400,12654934849062871531528),(1401,3394592769464282038292),(1402,32644834507279763442794516),(1403,1139548161053663293),(1404,31435797966661147531984916),(1405,102767107193235758475804692),(1406,123709555335328),(1407,123709555318944),(1409,421967748591707827500592728362994609733636),(1411,1697908742404227094),(1413,75564874335441879278280861),(1414,1108009217821417622),(1415,139105000005820),(1416,102767845067537494347546709),(1418,99135754491495030840434705),(1419,31435281372246045354147862),(1420,16510337196),(1421,9297978755151536250903),(1424,139104597016763),(1425,13208337185018053320745),(1426,981897982156210240),(1427,11437229051169969717255),(1428,869298093987987615),(1430,15101141185),(1431,139104597016749),(1433,869298093987979421),(1434,37480722203628425615786028),(1436,16980041887),(1437,1603340298196131876),(1438,108210298305247859372908582),(1440,11437229051170506792998),(1442,188022327418902),(1443,1612345847780139015),(1445,3088741),(1446,30528587007531224846876694),(1448,16980541501),(1449,1396220891536703526),(1450,1603340847951945796),(1453,120410953269398),(1455,1139514071965794452),(1456,51177164312283063796289460847652298758),(1459,1139529467276443844),(1461,10920940888539839766533),(1462,1396163716931960851),(1463,11363757329598631878676),(1466,138551350992993),(1468,16980558031),(1471,1107991623957209245),(1472,15089819494550180372486),(1473,981902380337037398),(1474,1116998269093740641),(1478,3726557585103036686344),(1480,16980082861),(1481,9335183041156771053688),(1482,1612344197237891113),(1483,1117012568382709880),(1484,118761685950647),(1485,206716307021865),(1486,1135017063770292289),(1487,1135032457134612545),(1489,1135007168165584950),(1491,2941239),(1492,135251675676831),(1493,2109531549725444853037173026586632),(1494,2150158273491089234897137515413508),(1495,1121530462063993028),(1496,136903627808925),(1497,9076770979996205957320),(1498,9297978721614351212598),(1499,1396198901773951014),(1502,1135024760351801409),(1503,136905574121688),(1506,196269000269892),(1507,574459190847246546381306921094),(1508,1396151622304153647),(1509,1396146124410241031),(1510,215511728767022),(1511,824256599485046934),(1512,131405062922374),(1513,544992735825420310),(1514,1116979029250982008),(1515,139104194322604),(1516,1098997070629601427),(1517,16980590821),(1518,99135754586077220420763656),(1519,1108009217821393055),(1520,1044961021591658672),(1521,1108004270019068087),(1522,1108004270018576531),(1523,1121515068900688019),(1525,604183655802242451499356684420),(1526,215421516141055859897210675204),(1527,3726665691837676298313),(1528,15101173920),(1529,14698561690),(1530,37480722203628425615786021),(1531,1098997070630109253),(1532,16980582590),(1533,3837377677628094578708),(1535,227054990180374),(1536,15200585535083281694728),(1537,1062977070509400240),(1538,12544240884268099248148),(1539,123709488177312),(1541,107598235323379624643567657),(1544,206716306792489),(1545,1121515068766961797),(1546,1387141674270367764),(1547,981901280825409620),(1548,15101264065),(1549,15101264029),(1550,262463237744553761983627837444),(1551,15100805201),(1552,123709554942109),(1554,16711950496),(1556,1535760461839351828),(1557,3579051189256885518365),(1558,1556655),(1560,20871848040),(1561,139102651064477),(1563,15101239455),(1564,8412679160296561352741),(1565,1612420065218281542),(1566,15101264077),(1567,4464598511778850947140),(1568,3136252770294190981140),(1569,2150158272886700134584118252052486),(1570,1108005919353659527),(1571,15100805265),(1572,137455531155610),(1573,901327947572963502293220950057),(1575,1695934),(1576,14430150815),(1577,247607956756593339174915981316),(1578,15101239456),(1579,139102919516314),(1581,16980582638),(1582,11363577191111095369757),(1584,120411020517574),(1586,1067452079008948356),(1587,170980367065110),(1591,15101239489),(1592,139103590424749),(1593,3468379733113528819743),(1594,567611593208238103180267554874140695871508),(1596,1008926177124515936),(1598,122105418783589787157012521),(1599,16980582588),(1600,2924853),(1601,139104731127967),(1602,9076770979996205891767),(1603,99135754568063921825587268),(1604,136905573990601),(1605,4501446939737518915604),(1606,15101141151),(1607,1108004270019068039),(1608,107598235323386772274618404),(1609,130881457479341629558276118),(1610,13909340484714308616214),(1611,9335097462319765594288),(1612,16979435581),(1613,11363649242107862130708),(1614,13135149190774271000612),(1615,544992735691186196),(1617,51177306242105847302383458256748167174),(1618,15101264017),(1619,1556591),(1620,1067469673342738564),(1622,119687567288493311217205314),(1623,1531292599292960788),(1624,25233924137),(1625,17614096571487847391846150224063021060),(1626,17613609726801645310645872814238875652),(1627,229254349103124),(1629,15101141152),(1630,15101141137),(1631,89464348029142593159110664),(1632,4464580474287509905449),(1633,31435281358735246472036383),(1634,544969643463712809),(1635,1396149973036736553),(1636,130881457452301340566282278),(1639,1108020213004820630),(1645,869275001425002550),(1649,16980041909),(1650,6004316231099598000573751083728900),(1653,1134999473195065384),(1656,93091014645392451370721300),(1660,855784546461073558),(1661,98964368818228),(1663,1135006070264832052),(1664,11363649248705133256724),(1666,864790092622602292),(1667,15100797073),(1674,123158255108150),(1675,138551418126390),(1680,9334903781686459678748),(1682,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220403d81890ecd 0x137c1ef88290dd6 0x74c33e881f13ba 0xaac0c488548167) (w 0x34043a3818b0786 0x8c37086db073e 0xb4c17a8b6104c6 0x31741b0854505aa)) (q (w 0x74c0ee805d0166 0x1c7c49680010346 0xf441487010dd6 0x137c1ef84dd0d92) (w 0x2ce33e881f13ba 0x56a0afc0110375 0x44698a5701e2 0x2f4c33e881d0d92))) (q (q (w 0x10fa0adc025002e 0x230c03784c70a52 0x5540d3809900ba 0x22ec12280f502b6) (w 0x1c04375892d0002 0x1b2401e840b1052 0x277426f83df09ba 0x262427a810b103e)) (q (w 0x5c5e9867d103a 0x17611d8247004a 0x26618e801101b9 0x104465d831d11e9) (w 0x262427a80b300ba 0x91c00b8bd3103a 0x8ec012867d0216 0x8c1af8c5280bb)))) (q (q (q (w 0x3dc50182ef0276 0x137426f805d05a2 0x13d401e86c90216 0x207437589dd1312) (w 0x19f45e98829103e 0x411d892d004a 0x41409e4017802e 0x1761f38cb2804b)) (q (w 0x3492059c4b90b01 0x136c06980db0db6 0x2bc427a40dd89be 0x19940ea410b8822) (w 0x4ee5ed85d30c02 0x239c00083271199 0x3c45e7413d802e 0x56e0e9828e82ab))) (q (q (w 0xb4433e85eb1039 0x400b813d145a 0x2d144ec87b48003 0x4f64ec8b44802f) (w 0x154c1f4807913d5 0x23944568afa80f3 0x6ee1018a968317 0x41608281091271)) (q (w 0x4262a68a2110fd 0x1b8a0eac1831541 0x8ee4c384570de2 0x32b2122c01f17d9) (w 0x642f242478db6 0x13d42168aa102ae 0x1fc44c48a9f0f76 0x166407b80ff0fd6))))) (q (q (q (q (w 0x16242088bfb102e 0x2f142cc415787ca 0x98e3b4830684c3 0x32a2132c47311d1) (w 0xb62d385a3005a 0x9c620c821f0f8d 0x226a11dc9890475 0x50441d428f9842)) (q (w 0x6e42098af0856f 0x75e0eb8c4685c3 0xdca17fc2a108a5 0x182406243019752) (w 0xd5e64180c0818b 0xd9630183f30b49 0x41b9c22513a1 0x10961d783c0881b))) (q (q (w 0x1d6426f82e90b31 0x28e221fc9dd0fda 0x192c2d3444983f2 0xd455a444d8c7e) (w 0x13da227c41305c2 0x228c6568c871316 0x34c06d8b810db6 0xe4440944698a92)) (q (w 0x1dbc3cc8307190e 0x28e43de87b903ee 0x15242a0846909be 0x11a616883e5089e) (w 0x2a44235ca3318b9 0xe5c639447185a2 0x37223bc56108e7 0x277454482910576)))) (q (q (q (w 0x1da43b685650ac6 0x24bc1cb899718e6 0x11ac3df40dd86c6 0x48c2bf429185a2) (w 0x240c148887f03a6 0x25bc20689831232 0x27fc4a542bb8002 0xc7415d446b936a)) (q (w 0x11ee1d78aa28577 0x16040a084b91075 0x121e0e98bf102ea 0x25bc0e9857f0252) (w 0x24dc06e80011136 0xc74481829110fe 0x420689831232 0x21fc0e9846b0576))) (q (q (w 0x25bc18e89030522 0x420689831232 0xaee365898281bb 0x448c80dd0002) (w 0x2a4425789de81bb 0x7440ed887f10be 0x8944d1446b8346 0x37400083b90913)) (q (w 0x122e25e863481bb 0x21c2248c52713fd 0xcbc06e449385a2 0x2684545887081bb) (w 0x12c620c8bac8933 0x137a01ac035085d 0x2774178839f0046 0x2e04177439f9456)))))) (q (q (q (q (q (w 0x1d6c1c8835504e2 0x3443ac84570e9a 0xb4406e86951456 0x21c2138c589081a) (w 0x98a25ac56118ce 0x98e20682d104e2 0x3dc1ca821d0619 0x31d43718749082e)) (q (w 0x1d9426e83550852 0x1d64068832505de 0x37434a8a2b13ba 0x8762c4840d05a2) (w 0xd2138c0fd0969 0x104c3e28ab50f32 0x8c37f40358372 0xbc426f84dd09f2))) (q (q (w 0x28ac4ee8a8918ba 0xb4418387690eda 0xc361f584488373 0x13da20bcb810dc6) (w 0x7e460e4449914e 0xb446208a3906be 0xade15b819e896b 0x4e4051839704c5)) (q (w 0x1a542068aa10a66 0x449b818301ba 0x28fc31d82f28147 0xc1c1c7824e8273) (w 0x31043de83530ede 0x15fc4da83e509be 0x15fa0c1c2d103a6 0xbce0e4824f936a)))) (q (q (q (w 0x1306620889b07ca 0xd45c087d70145 0x240c25389b505a2 0x74c18e85810afe) (w 0x24dc20680d910fe 0x130201ac00112de 0x60c43f8361125e 0xd418e890305a2)) (q (w 0x44b780dd081a 0x3f4243889a806b 0x21fc18e89030147 0x3c400080cd01b2) (w 0x137c5198138890f 0x115c37183eb03f2 0x158c2b280fb01ea 0x217c44d836100f2))) (q (q (w 0x74c0ee81c910fe 0x1e600089370346 0x16044da84a70855 0xd843cc887f1842) (w 0x25bc26f8c410f72 0x93e1f2824e8273 0xb4407e889b0272 0x121c03c831d1206)) (q (w 0x25bc244803509e6 0x75201ac001081a 0x2ad203cc93708d2 0x2e0409cc21f0832) (w 0x240c16889371146 0xe5460e44699672 0xc1c19286f10722 0x1ecc3b786eb1312))))) (q (q (q (q (w 0x24dc23484db0f7a 0x37459c890305a2 0x103406d80d30002 0x32b409c86da88d3) (w 0x34c06d846907d2 0x240c168855f126e 0x158444d80dd1672 0x1e2234c001081a)) (q (w 0x4bc1a840798002 0x12d432780c307da 0xe54107803f131e 0xc1c18484f9071e) (w 0xd4c1aa876f1312 0x31043de87b303d6 0xb4449b84df1472 0x2ce448180791296))) (q (q (w 0x37434585611136 0x18f21a8c001081a 0x1b6c34481370186 0x162413181390722) (w 0x103416880dd0d2a 0x32b43a7874d0e2a 0x1c41a883e907d6 0x11c423480791296)) (q (w 0x240c2ad855f126e 0x158444d80dd1672 0x185a03cc40d0002 0x295c061c9ad1792) (w 0x136c3de87b30ede 0x2044451845707d2 0x3dc20b82d1126e 0x122403c84f301fe)))) (q (q (q (w 0x156c44d8b391206 0x103401a85610abe 0xd6000893701ba 0x112436d81f70be9) (w 0x9fc168844f102e 0xf940ad81911206 0xd449b857f136a 0x74c06e80db01a6)) (q (w 0x25bc20680d910fe 0x6244a540798002 0x277426f83df07ca 0x4de00084f70f82) (w 0x4da0adc18310fd 0x44b7803500f2 0x1e600082251346 0x4de44d80fd145d))) (q (q (w 0x21fc0e980f105ce 0x25bc06e840d01b2 0xb9a0c1c0790002 0x31020c4c1c901e2) (w 0x62443f8361049e 0xb4407e889b0392 0x374206831d1206 0x60c03c800112de)) (q (w 0x1e600082251346 0x34c06d81390dc1 0x2b820c1c2d1126e 0xbbc17884df0852) (w 0x1d1c3a4818315d2 0xe5437589dd064a 0x11243e487c10722 0xc7448182d109ee))))))) (q (q (q (q (q (q (w 0x37434a840d0002 0xd400082251346 0xc942ff85948307 0x162411d875d0fd6) (w 0x15242a084d905a2 0x36c06980dd0d2a 0xe4401d4189881a 0x4b4027810a8077)) (q (w 0x44a5852f07ca 0xfb2085c4f109ae 0x2c0c3a3820f0666 0x7ac0fb876f1792) (w 0xb4426d82610f7a 0x162406d80d30dc2 0xccc0f583ec8323 0x2c0c3ad8597041e))) (q (q (w 0xc943b787590bfe 0x1d743f587c90f82 0xb4422b823b130e 0x93e2c48805000e) (w 0x1f143b787f90185 0x110420584f50f92 0x93c2288531172e 0x6240c883df07d2)) (q (w 0x204408580710bbe 0xb4407f8b81100a 0x449b8695145e 0x33406e80f10ad2) (w 0x30e20680db01a6 0x21fc06181bd026d 0x30e000840d01b2 0xcd2085c001145d)))) (q (q (q (w 0x1ef437582ef1a02 0x2f244c388a309ba 0x1b8c10e87690f82 0x3fc07b830d0dc2) (w 0x24dc206810b05a2 0x60c4d180c30002 0x4112803500f2 0x1e629d8976806b)) (q (w 0xd600080dd006a 0x30e2b183970371 0x2e4a06ec0c11371 0x42e0598bdb097e) (w 0x37209bc2f312dd 0x1a3c1e041838546 0x18040858bdb0c6a 0x183c4f7410b8ba6))) (q (q (w 0xa8c23d80c10156 0x2ce444d41898cca 0x2b620dcc5610323 0x8763f6843f0d02) (w 0x114a127c0c10d65 0x185453c4263876a 0x8743fb89f505e7 0x19c432e858907ca)) (q (w 0xafe15f824e843b 0x100a199c2251381 0xbfc35f43358012 0x295c36e42ff8d76) (w 0x4e607f813886a3 0xe560f983e5146d 0x2a421daca3509b9 0x20b21f6c7630f76))))) (q (q (q (q (w 0x103626c86b50bee 0x105e10b84131569 0x2c52214c8651225 0xc84477443f895e) (w 0xd42227c32d0893 0x165c3f987eb0e7a 0xd46168858903e6 0x26e41e2c3c500a9)) (q (w 0x11a6313837488a3 0x121e35785f706a1 0x3f444581cd0311 0x8644898ab501e2) (w 0x23bc1688411043a 0x22f4446890b0642 0x62606c886d0666 0x175447784871225))) (q (q (w 0x1974296867f0642 0x196a0e6c6710d16 0x295c19e44878696 0xb44177875d131a) (w 0x26e41a9832111de 0x6240e6890b0822 0xccc32e832d117a 0x239455288ae8313)) (q (w 0xca446b41cd884e 0x6260c48333865a 0xcf606c8a351521 0xe5425ac63b147d) (w 0x1721cac1f307ca 0x186c5eb405d87a2 0x1aba1c4c0c10712 0x1bac17a44c18c1a)))) (q (q (q (w 0xbd464c8818898f 0x14be2ea8a1c89f3 0xbd2299c32d1229 0x172c214453587da) (w 0xcbc4d1852d1216 0x16e432e867b0cfe 0x10a619683290312 0x268a29bc52d1185)) (q (w 0x2ab229cc67b0b7e 0x2c3c37685a307f6 0xca42e2890b0c02 0x197433d89a3065e) (w 0x244c32586490b72 0x10a419681890a72 0x7442a6887e8313 0xb6c43f43fb88d6))) (q (q (w 0x168414185a68853 0xc8c47542838cca 0x115425b863488d7 0x168434683a307e6) (w 0x17244b444558b46 0x194422a45399192 0x18043328b0f052e 0x23942e488b888ab)) (q (w 0x2ca423d83a28a8b 0x156607880fd1136 0x1dac39c87f90db9 0x21fa2b3c2d103e6) (w 0x71c09b833d0ab2 0x159c18480fd1136 0x240c0f982d10432 0x2344191831b11d6)))))) (q (q (q (q (q (w 0x11544bb897b006a 0x18fc35e433d9296 0x2ca4315862713de 0xe3c07e889b038e) (w 0x8643458cc70612 0x23ac48182d10ace 0xd446883230636 0xcf42e8897712f6)) (q (w 0x11544bb433d9296 0xcf44d185b90b7e 0x232a19ec1891296 0x16e419588c308aa) (w 0x42e185bb0002 0x4dc44d433d867a 0xc24548845581fa 0x1d743b1898d0f76))) (q (q (w 0x240c10c82d105de 0xd4c4d180d90636 0xdf4475838310fe 0x23222acc189067a) (w 0xcac46188cb192e 0x27a44fc82d11856 0xcf41c183530792 0x42dd85c30b72)) (q (w 0x42e18a0b0ab2 0x1645c6433d8ab2 0x2c3c0e5897710be 0xeac1e682a50d16) (w 0x2ad407e889b038e 0xc6c481821905a2 0x15841fd45598822 0x77c0e3896f1136)))) (q (q (q (w 0xcf42ac89a287f7 0x11ae0c4846b0312 0x3c407e82a31135 0x240c10c82d1156a) (w 0x23ac1fd84110636 0x11ac1be82a91346 0x2151c189067a 0xa8e19e82a30b82)) (q (w 0x28ac3f68a4f1031 0x1ef464987b2867b 0x443d543fb89ba 0x20a2235c013001a) (w 0x172c1ca44c7898e 0x1a542dd80b08ab3 0xa8c0c489190002 0x504045883a8313))) (q (q (w 0x14fa045c17702fa 0xa8e3228641028a 0x19fa2b5c567198d 0x276c66345839366) (w 0x8ae2df822a8b1f 0x1d842fb85918fde 0x164e0f982f50d5e 0x223a2ccc52d177d)) (q (w 0x11c4438887306ae 0x23d433882d10ace 0x624521852d06af 0x16b42cc89448b5b) (w 0xd5c4a245ad8cba 0xd5e0c485ad0bb6 0x160e32e86710b05 0x3c4439823905cd))))) (q (q (q (q (w 0x21c418480d9111e 0xb4410c85670b26 0x251447a89430d16 0x19741ab85830bb6) (w 0x31fc190818906a6 0xd5e20c85b285cf 0x176c32e89f7177d 0x642173c2e711ba)) (q (w 0xd7c1aa828701ea 0x293c11540f592f6 0xbd43b087ef0323 0xfac14d84f701ea) (w 0xcf451f87350f82 0x16242df81f30312 0x115c2988b9681eb 0x9841ef83e90882))) (q (q (w 0x261c27a88a30816 0xa1e2c4893712f6 0x18d4053861b0599 0x129c24684b30c5a) (w 0x312c2bb85f704ae 0x1fe43f0840d0456 0x1f144c487ed01a2 0x16fc0f986950f82)) (q (w 0x29e40287b10b12 0x32c21e8143172d 0x18c20489390256 0x13d4143840b00d2) (w 0x3c407d8b81014e 0x252c49b83b909ae 0x191c32285bf03e6 0x226c0d780cd1372)))) (q (q (q (w 0x36443f8a311672 0x6244bb81b901ea 0x2e0410d83568197 0x13dc3e280a70ff2) (w 0x16fc49b83b90196 0x2ce444d81af0b12 0x6244bb81b901ea 0x11c30f8bd6814f)) (q (w 0x36443f80f10d6a 0x1f043f68190808f 0x3d4053804709ee 0x6e44bb88eb03e6) (w 0x36429a404785ce 0x11c1a9838910fe 0xb9c475897703e6 0x13144da857a808f))) (q (q (w 0x11c4b7894b014f 0x150411d404785ce 0xbc41da83e90eba 0x32e168830d1472) (w 0x2c0c1568a6f0649 0x226c09b80cb01b6 0x159c09c8b6d10e2 0x11c48182d10432)) (q (w 0x23ac4bb81f30b7e 0x624173897b126e 0x117c13a85a2808f 0x1994324864b161e) (w 0x11a065c5cf0c02 0x14dc5df40478a76 0x234446185db0cba 0xb4c4ba4047808e)))))))) (q (q (q (q (q (q (q (w 0x225a068c63b05aa 0x11c423b887b057e 0x156447e868b0ce2 0x23fa07ac1890cba) (w 0x44c17688b505a2 0x1e5437587bb190e 0x166c41787f30fe2 0x142e581f307ca)) (q (w 0x304641889681f7 0x4ae47e887b08ee 0x1bac130863b05d9 0x22d437187bd1146) (w 0x179c3ca8c870226 0x7cc1f280fb105e 0x34c06d80050b96 0x3ec338812a81f7))) (q (q (w 0x3d406c818906a6 0x91400b40f598fe 0x8640ab854d0316 0x23544738005039a) (w 0xc8407a88e50b96 0x1a5436740f5808e 0x1e540898b811082 0xf9463f8353105e)) (q (w 0xe5407a8321000a 0x29ea07ac0470b96 0x3d607a865d0ce2 0x3dc2a987ed1201) (w 0x5c5f687f701fe 0x7bc0fa818b0f6a 0x7340ab85890432 0x2a942e5832111aa)))) (q (q (q (w 0x3d447388d911ca 0x219402384270d2a 0x22e42de821c802f 0x3d443288ca81eb) (w 0x22d200bc047002e 0x2a7c3dd8c870226 0x166a07ac3e50b96 0xbb41a985cb149e)) (q (w 0xf943f88a930c76 0x25ec49b80f50ec6 0x307c21540f583e6 0x104460587f1153e) (w 0x21fc07a896f03a6 0x172c1f2855901b2 0x5c47588d100f2 0xd1c1c54017808e))) (q (q (w 0x2ac30886b4808f 0xb4462e40f58182 0x26d4459885e81f7 0x25bc4a581a30356) (w 0x4ae0f682ec8227 0x2e620a1c0ff082d 0x17441b241578a1a 0x6462df88a48317)) (q (w 0x14ba0dcc66d0b3d 0x199426041cd8cbe 0x8ee12f8ae4843b 0xf1a122c3d11155) (w 0x172c605425f8b86 0x16e496805a84c3 0x242120c2dd0481 0xf4c25840918c9e))))) (q (q (q (q (w 0x5d60de8174850f 0xd4214dc3ab16fd 0x7cc36e42bf8b7e 0x6960d285f885a7) (w 0x27d2017c1b9005d 0xf9423241b98b7a 0x2d60ed80b485bb 0x5a012c0e10049)) (q (w 0x22b44ab40e18652 0xc361cb8cc285cf 0x1d8219ec32f01c1 0x1ce416943518b22) (w 0xa1c2d9435794ae 0x192432a8314850f 0xe5618e801686cb 0x18640a684250d81))) (q (q (w 0xf460ff80dc876b 0x6cc53c810114c9 0x16e434583d10c7e 0x21fc4bd8017006a) (w 0xe54481896f08e2 0xe5619e88eb0312 0x5c01a85bd026d 0xe542b4833d12f6)) (q (w 0xf44085897687a3 0xcf400b83950392 0x11cc51780168217 0x42c44d896f0ac2) (w 0xe5619e818911d6 0x11cc1b0815b0185 0x15a4517892f01fa 0x5c085889b072a)))) (q (q (q (w 0x24dc4bd869511d6 0x1eca085c189067a 0x2f5a0adc7bd1992 0xa0633489b90502) (w 0x3f4345810915d1 0xcf40858ce31206 0xcf42df8078872b 0x6d40c1887e87a3)) (q (w 0xdda0c1c6690346 0x9fc09783390486 0x204422b86170ea2 0x90e345846f04ee) (w 0x2bd455b81ef04c9 0x174452d4265947e 0x1854121826512ee 0xb3c31c863b0b62))) (q (q (w 0xf4449b897b0d2a 0x240c07f80f70432 0x1ef439e876f19c6 0x261c3dc87ef14ae) (w 0x129c4a587b31312 0x4244ee87e30aee 0x226c07881830d16 0xcf40c4810b072a)) (q (w 0x25dc064887e8487 0x1d0c05481ef02d2 0x8c400d86db00b6 0xef41c883bf045a) (w 0x15dc12183051792 0x1dbc39e871d0fc6 0x25ec26e87bd13ba 0x1a2c08483d1126e)))))) (q (q (q (q (q (w 0x240c07f80f70432 0x226c078818319c6 0xcf40c4810b072a 0x16e10a8b0e8037) (w 0x6c57440a98d16 0xcf4085868b0212 0xab4113826c8037 0xf0c133821705ae)) (q (w 0xe5c0898ab910e2 0x25dc1f581b71136 0x137c4e48bdb06a6 0xf44345818912f6) (w 0x1f2439e876f0e3e 0x115427b87c113ba 0xcf40858ce31206 0x2be44bb401b8036))) (q (q (w 0x13cc44d81090152 0x338c48180fd08aa 0x2a619e868b0216 0xfec44d86150515) (w 0x240c4e981090ac2 0xcf4345810b19c6 0x324053896e8193 0xf4400d82190152)) (q (w 0x42c67189031296 0x16c44d401b867a 0x864173830d12ee 0x62400d84110b8a) (w 0x42c67189030d16 0xc9c085401b867a 0x6e19e801b11a2 0x217a02dc141033d)))) (q (q (q (w 0x25ba053c2b3194a 0xc6400b40a98afe 0x42652080168193 0xab41f4848f0339) (w 0x64c0cb84db0aee 0x1c8c4ee87e10786 0x1f243e089890e3e 0x15841cb80fd09ee)) (q (w 0xce413f81ff1136 0x24dc4bd89c906a6 0x21fc2a68189036a 0x25dc06489030212) (w 0x32607088d1002e 0x322084c0650259 0xca44b740c98a76 0x54a064c0170192))) (q (q (w 0x1ad45af868f04f2 0x42e5108387041a 0x2c5a089c05305c1 0x18ca0a9c2190b8a) (w 0x21aa0c1c4530526 0x36446e420d81b2 0x36443d421590e6 0xb6c4a5422791ca)) (q (w 0x6c066810a8487 0x5a085c0170192 0x15941094265836e 0x3f41cb81d502b2) (w 0x44c132889b034e 0x24dc4bd85cb07ca 0x62443f897711a2 0x42c00b83191206))))) (q (q (q (q (w 0x8a2085c0e10036 0xd4c1e1877d131a 0x226c0d189c9072e 0x26d409b80a70152) (w 0x234406485690216 0x5c18c89030312 0x1fe459e401781c2 0x2a63e487c50ede)) (q (w 0x6ca00bc53b002d 0x37431f83b50116 0x33434581ff0182 0x252c4bd80350b72) (w 0xb44138889b037a 0x21fc00b8a2f0312 0x25bc19e801b01b2 0x5a045c33d11d6))) (q (q (w 0x22e04580c9864e 0x14ec070c5bd12ed 0x22c4bd8017006a 0x90c43f408b867a) (w 0xcf400d808b01b2 0xd45ed80e08037 0x1a2c00d801712f6 0x32419e88eb067a)) (q (w 0x170c2dd88ca802f 0x14ec00b80010037 0x22e2dd88e4806b 0x62400086cd13e1) (w 0xc7401a40c9802e 0x5c2dd800081c3 0x170464689448217 0x32400b80010216)))) (q (q (q (w 0x30c16d82268227 0x170407e8473128a 0x42c4b9889711fa 0x15a408980e1000a) (w 0x434a808b0192 0x30e29d80170312 0x19a419c8b210155 0x16ec2e089448193)) (q (w 0x30c193803481c3 0x22e42e588e4806b 0x42e4e789428187 0x7cc51587ed09f1) (w 0x1a2c46d899a8227 0xd5450641378cce 0x27604e81a082b3 0x1d1a0c4c2930155))) (q (q (w 0x10120d0c35906d2 0x199c50b41b388fe 0x84e333824e83ab 0xf5a113c2b30465) (w 0x10041fe80110026 0x4c1ed84ec8453 0x90e008800d0742 0x28c2127c4d50025)) (q (w 0x1c1c06f42658712 0x21e206fc92d0daa 0x3340748c1506c2 0x9b607f8b2684cf) (w 0x199c0898ac3105d 0x20bc56b82f484e3 0x33c06a86e08517 0xb863af82f4855b))))))) (q (q (q (q (q (q (w 0x25220d0c2ad0341 0x2f6449c42ad85a2 0x7ac152823f0092 0x4b417683c3023e) (w 0x26340668a2b0efa 0xe5c4cb892f0ed2 0x177c33384f102fe 0x12648182d100e2)) (q (w 0x4140558349033d 0xfe409b86b308a6 0x4160ff868b0cce 0x12608280491135) (w 0x20ec09284cd09d1 0x199c0a6899b0c0e 0x188c36041058bbe 0x84c0f083af1336))) (q (q (w 0x41416482b90782 0x7541dc80490d16 0xd444a440498d16 0x266c4bb85f703e6) (w 0x114c4c741058a76 0x19dc3458667023f 0x174448e80ba82ff 0x2ee333860107ee)) (q (w 0x22dc3b0873904ed 0x2db436c80d50eca 0x16fc2c4856704da 0x1e410c82d103e6) (w 0xc6c481848911a2 0x21bc43f83b9126e 0xee4368883f1082 0xb4c4bb41e18d2a)))) (q (q (q (w 0x12406688d10176 0x13ec208894b05de 0x28ac39c87f91512 0x21c43b4876b0eda) (w 0x15a42b081af01fa 0xb4417e868b03aa 0x186413186c0835f 0x199c024845d1076)) (q (w 0x226c17e868b0ad2 0x20ea024c9fb035e 0x1b0432686190a7e 0x6be4fd868b131e) (w 0x78448c81b50091 0x12408288d08093 0x126168868b03aa 0x14f406e861b0c85))) (q (q (w 0x126333804910fe 0x5fa06ec12509d1 0x240c4dc83890e16 0x78417286670092) (w 0x416458875c8093 0x2f4a0bfc5c317a5 0x2ec00d41d581fa 0x305406681d501de)) (q (w 0x3f4082832b16a2 0x225a0eac6670ac2 0xda41ac8b0f0c3a 0x30b415441e186a6) (w 0x252444b8b0f04ef 0x295c663838f03c2 0x20a440e876f0dd6 0xcac44285c30cfa))))) (q (q (q (q (w 0x756168868b03aa 0x3f4195817f10cd 0x21bc0ea88630ac2 0x199c13b89b882ff) (w 0x5fe0bf81d58756 0x2ec1a980cd1829 0x1704489890b161e 0x3f40828bd30b76)) (q (w 0x5241c540bb8ac2 0x193429f81370d66 0x199c62786bf164a 0x1a2c4fd81ff0426) (w 0x222c082c1ff08a6 0xb94333817f0176 0xf7c5aa40bb8d16 0x266c27288fd0bee))) (q (q (w 0x19f440f87ed0a76 0xcc02a864d0cce 0x7cc41c417f8702 0x2c3c4f788fd0bee) (w 0xcac45d85c302fe 0x2ec34586670636 0x19dc345811e82ff 0x7864c783b1023f)) (q (w 0x5fc47786770cce 0x12602486cd0176 0x30b205dc0fd1161 0x26e41c082a90066) (w 0x2c1c33e417f8cce 0x47a13bc0fd0427 0x23bc08fc3890e16 0x199c20885c104ee)))) (q (q (q (w 0xd44f1888b05ca 0x199c359888b0ac2 0x199c36681050d16 0x5fc345804905ca) (w 0x3f454c8870820b 0x47c481427785a2 0xb94333841104ee 0xd44d8889b1232)) (q (w 0x199c44d85610d66 0xd240d7411f8d16 0x199c09b84530156 0x297c0ff81af8d16) (w 0x1240bf8105023e 0x3f420882128093 0x235429d808b136e 0xcc2b080550cee))) (q (q (w 0xd41be8381110e 0x30fa082c6671372 0x22c2c485f707be 0x14ec67d899b09ca) (w 0xe0401980550c9a 0x26e4333869506fa 0x1560248667020a 0x3f42b085bb17a5)) (q (w 0x2c634a80b11116 0x274c058828111dd 0x1b34024805511ae 0x2c664a867c80ab) (w 0x235a082c1d500a9 0x1b3402a8105036e 0x1bf450640558092 0x4cc24a8039012a)))))) (q (q (q (q (q (w 0xacc0c9819709f6 0x1db41e187211512 0x86405d8ab90efa 0xce413f839701fa) (w 0x6a42b0897b06a6 0x2464468802f10fe 0x297c44d8ce31206 0x23ac191837311d6)) (q (w 0x23aa017c0550092 0xbc0248055036e 0x19c43338450805f 0xf1406280328073) (w 0xe401740498ce2 0x249c1ed84868073 0x199c009800d0022 0x316a02ac98f0d16))) (q (q (w 0x162c02a80958c32 0xc842ed85cf08ba 0x27ec338852515a6 0xeda01cc039005e) (w 0x2fe202ac24b049a 0x320c345866708a6 0xbe01c802f0ce2 0x29d201cc68b04c5)) (q (w 0x2bdc4a440bb8bb6 0x2522062c2d1057e 0x1dbc3758cc7077a 0x1fd4560410585a2) (w 0x1a34114411f8f6a 0x2faa09dcbdb0276 0x2e9c44f417f8012 0x19dc47d41938616)))) (q (q (q (w 0x23244b483c5057e 0x17dc1e58c5511c6 0x14ec333899b1372 0xf7c4164197805e) (w 0x1ad432985f709da 0x1aba0eac3530d66 0x2524329863b193a 0x7cc3f6866704e2)) (q (w 0x199c08980cd03aa 0x20a440f86eb0fda 0x75664082f48227 0x44e2e481130cf9) (w 0x84e33b83ad131d 0x17dc10982bf11f5 0xbc47181371336 0x8a601788c912d2))) (q (q (w 0x8a2131cc311505 0x49451242298a76 0x1172138c51f18aa 0xa0654382778a3e) (w 0x44e50f811302bd 0x146c36085e30305 0x12e4333847d0c32 0x181c14081130307)) (q (w 0x44e114899b0d5a 0x27ec0c1828100f9 0x44e11481130d16 0x1c2c15f83891205) (w 0x23444cd85f7035e 0x65c089897711d6 0x9c2089c6671372 0x8a40898bdb0ca6))))) (q (q (q (q (w 0x207c3f68b548227 0x13b41ef81838cfa 0x17dc4b7866701da 0xce430d86431336) (w 0x6be10c87b4832f 0x25a429c81971391 0x14ec089802f12de 0x3b428f881a832f)) (q (w 0x313a089c1970226 0xcac08941978756 0x162426685568453 0x225401c8c4f18f2) (w 0x1bac3f6887104ce 0x19f4414881f0ede 0x266c2fb89fb0cce 0x84c47d89f105a2))) (q (q (w 0x4dc488896911c6 0x25bc0898229064e 0x198c0554213805e 0x194434781bb0782) (w 0xf020ddc5d30c02 0x18b4317809f068e 0x4ec0dd8b0f0c32 0x84c04fc6010ba6)) (q (w 0x181c121413b8226 0x6ee22e866709de 0x28ac40f80e10cf9 0xd4c0dd80cd182a) (w 0x84e543851f14be 0xe2c266834917e5 0x27ec4dc813700fa 0x84c3338c5503a6)))) (q (q (q (w 0x11744fd80988427 0x2661098a870a3e 0x6ee28f80ed0375 0xb8a109c4cd1375) (w 0x32415c81bb0c36 0x11f204cc09913a6 0x5fc21141bb8a3e 0xa7c02384a502e2)) (q (w 0x193436080b308a6 0x26e45bc8619026e 0x12e422c86670d16 0x2660dd809882e3) (w 0x2644fd82771075 0x2a1c11481130276 0x13c40b840998276 0xc9c09d82290132))) (q (q (w 0x27c09d8a870226 0x19c422840998226 0x44e1968098813f 0x41608287fd035d) (w 0x232404c832911c6 0xbc4888969005e 0x250c04c8113065e 0xc8447d4113805e)) (q (w 0xbc04c81130277 0x219432882f6805f 0x173c3008bdb1412 0x26401786670227) (w 0x3222017c099065e 0x26401785210cce 0x5c6159882a805f 0x147462a81251035))))))))) (q (q (q (q (q (q (q (q (w 0x20e2017c099005e 0x1c6c04f40998bee 0xcbc4ac409f92b2 0x6ee33b81e082ff) (w 0x29e4360863f0071 0xe40c088908073 0xbc01a81b90c2a 0x19f440e898914ae)) (q (w 0xbcc0dc40398b8e 0x19dc33e881d14ae 0xd401c88f70b8e 0x254c49f8959005e) (w 0x231201cc035005e 0xbc01a890d020a 0x3220c0c32d14d2 0x60449f40c993a6))) (q (q (w 0xbc01a803912a6 0xd4017803914da 0x44a01cc039065e 0xc8c46f41138cca) (w 0xe629d80388303 0x78639e82190905 0x20a440e8a570302 0x254c2e489551736)) (q (w 0x6060178035118a 0x237c0f980990d69 0x23dc33b8317078a 0xbc4a988c50302) (w 0xd4017809f006a 0x26c452140998a76 0xe42138959158a 0x26448689510d9a)))) (q (q (q (w 0xcac04cc02f006a 0x2434366817e813f 0xd44a88099013e 0x163c062402f805e) (w 0x109c4eb857a8133 0xbc01c84c50ad2 0x2cec0f0402f806a 0x164113403983e6)) (q (w 0xfdc29184e4813f 0x60607b85f082ff 0x2f32113c5e90371 0x6e43da874b0512) (w 0x16ec4894227844e 0x90e2e088dc8453 0x2f2a075c0eb1241 0xec3a186e10302))) (q (q (w 0x12f400642678722 0xc0c2da4271896e 0x16ca13bca5717fe 0x2fc06f413d827a) (w 0x326c0d08948817f 0x19e418886be8343 0x2ee33080ba8503 0x15fa144c64509f9)) (q (w 0x296459d42a983b2 0x17a42df81f3135a 0xb9e1088cb48573 0x1e8c692854701bd) (w 0x139206fc92d0db6 0x19f2075c4e701d6 0x2c2a179c361098e 0x1efa17bc6490c9e))))) (q (q (q (q (w 0x28da181c0d91852 0x52a186c1f107ce 0x664063834902da 0xc46262845c82db) (w 0x52c27f800f0841 0x10820b6c34902da 0x18fc5d94317991e 0x134462b816d0d66)) (q (w 0x15fc0e98a5502db 0x271419ec68d08c6 0x2f6c0c1895e86a3 0x238433486af0bee) (w 0x257c2e383e511e6 0x2f6c1a8894110ee 0xd42bf868d03a6 0xca44704183938a))) (q (q (w 0x23e446385f7057e 0x1974190832f0d5e 0x5b45ed896512be 0xd40c181d3138a) (w 0x29542bf868d08c6 0x60e017894e82db 0xcf40b6857b0622 0x257a0b6c57b098a)) (q (w 0x144c0c1431197b6 0xc520c1c16d0a3e 0xd4470404d809a 0x5c38d433d91be) (w 0xf945aa401792ca 0x137c1ef807a86a3 0xd5633c8c8480f7 0xd665c18035182d)))) (q (q (q (w 0x1f21b4c67514f1 0x18fc4d44373897e 0xa2631f828886ef 0x8fa1bec6491321) (w 0xe0610385a7004e 0x4aa1c3c33311d5 0xf6c27e412b86d6 0x29c4119438b87b2)) (q (w 0x2382119c2b300b2 0x31943764395805e 0xe862e7865f0b4e 0xeb632f85d5177d) (w 0xebe6638ba7035d 0x10aa1dac6c90f99 0xf2e24683bd881e 0x2422010c0211301))) (q (q (w 0x10542da43d181a6 0x126c21043d3843e 0x2e5452c826087f3 0x1d741ab876087f7) (w 0x147c273435785a2 0x1006017898287fb 0x10264ee80d909bd 0x2af2181c36d0605)) (q (w 0x104455a440d8432 0x178450144178432 0x109628684e88833 0x185a21ec4a109fd) (w 0xd6c1734441892e 0x960de802488a3 0x115616883571291 0x2b1a1fec0e907f9)))))) (q (q (q (q (q (w 0x122a22fc5150bb6 0x174c31a44658c16 0x41c281446f8c06 0xe9420d800c88e3) (w 0x11de2958a54874b 0x120e32f85cf177d 0x126c27f44878a56 0x12262bf857b0242)) (q (w 0x29aa245c0e50259 0x248c46e8059171a 0x22e424388e50bb6 0x484280448d865e) (w 0x1256083880c891f 0x1aec30a82190325 0x19c42468bbf0c82 0x212c159848711ca))) (q (q (w 0xcbc45c852b194a 0x221c07e8333072e 0x23b20c9ca6b08ee 0x26345db448d805e) (w 0x8c4205873309fe 0x8c610c8059171a 0x32242488645091d 0x8c2247c6730a56)) (q (w 0x238424788dd0186 0x29ac15983970326 0x22e4443884b0666 0x14ac1978477194a) (w 0x1252061c48711ca 0x173c3094193821e 0x15402386b28463 0x28141908c511866)))) (q (q (q (w 0x23b402488ed0d16 0x2382023c8ed17f2 0x2aa023c047091a 0x281422943338542) (w 0x249a246c8ed0d16 0x123412883d50762 0x23b4023833d0ce2 0x23b45fc88ed0092)) (q (w 0x102c5248314808f 0x1262d885af041e 0xdca05cc4c30171 0x197c25142518972) (w 0xcf628883158ce6 0x18d4319827d0665 0xb5c173427d868e 0xcce28a8c8885cf))) (q (q (w 0x5da1b9c3b9070d 0x2f820bbc13f04aa 0x446f4387897a 0xec6289851f11c2) (w 0x11fc21c866b0809 0x2f8a202c4e709d2 0x1ae221cc5170cf2 0x123624e849b0c86)) (q (w 0x13fa247cb471795 0x1a40cd43a5874a 0xe5428788e28337 0x1a5402388eb0d9a) (w 0xde41e28b908923 0x124446b84958cea 0x18641b44491872a 0x128e1f08ab2893b))))) (q (q (q (q (w 0xec40b682510af5 0x94634a804711d6 0xec635a83c51a09 0x18241d844b18c0e) (w 0x19d452e834f0156 0x186c56f84530c8a 0x23ac345839506d2 0x1f21b4c695008e)) (q (w 0xe5433a83690962 0x238c34a804711d6 0x124446e85c704a2 0x1a5402388eb11ca) (w 0x13c41ca8cfe80fb 0xe5624e807c86d3 0x2cba1d8c67506f1 0x12c633a83b1078a))) (q (q (w 0xbfa259c6750535 0x12de33382ff8d16 0x13a2260c34d0311 0x121420144c78e5a) (w 0xcbc469402b8056 0x1aec34983c0890b 0x9bc0c443c18c66 0x11d41224189868e)) (q (w 0x2a3a122c4df09ba 0xffc2d4426f89a2 0x231a104c66d0412 0x246a1ffc8c5006a) (w 0x11d6176883115a2 0x13964ac803512c9 0x5a276c6751619 0x93405a40178cba)))) (q (q (q (w 0x5fe335817e816b 0x11c21c3c5d1070d 0x171c5ee447189a6 0x9f60c4827c89df) (w 0x1b92169c2d105a5 0x19ac07544f787ca 0xe62df803881d7 0xc320f0c5bf03c1)) (q (w 0x19e4024430d81b6 0x13e62e0894c8093 0x9ca27dc5c111e9 0xc4c35f451594c6) (w 0x1a4411f8223061e 0x100c004800d004e 0x80c31a84b9097e 0x3841608605031a))) (q (q (w 0x6362dc824b01de 0x135c000811902ba 0x180c11a86b6861f 0x169a11ac62d0c66) (w 0x8d425f8403046e 0x2435d863f0c96 0x135c14c82231536 0x74c0be42358d82)) (q (w 0x3f419f4237819a 0x52c11b8a671636 0x90c5f9834d071a 0x1aec22681eb040a) (w 0x44201808d0d22 0xd425c84bf0992 0x13ec07080ef0b72 0xcc1c78643061e))))))) (q (q (q (q (q (q (w 0x4640c686c1050a 0x2400784d70002 0x265c19f8b1a801f 0x11d43ae898d060e) (w 0xb442c081d3046f 0x169c0f582050486 0x180c31f864b0806 0x24007862d0782)) (q (w 0x38407785b9006a 0xcc1c7830f09f6 0x4640c686c1050a 0x11aa007c4d70002) (w 0xb2405043138b82 0x12e42528633053e 0xb4401a82368143 0x81c1218467049e))) (q (q (w 0x38407781eb040a 0x408c831309f6 0xe042608bf2846f 0x192c11b85a70806) (w 0xc4c34886bb0c7e 0x3c21188c10142 0xe3c0198285046a 0x16e427886c10c86)) (q (w 0x135c0c680e101de 0x3e0008119061e 0x2272050c5c110e5 0xd441886c9125e) (w 0xc0c48d423581b2 0xd400080a1046a 0xac0bd40a185a2 0x2fcc32b802d0b4e)))) (q (q (q (w 0xae1a3834d0546 0xbec016865717e5 0xac05082430cda 0xc3c27d80e10b72) (w 0xa1401986190626 0x2ac1a58347069a 0x135c0c6800f0c36 0x5e2015c0010232)) (q (w 0x2840eb808d03a6 0xac10282070486 0xcc142834d068e 0xc3c27d80e101de) (w 0x634007861b0156 0xae000811909ae 0x5142c081df0141 0x18845f981190292))) (q (q (w 0x81c12184030b42 0x38407785b9040a 0x186c055830f09f6 0x18fc00786190626) (w 0xac58c864d0c96 0x408c84d7031a 0x188c0048bc6805b 0x11342d18403004e)) (q (w 0x2c6431f864b005a 0x3bc18785b90056 0x426b818d01c2 0x3e007861b0232) (w 0x74c0e480a10485 0xc3c27d8581064e 0x38425f846f058e 0x46400080ef001e))))) (q (q (q (q (w 0xf6c1aa87e6801f 0x6444b4402787b2 0x2434007890e8057 0x2d04116402d9232) (w 0x23619488dc8067 0x259a02dc1bd00b5 0x147c289895b001e 0x3be19480468143)) (q (w 0x259a0a2c4bf0111 0x22040f1886102e2 0x30940e9812103ba 0x12141908905113a) (w 0xca4476832d1236 0xaa414080548293 0x31c150814b0156 0x1aec35f8199069e))) (q (q (w 0x23c4268869117e6 0x15ec24686730112 0x14442bd84bf0a22 0xa22063c5110afe) (w 0x172c65f4171862e 0x20bc0e9883082f3 0x1da429580ef0afe 0x5ee1f284850b96)) (q (w 0x124c0c6c4771139 0x25e20bdc17b01de 0x5220bdc17b090e 0x159c4bc414988ee) (w 0x124c0bd894d039a 0xc8419689051236 0x259c33880ef090a 0x6340a4895b018e)))) (q (q (q (w 0x3be03b873e818f 0x9ca0a4c0690915 0x5ee2c6889f0c2a 0x260a0c6c4b5146d) (w 0x2dd20ccc0c7001e 0x260c0cc89710656 0x78e2e188d2839b 0x7364c18001039a)) (q (w 0x25e44a6865f0b31 0x234c0e685bf0b8a 0xcb448d42058b72 0x8bc00e8244840f) (w 0x263439c87bb16da 0xbc43ae87610ec6 0xb4409c8219146e 0x105c2cc894c803b))) (q (q (w 0x2f241334235839a 0xcb43b4891b198e 0x7b40f88139073e 0x25fc49d823501ee) (w 0x1b5c0f989790b9e 0x81a11bc2d1039a 0x7b44bf8cc70076 0x81e49d81f10dc2)) (q (w 0x128c122ccad1309 0x1da43b689dd1512 0x3dc0c08237040e 0x4e449d897f046a) (w 0x1b5c0cc897105a2 0x7cc4bc85cf03e2 0x2b244a64235839a 0x11342c385b30822)))))) (q (q (q (q (q (w 0x228c26d83df0b4e 0x27743fc8a89130e 0x81c3b4876b0eda 0x173c11a80d31702) (w 0x7ac36b81f312f2 0x8140e6893b12fe 0xb4409c88d30432 0x81e0cc897111da)) (q (w 0x1b8419681591235 0xbb4178822d01b6 0x1da43b58a2b0e72 0x8140e6893b12fe) (w 0xb4409c88d30432 0xea0acc20711da 0x25fc196891b06be 0xcb463e891a846b))) (q (q (w 0x29f43b08739045a 0x25fc06d86e1046a 0x91c12942359276 0x7211bc3e707c2) (w 0x295c39c823705a6 0x28dc178875d0ec2 0x25fc0ac8cc7046a 0x86410281cd1276)) (q (w 0x23b4168813911a6 0x4e6103819912e2 0x34c20b85670039 0x81c09c80f716da) (w 0xb4410288d30432 0xca40e6401d91da 0x1a4435f401d803a 0x7419089048273)))) (q (q (q (w 0x760e6832f039a 0x566032805f0fa9 0xca44c180a10afd 0x11fc2bd40a18392) (w 0x66628f80ed09ce 0x16aa0e6c2930599 0x73431886330b3a 0x1b04321805509d6)) (q (w 0x12e428f8619194a 0x664044866f01da 0x28419383190426 0x260a050c9710646) (w 0x666194891b0d9a 0xc8c5ba41cd8646 0x2860e680a0840f 0x26720e6c20712e1))) (q (q (w 0x81e289810709a6 0x744b38c070399 0xc2a11ac0a112b6 0x234c48d83970432) (w 0x19f4414876f0646 0x434088889d120a 0x259c19381e301e2 0x8de050895b003a)) (q (w 0x2674329843d0d75 0x73433a8513046e 0x2844ad801d12ce 0x13bc1048978848f) (w 0x10c027815900e6 0x25341038327025a 0x102c4ce8657046a 0x91c044857d09fe))))) (q (q (q (q (w 0x144c33a823711e2 0x2844ad801d12ce 0xbe42d44043839a 0x255c26f897907be) (w 0x277454f8043019a 0x8d44a6881f104e 0x15f44ce86570c8a 0x8dc47882470112)) (q (w 0x744b385130cea 0x32c40e680a112b6 0x260a021c32711a6 0x10e02180738652) (w 0x1ff417d873d14ed 0xedc10c8097068e 0x190c35f86150c36 0x194c32c840b0566))) (q (q (w 0x7744ce84ff10c2 0x234c02181e30cea 0x256c00e8967064e 0x1ce48d80730142) (w 0x1ca0acc1210085 0x267432282fd024a 0x744b3851302b2 0x10c0cc89710392)) (q (w 0xc8c56a80a112b6 0x26bc3308c888087 0x1ce46f88dd11d6 0xa942fb8c0311c5) (w 0x1fb412f8b550d8e 0x5ec3fe87f70e7a 0x28645c849111da 0x28446a831b06dd)))) (q (q (q (w 0x139c1ef83f10876 0x2394027849111da 0x1cc03883bb0a8a 0x203426780e3080a) (w 0x26dc46e806900c6 0x17144e8404f91be 0x16da034c4270486 0x2672027c8df009e)) (q (w 0x1074103819307b6 0x22e4007828d11c2 0x170c3d0804f0a52 0x23ac121808b00d2) (w 0x190435d404f8186 0x1ce322817080d3 0x30c47186cb008d 0x11e33d837311ae))) (q (q (w 0x1b12045c54b09b5 0x39408440a186ca 0x185410780a08187 0x28633b85af0b66) (w 0x23aa084c6650961 0x566471804706d2 0x235c47681090729 0x11c47586cd0d8e)) (q (w 0x4260ac88e111c6 0x7a4470415998aa 0x23ac0ac88df001e 0x23b20acc109008e) (w 0x23ac02786c904a2 0x11e46b8109008e 0x11c1dc8a4502b1 0xca023c1090ad2)))))))) (q (q (q (q (q (q (w 0xce108876f0e7a 0x3052027c4bf1705 0x14ec4af410981b2 0x1a2c2dd831082b3) (w 0x2cd419b84da82e3 0x24d41e581f705d2 0xf941a88c9100fa 0x27ec357894f0cd2)) (q (w 0x24945c1846d0c0e 0x16244a0868b0d2a 0x1f63f689dd12be 0x11c080840910ed) (w 0x1abc1bb866914f2 0x16041f283510bee 0x1a2c059807d0306 0x207c3f68cbb1282))) (q (q (w 0x209c54f881d14ae 0x14ec0b8895f0cfa 0x406191804680fb 0xe1a0bdc0d916dd) (w 0x2e0a0c1c18b04b6 0x64e0cb805b17e2 0x3e43a183710db5 0x224c1cd839d01e6)) (q (w 0x4ac07888770326 0x1bac663830902f6 0x32c410c88290ede 0x11c168892512c2) (w 0xe3c66241938646 0x64e19180470326 0x64e0c9832b118d 0x64c0ccc31b11f1)))) (q (q (q (w 0x64c637894e8327 0x1f44b386c9121e 0x295c01c815880fb 0x20a440f881d0fda) (w 0x170c19180470cfa 0xe619588c70332 0x1b34363890f12ce 0x301203ec07d12ba)) (q (w 0x1dc382415981b2 0x17ec57681ef055e 0x1b1c52340778fda 0x1f41dc803912ce) (w 0x1a2c624898e8073 0x263c31183768327 0x188c53c41998d82 0x1a2c22986b50c7e))) (q (q (w 0xbba0e6c1890526 0x3641688361137e 0x259c0e6819883c7 0x66601c890f0d92) (w 0xd4c1e188210f01 0x1f40b881a31392 0x259c0db8893072e 0x73601c890f0d92)) (q (w 0x250433e8b4b06a1 0x1abc30d85f705c6 0x14ec4af868b0192 0x664366895d02e2) (w 0x243c36489670cd2 0x3cc37041998072 0x1bbc16b8307091e 0x8c0fd87290e5e))))) (q (q (q (q (w 0x295c2cb859504b2 0x207c40e876f0fda 0x9fc33e85891052 0x253c4cd80c90bee) (w 0x24944b082250332 0xe5c0b8853b12be 0x1b244b381b71126 0x11c0e68039121e)) (q (w 0xacc0ee88588333 0x1f40e68199118e 0x243c366895d008e 0x186c0b041998072) (w 0x274c0cc88f917ae 0x259c34580470cd2 0x58601c890f0d92 0x177c49a83e51281))) (q (q (w 0xbcc13e881f1872 0x14ec4af85790cfa 0x1b244b3807d02e2 0xe448786cd12ba) (w 0x15ea0ccc16101b2 0x21dc0cc816d009e 0x263c30486b50182 0x199c4a78b7902ba)) (q (w 0x1b344ae867705fe 0xe448786c912ce 0x5c42f08c5c809f 0xe448786c912ce) (w 0x21da0b8c16105a2 0x1b344ae817103a6 0x5c603e8039121e 0x313c1a481931705)))) (q (q (q (w 0x27ec09b84530156 0x5c44a7866714be 0x259c345804f11f2 0x13e01c890f0d92) (w 0x253c52f81d30e15 0x186c5eb88f902e2 0x584172804f0496 0x1b24366896712ba)) (q (w 0xe603e8039121e 0x15fa027c2190161 0x26c12a407d8a12 0x95204dc1bf02de) (w 0xb6417340b1874e 0x259c00e895a826f 0xb441ab8c9a82c3 0x1a7c019863c82df))) (q (q (w 0xd5c07e89490492 0x159c2b585fb0612 0x8642c485bf057e 0x88a0b8c2d103e6) (w 0x19d447841938532 0x6de16284648333 0x6fe43b800f10e9 0x7365c1800f182d)) (q (w 0xe8a0f4c51b13f9 0x5de0e082bd02ee 0x5b20e0c02f12b9 0x31c4b841fb8a22) (w 0x7cc515828a818f 0xbd427087628413 0x15540f9836d01b2 0x6360f9818c8423)))))) (q (q (q (q (w 0x7211ac0bb1289 0x11a11bc035195e 0x17c1ed42438652 0x2eba02fc12d0186) (w 0xd8c60a40c38cc2 0x15942098c42848f 0x11cc24c892f0ac6 0x93e16882fd000a)) (q (w 0x1418381370615 0x12fc592413785fa 0x15441f086e484a3 0x93e249824f0ed2) (w 0x68212dc2df0afd 0x1dbc375803304da 0x7cc16882fd000a 0x141b584508343))) (q (q (w 0x13dc3ca425f85fa 0x36c12f4267887e 0x1ce4546425f81a6 0x9ce00683da84db) (w 0x234a140c98d026d 0x44139428b8d96 0xa36196890a84e7 0x45626981150a01)) (q (w 0xa4e01a8ae30039 0x309214cc67315cd 0xc8445d429f83a6 0x219c023830305a2) (w 0xd4063829f0652 0x333c33f42a18ad2 0x2bfc0af42a98ce6 0x7e445b42af95fa)))) (q (q (q (w 0xf1450941f987d6 0x1a2c01788c70cea 0xaf619688d119d6 0xd4102c6c70409) (w 0xb1619688d10002 0xb2619686c711a1 0xa2400d840b0005 0x234453c84b10c2a)) (q (w 0x1a2c58788cb065a 0xb244698675078a 0xaf446282c5118e 0xffc10280008007) (w 0x135c19688d1118e 0x232c0ac8046840b 0x1b1c4698c7113a6 0xcb446883b10a9a))) (q (q (w 0x56640f89dd040a 0x8140ac85171185 0x234c638801a82b3 0xec40ac867d0d8e) (w 0x6e19688d1040a 0xc00d82bd1189 0x1ad430483788007 0x21bc1ff86750706)) (w 0x37 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,869287093569126429),(2,1491011),(3,1805979735667294212),(6,119860593524869),(7,123703179010133),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,139104664338552),(13,1139516819872391208),(14,138546787311701),(16,2150106273661730055637312314073109),(18,10671595667),(19,7969961794035753451574),(21,107602810669858705757347881),(22,9150598488138068787264),(23,2072663),(25,130870057143776410199203876),(26,16979255381),(28,14362288214),(29,14905446628856175190060),(32,128450951049373550557331463),(33,16912916604),(34,389300641935207681905832873525591345864708),(35,1474612),(36,7261637493191042687327402715840610),(38,74356280566225577106915463),(39,4464607518975018213398),(42,864796144030818462),(45,986392782670373014),(46,262470492295739760873408970758),(47,534853873711934201647246491793),(52,16510787822),(57,9076901584935491059912),(59,8458074321168365905515481684746257),(60,139104864895076),(61,102770059001129490444623892),(62,123709488275616),(66,7563957791726800871560),(68,1135026966690889852),(69,1531292599292960836),(70,136902620020788),(72,104465752809644),(74,16980582607),(75,13208364209914352427049),(76,626473226744594339043553484841),(77,477902286114173899521553211533),(78,7637807818416556523665),(79,89464347903048400192700433),(80,108205871442498522926825542),(81,5030594702179165795957652284956695),(83,74961702823783672702181417),(84,12654934847413067112486),(85,12483674284),(86,11363433064927097757716),(87,1139540460379021462),(88,869299744127836317),(89,15101190304),(90,869289845570257029),(91,14430150837),(92,7563953288127307718796),(93,136905708183753),(95,3099179117818564100100),(96,139100905914525),(97,136903627808964),(98,762647537982355845326043521065),(99,138555176222816),(100,16980025518),(101,9335174033409303806120),(104,59485103004305659197921594096168017924),(110,1098997070630109345),(111,2535563671855190644012429787316228),(112,125357748330601),(117,70126147119328881762795688),(119,1052281676603528315020660416529),(122,1139523418150256797),(125,11363577191111229612061),(128,1581108),(130,30528587007536722740682793),(132,11363577188362450542621),(133,75264709114047156185727048),(137,139104932896936),(138,1108004270018650259),(139,118761685827743),(140,1843401),(141,972895730502197383),(143,30528587007530124731269128),(149,11363757328498919055401),(154,117661570228391),(155,767554863178799545422083964932),(156,16510574782),(157,136904230830134),(158,31435687263672110068056086),(161,3210062261838185570311),(162,9298172442926567243900),(164,7969898751339095310469),(166,127557242003632),(167,136903627808916),(168,139102650802335),(169,3210062265686811811862),(170,824256599485046807),(171,14430150839),(173,12581147871118228906022),(174,1499308),(175,981897982156013608),(176,138552828133500),(177,1603338648727093284),(181,837758051981418645),(182,139103322202328),(183,454893802491289620),(184,309517050082199007642884939817),(186,716158662750683284),(187,869292045533159572),(188,89464237222577361335427080),(189,11363757346091440709661),(191,125908377288905),(192,14647106643980540108804),(193,89468960183616749412098086),(195,309511307094196971351958609949),(196,12819341489),(197,125907840344228),(198,31435797935126603150729236),(200,1603336997244936233),(201,105015575634054),(203,13893116063),(204,120411020517526),(205,116011966808201),(206,2150128559605231334346751075393563),(208,8782545833105299738314094001070109),(210,389300641935232441916208542080267184160785),(215,13208323668172058583081),(217,1026935627428962436),(219,1044947826982265005),(220,1612349146516873289),(221,16980541623),(223,8301998720048258031644),(224,139103255052384),(229,106115489849489),(230,68010121097625910757654649),(234,1607818055877165076),(235,15100780689),(240,130879428319477473730797609),(241,210469454010727376716709494813),(242,74357018553099709866115271),(243,9076784491345179427016),(244,1013427027905683604),(252,257522057164249040121491521541),(253,1139547610023682263),(254,16980541645),(255,1433759),(259,15101255827),(260,1032507282617047744532183425065),(262,6715317451105015078933),(264,37782658488103406317936669),(265,123709756711093),(266,7379508363184359145493),(270,139105000005837),(275,886395596826083335535789154370),(276,1026926276277772352),(277,1603340847750127652),(280,136904567349461),(281,2109551357672841624852033526038545),(282,9187586559574310420552),(283,1531277205459083284),(284,88517128732700),(285,4575283464424686755886),(286,76469022657601429519638569),(288,1139516270989172894),(289,2039860),(290,980551878182744869138680324162),(291,11363757335096324431892),(292,32038895686789422668677150),(295,20771337584984556794027304154340696095),(296,8302016732800856096832),(297,227055460081737),(298,106115557081245),(301,123709554163740),(303,2535563669436711720926666868187157),(304,13134536690777708732457),(305,4464580474287509905446),(306,139101979730077),(307,2109620691987555080316468865605649),(310,128452205711714384043384870),(311,76473634987712128990503090),(312,119860794826885),(313,981900731069595794),(315,124825649627328873090244663),(317,262463237744544753136515039236),(318,127557309030589),(320,1022570511271587882051303555076),(321,626467786025566774630070681732),(322,12819202207),(323,59485103004314122564255748169272541188),(325,1134999471584190504),(326,136902620020800),(327,9150598489233888837662),(328,4612068860133533720605),(329,1531271707766267924),(331,139103590383803),(332,1121516718235771078),(333,135252883529885),(335,16711950493),(336,9187491950988330967080),(337,134704872775837),(340,1121523865061351574),(342,11363649245956488470569),(343,8302016736646596395048),(347,5030547674664027125569636388749432),(348,481940690163900457),(349,1135043453593067585),(351,486444288784637993),(361,13209201877794769248297),(365,15101141149),(366,3726656681889508171817),(367,123705863176220),(368,1337602078234935316),(377,36573843258872979374972948),(379,9113547359708362563741),(383,16980558068),(384,16510189727),(385,562996686222671901),(390,3136275284443835736069),(394,136904567357655),(402,11363649248705133297709),(409,136905573982409),(410,954875284611965063),(412,139100905971886),(413,9335061412629206269980),(414,136904567431383),(416,1697914238821392425),(418,126035017979635242799349786),(423,16510312603),(424,13134568226422340100169),(427,1391667813886107689),(428,9335034403677772824780),(430,544992734214545449),(442,135255903707313),(444,16510361772),(446,1130522268155822230),(450,1008911878036856928),(451,125907840344240),(452,139100905988253),(453,9076770979991910400132),(464,75264081897717705106325636),(465,12953534641),(466,8043753311868068372630),(468,138003206561927),(470,136904567357641),(471,30528587007535073473241129),(472,14429986988),(474,7084207323526202368121),(477,125908377215123),(478,12101532530700479701060),(482,139104731275453),(483,10920940896237092413448),(485,108210962388049907220553796),(487,80273342496835),(488,14647097636781151133702),(489,13208364209914553753607),(490,139102650753183),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(497,126035128835749417312296977),(502,1391665616876118045),(503,11953940565911115702276),(506,70125667467949770584162437),(508,114912388505734),(509,30528513247586423713210409),(510,123709353918621),(512,136347764326487),(515,1026937276696404100),(516,1878047778421514269),(518,1396146124611723286),(523,3210062261838185570326),(524,4464580470439084851220),(527,118761685901447),(528,113263121064070),(530,1098996520874295444),(532,1117016416135872540),(540,118211594494135),(543,99135754568056224505733137),(544,201218077745198),(548,136902083084342),(549,2695489),(550,1112516666678870180),(551,16710631478),(554,454896551404675113),(555,15053020595190753755202),(557,112709740839044),(558,1139531116745236680),(559,139104932782281),(560,113809252466820),(563,120406322233476),(564,135255568162993),(568,1108004270018969747),(573,842261101920100502),(574,15101264079),(577,16711983320),(578,138555176222760),(579,16711983329),(580,123709555400911),(583,108210298305263252065894407),(585,11437373174605322559519),(586,16980304065),(590,16980304079),(593,1531277205324800073),(598,250091696365714678103039680517),(601,118210453299357),(603,16980558037),(605,1013428677173125280),(611,9002970490149545115734),(618,137453651599507),(626,1139547059529613432),(627,118761551593620),(630,123709488275606),(635,1878056576125411401),(636,1135017065582633065),(639,118761685827734),(642,14430052487),(647,15101255881),(650,9298230997419579539653),(665,16710983744),(669,2072805),(684,3726625148993387438100),(691,1400675013140848681),(693,454897650916302889),(706,123709488234689),(709,1868003),(722,1062977070777794724),(725,1135037413527748780),(766,1639370194458083372),(767,1639378441399271468),(777,136904768676053),(779,201218077605934),(782,108202587359051218980012073),(801,1949907),(845,1612355194434920486),(858,16980476092),(864,1949886),(865,9298185943824139460677),(874,1751936540138848260),(877,1787965337157812228),(880,1823994134176776196),(881,1842008532686258180),(884,3514653),(885,3547445),(886,9187541525778134745284),(887,1751958533056086060),(897,1769972931565568044),(909,139104663568468),(910,3547421),(911,3547457),(912,3514655),(913,3547423),(918,119311306784854),(923,3449129),(924,3481897),(925,257515709381291302889053274120),(926,3547433),(929,1783483730447679532),(931,1819512527466643500),(935,14942340130748496445506),(940,229256362475570),(951,3547447),(956,137454927143102),(962,1139534415213011140),(971,125908377215157),(972,3481929),(973,2941257),(976,125909182521477),(977,14610298737421724516418),(978,80273342496875),(980,1026900988382969956),(981,900800198816596040),(989,3514709),(993,1139548161256030396),(997,954843394345042004),(998,864771401797632064),(1002,1134987379439861884),(1006,963850593599782998),(1010,3514721),(1011,819735405523927094),(1014,3416421),(1015,3481957),(1020,3481959),(1029,1008886589873487968),(1034,227057339220018),(1037,139102718173332),(1045,26296534901074886576562205),(1047,126034354072493372836585513),(1048,1134992872366907445),(1049,8449581680390435315848),(1051,3416445),(1052,66527702065188),(1053,1117012568181407864),(1059,1135034664748851407),(1064,1071986467646464175),(1070,267426484283635819374929559620),(1105,123314344747336099095494722),(1127,11474329710398745780265),(1144,1108005919353659542),(1171,9335160492370966266014),(1173,26296424243129542303277076),(1174,67),(1175,26296534923593984560586772),(1177,1098995421160833093),(1178,229253879201812),(1180,1116972980930379896),(1182,262470492037476332793191841836),(1188,11363649245956354228265),(1195,1531279404348022804),(1216,262463237560108839246212947972),(1218,188022797295689),(1220,3383639),(1222,3383607),(1223,16980558014),(1225,65892360838755939798630540),(1226,1396149973036736534),(1228,16980582636),(1229,16980476117),(1230,118761685926038),(1231,118761685926047),(1233,8053588008),(1235,134702322122872),(1240,119305065365576),(1242,119305065463880),(1251,977373484559269928),(1252,16980082869),(1254,1139547611433074904),(1255,1121531562716569813),(1256,8053489704),(1257,16980025517),(1259,119303454752840),(1261,2548021),(1262,3416405),(1264,1139538264443338948),(1266,73753182891143743537709225),(1267,105557411676200),(1268,4295409704),(1272,1026943868463816800),(1277,16980287693),(1279,123709555286176),(1283,1116974629257904180),(1284,16980418748),(1286,14905446628855839596585),(1292,3088693),(1298,1139529467276443796),(1301,3416373),(1304,16980222140),(1305,2793781),(1309,119305065381960),(1311,31435797993682745161973780),(1313,139104932921560),(1321,1139531116677685405),(1323,3383655),(1328,123709555343519),(1332,136903425425460),(1334,136903425425462),(1337,8560262140434176311432),(1342,1387141674270367780),(1345,1396149973036736550),(1347,15101239497),(1350,89464348029142593159110694),(1352,1531277205324603421),(1354,8412616123095850721344),(1358,3468379729264902455318),(1359,3514697),(1360,1531279404817883209),(1364,15975348768584749072392),(1368,972894631594852533),(1372,11437373174605322436639),(1373,139104731644094),(1374,1396146124611698710),(1375,15101255825),(1378,1121524414547656776),(1379,1139547610493419735),(1381,1396198901304148006),(1382,11437274089915827929119),(1383,1108004270019092630),(1384,7084252354570109820981),(1390,9002984003701568995476),(1391,16980304062),(1396,3468402264857574031380),(1401,3394592769464282038292),(1406,123709555335328),(1409,421967748591707827500592728362994609733636),(1416,102767845067537494347546709),(1425,13208337185018053320745),(1426,981897982156210240),(1428,869298093987987615),(1430,15101141185),(1433,869298093987979421),(1446,30528587007531224846876694),(1449,1396220891536703526),(1450,1603340847951945796),(1453,120410953269398),(1459,1139529467276443844),(1461,10920940888539839766533),(1466,138551350992993),(1468,16980558031),(1472,15089819494550180372486),(1474,1116998269093740641),(1483,1117012568382709880),(1485,206716307021865),(1486,1135017063770292289),(1487,1135032457134612545),(1489,1135007168165584950),(1491,2941239),(1493,2109531549725444853037173026586632),(1496,136903627808925),(1498,9297978721614351212598),(1502,1135024760351801409),(1503,136905574121688),(1508,1396151622304153647),(1512,131405062922374),(1514,1116979029250982008),(1519,1108009217821393055),(1522,1108004270018576531),(1523,1121515068900688019),(1527,3726665691837676298313),(1528,15101173920),(1529,14698561690),(1530,37480722203628425615786021),(1531,1098997070630109253),(1536,15200585535083281694728),(1539,123709488177312),(1544,206716306792489),(1545,1121515068766961797),(1546,1387141674270367764),(1548,15101264065),(1549,15101264029),(1550,262463237744553761983627837444),(1552,123709554942109),(1554,16711950496),(1561,139102651064477),(1563,15101239455),(1565,1612420065218281542),(1566,15101264077),(1569,2150158272886700134584118252052486),(1570,1108005919353659527),(1571,15100805265),(1575,1695934),(1576,14430150815),(1578,15101239456),(1582,11363577191111095369757),(1584,120411020517574),(1591,15101239489),(1596,1008926177124515936),(1601,139104731127967),(1604,136905573990601),(1605,4501446939737518915604),(1606,15101141151),(1607,1108004270019068039),(1615,544992735691186196),(1617,51177306242105847302383458256748167174),(1618,15101264017),(1619,1556591),(1622,119687567288493311217205314),(1624,25233924137),(1627,229254349103124),(1629,15101141152),(1630,15101141137),(1632,4464580474287509905449),(1635,1396149973036736553),(1645,869275001425002550),(1649,16980041909),(1650,6004316231099598000573751083728900),(1653,1134999473195065384),(1656,93091014645392451370721300),(1660,855784546461073558),(1667,15100797073),(1674,123158255108150),(1675,138551418126390),(1680,9334903781686459678748),(1682,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33aa0accc4309b9 0xcb446888670036 0xe8c59940038006 0x135c00189c68037) (w 0x81600188c91832 0x57c62283f918c1 0x77c2c28afd097e 0x3c46386750a26)) (q (w 0xcb44688205118a 0x232459680031192 0x106c08b40038006 0x148c1fb80ea840b) (w 0x190c2dc8c3a81d7 0x13fc4ce82a90816 0x232c183858901e2 0x1d7419e898d14ae))) (q (q (w 0xb444978c15118e 0x23442958329008e 0xe5c36586c91192 0xaf6090857e8513) (w 0x159422b42c58a56 0x87c0d286e30ac6 0x2d3415883e30e42 0x35406787690eda)) (q (w 0x124c1cb80fd1056 0x22144248867125e 0x7240ee81d31196 0x2ec2bf85cf1186) (w 0x19c446688bf139e 0xb4419688bd06c6 0xc8445d867b13a2 0x2ec15088c48177)))) (q (q (q (w 0x14ac463802f11a6 0x219c06c82888177 0x1894530829f110a 0xaa432188bb118a) (w 0xb144ce832109da 0x11c19688bd06c6 0x69605d85110652 0x3cc36a883d0d9d)) (q (w 0x263452b8307091e 0x36462e81f90eba 0x16244428867072e 0xabc46581c903a6) (w 0x19ec2b488bf067a 0x16e40fd832d117a 0xc8445d82d1139a 0xca402381a511a6))) (q (q (w 0xa2605d85110ce6 0x49446284cb1449 0x234c0fd82af0512 0x2ee05d8511034a) (w 0x5b424e8c3d02bd 0x2ec46886c911a6 0xe00188bc82bf 0xa0afc51302be)) (q (w 0x57c46341a58d92 0x23440d288d3005e 0x1b3400140bb8176 0x1af2001c0bb1192) (w 0xbfa0afc61b10a2 0xbc463865d0ce6 0x22f4145800311a2 0x232400188d1065a))))) (q (q (q (q (w 0x39c02340038176 0x39e23181e68177 0x11a0d2c0fd082d 0xbec02340ed81da) (w 0x7ee334804683cf 0x11a144c66d008d 0xc64023428b864e 0xaa617283308543)) (q (w 0x11a105c2e50415 0x2ac402342af934e 0xb1619c80468563 0x11a164cb11008d) (w 0x274c02342d799c6 0x5460a8804685b3 0x11a171c9c9008d 0x2dc02342e78f2e))) (q (q (w 0x9061208046816f 0xa0a048c091008d 0xb9410a428385ca 0x32e17280ca842b) (w 0xe82064c0c9008d 0x84c02342e985ca 0x10e02180468427 0x2592023c2e501d5)) (q (w 0x144c07340eb8072 0xe6c1ce874685cb 0x1c370870f0206 0x3641b6892a800f) (w 0xbc601782ba8207 0x273217cc1c317e1 0x2662065c0cb0b9e 0x32c4a982bf0bee)))) (q (q (q (w 0x256419788c50a56 0x2c8a065c9590486 0xbee52b83050c76 0x1aea182ca190559) (w 0x72183c6750d22 0x6fc43f401d806a 0x5f61bf817c806b 0xc220c2c1851505)) (q (w 0xc220dfc21701f2 0x4b20c2c2d1030a 0x18e0318517021e 0x84210bc32d121d) (w 0x1ad44b3421187ca 0x23e2184c35306c6 0xc2422a430b8642 0x231c18582bf0bee))) (q (q (w 0x90c4b2832f12be 0xc264b2821712ca 0xc22187c32d12c9 0x2592184c965090e) (w 0x28ec6444311865e 0x18ba189c9651282 0x44a0c4cabb0312 0x1d82089c9650622)) (q (w 0x26406283bf04da 0x44c4af830b0432 0x231c4b280170d16 0xe4430e40c58622) (w 0x1d744c68a571506 0x86415f82ad0bf6 0x25740628bbc8227 0x197c18940c58612)))))) (q (q (q (q (q (w 0x3142e285bf12be 0x90c18888c712ca 0x3164b2821712ca 0xe418742178072) (w 0x3054481426d921e 0x148c41943098636 0x11a185c3bb0336 0x126c13940478ba2)) (q (w 0x17644f284430902 0x195c29183f70cd6 0xc2c1dd819b099a 0x11e0bf82e7008e) (w 0x5fe26784cd04e5 0x1b240a683751221 0x12c026414d8c32 0x13631f80728097))) (q (q (w 0xbfa01bc0370dc5 0x79414c40738ce2 0x10aa0f2c6730a22 0x1ea14cc3e10956) (w 0x118c0f2407b81b2 0x28c40af80c083cb 0xbfa173c4bd0c0e 0xa185c67503f6)) (q (w 0x3154272430f8656 0xc4e2de83508623 0x10c42158019006d 0xde5da88f68033) (w 0x23ec47b800f11f1 0xc661ab8a7c862f 0x10b2191c67b0189 0xb1c001403f807e)))) (q (q (q (w 0xc9e5d38b22858f 0xca6083810f1271 0x99e2e583e504cd 0x1ef2045c08b0039) (w 0xcc614980591552 0x202a030c0610005 0x177400143378d8e 0xcf619780028673)) (q (w 0x59219fc2190e75 0x2921a5c6e9030a 0xb0c05a80bd093e 0x19603281db0496) (w 0x29628c810717cd 0x21ea05aca5703c1 0x1ea205ec86b08aa 0x25a20edc7e708aa))) (q (q (w 0x5e2125c8fb08aa 0xd2a161c1f305c2 0xb863ae8763131a 0x17341a0c4110681) (w 0x8f4001434b9822 0xd463038c78847b 0x215a00fc01f017d 0x2fe42c885f001e)) (q (w 0x1eaa1aac5d313c1 0xbc3ee8517047a 0xd4c3e1423d8f52 0x3c418c850306fa) (w 0x159c15f8abd0bee 0x1f7411e80270432 0x7cc1ed83d9005e 0x106211ec0030f52))))) (q (q (q (q (w 0x143401384eb019a 0x7cc11e87cb0cce 0xf5c1ed802f0fba 0xcac00187a90b92) (w 0xcb449c87d5047b 0x16e420c43198202 0x18042d4828303d6 0x2b74066831906aa)) (q (w 0xbc3ee850d004e 0xf74080832d1272 0xa0e3ea866707ae 0x1f5218cc6cd1271) (w 0x142c5b3432b805e 0x1e1440583db0632 0x1f541eb82830f9a 0xa141c32b0fba))) (q (q (w 0x282411e43198bbe 0x1b343e68675078a 0x1f54233828306b2 0xe2a11ec46108b6) (w 0xd64195c6750a26 0xa0c230845b08ce 0x8f63ea823d1016 0x1ea416885671595)) (q (w 0xba401385030432 0xf7419785190006 0x19cc1ed83d907ae 0xa0c1ac823d1076) (w 0x118422d87d508ce 0x8f60098272804f 0x812139c02f0645 0x146c25d42058a2e)))) (q (q (q (w 0x39e33a80e685d3 0x3062039c65d00e5 0x19d4172432f8a26 0xc0633a830085cb) (w 0x72004c00900c9 0x2c404d4065830e 0x2c606d81f88137 0x281a081c1030039)) (q (w 0x73c02f41878592 0x7e6196830880bf 0x1a127c24f0039 0xb040014007925a) (w 0x80610080028583 0xa164c5d30005 0x1b40014309863e 0x1c6038800280db))) (q (q (w 0xa033c0670005 0x80c001431d863a 0x1ae03580028407 0xa145c28b0005) (w 0x8941104003847e 0x82e112820a8443 0xaa211fc2250599 0x9c1854225844a)) (q (w 0x116c230846706b2 0x1b1c013c2830faa 0x169c13c820a8507 0xed213cc65f0dda) (w 0xc3c3e642a98202 0x1f72166c0270d92 0xc2e0138337065e 0x17343d480470f55))))))) (q (q (q (q (q (q (w 0xc2c1da431f8b92 0xed4013430b804e 0x2b40f880d086ab 0xdb406682f505de) (w 0xff428f801509d6 0x1bac52b82831016 0x20a440e83db0822 0x11c33587ab0cfa)) (q (w 0x9c1eb87a5079e 0x2b618582cd063e 0x19f441481a119b5 0xc2c166831f0f4a) (w 0x541aa80ad0f52 0x9c19b83d707fa 0x73200ac0270552 0x1184141880b0656))) (q (q (w 0x5600a845b08ce 0x24e2056c299044d 0x1ea2068c015067a 0x1f9c13c83630226) (w 0xf5c01383210486 0x24e419687cd07ba 0x24e2089c0d1002a 0x76a0d0c0150486)) (q (w 0x1f3401383630642 0x173c06881a1065a 0x5600a89390226 0x9e16082030005) (w 0x246c487845f1215 0xfc11740d1865a 0xfe3ca873500a6 0x13c44a58a3b0749)))) (q (q (q (w 0x1112089c46308b2 0x12220d0c0710632 0x21c0be41cd8a22 0x76e2418968810f) (w 0x185431d8b530ef1 0x263452b80971646 0xc9c66342798432 0xfcc2e88a728507)) (q (w 0x7cc0ea82608553 0x1960d380648583 0x1152166c52d0905 0x5c644430b86c6) (w 0xb344b4830b12e2 0x14b4190824311f6 0xcb4488867b09e2 0xf2c06f4017867a))) (q (q (w 0x2444082813a81bf 0xcf400b8943065a 0x1494241431f8486 0x1aaa193c31f12d2) (w 0x168c24b85f71a4a 0x18dc2c384f5012e 0xa0c05488370ff2 0xec0f587690ed6)) (q (w 0x91c0958a7d1606 0x741b182d10432 0x13d422080968153 0x26344c48a571792) (w 0x2a2195c2d10eba 0x2024370832b0b9e 0x105c0a1818101ee 0x25ac49482d1061a))))) (q (q (q (q (w 0x90c32f84110b8a 0xcb4488832712a2 0x25a419e80171286 0x2200bc13b063e) (w 0xd2c4a140098102 0x23ec1698969008e 0x170c00089510636 0x207452b88290e7a)) (q (w 0x5c4b781011962 0x7044b88385061e 0x6278801712de 0x322c16a8981050d) (w 0x13742fd85430d3a 0x295c3f787bb0456 0xfac3ae87610ec6 0x7cc51f82f507d2))) (q (q (w 0x5e00e85890b7e 0x18d4219843709f9 0xec410186050b4a 0xb1c1c38c7909a2) (w 0x25c4364814d1222 0x27c42dc86750a76 0x2062e089430b86 0x204054c00112b9)) (q (w 0x132c33384248103 0x295c169830e8277 0x19f4414881d0e7a 0x28244b4831b11f6) (w 0xf120a1c1010102 0x4ec4a8414d8cea 0x3054084813b819a 0x70433e88290dd6)))) (q (q (q (w 0xe0c43c83530202 0x50e04081431a2a 0x1062143c40d061d 0x4ac00381f116d6) (w 0x1dbc1688219198e 0x19f441486eb0e7a 0x225418780f301f2 0x13c44b584b301f3)) (q (w 0x254462880f885a7 0x25ac169887902f6 0x19f441486eb09e2 0x19f4414876f050e) (w 0x2a44b88d150202 0x7f207cc1430102 0xa5c2c5414383f6 0x9bc56f817b868e))) (q (q (w 0x50c63c8241124e 0x12740a881fb0542 0x7f64b881c10cea 0x252434d802119e1) (w 0x25ac49489690056 0x207c3f688290dd6 0xd84658881d14ae 0x57419d82570a76)) (q (w 0x20a43b78cc711f6 0x2b7c30a838f1962 0x25a2010c1c1060e 0x7cc37589dd00f6) (w 0x32c41798829103e 0x31e44fd895101b2 0xae0e0849d0042 0x23ec4b483050cf9)))))) (q (q (q (q (q (w 0x28c4132821d06a6 0x8463c802b10f2 0x1274345891103fa 0x2b7a010c9710382) (w 0xa8c17f402b8676 0x7f633a8a53124e 0x12f42ff83131285 0x30540af83d11002)) (q (w 0x28c44a883530182 0x31e423689fb0c0e 0xb44247832503fa 0x24a443c802b11f6) (w 0x1dbc33a849d0d16 0x207c3f688290dd6 0x244433e881d14ae 0xae4b881c10b12))) (q (q (w 0x70407d813b1829 0x19d425b413b86c2 0x9bc1a886ae843b 0xa1c3228438850f) (w 0x31741f282cf1286 0xac09d88fb0812 0x127434589690b16 0x1bac10e89510cea)) (q (w 0x70433e881f1052 0x302015c91112e2 0xb240c488790c36 0xac3008a0900f6) (w 0x20a440f86eb13ba 0x254401086750cfa 0x864b881c1043a 0x904493817b0cb5)))) (q (q (q (w 0x31e42688adf05ae 0x840a881fb0286 0x704345849d0cea 0x3e448886c912e2) (w 0x186c18340218102 0x12740a182c5164a 0x41c5ad402b829a 0x1c4223407b8842)) (q (w 0x141a040c4710842 0x41c04085170842 0x23ba040c67509a6 0x41c28b8c150092) (w 0x1ef43d986eb14ae 0x9f41ef840709c6 0x16242dd80150102 0x153406c83531226))) (q (q (w 0x141a024c90d10da 0x12f4040c421020e 0x185430d80c10092 0x54269849d0312) (w 0x27ec33a81430c0e 0x12418c80808093 0x127433a86070d6a 0xeda024c01509a6)) (q (w 0x1ec1a781470872 0xc1c56f853f0c36 0x19d43458049164a 0x14ec00a84d3093a) (w 0x3642a68c9e8093 0x324436890d00f7 0xc1c30d84d5096e 0x244c2e486750d16))))) (q (q (q (q (w 0x172403d40818a76 0xab450c8b9a80f7 0x28c413283531a42 0x50c486807b10da) (w 0x1240408b2513f6 0x5429d849d1226 0x20637582ac8093 0x122064c14d1461)) (q (w 0xc3c1144049892a 0x263440e867d0b86 0x3c456f838f132a 0x3e601780390d9a) (w 0x1ac1d882010005 0x170c0708229058e 0xe3c660406b8b72 0x191417f40e195be))) (q (q (w 0x127433a84210a0e 0x3413883f4820f 0x41c28b831911e2 0x64c03580e100ce) (w 0x1ae24e867515be 0xf40f680f3000d 0xa9404b804f045a 0x1cf431686350c2a)) (q (w 0x331c10c881d14ae 0xf633e88290ede 0xc4c0b183cb17e9 0x3e4035404f8b12) (w 0xbc01c80490a76 0x23ba035c0210d9a 0xbc01c806b092a 0x2d6a035c0210d9a)))) (q (q (q (w 0x134421c81110842 0xbf44f440e1893a 0x244c486886d00f6 0x384006826513f6) (w 0x38400680c9093a 0x12429d849d00d6 0x84366802f0072 0x9bc1d8824080d7)) (q (w 0x7ec16c8143001a 0x19d42c5806b02a2 0xe4024853b093a 0x12601086cd005e) (w 0x1ae01784950071 0x2d641480b51039 0x21b2064c9150cfa 0x266c486807b015e))) (q (q (w 0x23bc08e88390bee 0x2d5203dc1f30192 0x11b425e85ff152a 0x7f4060801102be) (w 0x7dc1e8886d1002 0x1fb453e8c150212 0x19f4414881f0dd6 0x1ad41a989e705fa)) (q (w 0x241c01886750d16 0x1274489822900f6 0x249c1a6853e8063 0x442688adf02ba) (w 0xc430486070602 0x14ec24e86750d16 0xc401582e28063 0x124035821d121a)))))))) (q (q (q (q (q (q (q (w 0x1b1c366802f0072 0x2d4021402b8042 0xc668b897f1736 0x104418d835d1209) (w 0xc44bc8047129a 0x241405a8cb08063 0xc2024c1010636 0x1b34136895b0b86)) (q (w 0x84363802b16ea 0x11c02489788063 0x1264ad897f129a 0x2b3c3b780f10819) (w 0x55c2868829120a 0x12433a81011822 0x2dd4363803112b6 0xf2018c0210056))) (q (q (w 0x25342348629061a 0x60c301889d079a 0x22425981d104aa 0x102c5488b5b1102) (w 0x185430d86190b6a 0xe3c20680f10d82 0x1cf44ee8a5712f2 0x207405a82630ede)) (q (w 0x32c410c8829103e 0xc6c48282d10b86 0x19d400e897f0202 0x1b1c01884d702c2) (w 0xc3c010802b16ea 0x86010802b16ea 0x143c17f85130099 0xe40108675093a)))) (q (q (q (w 0x11f40a2402b805e 0x1b2428982e50af6 0x942018c02b0042 0x144c172857b08fa) (w 0x52018c0210062 0xc201ec7a10a0a 0xb2018c0210a1e 0x19ec01881610d92)) (q (w 0x2fda024c02b0042 0x129c25f842b02fe 0x147c026c47d0af6 0x209c54f84110042) (w 0x19ac01880390cfa 0x18fc034406b8092 0x124010851f009a 0x18544138a9f0822))) (q (q (w 0x295c03589790372 0xe427c867d103a 0xac364894d0062 0x9340ae88ee80d3) (w 0x3340b586eb182a 0x15fc02684e90f3a 0x2c94348817f0a7e 0x8423e857b097e)) (q (w 0x2c0d984e6809b 0x19ac1a7814b02d6 0x14fc1b6804d0c7e 0x2c940bf82130d22) (w 0x96c0e981c9097e 0x147c23e857f0af6 0xac48d890b0042 0xc401c84110092))))) (q (q (q (q (w 0x2e034890b0b82 0x840058a870091 0x7a409282e88017 0xc614a823e8057) (w 0x2a024c51f1949 0x4400a404d861e 0x2fc2006c00d0026 0xcbc010401183b2)) (q (w 0xd0449f40138016 0xe418b800f0cfa 0x15a402685c30026 0x31bc005400f8042) (w 0x32007c021001e 0xc6c00740138972 0x77c0108cbb0016 0x52005c00b0042))) (q (q (w 0x62007c06100ce 0x13f200cc0d309b2 0x1b0432983a917a2 0x32010c6750d7e) (w 0x181c0064039987a 0x144c60d404d83fa 0x313c09c800c80c3 0x1a633a82fe80cf)) (q (w 0x1ae1c78ca704ed 0x12740fe82e70019 0x3203dc6750d16 0x145c102810d0332) (w 0x1ad4304815c8113 0x27400640af8712 0x3204ec1c500b6 0x2d624e8143060e)))) (q (q (q (w 0x9e2064c55d02b1 0x140427f86530816 0xa7411040e18cea 0x12e02586c519f2) (w 0x38620680f101c1 0x10e427f86590095 0x1e8a025c1110cea 0x14c02e40f98d06)) (q (w 0x176168812a80a7 0xb1201ec2070079 0x2d650480b50c36 0x212083c9fb0019) (w 0x30cc43c4085839e 0x4761b1836112e2 0x10ba092c36315a1 0x2662029c42b00a6))) (q (q (w 0x2b1a026c49d009a 0x13a095c3390a32 0x1d843ca87f70fde 0x13e1f282ef126a) (w 0x2e0400c879b07a5 0x228c3a7880f0c2e 0x8ea00cc5490a82 0x1d641e181950686)) (q (w 0x1e743ca871f0e46 0x103c049842b10ba 0xe5c42f804f0032 0x57c44d84c30b12) (w 0xd4c060827f07aa 0xb441f286071462 0x240c4bb883b1296 0x14ec24e807b03fa)))))) (q (q (q (q (q (w 0x24dc33a868b015e 0x15d42b9812b12f6 0x150434a83b90ada 0x16f44a5404f8a92) (w 0x2bc29d807b12ee 0x4ac02783b90127 0x30610e8958809f 0xc24026404f809e)) (q (w 0x302026c04f0772 0xcf4026887f0a9a 0x13e19c8ac6809b 0x1e8a095c04d0575) (w 0x1b2c242413b881e 0x642026c04d0256 0x260a095c1f303aa 0x1ea0a2c6cb043a))) (q (q (w 0x3044c1407b815e 0x2f2400c40c18d96 0xb441fd856702de 0x1ec48189771296) (w 0x15cc04980af0a76 0x260c060854d10fe 0x1341dc897b126e 0x1cc4ad40198d96)) (q (w 0x24e36580191762 0x1cc4ad823112f1 0xf7c066812a8183 0x256c41880c3029e) (w 0x13404980c100e6 0x632049c0190d96 0x2043f940c18b7e 0x51e28c83148103)))) (q (q (q (w 0x15cc21583d10275 0x1fc43f68a9f007e 0x1b0c4a681910182 0x16fc0f9897f125a) (w 0x3062a0854912f2 0x8642b38acd1139 0xc843228037133e 0x51c4bc80c10666)) (q (w 0x24c26b851900e6 0x6602686cb0032 0x73401c850f03c9 0x120c12540378a22) (w 0xcf428c83630642 0xa7c00c8073018e 0x4ac11889688073 0x33419e83df023a))) (q (q (w 0xdc4a880c3029e 0x173c2ac8968809b 0x146422f8ac71286 0x31c02780c701b2) (w 0xdc28c88790aaa 0xe600c8039009a 0x70c05982f90019 0x13e18e8902809b)) (q (w 0x131425f80e70019 0x144c049c57b08fa 0xe4061c96f0183 0x152c48d40198032) (w 0x260a01cc90d1222 0x47600c8919092a 0x20209dc0191345 0x4ec15f81910d52))))) (q (q (q (q (w 0x240c33583df12ee 0x3a418d84c709ce 0x256443f84cb0e5a 0x25bc08e854b0a9e) (w 0xcbc00c891909e2 0x52040c0191232 0x53c60980e3191e 0x21b42a6890d0996)) (q (w 0x6448885190ce6 0xe2071c081065a 0xcb40718bb100e6 0x20401b80190102) (w 0xd6c1b587428033 0xe6041817c806f 0xecc4cf86530095 0xfb4084404b8a2e))) (q (q (w 0x33417081f88103 0x132c00c866b09d2 0x260c1b684f10e5a 0x314444d81a9043a) (w 0x25da041c87f12de 0x268c10c808308aa 0x21fc10e898306da 0x260a041c9031232)) (q (w 0x2041a9836d1412 0x3644d1816f12ee 0x25bc43f808312b2 0xcbc48c831b1206) (w 0x2044ac40839232 0x20c43f8361028a 0x51404140818186 0x12a41de40c392de)))) (q (q (q (w 0x206040804e81c7 0x252c04082c100f1 0x256406c808306c2 0x25bc15d887f0186) (w 0xad203cc0c10106 0x1d0c3aa86db00ea 0x87c1e1825d0e06 0x6141cb81330262)) (q (w 0x1d61688bc906c2 0x45425e83f51271 0x19d428b811b0112 0x5a2040c0710632) (w 0x1ba43bf816500ea 0x1d743b18a2b131a 0x5144ac80d901f6 0xd844bd89370032))) (q (q (w 0x226c027887f036a 0x25bc04180790102 0x4540cd82a8809f 0x2b3444d899f0112) (w 0x5bc3ae8977131a 0x5144ac80d901f6 0x1e428b887f0432 0x9d411f40758cea)) (q (w 0x62c504838700de 0xa9c546406f8552 0x4c43ff827b0dde 0x5a413585ff0266) (w 0x1fbc374822b02ca 0x1d843b183eb0e72 0x7cc2df8cf10256 0x181c0af806f12ee))))))) (q (q (q (q (q (q (w 0x25ec49b86950d16 0x36423683610772 0x20ec0a289590576 0x44c0cc889b172e) (w 0x1d448181110096 0x20c0da8675009e 0x145c213887f0032 0x1e4287896f00f2)) (q (w 0x74401c83788097 0x32201cc1290cea 0x15dc1f08415081e 0x1e643f2843f085e) (w 0x1da43b5876d13ba 0x6b425780590b8a 0x1740f88006809f 0x1fa439e86eb045e))) (q (q (w 0x6fc0c780f30aee 0x6b40278cc7081a 0x8642e28059095e 0xe442f404f85a2) (w 0x13c42868959009e 0x226c4bd89370032 0x260c18d89030966 0xde201cc04b092a)) (q (w 0x1404194806f810e 0x19d40e880e90996 0x1404269805e80eb 0x21420f883a80bf) (w 0xde203ccbd5024e 0x1e402f83290012 0x2564027885f0596 0x260c01c80e700ea)))) (q (q (q (w 0x226c18d8903092a 0x24644d186750966 0x25ec49b801909e2 0x20ea004c94b0096) (w 0x12745298c8301ea 0x43423d82bb0cea 0xdec4934039837a 0x2bc0fe883b1462)) (q (w 0x1b2c33a8983093a 0x13c01c804a809f 0x25bc00483b90096 0x5bc15489768013) (w 0xc6c48180cd024e 0x2f9449c40398a2e 0x52441d803900c6 0x268c21381130332))) (q (q (w 0x246433a81d10a2e 0x1ba01cc0090096 0xe4087832917aa 0x12c48c81d10cea) (w 0x12c03d82ba8073 0xe400483b912de 0x260a004c04b00c2 0x23f201cc6cb0a76)) (q (w 0x1274083404b8642 0x146406e807c809f 0xbb2031c6610996 0xb445d8812506ae) (w 0x244c477891b03e6 0x2b32037c321065a 0x22744bc80758ace 0x2e8c03cc6cb0432))))) (q (q (q (q (w 0x13c19c806f00f7 0x120c62883210c26 0x1122037c51901ce 0x13dc3f987f703c2) (w 0x2454486891304c2 0xa0a03ec32d1216 0x45c010840b071e 0x2e7c2c485bf00f2)) (q (w 0x120c037807d00e6 0x264a03cc519067a 0x434087801500fe 0x83442681cf00be) (w 0x23f42ac8267019a 0x39c052867311ea 0x29b428c833d0906 0x331a00ac06f00f2))) (q (q (w 0x23ec1cb8363119e 0x225406381db1222 0xcb4628804f00c6 0xc8428c833d01ce) (w 0x159c07087ea809f 0x244c47785c504c2 0x78a02fc90b121a 0x21ec0d882b3071e)) (q (w 0x2afc030885b0042 0x17c4a989690096 0x120c19e8321009e 0x21aa031c519065a) (w 0x23ec47a821100c2 0xd8c031845514da 0x13c02f8073018e 0x120c19e8321002a)))) (q (q (q (w 0x1a00ac32d0a32 0x2c42fd840d01a6 0x5bc16881bf0ad6 0x16fc2c482bf0ace) (w 0x244c48688ef1116 0x2672003c0d1122a 0x1d2027cc070242 0x225447d805f8432)) (q (w 0x1c03d804f03b6 0x184c1908645133e 0x176c6448483067a 0xcb400a842708be) (w 0x13c400c80090a32 0x1c2008964800f 0x4600882b68013 0x19dc1d982f900cd))) (q (q (w 0x661688416802b 0x25944a5831b1206 0x644b2404f800e 0x66481894b000e) (w 0x136c09c83df0899 0x17440c589591076 0x29f44bb81eb008e 0x1da451589dd055a)) (q (w 0x65c18d8903081a 0x158444d856d0756 0x18e027800712ca 0x1c4b282191539) (w 0x18c18d890305a2 0x3002031c9191346 0x16420885c504a6 0x7fc12a4067895e)))))) (q (q (q (q (q (w 0x21fc07481771652 0x71c2a5854f12b2 0x59c23c845680df 0x14c5b5801f0dc6) (w 0x2a7c0fc8a7d0856 0x1fec39e86eb0e3a 0x171410c80970ffa 0x67c360812f0c2a)) (q (w 0x157c279856f0ae2 0x3c44bd89370ab6 0xeac0e380ff01ee 0xc6c48180fd1136) (w 0x1aaa00fc00712ca 0xfbc2fe80e301f2 0x5fc499842a80a7 0x19ac029846d0956))) (q (q (w 0x25dc4bd893709ae 0x27404d80b880a7 0x256406c887f04aa 0x1b6c3c487ff00a6) (w 0x72c0668b6b0daa 0x1e4c42f81f900ba 0x115441a87330eba 0x171410c825300ce)) (q (w 0xeac037801f0822 0x3c449b894b032e 0x71c07f80f71346 0xc6c48180fd1136) (w 0x2464003896500c6 0x1a5c40a401f8012 0xab415f85890eba 0x3940b9405385a2)))) (q (q (q (w 0xf241058029027e 0xe1c0c581b70746 0xc0c43f805b1076 0x25dc02385d112b2) (w 0x7c0cb83ab00a6 0x3f444d81c70012 0x259418d890305a2 0x18c0788919000e)) (q (w 0xbdc14d401f9346 0x226c00dc3ab0036 0x19c42f40298ac2 0x3f402740538396) (w 0x240c01480531136 0xdb443f830f0636 0x1c4b2894b0012 0x13e00f83531232))) (q (q (w 0x14e574825f1539 0x16e30e8ba70819 0x16a02ec1771651 0x25dc02e889b01fa) (w 0xc3c4b2804701d2 0x1c0e8831b1206 0x6e00d891880b7 0x6c44d80fd00a5)) (q (w 0xb4402d89590a96 0xc3c014831b1206 0xdb41ad836b10fe 0x7c1a9804f0012) (w 0x1c4b2897b1232 0x135c38d81ba8013 0x259417880088037 0x30dc4b74009800e))))) (q (q (q (q (w 0x83c020401f8012 0xc209808f00a2 0xa62c682c91946 0x24f40ce86850689) (w 0x1594014897707c6 0x217c02282ab0ac6 0x25ec49b812d03ba 0xe5c168800912de)) (q (w 0x1c84152876b01fa 0x35406780cd0eda 0x29f412c81eb048e 0x260c24987691456) (w 0x268c4158361005e 0xa600389651206 0x24dc4bb83e3044d 0x19ac27440419296))) (q (q (w 0x1142b185650082 0x3c03684cf10be 0x25bc28f897b126e 0x1fe407e83970012) (w 0x3343b687210ed6 0x29f412c824701aa 0x260c24987691456 0x226c4158361005e)) (q (w 0x259448189a3003e 0xaf40144041800e 0x252c00f889b0082 0x7e004896f0a3e) (w 0x7c014cc1b10fd 0x7e004896f0a3e 0x181411183350b49 0x9e16480270406)))) (q (q (q (w 0x741238a3312ad 0x1340a081748083 0x9c4bb8041019a 0x7fc11c847b0156) (w 0x25ec127889b05f2 0x21fc004896f06c6 0xb444d1894b0606 0x7c4ac801d1206)) (q (w 0x9e091800712ca 0x21fc0138025001d 0x93c44d82d10606 0x268c00e836312f6) (w 0x259400f89591206 0x21fc610894b000e 0xd8c12783031136 0x252c00f8959003a))) (q (q (w 0x244b7896512f6 0x240c4d182d1000e 0x244b78c8d001f 0xc2508134803f) (w 0xbc15281eb0a2a 0x28ac1b0882b14fa 0x11c21484930ed2 0x1c426284470342)) (q (w 0x25bc00785290632 0x268c00f889b0012 0xe00389651206 0x40c43f81d313fd) (w 0x226c1cb800312b2 0x268c0078529003e 0x25bc00389651206 0xcfa001c31d0012))))))))) (q (q (q (q (q (q (q (w 0x29c415400f8822 0x147c001800712ca 0x31bc48c8c371136 0x147c014800912de) (w 0x7e481800912de 0x461d581970021 0x226a00cc0190005 0x6407880fd0022)) (q (w 0xb44181887f03a6 0x7c4ac801d1206 0x244b7800712ca 0xacc2e2800e8023) (w 0x217c253800f80b2 0x89200ccd070b02 0xc6c008c0030022 0x226c1078154803f))) (q (q (w 0x1941988af3059e 0x256406c85550606 0x1c4b2851f004b 0x21fc008800912de) (w 0xc159894b0b8a 0x1cd2013c01f1232 0x15fa014c1790412 0x5fc5f984e902d6)) (q (w 0x57425f824d1076 0xa44bb866b0af6 0x21fc1b08011186e 0xc159894b00b2) (w 0x25bc23e801f1232 0x260c01380250012 0x440038965005e 0xacc4a585c510fe)))) (q (q (q (w 0x9600f89190006 0x28200dc01b09c9 0x226c3fb80f10766 0x19465b8af30c76) (w 0x256406c85550606 0x1714012885f0092 0x25bc00189650822 0x7c48c894b0012)) (q (w 0x4400d898310fe 0x112c1e1401b800e 0x10442e2838f085e 0x129c41d86910d7e) (w 0x6ac059858117e2 0xc4b280590566 0xc444c183631296 0x19dc18d8919000e))) (q (q (w 0x74c00880151136 0xe004896f0036 0x6c00181d710bd 0x25bc08c800912de) (w 0xcb448940038012 0x46196890c8013 0x222a00ac2d10349 0x254a00dc015065a)) (q (w 0x241200fc527075a 0xe3c4c7402584e6 0xa628e857e804f 0x8d402385cf0215) (w 0x11636581608083 0x922026c33d0005 0xebc13487fd0066 0x7cc22a82bf035e))))) (q (q (q (q (w 0x23bc00482d1002a 0xcb429283210906 0x31400885330b8a 0x13e0268003000e) (w 0x27ec22e80950019 0x14942418427173e 0x92028c003009e 0xc8402881050d96)) (q (w 0x13c0018007018a 0x9cc0224025809a 0x1c001804f004a 0x1a2c0138098804b) (w 0x25141908b9d11ea 0x19c42418c891216 0x26c4001832d0cc2 0x582013c04d004a))) (q (q (w 0x120c52189530616 0x9c4868ac514da 0x9419689b1009a 0xa2012c0070006) (w 0x31400d80278392 0x124a014c003000e 0x41444b404593b6 0xc0148027002a)) (q (w 0x13400380a9018a 0x2de40b6800c8053 0x1dc60e404f93f6 0xe4c10d80cf01aa) (w 0x47c16187350732 0x164159809f0466 0x74c0ee80bd109a 0x23fc1b1892d0346)))) (q (q (q (w 0x16240f98007018a 0x9c444857f11fa 0x112402780c70642 0x2efc2dc8029065a) (w 0x198402686710906 0x1c01280a90a3a 0x11444740298006 0x7cc1b1802714fa)) (q (w 0x10419c890b018e 0x19c45df8c89009e 0x2a428e8661018a 0xa41968007004a) (w 0x322447a40278006 0x147401480270642 0x1c01280a90cc2 0x120c4a940278006))) (q (q (w 0x3145368011020a 0xc19e852b000e 0xab402288908053 0xa449f801f191a) (w 0xcf406580c706c6 0x2a4013801114da 0x1c0628003004a 0x295c3cc80ac8023)) (q (w 0x1ecc3dc855b0abe 0x10442de8aa117de 0x742a5892d0012 0x213c142809c803f) (w 0x169403386050c06 0x128c0f583df195a 0x28ac4ee8a7d0116 0xc0c436801b0a66)))))) (q (q (q (q (q (w 0x7c2e7832d003a 0xc20b818101e2 0x4402682d1061a 0x6e4968007018a) (w 0x1e543e082990489 0x1f244c2401f8822 0xdc1758cad0066 0x277400d82370946)) (q (w 0x171420b8181003e 0x7449680030a66 0xb4400380c5061a 0x743658011009a) (w 0x6e0088007018a 0x1b2c00d844f0005 0x1c0628011003a 0xc0c16f8c248037))) (q (q (w 0x314008801d05a2 0xc003801b0152 0xa00fc003089e 0x1c00d80a9090e) (w 0x225c61080bc804b 0xbf41b18015004a 0x14ac062801d0522 0xc008804d003e)) (q (w 0x414003801b0152 0x1c062801f009a 0x54241804a802b 0x6c05480030a56) (w 0x1fdc06f4015800e 0x20bc01f85510f2a 0xb7415c80d301b6 0x15641f281f30b12)))) (q (q (q (w 0xd8c20885c5002a 0x4400e804d003e 0x2a200ac007018a 0xb34004401b8d96) (w 0x260018015051a 0xc8447a82cd11f9 0x43658008803f 0x4400380c5003a)) (q (w 0x1340b884488013 0xcb4008801d0a66 0x2400380c50006 0x4400e80010d96) (w 0x21b2000c007018a 0x23bc168830305b6 0x4400e828d0642 0x541968007018a))) (q (q (w 0x5a004c0010006 0x24b44a38945042a 0x241b1833d002a 0x1c0628011003a) (w 0x414f852b0906 0x17c43d40258006 0x5a013c29110c6 0x9c00f820d11fe)) (q (w 0xa7c0128c8d0642 0xcf400483630906 0x7400a80010a56 0x31449680030022) (w 0x4a000c00b000e 0x41214003897e 0x410e8042800f 0x10c01782168013))))) (q (q (q (q (w 0x2462004c0010012 0x147c60d40118016 0x56000828a8027 0x5e00080b70189) (w 0x2eaa00dc4f10035 0x16415982190b8a 0x21fc42f81a306ce 0x147c0098ca50afe)) (q (w 0x252c00483970036 0x40808919008e 0x6e4c682fa8027 0x2400081011709) (w 0x226c61b84f10152 0x5400580170026 0x4c15089028027 0x4f2009c0010016))) (q (q (w 0x104410c84170c76 0x8bc011842c802f 0x7e3c9873300ae 0x4e00082430025) (w 0x2462011c0010169 0xe2012c00b0202 0x9600080250016 0x29a2013c00114d1)) (q (w 0x92014c0010026 0x741914025800e 0xce0058958805f 0x79a014c0130052) (w 0x40fd40378002 0xfe00082888073 0xac2020c001055d 0x40c340458002)))) (q (q (q (w 0x12e0008150808f 0x3392026c0010541 0x4120404f8002 0x14e000809080a3) (w 0x10a02bc0010119 0x410940438002 0x17600080ba80b7 0x40202fc00101d9)) (q (w 0x40a140638002 0x196005896e8003 0x10c00e8023042d 0x51c4b7401d8052) (w 0x8e01280a90016 0x6c402c83671755 0x217c43f838f0566 0x171455f80610042))) (q (q (w 0xf400589191296 0x18c10c80070a26 0x69c05383c28043 0x1df416d803506ce) (w 0x226c1cb8ab9131a 0x4c2948007191a 0x5c07e828e807b 0x19e003894b0b8a)) (q (w 0x171400b80f10145 0x174033852b136a 0x129c00780be80bb 0x3f444d8a61194a) (w 0x1c4a585c5002e 0x86400d400f8026 0x164623885e8037 0x1cbc00d8733009e))))))) (q (q (q (q (q (w 0x56c14980d70dc2 0x3fc20882190b1a 0x3f444d81c901ee 0xda00dc5c5002e) (w 0x2ac02981eb0692 0xec5068257045a 0x1ecc00f80470dc2 0xe44035819f0e66)) (q (w 0x7240ff801b071e 0x3fc07e80f71136 0x1714208801701e2 0x14ac4da897b006a) (w 0xfc01e805d001e 0x2c0628219004a 0x8c0108013000a 0x16014801d002a))) (q (q (w 0x8400280070059 0x7400980630046 0x1c4814005802a 0x252a002c0050016) (w 0xbc272400f80ae 0x134002401382c2 0x18c0038918800b 0x14413740178016)) (q (w 0xe424e8001001a 0x192000c04b0cea 0x9c019401b8d96 0x2400d8010803b) (w 0x260038063003a 0x10d431880310949 0x190c02a80450b56 0x32346278619108e)))) (q (q (q (w 0x3426280630092 0x1400a805b0056 0x3c026805f1036 0x242b489d70016) (w 0x1cb4049400d803a 0xa02007c00b018a 0x8cc3be81ef03ea 0xe5c43f83670786)) (q (w 0x74c2e582b301fa 0x260c42f889b0346 0x16044bd89771206 0x12461b881b0006) (w 0x17c02d851f000e 0x3c0058005002a 0x134004800d003a 0x2626b8003802e))) (q (q (w 0x1b2c021858b0001 0x2c4b7891912ca 0x25bc48c82f1000a 0x3628780018016) (w 0x2c4c1804100d1 0x1e0439b83c6801f 0x25dc2e583970786 0x344a580591206)) (q (w 0x2afc42f81b10566 0x2464030887f06ce 0x54000800f0016 0x12fc11e400d800a) (w 0x4345ef8a6111e2 0x144c23e800d1136 0x13400086750016 0x17ec0f780ee801b))))) (q (q (q (w 0x1df43c1898d026e 0xd9c15984ad0786 0x3e00180150aaa 0x69c0078cbd017d) (w 0x226c01a839701fa 0x25dc4bd8c8d05b6 0x252c48180eb0026 0x1400180090016)) (q (w 0xe5c07e8152801f 0x6444d4011802a 0x540e9800b0022 0x4c2aa82dc8023) (w 0x24075800b12ee 0xe00280150006 0x3c00180110069 0x3ac00089191206))) (w 0x134004800b001a 0x63000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h41 h44 h51 h58 h59 h64 h76 h81 h92 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,Z921,Z1758,(R u120 Z2790 120)⟩,⟨⟨Z285,Z3959,Z285,Z285⟩,(R u21 Z1130 21),(R u101 Z1934 101),Z3105⟩,⟨⟨(R Z533 u12 12),Z4060,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1355,(R Z2219 u111 111),Z3399⟩,⟨⟨Z731,Z4159,Z731,Z731⟩,Z1541,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z985 u81 81) u115 115),(R Z1814 u115 115),(R u120 Z2888 120)⟩,⟨⟨(R Z347 u69 69),Z3983,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1996 101),Z3168⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4081,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u92 (R u76 Z1430 76) 92),Z2263,Z3465⟩,⟨(R Z775 u111 111),(R Z1577 u63 63),Z2588,Z3663⟩⟩,⟨⟨⟨Z113,Z3892,Z113,Z113⟩,(R u21 Z1044 21),Z1867,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z420 1),Z4021,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1221 120),Z2052,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨Z648,Z4104,Z648,Z648⟩,(R u21 Z1464 21),Z2330,Z3519⟩,⟨Z806,(R u64 Z1621 64),(R u51 Z2655 51),Z3718⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3916,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1081 21),(R u101 Z1894 101),(R u121 Z2975 121)⟩,⟨⟨(R u76 Z486 76),Z4040,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u121 Z1271 121),(R (R Z2142 u41 41) u58 58),Z3325⟩,⟨⟨Z688,Z4127,Z688,Z688⟩,Z1512,Z2389,Z3568⟩,⟨Z827,Z1723,Z2693,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,Z1763,(R u120 Z2794 120)⟩,⟨⟨Z291,Z3965,Z291,Z291⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R Z3129 u63 63)⟩,⟨⟨(R u76 Z543 76),Z4066,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R Z1365 u28 28) u59 59),Z2250,Z3415⟩,⟨Z740,Z1546,(R u57 (R u51 Z2490 51) 57),Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,Z1822,(R u120 Z2895 120)⟩,⟨⟨Z366,Z3993,Z366,Z366⟩,Z1188,Z2016,Z3178⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4085,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u92 (R u76 Z1436 76) 92),(R u76 Z2267 76),Z3488⟩,⟨Z781,(R u127 Z1588 127),Z2592,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1873 37),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z450 65),Z4025,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1227 120),(R u120 Z2057 120),(R u64 Z3277 64)⟩,⟨⟨Z660,Z4109,Z660,Z660⟩,(R u85 Z1481 85),Z2340,Z3525⟩,⟨(R u76 Z810 76),(R u92 Z1643 92),Z2662,Z3724⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3944,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1085 21),(R u101 Z1901 101),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z498 76),Z4045,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1296,(R Z2166 u110 110),Z3337⟩,⟨⟨Z697,Z4133,Z697,Z697⟩,Z1517,Z2435,Z3574⟩,⟨(R u21 (R u1 Z849 1) 21),Z1729,(R u37 (R u21 Z2716 21) 37),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,(R u51 Z1773 51),Z2799⟩,⟨⟨Z308,Z3970,Z308,Z308⟩,Z1154,(R u37 Z1969 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u76 Z548 76),Z4070,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u92 Z1373 92),Z2255,Z3430⟩,⟨Z744,Z1554,Z2551,Z3641⟩⟩,⟨⟨⟨Z88,Z3871,Z88,Z88⟩,(R Z1014 u28 28),(R Z1844 u44 44),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z377,Z4001,Z377,Z377⟩,Z1196,(R Z2032 u56 56),(R Z3206 u128 128)⟩,⟨⟨Z619,Z4092,Z619,Z619⟩,(R u92 Z1442 92),Z2276,Z3496⟩,⟨Z791,(R u127 Z1597 127),(R (R u51 Z2616 51) u59 59),Z3696⟩⟩,⟨⟨⟨Z148,Z3904,Z148,Z148⟩,(R u85 Z1066 85),(R u37 Z1879 37),(R u121 Z2939 121)⟩,⟨⟨Z466,Z4031,Z466,Z466⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R Z669 u69 69),Z4115,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1496,Z2346,Z3543⟩,⟨(R u76 Z815 76),(R u37 (R u1 Z1666 1) 37),(R u120 Z2685 120),Z3745⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3948,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1105 85),(R u37 Z1907 37),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,(R (R Z1312 u28 28) u58 58),Z2170,Z3351⟩,⟨⟨Z709,Z4139,Z709,Z709⟩,Z1524,(R u64 Z2445 64),Z3591⟩,⟨Z897,Z1749,(R u101 (R u85 Z2742 85) 101),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3841,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u51 Z945 51),(R u51 Z1785 51),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z331,Z3976,Z331,Z331⟩,(R u85 Z1166 85),(R u37 Z1973 37),(R u64 Z3161 64)⟩,⟨⟨Z555,Z4076,Z555,Z555⟩,(R u92 (R u76 Z1423 76) 92),(R u76 Z2259 76),Z3454⟩,⟨Z751,Z1561,(R Z2565 u58 58),Z3656⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u92 Z1026 92),Z1857,(R u57 Z2925 57)⟩,⟨⟨Z403,Z4017,Z403,Z403⟩,(R u120 Z1215 120),(R u120 Z2045 120),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4098,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1456 21),(R Z2299 u41 41),Z3512⟩,⟨(R Z800 u12 12),Z1606,Z2647,Z3712⟩⟩,⟨⟨⟨Z160,Z3908,Z160,Z160⟩,(R u21 Z1077 21),(R u101 Z1889 101),(R u121 Z2944 121)⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,(R u57 Z1251 57),Z2135,Z3319⟩,⟨⟨Z678,Z4121,Z678,Z678⟩,Z1506,Z2353,Z3559⟩,⟨Z819,(R u101 (R u65 Z1698 65) 101),Z2689,Z3752⟩⟩,⟨⟨⟨Z262,Z3952,Z262,Z262⟩,(R u85 Z1109 85),(R u37 Z1912 37),(R u121 Z3041 121)⟩,⟨⟨Z529,Z4055,Z529,Z529⟩,(R u92 Z1328 92),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3384⟩,⟨⟨(R Z721 u110 110),Z4146,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1533,Z2479,Z3610⟩,⟨Z903,Z1753,Z2770,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,Z922,Z1760,(R u120 Z2791 120)⟩,⟨⟨Z287,Z3961,Z287,Z287⟩,(R u21 Z1131 21),(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨⟨(R Z534 u12 12),Z4062,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1358,Z2220,Z3408⟩,⟨⟨Z734,Z4165,Z734,Z734⟩,Z1542,(R (R Z2486 u111 111) u128 128),Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z988 u81 81) u115 115),(R Z1815 u115 115),(R u120 Z2889 120)⟩,⟨⟨(R Z349 u69 69),Z3985,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u64 Z3172 64)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4082,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u92 (R u76 Z1432 76) 92),(R u76 Z2264 76),Z3467⟩,⟨Z777,(R u127 Z1583 127),Z2589,Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3896,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),Z1868,(R u121 Z2932 121)⟩,⟨⟨(R Z429 u41 41),Z4022,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1222,(R u120 Z2053 120),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨Z651,Z4105,Z651,Z651⟩,(R u21 Z1467 21),Z2335,Z3521⟩,⟨Z807,(R Z1627 u28 28),(R u51 Z2656 51),Z3719⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3940,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1082 21),(R u101 Z1895 101),(R u121 Z2976 121)⟩,⟨⟨(R u76 Z489 76),Z4041,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u121 Z1274 121),(R (R Z2143 u44 44) u58 58),Z3327⟩,⟨⟨Z690,Z4128,Z690,Z690⟩,Z1513,Z2395,Z3569⟩,⟨(R u21 (R u1 Z836 1) 21),Z1724,(R Z2697 u115 115),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z930 u81 81),Z1765,(R u120 Z2795 120)⟩,⟨⟨Z293,Z3966,Z293,Z293⟩,(R u21 Z1143 21),(R u37 Z1960 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u76 Z544 76),Z4067,(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R Z1366 u28 28) u59 59),Z2252,Z3424⟩,⟨Z741,Z1547,(R (R Z2537 u81 81) u115 115),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,(R Z1839 u44 44),(R u120 Z2898 120)⟩,⟨⟨Z370,Z3995,Z370,Z370⟩,Z1190,Z2022,(R Z3183 u58 58)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4086,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R u92 (R u76 Z1437 76) 92),(R u76 Z2268 76),Z3489⟩,⟨Z785,(R u127 Z1589 127),Z2593,Z3672⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),(R u37 Z1874 37),(R u121 Z2936 121)⟩,⟨⟨Z455,Z4026,Z455,Z455⟩,(R u120 Z1228 120),(R u121 Z2093 121),(R u64 Z3280 64)⟩,⟨⟨(R Z665 u69 69),Z4111,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1484 85),Z2341,Z3528⟩,⟨Z811,(R u92 Z1644 92),Z2663,Z3733⟩⟩,⟨⟨⟨Z183,Z3945,Z183,Z183⟩,(R u21 Z1086 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2980 121)⟩,⟨⟨(R u76 Z500 76),Z4047,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1305,Z2167,Z3339⟩,⟨⟨Z698,Z4135,Z698,Z698⟩,Z1518,Z2437,Z3577⟩,⟨Z883,Z1732,(R u37 (R u21 Z2719 21) 37),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,Z942,Z1774,Z2804⟩,⟨⟨Z309,Z3971,Z309,Z309⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z550,Z4071,Z550,Z550⟩,(R u92 Z1376 92),(R u76 Z2256 76),Z3445⟩,⟨Z747,Z1556,Z2560,Z3652⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3872,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1015 u28 28),Z1845,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z378,Z4006,Z378,Z378⟩,Z1199,(R Z2034 u56 56),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z621,Z4093,Z621,Z621⟩,Z1447,(R u37 Z2278 37),Z3508⟩,⟨Z792,(R u127 Z1598 127),(R (R u51 Z2618 51) u59 59),Z3707⟩⟩,⟨⟨⟨Z151,Z3905,Z151,Z151⟩,(R u85 Z1068 85),(R u37 Z1880 37),(R u121 Z2940 121)⟩,⟨⟨Z469,Z4032,Z469,Z469⟩,(R u57 Z1242 57),(R u121 Z2106 121),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R Z670 u69 69),Z4116,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1500,Z2347,Z3545⟩,⟨(R u76 Z816 76),(R u37 (R u1 Z1672 1) 37),(R u120 Z2686 120),Z3746⟩⟩,⟨⟨⟨Z190,Z3949,Z190,Z190⟩,(R u85 Z1106 85),(R u37 Z1908 37),(R u121 Z3028 121)⟩,⟨⟨Z524,Z4052,Z524,Z524⟩,(R Z1313 u58 58),Z2188,Z3352⟩,⟨⟨Z718,Z4142,Z718,Z718⟩,Z1525,(R u64 Z2449 64),Z3598⟩,⟨Z898,Z1750,(R u101 (R u85 Z2745 85) 101),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u51 Z946 51),Z1796,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z334,Z3978,Z334,Z334⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R u64 Z3162 64)⟩,⟨⟨Z556,Z4077,Z556,Z556⟩,(R u92 (R u76 Z1426 76) 92),Z2260,Z3456⟩,⟨Z771,Z1565,(R Z2567 u58 58),Z3658⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1029 92),Z1860,(R u57 Z2927 57)⟩,⟨⟨Z404,Z4018,Z404,Z404⟩,Z1216,Z2048,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4099,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1458 21),(R u101 Z2320 101),Z3514⟩,⟨(R Z803 u12 12),Z1608,(R u51 Z2649 51),Z3713⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3910,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R u121 Z2945 121)⟩,⟨⟨Z479,Z4037,Z479,Z479⟩,Z1256,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3321⟩,⟨⟨Z681,Z4122,Z681,Z681⟩,Z1507,Z2383,Z3560⟩,⟨(R u76 Z820 76),(R u101 (R u65 Z1703 65) 101),(R u120 Z2690 120),Z3754⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3953,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),(R u37 Z1913 37),Z3052⟩,⟨⟨Z530,Z4056,Z530,Z530⟩,Z1339,(R (R Z2195 u44 44) u59 59),Z3385⟩,⟨⟨(R Z722 u110 110),Z4156,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1536,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3613⟩,⟨Z904,Z1754,Z2771,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3817,(R u1 Z7 1),(R u1 Z7 1)⟩,Z924,Z1761,(R u120 Z2792 120)⟩,⟨⟨Z288,Z3963,Z288,Z288⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z539 76),Z4063,(R u76 Z539 76),(R u76 Z539 76)⟩,(R (R Z1363 u28 28) u59 59),(R Z2221 u111 111),Z3410⟩,⟨Z736,Z1544,(R (R Z2487 u110 110) u128 128),Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R Z1817 u115 115),(R u120 Z2891 120)⟩,⟨⟨(R Z352 u69 69),Z3987,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1182,(R Z2009 u111 111),(R u64 Z3173 64)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4083,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u92 Z1433 92),(R u76 Z2265 76),Z3469⟩,⟨Z779,(R u127 Z1586 127),Z2590,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1050 21),Z1869,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z437 65),Z4023,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1223 120),(R u120 Z2054 120),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z654,Z4106,Z654,Z654⟩,Z1470,Z2336,Z3522⟩,⟨(R u76 Z808 76),(R u92 Z1633 92),(R u51 Z2657 51),Z3721⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3941,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1083 21),(R u101 Z1896 101),(R u121 Z2977 121)⟩,⟨⟨(R u76 Z496 76),Z4042,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1288,(R Z2164 u110 110),Z3328⟩,⟨⟨Z694,Z4130,Z694,Z694⟩,Z1514,Z2400,Z3570⟩,⟨(R u21 (R u1 Z842 1) 21),Z1726,Z2700,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z932 u81 81),Z1770,Z2796⟩,⟨⟨(R Z296 u69 69),Z3967,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z545 76),Z4068,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1367 u59 59),(R u76 Z2253 76),Z3425⟩,⟨Z742,Z1548,Z2541,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1011 u28 28),(R Z1842 u44 44),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z372,Z3997,Z372,Z372⟩,Z1193,Z2024,Z3193⟩,⟨⟨(R u76 Z613 76),Z4087,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u92 (R u76 Z1439 76) 92),(R u76 Z2269 76),Z3491⟩,⟨Z786,(R u127 Z1592 127),(R u51 Z2610 51),Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u37 Z1875 37),(R u121 Z2937 121)⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,Z1229,(R u121 Z2096 121),(R u64 Z3283 64)⟩,⟨⟨(R Z666 u69 69),Z4112,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1487 85),Z2342,Z3531⟩,⟨Z813,(R Z1656 u128 128),Z2667,Z3735⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3946,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1102,Z1905,(R u121 Z2981 121)⟩,⟨⟨(R u76 Z501 76),Z4048,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1310 u28 28) u58 58),(R Z2168 u110 110),Z3341⟩,⟨⟨Z700,Z4136,Z700,Z700⟩,Z1519,(R u64 Z2438 64),Z3578⟩,⟨Z894,Z1735,(R u37 (R u21 Z2720 21) 37),Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3833,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u51 Z943 51),(R u51 Z1775 51),Z2806⟩,⟨⟨(R Z323 u5 5),Z3972,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1158 85),(R u37 Z1971 37),Z3158⟩,⟨⟨Z551,Z4073,Z551,Z551⟩,Z1393,Z2257,Z3446⟩,⟨Z748,Z1558,(R Z2562 u58 58),Z3653⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1016,Z1847,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z400,Z4011,Z400,Z400⟩,(R Z1205 u56 56),(R Z2035 u56 56),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z622,Z4094,Z622,Z622⟩,(R u21 Z1449 21),(R u37 Z2284 37),Z3509⟩,⟨Z793,(R u127 Z1599 127),(R (R u51 Z2619 51) u59 59),Z3708⟩⟩,⟨⟨⟨Z154,Z3906,Z154,Z154⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1885 37),(R u121 Z2941 121)⟩,⟨⟨Z476,Z4034,Z476,Z476⟩,(R u57 Z1245 57),(R u121 Z2109 121),Z3317⟩,⟨⟨Z671,Z4118,Z671,Z671⟩,Z1501,Z2348,Z3546⟩,⟨Z817,(R u37 (R u1 Z1678 1) 37),Z2687,Z3747⟩⟩,⟨⟨⟨Z258,Z3950,Z258,Z258⟩,(R u85 Z1107 85),(R u37 Z1910 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z525,Z4053,Z525,Z525⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3372⟩,⟨⟨(R Z719 u110 110),Z4143,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1529,(R u64 Z2451 64),Z3603⟩,⟨Z899,Z1751,(R u101 (R u85 Z2746 85) 101),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u51 Z954 51),Z1800,(R u120 Z2842 120)⟩,⟨⟨Z335,Z3979,Z335,Z335⟩,(R u85 Z1168 85),(R u101 Z1987 101),Z3166⟩,⟨⟨Z558,Z4079,Z558,Z558⟩,(R u92 (R u76 Z1428 76) 92),Z2261,Z3458⟩,⟨(R Z772 u111 111),Z1570,Z2579,Z3660⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3887,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1030 92),Z1865,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z405,Z4019,Z405,Z405⟩,(R u120 Z1217 120),(R u120 Z2049 120),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z645,Z4100,Z645,Z645⟩,(R u21 Z1461 21),(R u101 Z2322 101),Z3515⟩,⟨(R u76 Z804 76),(R u64 Z1610 64),(R u51 Z2650 51),Z3715⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3913,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u21 Z1079 21),(R u101 Z1891 101),(R u121 Z2973 121)⟩,⟨⟨(R Z480 u12 12),Z4038,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u121 Z1265 121),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3322⟩,⟨⟨Z683,Z4124,Z683,Z683⟩,Z1510,Z2386,Z3563⟩,⟨(R u76 Z821 76),(R u101 (R u65 Z1704 65) 101),(R u120 Z2691 120),Z3756⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3955,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1111 85),Z1931,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z531,Z4057,Z531,Z531⟩,Z1341,(R Z2217 u111 111),Z3388⟩,⟨⟨(R Z723 u110 110),Z4157,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1539,(R (R Z2483 u110 110) u111 111),Z3614⟩,⟨Z906,Z1755,(R Z2776 u56 56),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,Z1762,(R u120 Z2793 120)⟩,⟨⟨Z290,Z3964,Z290,Z290⟩,(R u21 Z1141 21),Z1958,(R u57 Z3124 57)⟩,⟨⟨(R u76 Z542 76),Z4065,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1364 u28 28) u59 59),(R Z2222 u111 111),Z3412⟩,⟨Z737,Z1545,Z2488,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,Z1818,(R u120 Z2892 120)⟩,⟨⟨Z353,Z3990,Z353,Z353⟩,Z1187,Z2011,(R u64 Z3174 64)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4084,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u92 (R u76 Z1434 76) 92),Z2266,Z3471⟩,⟨Z780,Z1587,Z2591,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3898,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1057 21),Z1870,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z443 65),Z4024,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1226 120),Z2055,(R u64 Z3276 64)⟩,⟨⟨Z657,Z4108,Z657,Z657⟩,(R u85 Z1475 85),Z2339,Z3524⟩,⟨(R u76 Z809 76),(R u92 Z1637 92),Z2661,Z3722⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3943,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1084 21),(R u101 Z1898 101),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z497 76),Z4044,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1294,(R Z2165 u110 110),Z3331⟩,⟨⟨Z695,Z4131,Z695,Z695⟩,Z1516,(R Z2406 u63 63),Z3572⟩,⟨(R u21 (R u1 Z847 1) 21),Z1727,(R u37 (R u21 Z2710 21) 37),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R u51 Z1771 51),Z2797⟩,⟨⟨Z305,Z3969,Z305,Z305⟩,(R u21 Z1145 21),(R u37 Z1962 37),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z547 76),Z4069,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u92 Z1372 92),Z2254,Z3427⟩,⟨Z743,Z1553,Z2547,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3870,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1013 u28 28),(R Z1843 u44 44),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z375,Z3999,Z375,Z375⟩,Z1194,Z2029,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,(R u92 (R u76 Z1440 76) 92),Z2270,Z3495⟩,⟨Z787,(R u127 Z1595 127),(R (R u51 Z2615 51) u59 59),Z3691⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,(R u85 Z1064 85),(R u37 Z1876 37),(R u121 Z2938 121)⟩,⟨⟨Z465,Z4029,Z465,Z465⟩,Z1235,(R u121 Z2100 121),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨(R Z668 u69 69),Z4114,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1493 85),Z2345,Z3534⟩,⟨(R u76 Z814 76),Z1659,(R u120 Z2684 120),Z3742⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3947,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1104 85),(R u37 Z1906 37),(R u121 Z2982 121)⟩,⟨⟨Z504,Z4050,Z504,Z504⟩,(R (R Z1311 u28 28) u58 58),(R Z2169 u110 110),Z3345⟩,⟨⟨Z705,Z4138,Z705,Z705⟩,Z1520,(R u64 Z2443 64),Z3579⟩,⟨Z896,Z1737,(R u101 (R u85 Z2736 85) 101),Z3780⟩⟩⟩,⟨⟨⟨⟨Z35,Z3835,Z35,Z35⟩,Z944,(R u51 Z1782 51),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R Z326 u5 5),Z3973,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1159 85),(R u37 Z1972 37),(R u64 Z3160 64)⟩,⟨⟨Z554,Z4074,Z554,Z554⟩,(R u92 Z1421 92),(R u76 Z2258 76),Z3449⟩,⟨Z749,Z1559,(R Z2563 u58 58),Z3654⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1017 92),Z1855,(R u57 Z2923 57)⟩,⟨⟨Z401,Z4013,Z401,Z401⟩,(R Z1206 u56 56),(R u120 Z2043 120),(R Z3209 u110 110)⟩,⟨⟨(R Z642 u5 5),Z4097,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1452 21),(R u37 Z2290 37),Z3510⟩,⟨(R Z798 u12 12),Z1600,(R (R u51 Z2620 51) u59 59),Z3710⟩⟩,⟨⟨⟨Z157,Z3907,Z157,Z157⟩,Z1076,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121)⟩,⟨⟨Z477,Z4035,Z477,Z477⟩,(R u57 Z1248 57),Z2117,Z3318⟩,⟨⟨Z677,Z4119,Z677,Z677⟩,Z1503,Z2349,Z3547⟩,⟨Z818,(R u101 (R u65 Z1692 65) 101),Z2688,Z3749⟩⟩,⟨⟨⟨Z261,Z3951,Z261,Z261⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z528,Z4054,Z528,Z528⟩,(R u92 Z1325 92),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3375⟩,⟨⟨(R Z720 u110 110),Z4145,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1530,(R Z2457 u44 44),Z3609⟩,⟨Z901,Z1752,Z2753,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u51 Z956 51),Z1809,(R u120 Z2886 120)⟩,⟨⟨Z343,Z3981,Z343,Z343⟩,(R u85 Z1169 85),(R u101 Z1988 101),Z3167⟩,⟨⟨Z564,Z4080,Z564,Z564⟩,(R u92 Z1429 92),(R u76 Z2262 76),Z3463⟩,⟨(R Z773 u111 111),(R Z1575 u63 63),Z2586,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3888,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,Z1866,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z408 1),Z4020,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1218 120),(R u120 Z2051 120),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨Z647,Z4103,Z647,Z647⟩,(R u21 Z1462 21),(R (R Z2325 u110 110) u111 111),Z3517⟩,⟨Z805,(R u64 Z1615 64),(R u51 Z2651 51),Z3716⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3915,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1080 21),(R u101 Z1892 101),(R u121 Z2974 121)⟩,⟨⟨(R Z481 u12 12),Z4039,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u121 Z1268 121),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3323⟩,⟨⟨Z684,Z4125,Z684,Z684⟩,Z1511,Z2387,Z3564⟩,⟨(R u76 Z822 76),Z1712,(R u120 Z2692 120),Z3757⟩⟩,⟨⟨⟨Z284,Z3958,Z284,Z284⟩,Z1129,(R u101 Z1932 101),(R Z3099 u128 128)⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,Z1353,(R Z2218 u111 111),Z3390⟩,⟨⟨Z724,Z4158,Z724,Z724⟩,Z1540,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3615⟩,⟨Z908,Z1757,(R Z2777 u56 56),Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
