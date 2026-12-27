import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10200793112) (lf 57349) (lf 57349)) (lf 8412526037914533249156) (lf 15906513101) (lf 7315529777)) (node (node (lf 11342520455) (lf 15301640227) (lf 11342520455) (lf 11342520455)) (lf 16040468655) (lf 117112082825364) (lf 1720444884832075838)) (node (node (lf 46732801187861) (lf 136353669906516) (lf 46732801187861) (lf 46732801187861)) (lf 16711622809) (lf 139103322218701) (lf 3326235)) (node (lf 32437673631771) (lf 1614019) (lf 130307497681093) (lf 3490135))) (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 7449731087) (lf 1728691)) (node (node (lf 95117487743109) (lf 13087604776) (lf 95117487743109) (lf 95117487743109)) (lf 401425) (lf 9076798001593970114710) (lf 9445881518900173848766)) (node (node (lf 99516339626117) (lf 138553498501216) (lf 99516339626117) (lf 99516339626117)) (lf 16845856923) (lf 53332690001999) (lf 3522857)) (node (lf 103914654638229) (lf 125907840311429) (lf 843877) (lf 3178861))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (lf 1433763) (lf 15101206735) (lf 140754200477880)) (node (node (lf 7674566190327676371080) (lf 125356405981236) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11363464594523139899412) (lf 16846119067) (lf 3260675)) (node (node (lf 47830836371463) (lf 16913358972) (lf 47830836371463) (lf 47830836371463)) (lf 103916399665309) (lf 123710025162959) (lf 3277119)) (node (lf 123705863938193) (lf 127008023044231) (lf 1925347) (lf 3219847))) (node (node (node (lf 13355835527) (lf 16912449566) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 14295916691) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 15436636262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819308711) (lf 51132995575837) (lf 3457297)) (node (lf 153933305790484) (lf 69823216705567) (lf 141302345490641) (lf 3162443)) (node (lf 55528894308389) (lf 1695939) (lf 8523735119) (lf 85771570872336)))) (node (node (node (node (lf 286739) (lf 98966247473176) (lf 286739) (lf 286739)) (lf 11745435815) (lf 15906611405) (lf 1007667)) (node (node (lf 10268778629) (lf 876579) (lf 10268778629) (lf 10268778629)) (lf 16040583343) (lf 52232641372183) (lf 141304358985951)) (node (node (lf 86321931657363) (lf 125358687682646) (lf 86321931657363) (lf 86321931657363)) (lf 136901614182553) (lf 121510330736797) (lf 3522845)) (node (lf 120407060603027) (lf 1613893) (lf 125909249589412) (lf 3277149))) (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 16040730831) (lf 16712130775)) (node (node (lf 112711552966797) (lf 125355600674856) (lf 112711552966797) (lf 112711552966797)) (lf 97318457409680) (lf 8255152219) (lf 141304358969569)) (node (node (lf 6641530511650192507012) (lf 15772450916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094124061) (lf 53332689936415) (lf 3260715)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 843817) (lf 3539313))) (node (node (node (lf 7231862348606289805445) (lf 11274616862) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 14027432081) (lf 8523849851)) (node (node (lf 7674638256168252833928) (lf 136351522422836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363464594523139899412) (lf 68725987057755) (lf 3350935)) (node (node (lf 10268893331) (lf 139654620758136) (lf 10268893331) (lf 10268893331)) (lf 139100905971885) (lf 140202699579599) (lf 3440961)) (node (lf 123156108116112) (lf 14027382921) (lf 8389501005) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 12080021539) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 8043744303020015894674) (lf 1711436585126035516)) (node (node (lf 46730922074131) (lf 16643981379) (lf 46730922074131) (lf 46730922074131)) (lf 12819161239) (lf 105181121531399715726983196) (lf 3162391)) (node (lf 88520954929301) (lf 139650796044462) (lf 1153045214564942032) (lf 3293515)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 140203773452495) (lf 98965710602256)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 15503532199) (lf 1695823) (lf 2023651)) (node (node (lf 11342585993) (lf 16643981347) (lf 11342585993) (lf 11342585993)) (lf 3288719377) (lf 1540282755446259734) (lf 141304358887615)) (node (node (lf 117108525670547) (lf 136353804124246) (lf 117108525670547) (lf 117108525670547)) (lf 4228341787) (lf 8265136760400524181660) (lf 3227941)) (node (lf 1286173) (lf 14295867589) (lf 7449927751) (lf 3375457))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 16040845519) (lf 2089207)) (node (node (lf 25840603766799) (lf 136350717116456) (lf 25840603766799) (lf 25840603766799)) (lf 1482931) (lf 104576584825608357357961242) (lf 141304291852512)) (node (node (lf 7822230220957885309060) (lf 15435915366) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4094074909) (lf 69825364451359) (lf 3391797)) (node (lf 34636696838159) (lf 15503843527) (lf 8120999977) (lf 3375481))) (node (node (node (lf 1543626759) (lf 14227767326) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 1728595) (lf 8523833403)) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (lf 101716973625493) (lf 68725718605853) (lf 3547567)) (node (lf 14429659287) (lf 1135011022429913260) (lf 53332690051153) (lf 3547567)) (node (lf 417827) (lf 13289160840) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 22541666164743) (lf 1335363) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 1531274456545771540) (lf 139104127525053)) (node (node (lf 15944596496389) (lf 17046683715) (lf 15944596496389) (lf 15944596496389)) (lf 1107986675349635222) (lf 139103322218715) (lf 3375385)) (node (lf 101715631349909) (lf 21475344444) (lf 1153045214564843680) (lf 3375445)) (node (lf 99517145063557) (lf 5436448781) (lf 1076488969238724782) (lf 117657408552976)))) (node (node (node (node (lf 1597575) (lf 10201423896) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 5436465167) (lf 2056403)) (node (node (lf 24740957921293) (lf 17046683683) (lf 24740957921293) (lf 24740957921293)) (lf 401453) (lf 999917328870719638) (lf 9445881521099734106334)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 16845873339) (lf 1826911) (lf 3375401)) (node (lf 10478164998020038606868) (lf 14295801989) (lf 1108016365720846502) (lf 3490145))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 53331750412305) (lf 2039929)) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (lf 1466515) (lf 14967070931) (lf 3195139)) (node (node (lf 17044108140551) (lf 139653412798566) (lf 17044108140551) (lf 17044108140551)) (lf 8389107741) (lf 69825364353055) (lf 3522869)) (node (lf 10551960982613777399822) (lf 15503777927) (lf 876643) (lf 3506553))) (node (node (node (lf 9597689991) (lf 15435874334) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 6107619411) (lf 16980598971)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 846776247694688404) (lf 68725987057741) (lf 3293449)) (node (lf 1253401) (lf 8523341883) (lf 1585320401457348688) (lf 3342661)) (node (lf 1466531) (lf 12175328519692063703106) (lf 1067481769849749676) (lf 3441023))) (node (node (node (lf 92918464454791) (lf 14362001443) (lf 92918464454791) (lf 92918464454791)) (lf 7449468943) (lf 117112149942421) (lf 1139548160517701820)) (node (node (lf 46730922074117) (lf 125358553464916) (lf 46730922074117) (lf 46730922074117)) (lf 12416622745) (lf 139103053766813) (lf 3490073)) (node (lf 828746454143238280) (lf 1597507) (lf 1876069) (lf 3539285)) (node (lf 125905692565637) (lf 7315628109) (lf 909393) (lf 136349106503696))))) (node (node (node (node (node (lf 155653) (lf 10200834072) (lf 155653) (lf 155653)) (lf 8412526040113556504708) (lf 14832738501) (lf 663601)) (node (node (lf 84122371432581) (lf 15302156388) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 990909030104334484) (lf 1720444884831944766)) (node (node (lf 46732801122309) (lf 138552693194836) (lf 46732801122309) (lf 46732801122309)) (lf 101716973658265) (lf 123709890863261) (lf 3391773)) (node (lf 50029859676187) (lf 1630403) (lf 130307497681061) (lf 3539287))) (node (node (node (lf 872488965) (lf 10469228572) (lf 872488965) (lf 872488965)) (lf 92919941079177) (lf 100949364644900102929432590) (lf 1126035161941164210)) (node (node (lf 112710479126669) (lf 116559507521576) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 1794139) (lf 9408965512754617893054)) (node (node (lf 117108525670533) (lf 139653010145376) (lf 117108525670533) (lf 117108525670533)) (lf 9224227824150620029082) (lf 69825498701911) (lf 3162411)) (node (lf 121508719763613) (lf 125908377182341) (lf 8121016421) (lf 3285391))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 14027448465) (lf 16712122552)) (node (node (lf 7674638247921714299016) (lf 126455917625396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136125476) (lf 9224371956933029675162) (lf 3293443)) (node (node (lf 10256524826167014998022) (lf 17046683755) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 139100906021045) (lf 140202833862871) (lf 3350935)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 2056427) (lf 3309947))) (node (node (node (lf 11208417415) (lf 17046683678) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 14698602707) (lf 1711436586065690716)) (node (node (lf 1220629) (lf 876611) (lf 1220629) (lf 1220629)) (lf 12819308695) (lf 68725718556701) (lf 3178773)) (node (lf 1261021641035644936) (lf 11732696719070832476190) (lf 141302345474257) (lf 3195211)) (node (lf 29140078338053) (lf 1794255) (lf 8523735087) (lf 9663963152)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 14832738445) (lf 679987)) (node (node (lf 11342520453) (lf 1925155) (lf 11342520453) (lf 11342520453)) (lf 16040452239) (lf 1540282755446358086) (lf 141304358985919)) (node (node (lf 99516071190675) (lf 126458199326806) (lf 99516071190675) (lf 99516071190675)) (lf 1116994424494424216) (lf 139103053717661) (lf 3359007)) (node (lf 120409073885339) (lf 55531042086981) (lf 1062975421309026468) (lf 3293533))) (node (node (node (lf 2483134469) (lf 98966515908636) (lf 2483134469) (lf 2483134469)) (lf 828755251310133384) (lf 14966972615) (lf 2040055)) (node (node (lf 918828891648401540) (lf 126455112319016) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466419) (lf 6241869851) (lf 141304224751841)) (node (node (lf 7822122132367603810436) (lf 136354743648356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8389107771) (lf 69825498701855) (lf 3309867)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 8121016361) (lf 3359091))) (node (node (node (lf 1105927) (lf 12080021534) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 123709085556881) (lf 8389615707)) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (lf 1387141674136010772) (lf 53332555816989) (lf 3416479)) (node (node (lf 118207768879251) (lf 139654889193596) (lf 118207768879251) (lf 118207768879251)) (lf 139100905971869) (lf 1008928926708973774) (lf 3473729)) (node (lf 1335331) (lf 13960265924) (lf 8389500973) (lf 3441021))) (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 1744981) (lf 141304224768221)) (node (node (lf 29139004465171) (lf 16644595832) (lf 29139004465171) (lf 29139004465171)) (lf 855785096216887446) (lf 105181121531399715726917660) (lf 3211543)) (node (lf 101715094462613) (lf 4228358193) (lf 1013431976714698912) (lf 3342667)) (node (lf 99517413531813) (lf 5436448837) (lf 140203773452463) (lf 9664225296)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 127004935774343) (lf 5436465223) (lf 2023635)) (node (node (lf 11342651529) (lf 16644333688) (lf 11342651529) (lf 11342651529)) (lf 401455) (lf 122609976631495) (lf 141304358756543)) (node (node (lf 117110136283283) (lf 138552827412566) (lf 117110136283283) (lf 117110136283283)) (lf 94905178124558541550665754) (lf 9298167940976811344028) (lf 3309861)) (node (lf 51129237069845) (lf 15369609413) (lf 127008828350631) (lf 3408225))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 16040714383) (lf 16577781975)) (node (node (lf 113809185431687) (lf 138549740404776) (lf 113809185431687) (lf 113809185431687)) (lf 12550840499) (lf 14967087323) (lf 141304157634784)) (node (node (lf 1237015) (lf 15772467302) (lf 1237015) (lf 1237015)) (lf 8389107765) (lf 69825364418639) (lf 3424565)) (node (lf 52228882882575) (lf 13893165191) (lf 991273) (lf 3408249))) (node (node (node (lf 2617434119) (lf 14362001438) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 5839167571) (lf 114248139091603012690067514)) (node (node (lf 10403094675) (lf 14362001475) (lf 10403094675) (lf 10403094675)) (lf 846777897163571364) (lf 53332555767885) (lf 3358983)) (node (lf 14429642899) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3178821)) (node (lf 811043) (lf 13960265864) (lf 139104127590573) (lf 3359103))) (node (node (node (lf 22541666164741) (lf 1597603) (lf 22541666164741) (lf 22541666164741)) (lf 4228243495) (lf 1531270608053633044) (lf 1153060609606910172)) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (lf 1107989974287171734) (lf 123709890977949) (lf 3408153)) (node (lf 6789122479188201341064) (lf 175926021685296) (lf 1153045214430625952) (lf 3391829)) (node (lf 125906229469349) (lf 6241755205) (lf 1144045712696787118) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 15771828248) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 6375989319) (lf 2056371)) (node (node (lf 9887797121270329483268) (lf 17046986878) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288670225) (lf 1108007568553951382) (lf 9445881521099734106302)) (node (node (lf 99516071190661) (lf 15033262176) (lf 99516071190661) (lf 99516071190661)) (lf 12819325083) (lf 53332690034775) (lf 3424553)) (node (lf 10478164998020038557708) (lf 15369543813) (lf 1108012517094375590) (lf 3514795))) (node (node (node (lf 13221568645) (lf 10469859356) (lf 13221568645) (lf 13221568645)) (lf 1417379) (lf 5436465169) (lf 3080313)) (node (node (lf 44533509398543) (lf 116560312827956) (lf 44533509398543) (lf 44533509398543)) (lf 12550824083) (lf 16846151899) (lf 3219847)) (node (node (lf 47830836387863) (lf 16643981419) (lf 47830836387863) (lf 47830836387863)) (lf 68723570810925) (lf 105785658223678075989245982) (lf 3391803)) (node (lf 10551960982613777367054) (lf 127008023109831) (lf 1007723) (lf 3539321))) (node (node (node (lf 10134560903) (lf 876574) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 5839151123) (lf 17114816731)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 846777897163456660) (lf 53332555702301) (lf 3178765)) (node (lf 13745439023113) (lf 4228243487) (lf 193520556818512) (lf 3227975)) (node (lf 1859747) (lf 1695949) (lf 1135037413930401964) (lf 3506559))) (node (node (node (lf 9731907719) (lf 14362632278) (lf 9731907719) (lf 9731907719)) (lf 11879702695) (lf 121510330671253) (lf 1153060608667254972)) (node (node (lf 46732801155093) (lf 126458065109076) (lf 46732801155093) (lf 46732801155093)) (lf 16711622837) (lf 123709890928845) (lf 3522841)) (node (lf 828750302635278472) (lf 565315) (lf 6778560549) (lf 3359063)) (node (lf 125906229436549) (lf 100344827939109294114897932) (lf 7449747505) (lf 138548129792016))))) (node (node (node (node (node (lf 286727) (lf 10939990040) (lf 286727) (lf 286727)) (lf 1368103) (lf 15906480325) (lf 1657385143260282928)) (node (node (lf 9731907717) (lf 15435874339) (lf 9731907717) (lf 9731907717)) (lf 16040452263) (lf 120960574849172) (lf 1720444884026638398)) (node (node (lf 83418980732527781374738436) (lf 139652204838996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614280873) (lf 139103322218653) (lf 3440925)) (node (lf 10404369013426366930962) (lf 1728707) (lf 129757741859012) (lf 3359067))) (node (node (node (lf 1409359877) (lf 10469269532) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 14027448519) (lf 17114800375)) (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (lf 97318390276241) (lf 6376104027) (lf 141304359002361)) (node (node (lf 117110136348821) (lf 126459138850916) (lf 117110136348821) (lf 117110136348821)) (lf 1548349) (lf 53332690001951) (lf 3195179)) (node (lf 121506572181645) (lf 8412670172895966150788) (lf 6913040425) (lf 3457393))) (node (node (node (lf 13221666949) (lf 286750) (lf 13221666949) (lf 13221666949)) (lf 1532067) (lf 123709085573265) (lf 17181909176)) (node (node (lf 7674638256168252850316) (lf 12080472116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136125460) (lf 1810525) (lf 3318163)) (node (node (lf 10256777027746147745798) (lf 17047576702) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 139100906021021) (lf 140202833862863) (lf 3375425)) (node (lf 88521156264080) (lf 14027382981) (lf 1941613) (lf 3375485))) (node (node (node (lf 13355901063) (lf 11274616867) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 14430134419) (lf 1711436586065690684)) (node (node (lf 15944596496403) (lf 1925187) (lf 15944596496403) (lf 15944596496403)) (lf 12416508055) (lf 68725718491165) (lf 3227925)) (node (lf 153933305790472) (lf 17114325179) (lf 123709890896033) (lf 3244363)) (node (lf 55528894341157) (lf 1794243) (lf 69826438291535) (lf 10939924496)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 15906480269) (lf 1666398938913718322)) (node (node (lf 92919001391241) (lf 1335403) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 1540282755446358038) (lf 141304358953199)) (node (node (lf 117108257235091) (lf 14362173526) (lf 117108257235091) (lf 117108257235091)) (lf 4228358203) (lf 139103053652125) (lf 3522847)) (node (lf 102265051635858) (lf 55531042021381) (lf 129757741613220) (lf 3211615))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (lf 828759099802173576) (lf 16040714439) (lf 17114783975)) (node (node (lf 918828892453732493) (lf 11275165736) (lf 918828892453732493) (lf 918828892453732493)) (lf 3959857203) (lf 6376087635) (lf 141304291885304)) (node (node (lf 7822230220957885309074) (lf 138553766936676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 68723570860085) (lf 69825364451415) (lf 3326251)) (node (lf 34636696870935) (lf 12027736546106338197510) (lf 991333) (lf 3391859))) (node (node (node (lf 1543577607) (lf 548894) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 15101206673) (lf 8389615675)) (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 99517816152213) (lf 68725718605909) (lf 3449251)) (node (lf 10268893319) (lf 139100905906333) (lf 1144037465621479630) (lf 3506497)) (node (lf 303139) (lf 114362498449544) (lf 68726792429645) (lf 3473789))) (node (node (node (lf 13745036271623) (lf 548899) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 51132995510293) (lf 141304224653533)) (node (node (lf 46731190509587) (lf 16912449603) (lf 46731190509587) (lf 46731190509587)) (lf 1107989974287270054) (lf 105181121517887267174711324) (lf 3277079)) (node (lf 101715631349911) (lf 175926021685296) (lf 1153045214564941984) (lf 3490125)) (node (lf 95119098552453) (lf 6241787981) (lf 131407143362735) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 15503581351) (lf 6376005711) (lf 2023603)) (node (node (lf 6198790635083801870468) (lf 16912449571) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703017) (lf 118211661586583) (lf 140204578824383)) (node (node (lf 86321931657349) (lf 139652339056726) (lf 86321931657349) (lf 86321931657349)) (lf 12819341499) (lf 9298167940976811278492) (lf 3326245)) (node (lf 51131384569883) (lf 13758931077) (lf 131407143297191) (lf 3440993))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 483363) (lf 1712209) (lf 2023655)) (node (node (lf 113261375783055) (lf 139649252048936) (lf 113261375783055) (lf 113261375783055)) (lf 12148170899) (lf 14832853203) (lf 3162371)) (node (node (lf 17044108140563) (lf 136354877866086) (lf 17044108140563) (lf 17044108140563)) (lf 4094009373) (lf 52232641437727) (lf 3473717)) (node (lf 52231030431767) (lf 15503909063) (lf 893035) (lf 3424633))) (node (node (node (lf 4764917767) (lf 15033171998) (lf 4764917767) (lf 4764917767)) (lf 3020201997) (lf 6107603027) (lf 17114833147)) (node (node (lf 12013707411) (lf 14362894422) (lf 12013707411) (lf 12013707411)) (lf 846777897163571348) (lf 68725987057749) (lf 3383707)) (node (lf 14429642887) (lf 1564735) (lf 1585320401457348688) (lf 3227973)) (node (lf 1351843) (lf 13960249480) (lf 130307497500845) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 14227767331) (lf 22541666230281) (lf 22541666230281)) (lf 4228243471) (lf 12544200348022960848916) (lf 1153060609606910140)) (node (node (lf 46731190542357) (lf 117661971955796) (lf 46731190542357) (lf 46731190542357)) (lf 1107989973884518550) (lf 139103053766869) (lf 3424537)) (node (lf 720660063086346376) (lf 21475344432) (lf 15504023779) (lf 3424597)) (node (lf 125905424130181) (lf 7315497029) (lf 909421) (lf 125353990062096)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 2751766537) (lf 7449731143) (lf 1859795)) (node (node (lf 9887797121271134789636) (lf 98967321215016) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 401449) (lf 1108003719927611542) (lf 9445881521099733975230)) (node (node (lf 117108257235077) (lf 15772418144) (lf 117108257235077) (lf 117108257235077)) (lf 16845889723) (lf 69825498701915) (lf 3457321)) (node (lf 88521223397525) (lf 125908377247941) (lf 1108016365720617126) (lf 3539297))) (node (node (node (lf 10000375941) (lf 15771861020) (lf 10000375941) (lf 10000375941)) (lf 1532077) (lf 6510223437) (lf 17181909238)) (node (node (lf 10035244958226898321416) (lf 117659824472116) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1482805) (lf 14967070875) (lf 3227907)) (node (node (lf 47830433718279) (lf 16644923512) (lf 47830433718279) (lf 47830433718279)) (lf 68723570810909) (lf 123710025195735) (lf 3277117)) (node (lf 88521223381137) (lf 118211393151111) (lf 1941739) (lf 3162491))) (node (node (node (lf 11208302727) (lf 1925150) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 14430150867) (lf 17114816699)) (node (node (lf 14161207443) (lf 15302418532) (lf 14161207443) (lf 14161207443)) (lf 12416606375) (lf 68725987057693) (lf 3293453)) (node (lf 1261021641035644936) (lf 8523341871) (lf 193520556802128) (lf 3293511)) (node (lf 1351717) (lf 1679555) (lf 1957999) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 15033172003) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 120960574963908) (lf 2089087)) (node (node (lf 29139004465157) (lf 14227955796) (lf 29139004465157) (lf 29139004465157)) (lf 12416524441) (lf 139103322218709) (lf 3244315)) (node (lf 828750302635262088) (lf 581699) (lf 59930162274341) (lf 3408215)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 893009) (lf 139647641436176))))) (node (node (node (node (node (lf 548871) (lf 92369177608216) (lf 548871) (lf 548871)) (lf 10847144907794593103878) (lf 13758931085) (lf 1007699)) (node (node (lf 92919001325701) (lf 15436374118) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 1761367) (lf 141304358985967)) (node (node (lf 83418980840616371454885892) (lf 123159664394326) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614280857) (lf 139103053717709) (lf 3490077)) (node (lf 102814874558611) (lf 1859779) (lf 129757741858980) (lf 3178845))) (node (node (node (lf 2483101701) (lf 10940022812) (lf 2483101701) (lf 2483101701)) (lf 828759099802173604) (lf 14966989007) (lf 16712130791)) (node (node (lf 112710479093893) (lf 123156577386536) (lf 112710479093893) (lf 112710479093893)) (lf 97318457409704) (lf 6241869907) (lf 141304359002337)) (node (node (lf 117110136283269) (lf 15301697636) (lf 117110136283269) (lf 117110136283269)) (lf 4094124085) (lf 69825498701903) (lf 3244331)) (node (lf 8117288054694580748428) (lf 1630279) (lf 991335) (lf 3482023))) (node (node (node (lf 13221798021) (lf 1335326) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 15101206733) (lf 2056315)) (node (node (lf 7674638256168252850312) (lf 15772057652) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387137825643986964) (lf 53332555817045) (lf 3326211)) (node (node (lf 10256777031044682629126) (lf 138555109113976) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103915996946589) (lf 140202699612375) (lf 3408193)) (node (lf 123156108116120) (lf 13356277897) (lf 8389501029) (lf 3391869))) (node (node (node (lf 13356032135) (lf 11275624488) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 14698569875) (lf 1711436586065559612)) (node (node (lf 29138736029715) (lf 1597547) (lf 29138736029715) (lf 29138736029715)) (lf 12013854871) (lf 105180088500219139439820828) (lf 3277077)) (node (lf 153933305774088) (lf 17114325167) (lf 141302345474209) (lf 3260747)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 69826438291503) (lf 92368640737296)))) (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 11342766215) (lf 8707854109071898083468) (lf 2056439)) (node (node (lf 10268844169) (lf 1925283) (lf 10268844169) (lf 10268844169)) (lf 3288719401) (lf 1540278906820018198) (lf 141304358887647)) (node (node (lf 99516339626131) (lf 15772336214) (lf 99516339626131) (lf 99516339626131)) (lf 4094124059) (lf 9298167940976811344076) (lf 3178789)) (node (lf 119859250946194) (lf 11953940561512599404548) (lf 1892455) (lf 3318163))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 828759099802157192) (lf 13893165199) (lf 17114783959)) (node (node (lf 918828892453707908) (lf 15771959336) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 6376087579) (lf 141304291885280)) (node (node (lf 7822230220957683957892) (lf 139653278580836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094074925) (lf 52232909938719) (lf 3375413)) (node (lf 52231030431771) (lf 14430101703) (lf 827433) (lf 3252619))) (node (node (node (lf 4764803079) (lf 1597470) (lf 4764803079) (lf 4764803079)) (lf 3288702989) (lf 1008921229322190992) (lf 8523833435)) (node (node (lf 5570224147) (lf 14227767363) (lf 5570224147) (lf 5570224147)) (lf 103916265447589) (lf 51133398294557) (lf 3514795)) (node (lf 118207768879239) (lf 851282596235411612) (lf 1843297) (lf 3522881)) (node (lf 319523) (lf 114362498449544) (lf 110016824868412175078228012) (lf 3506557))) (node (node (node (lf 22541129293831) (lf 1597475) (lf 22541129293831) (lf 22541129293831)) (lf 4228259887) (lf 1531274456545771588) (lf 141304224653501)) (node (node (lf 46732801122323) (lf 16913031292) (lf 46732801122323) (lf 46732801122323)) (lf 1107989974287270038) (lf 123709890978005) (lf 3293463)) (node (lf 101715094462601) (lf 175926021685296) (lf 9445746397716005126304) (lf 3359055)) (node (lf 125905692598437) (lf 7315529805) (lf 1144045712696983758) (lf 116557896908816)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 15503515783) (lf 7449747535) (lf 2056419)) (node (node (lf 1155085) (lf 16912769148) (lf 1155085) (lf 1155085)) (lf 3288702993) (lf 1108007568553951430) (lf 140203773386943)) (node (node (lf 99516339658901) (lf 125359358771296) (lf 99516339658901) (lf 99516339658901)) (lf 12685107355) (lf 9298167940976408625308) (lf 3309863)) (node (lf 51131384569877) (lf 15369674949) (lf 1108016365720846534) (lf 3473761))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 6510223439) (lf 2023639)) (node (node (lf 113261375774854) (lf 12080144436) (lf 113261375774854) (lf 113261375774854)) (lf 1532083) (lf 16846135515) (lf 3187075)) (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 8389107757) (lf 69825364418591) (lf 3506485)) (node (lf 10551960982613777399830) (lf 14430036103) (lf 909419) (lf 3449251))) (node (node (node (lf 79187223900077411688054791) (lf 15301640222) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315234853) (lf 5704933395) (lf 16980599003)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (lf 828761849185206420) (lf 53332555767837) (lf 3178761)) (node (lf 963853893275631750) (lf 4228341791) (lf 193520556818524) (lf 3293509)) (node (lf 1368227) (lf 745551) (lf 139104127393965) (lf 3408255))) (node (node (node (lf 9740061023700435124228) (lf 14228414548) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449600047) (lf 1531274456545656852) (lf 1153060609606779068)) (node (node (lf 29138736029701) (lf 123159530176596) (lf 29138736029701) (lf 29138736029701)) (lf 12416622761) (lf 121510733455517) (lf 3473689)) (node (lf 828750302635278484) (lf 21475328048) (lf 8634112179769926238370) (lf 3490133)) (node (lf 125906229502117) (lf 5167947789) (lf 7449976881) (lf 126453501706256)))) (node (node (node (node (lf 873787397950718084) (lf 138548666662936) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920688686960707141640) (lf 7449862223) (lf 1859763)) (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (lf 3288670225) (lf 1108007568553853078) (lf 9445881521099197104318)) (node (node (lf 117110136316053) (lf 136354475212896) (lf 117110136316053) (lf 117110136316053)) (lf 12550824091) (lf 53332690034719) (lf 3506473)) (node (lf 103914654638235) (lf 117111747289221) (lf 9076870067985174806694) (lf 3391845))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (lf 1925293) (lf 6510223377) (lf 140754200477880)) (node (node (lf 114910844690577) (lf 123157382692916) (lf 114910844690577) (lf 114910844690577)) (lf 33538661720085) (lf 14698569883) (lf 3252619)) (node (node (lf 47830836371475) (lf 16912449643) (lf 47830836371475) (lf 47830836371475)) (lf 95509714816837451367415836) (lf 140202833862875) (lf 3211583)) (node (lf 123705863938201) (lf 127007486173319) (lf 1958123) (lf 3187075))) (node (node (node (lf 13355786375) (lf 16643981342) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 14698586323) (lf 9372081034554964132026)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 12416606359) (lf 68725718556749) (lf 3326221)) (node (lf 1261021641035644936) (lf 8523341855) (lf 141302345490653) (lf 3342663)) (node (lf 29140078370853) (lf 1794253) (lf 8523735143) (lf 83572547584016))) (node (node (node (lf 10268778631) (lf 15033720928) (lf 10268778631) (lf 10268778631)) (lf 11879702671) (lf 120960574963860) (lf 1720444884832075870)) (node (node (lf 46731190509573) (lf 15772319828) (lf 46731190509573) (lf 46731190509573)) (lf 16711622825) (lf 123709890928797) (lf 3277083)) (node (lf 1269787) (lf 680003) (lf 13134568224772871192612) (lf 3424599)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 892977) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122a329c5bb0ca5 0xbca4a6c3a90a42 0x1e52175c2eb0c2a 0x155c179c6f50f6e) (w 0x253e07d84d502c2 0xb6a4a8c2b105dd 0x1a0a4a9c12103e2 0x114c24649558c92)) (q (w 0x198c303846e92af 0x256e303868292b3 0x12423cfc7c90f3d 0x257637886d50ef6) (w 0x2aa4afc52502ca 0x149424840ab880e 0x258607d82c4880f 0x258e3178549092d))) (q (q (w 0x1f1a4b2c7d50ef5 0x25a63c989678f92 0x2a4b5c5570cc6 0x16624b6c07100e6) (w 0x1a024b7c6150c3e 0x186434c49718bbe 0x34c0c649738c26 0xc5c0c7419d833a)) (q (w 0x1bc24bac1a70356 0x25e6246897792ca 0x7a4bdc60b0919 0x11f423f80450222) (w 0x25fe30c847e92fb 0x195433949818ce6 0x261622984709307 0x1f4a4c3c62f0935)))) (q (q (q (w 0x262e3e289898faa 0x192429b86670d06 0x1264309849e931b 0x127e2a083af0933) (w 0x12024c7c0f502b9 0x264e09389918732 0xcc44cac0f30589 0x101e09d8406932f)) (q (w 0x190a4ccc6a51305 0x1f24381499b860a 0x1f4c3ea87b08e07 0x11fa4cfc63b133b) (w 0xc1c32249a1823e 0x19124d0c9a11202 0x1f543b849a38612 0x1edc38249a58ef6))) (q (q (w 0xb06160819b0e66 0x1d8a4d3c7c90e8d 0x195433b47638f82 0x26ae3ea87909353) (w 0x26be2ad89ad8fa6 0x1eae36a87ab0c19 0x26c618183071161 0x26ce31386a50c79)) (q (w 0x1dca4dac7b70e65 0x26e63c989b78f92 0x26ee36687b50c75 0x1cba4d5c9ab0ef5) (w 0x8442cd49bd8daa 0x166a4dfc3b50c66 0x1e6c3cc49c1876a 0x156c4e2c74d1387))))) (q (q (q (q (w 0x27264d38730938f 0x1e4c2ac49cb86da 0x273e1da849c939b 0x1c144e8c7b70ee9) (w 0x19fa382c19b08ea 0x26e42aa49d38c0e 0xe4423e455588ee 0x227418488c893ab)) (q (w 0x195433a49b19362 0x27661db849893af 0x1f543a249db8a86 0x26a635389a893bb) (w 0x50a4efc5a3122d 0x26d416549e18dd6 0x91a4f1c36d0e92 0x47c41849e583d6))) (q (q (w 0xe4424249e79056 0xab433f836293d3 0x18a448a49eb8c12 0x47c44e49ed8c4a) (w 0x18ac32149ef9146 0x232408f890093e3 0x1b1636286ee93e7 0x2302377c6cf0e0d)) (q (w 0x1b3c3dc49f5872e 0x1da24fbc7990c76 0x8dc1ec872b0f1e 0x27ee10782f093f3) (w 0xb524fec62b0c81 0x280608989ff856a 0x1cb2501c3b7003d 0x190a396c2370d92)))) (q (q (q (w 0x1f243d94a058c52 0x282631d8a078e62 0xbba505c45d08fd 0x256c2454a0d8c62) (w 0x284610782ea941f 0xdd2509c34b0ced 0x46445d4a1586aa 0x11fa4f3c9e7022e)) (q (w 0x14241f34a178a16 0x27141ba4a1989ee 0x6c60d981b10ab6 0x6ce17c82fd1139) (w 0xf4a50dc2fd1051 0x91a50ec3d107fa 0x1f243984a1f84b6 0x224c475801e9443))) (q (q (w 0x288e3cd873691d7 0x26e42ae4a258eee 0x28a60888484944f 0x2052515c3910a12) (w 0xae400f4a2d8b5a 0x28c631a859c945f 0xd2c16a4a338422 0x28de1b28246946b)) (q (w 0xdd451cc9dd0fa5 0x28f64e483769477 0x18fa51fc79b0eed 0x280a520c6250d4a) (w 0x75c1154a038706 0x171433d4a4383aa 0x291e3db87b4948b 0x26dc3d94a498e92)))))) (q (q (q (q (q (w 0x293631d84731497 0x14f44ec4a4f88a6 0x2946327868293b3 0x294e309862105e1) (w 0xbc252ac6570985 0x182c2394a578c62 0x1cae395823694b3 0x284a52dc2130459)) (q (w 0x96c1544a5d8a0a 0xee451782f094bf 0x297a517c2110c6a 0xbac116822b06ce) (w 0x130a530c21114bf 0x25c20c4c4670312 0x213c00f4a639472 0x13740cd484f908e))) (q (q (w 0x299e31b82f094cb 0x28d2534c1d703b2 0x52400f4a358562 0x1f2a535c8f3029a) (w 0x199c16289b5936a 0x29b607984dd067a 0x1f2a4beca1912f9 0x26d43334a198f6e)) (q (w 0xa7451e82ca936b 0x13743334a6f83c2 0x84453788a494e3 0x117c20483e694e7) (w 0x7f40218481090a 0x16142c4822104ce 0xcc45398909072e 0x243c0eb88bd01e6)))) (q (q (q (w 0x188a539c6270c86 0xbec5394a75896e 0x121253bc6270c86 0x7c28483910246) (w 0x25f422f846107ce 0x29de53b883312fb 0xb1253cc50913d1 0x23c0ba4a7b9392)) (q (w 0x10d403583d494fb 0x2a064c5866494ff 0x2a0e18082fb1011 0x1f1a542c66b0c45) (w 0x2a261b88a87934e 0x5f2545c2a106ed 0x10142ed4a8d822a 0x38c53d8376951f))) (q (q (w 0xe5c2c44a918542 0x7740f088151527 0x2a5e22f83e6952b 0x10c5498a6f1029) (w 0xe44283848501c6 0xb2c4da881e9533 0x11f407184c50a0e 0x2a442424a9b8902)) (q (w 0xf5422483ff0fbe 0x16bc40a4a918722 0x2a4401c8a93153b 0x1a8c4104a918662) (w 0x1dec24585190a46 0x182433387c50daa 0x2a6440f84dd1522 0xbfc17088070662))))) (q (q (q (q (w 0x190a54cc6431012 0x186454c4a9f85f6 0x2a44304860b1536 0x201c54a83310722) (w 0x2a46404864305fe 0x118431186471535 0xcc454a8a91003e 0xe4417f82dd100e)) (q (w 0x19c0eb83a70706 0xb12548c8090c86 0x1ccc2458a958c16 0x1f2c36a86cd0ef6) (w 0x38c29186670f8a 0x11fc410833d09ba 0x195c25b865b103e 0x188a54cc45f0c8e))) (q (q (w 0x117c54c8a9b85ba 0x2a7c4048a9107ce 0x2044321897d0ffe 0xe9c1c183b50762) (w 0x165403381d70c4e 0xb2a548c81b0b26 0x2a6636581dd0e62 0x155a550c5251001)) (q (w 0x131423e4aa38a46 0x2a9e19c8376954b 0x1f643bfc7b70efd 0xdd2555c48b1553) (w 0x2abe4008aad86be 0x1af2558c6550d31 0x2c3938ab38f5e 0x162413385da956b)))) (q (q (q (w 0x99c1174ab78b0a 0x91a55cc5db04c2 0x1edc38d4abb8692 0x2aee1a18aba8e37) (w 0x2c559cab30ec9 0x1a2c1774abd87b2 0x199a345c2b90c46 0x199a55fc6cb0f8e)) (q (w 0x279416b4ac192d2 0x2b0e1d18ab693cb 0xf62562c7af0ec9 0xac416b4ab39566) (w 0x2b26291848a958f 0x1612565c9b908dd 0x19643114acd8ba2 0xd341234acf8576))) (q (q (w 0x26b43414345868a 0xd7c295855b15a3 0x1b1e36486c695a7 0x2a3a364c2b501c1) (w 0x161c117858904c2 0x188a547c30503e6 0x43c00f4ad58cb6 0xac416a812115af)) (q (w 0xce44048a830ffe 0x188a56cc3250666 0x1e6c3c04adb856e 0x2b763c885568f03) (w 0x1dec2454adf89aa 0x2b7e2298adf0daa 0x204440f8aa1074e 0x2b86548880f076a))))))) (q (q (q (q (q (q (w 0x28d24ffc10f13fd 0x1d145574ae3821e 0x2084245877b0daa 0x2abe14e84530d4a) (w 0x28d2572c2b7048d 0x2abc4034ae78242 0x1a9441085230422 0x203c1da881115c2)) (q (w 0x2b72548c3a71522 0x122c557c77b0daa 0x2b86324866295bb 0x11c2574c6570c45) (w 0x18f2575c4d70202 0x2a465488aed8c4e 0xdc2577c9690ab9 0x155a578c557138a))) (q (q (w 0x2a243334af39372 0x2bde4e4837095eb 0x2b042ab4af9858a 0x2bee55784069583) (w 0x91a57ec29d06e9 0x2a1c3324aff8cba 0x2c0e19983771603 0xccc582c5cb0cc9)) (q (w 0x257e09d895e960f 0x156a37dc6d10df5 0x3d44154b09887e 0x2c364e887ca9617) (w 0x2c3e333860708e1 0x1b3436787cb0eee 0x2a399c7330e6e 0x11c2588c6bf0d7a)))) (q (q (q (w 0x1f2c30586cd0eea 0x1dd63998667058a 0x2c4e36586f302cd 0x11c458ac9a51591) (w 0x182c2384b1788a6 0x2c663988773058e 0x2b2258dc3330ee9 0x2b7a58ec523155e)) (q (w 0x3ec58d4adf8a46 0x2c7e09981609637 0xbba590c3f50cc5 0x2c8e0eb821515ca) (w 0x188a592c2b105a5 0x2c8c15b8b27863a 0x2ca610a81d7048e 0x91a390c6d10e41))) (q (q (w 0x1b4439c4b2b841a 0x1ce655a82368da3 0x2b1a55ac1f71649 0x3ec58c4b2d85f6) (w 0x7741c48588965f 0x1dcc59784771663 0x1ccc1624b2f81f6 0x3ec59ac6091667)) (q (w 0x227458dcb1b0666 0x2ce626a8b1a966f 0x2cee26a8b1b1521 0x11c2393c727046d) (w 0x2cfe3318b3d961a 0xf625a0c6070cc5 0xd041234b438eca 0x2a1c3344341868e))))) (q (q (q (q (w 0x186c18c89e4968b 0x181c33349e58b86 0x1dcc3e3846f168f 0x1e9c3d24b498d96) (w 0x2d2e28c86a28f4b 0x2d3649686a5125d 0x1bca567c465159d 0x59c5a7c7310f92)) (q (w 0x2d4e02182d496a3 0xb525aac52b1091 0x3ec1634b5784c6 0x2c2e07d8b0a96b3) (w 0x25425adc2fb1649 0x174c2c34b5d85f6 0x2d861c4847296bf 0x1bca5b1c6090d05))) (q (q (w 0x1ad40054b65936e 0x1d1c1bb4b678d6e 0x2b5a5b4c7730d96 0xd045ad82d50086) (w 0x188a56bc2b105f6 0x189c54f4b6b81ba 0x1c763d3871c96db 0x25b40b3821f0dee)) (q (w 0xf643b286bf0d7a 0xa741d883e707d2 0x146c4a586a30cb6 0x2b2409b85190a42) (w 0xe9c1c1848f0916 0x24fc2ca82050c4e 0x1bde47688951282 0x2dbe0b0813b10c1)))) (q (q (q (w 0x1bdc3bd86d50de2 0x114c10882e11166 0x101c43046f781f6 0x11cc3b886d50ef6) (w 0x78449685890712 0x164c1d382111166 0x1bdc0ee80fb08a6 0xed44898b6d1196)) (q (w 0x16bc1c746f79522 0x2c35a86b70ea6 0x11cc0388073026e 0x1bc43b8816702c2) (w 0x2dc626980fb08a6 0x1bde31386f70c85 0x12425b9c4d70aad 0x3443454b758266))) (q (q (w 0xb54021801f01ae 0x1a2e15882fb16b6 0xdc4099835516b9 0x1b2c379874702c2) (w 0x2bea5bbc4710ee6 0x21741234afb8a4a 0x2bfa42ecb5d06ca 0x12e42344aff8b86)) (q (w 0x2bfc31186a301ba 0x2cb4131885d05d2 0x1a2c1928b7701c6 0x1a2e23581d70562) (w 0x199c2ab86471695 0x1b2c36787c70f32 0x1b3e1bb87470e9a 0xe0c10a868b1095)))))) (q (q (q (q (q (w 0x164c2ca80670c4e 0xe9c26a8afb08a6 0x3d419c8b768d17 0x233410a8ad71086) (w 0x189c1c1868b128a 0x114c26a806703ae 0x11c45b281608d17 0xe9c56f868a90bb)) (q (w 0x7340e88b588d17 0x1a2e59c868a9697 0xdc25bbc6271335 0x4cc5ae83550672) (w 0x2de6379874702c2 0x11c430383390ccd 0x2de436587730f8e 0xe0c10a8ad71066))) (q (q (w 0x135403381d70c4e 0x1a2c59d88bd121e 0x2a441da86f715da 0x75c10a8ad696f3) (w 0x22f45bc80f51066 0xe0c345890f1676 0x2bb41da8a9100ce 0x784484468b8dee)) (q (w 0x1bde07d8b2f1632 0xdd42ab81b510a5 0x1bcc3a3879302c2 0x229414e86f70d96) (w 0x2c5c07d85930422 0x218a37bc0fb074e 0xe9c37b891515f6 0x101c43146f78d4a)))) (q (q (q (w 0x22d45b886d50ef6 0x1a9444c88f10422 0x2dc256bc3a70dee 0x11cc1bd872f1696) (w 0x2bee22980fb0ee2 0x1b5c57d843f00ed 0xdec00586b50d6e 0x156c09b813d0052)) (q (w 0x5840b38b4b08e6 0x1bc439787710f22 0x148c564877b0daa 0x3ec1d3845315ae) (w 0x33c23946b58dee 0x1d4c375838f028e 0x1c8c39286b70d76 0xd741af832f046e))) (q (q (w 0x16bc1ba837706b2 0x1bc43a2877102c2 0x1cc038829d01f6 0x1ede3db86f48d6f) (w 0x2bee0b08ad78e92 0xd7c09a8b1786ea 0x6c40a34b1990a6 0x1e5436686f502c2)) (q (w 0x178421b84230ab6 0x1bac3b283d90a4e 0x1ae435e86bb0d7e 0x1b543b78b1912da) (w 0x243407d80710d6e 0xe9c14e88d310f2 0x108e1af88528363 0x1bd4366874906ea))))) (q (q (q (q (w 0x229414e81b102ce 0x131c35a89150422 0x1a9407d86f709a6 0x1ad61af884a8363) (w 0x22743a2829d06ea 0x2b243bd82110daa 0xe9c45e88cd08a6 0x1aee07181608d6f)) (q (w 0x1ada35ec35f15f9 0x189c54881b1153e 0x6c634583b50d4a 0x2baa345c6550d35) (w 0x2b2235bc4d715e6 0x269c3b946bf88a6 0xcc45b48aea8d9b 0x189c0d8863c8dd7))) (q (q (w 0x1bd64ee877a8363 0x214237bc3b511e9 0x1dbe1d38765880e 0x1d141ba835f10a1) (w 0x23d43b7877b0daa 0x844451829d076a 0x6c457686a5120a 0xec453b476f9522)) (q (w 0x19c0eb8383121e 0x148c1da87738b26 0x19ac4ea83e6934f 0xf52335c6230cae) (w 0x1e4401b855b086a 0x13141c886d5090a 0x2c741f3801f0ef6 0x114422f84611592)))) (q (q (q (w 0xe9c1c188af0cd6 0x59c53f855a93bb 0x1bc4283848501c6 0x2a5c3354a778f22) (w 0x2a5e2d7892894ff 0x29dc53f85bd0b0a 0xe5c54b8a7e94ef 0x19aa53bca770722)) (q (w 0x2b2422886230b86 0x277453b86d50ef6 0xb741da83b10ee6 0xe9c1c182110c86) (w 0x164c03381d70c4e 0x2a44576876f134e 0x1b2c39882c48ee7 0x2d340218a92934f))) (q (q (w 0xe44537801f090a 0xcc407984610a0e 0xb74421866b14fe 0x22d41d8864312fa) (w 0x1dcc46689450422 0x19c0eb86270706 0x1a943308a910b26 0x19ae5b6876f15da)) (q (w 0x5923b7c3a30b11 0xccc332477395ae 0x29de14e8b0293bb 0x1d1436a877b0ec9) (w 0x228c199829d06ee 0xe9c33589030422 0x2a440d88b6d1176 0x25f20d8c1b10dee)))))))) (q (q (q (q (q (q (q (w 0x1b5603381d70706 0x1bde16286090ccd 0x1b2e36587310f8e 0x1a8c155835515f1) (w 0x1cc622f865b0c46 0xb123b2c74706e1 0x25f60b086f91446 0x156a511c52510c1)) (q (w 0x2c7253fc4911356 0x192426e8a6d0c16 0x1d1c54c8a92952f 0xa745378377125a) (w 0x1b54420833101e6 0x2a440d885930762 0x19ac10888b31282 0x1f1c0358b129283))) (q (q (w 0xffc071866707aa 0xe4423e8481098a 0x156a3e3c6470c32 0x196c3574a998f26) (w 0x153c1c187c707ce 0x19ac1d885c30666 0x1f1e4a08a910362 0x2bce45285231169)) (q (w 0x2bf623082b90c45 0x2334367c29d0d9d 0xa741bb4b138a46 0x1e643cd874d1633) (w 0xce45898b2f8aae 0x227436a882b09ba 0x2db42ca88bd118e 0xb8417f83b50762)))) (q (q (q (w 0x231e0d886270c86 0x2c4e3e787370ded 0x22644788ab312d9 0xf9c3988af31286) (w 0x146429083d50722 0x4dc25783f1086a 0x66c2ae855700d6 0x1e640b381610332)) (q (w 0x2c4c3cd86f90e0e 0x3cc26e8a73152e 0x16542c98383074e 0x2a4417f83b516da) (w 0x189c32183b10666 0x210a257c8c70362 0x20da383cb1d0d9e 0x38c0218a9314de))) (q (q (w 0xe6438384c5090a 0x2bf4311801f08a2 0x12bc3e388291066 0xe0c1d381d70daa) (w 0xbfc1da85950b26 0x18f419982e105ba 0x189c32180670762 0x2512257c8c70362)) (q (w 0x20f2367cb1d0d9e 0x131426e84850246 0x7c22883990d9e 0x243c4578afd0c46) (w 0x231c19984af0b86 0x164c1c183a703ae 0xbfc1da80670b2a 0x189c32182e105ba))))) (q (q (q (q (w 0x250446541b18362 0x6c63358b6d0362 0xda2257c0830181 0x16bc47c466b830e) (w 0x1c1e18086428d9f 0x1c620d8c6270362 0x289c57547198faa 0x190a398c45309ae)) (q (w 0x40459947998612 0x2abc24847c7867a 0x231e1af8682907b 0x126a4a0c6270e0d) (w 0x1314331496d88ba 0xc8418f8622944f 0x1ddc3cd8b12863f 0xf643b1878c8643))) (q (q (w 0x27c257453b8a76 0x1dde18b83508ec7 0x1e3632e83650d45 0xdda539c09302f9) (w 0x189c3214a918536 0x2abe1838642952f 0x24ba559c26306a5 0xbec31f4b338b5e)) (q (w 0xe42ea81fc9677 0xe4c1ea85850b12 0x2da42394b71888e 0xe5c48280fb08a6) (w 0x24545b88ab70712 0xa742d7892f076a 0x25142c981d7116a 0x1aac4a58333057a)))) (q (q (q (w 0x84457681b11246 0x1624202858696d3 0x2da4383882096e3 0x2a7c4664b698c4e) (w 0x21525b4c62716d2 0xe4c2c24b798276 0x91c32d83e70baa 0x189c0eb878d0d46)) (q (w 0x24742ca85930706 0x6c45768b690d52 0x241a3c6c2150762 0x1aa44a0881316f2) (w 0x2dee0d88aed16d2 0x2dec2498a9b0c85 0x164c313878d0d12 0x2da435485af122e))) (q (q (w 0x190a2c9c1b115da 0x164e313859305c2 0x3ec41a86d511ed 0x1b560d8891d01e6) (w 0x1b543c6cafb06ed 0xa7435289210666 0x2da435489411026 0x164c1d881b115da)) (q (w 0x164c5b688be8b27 0x6c45768b690d52 0x1b562d789168b27 0x229a54dc45d0901) (w 0x1aa40d885930422 0x1f1a2c9caed16d2 0x14dc46347c789c6 0x26145868666918f)))))) (q (q (q (q (q (w 0x2da6271898495f7 0x177c33f4b7b81ea 0x2dfe271847096fb 0x6060c0818313f1) (w 0x60e11c823d06d1 0x2e0631385750b35 0x2e0e007800d02ad 0x125a5c2c5eb048d)) (q (w 0x2d4c5ad4b878a82 0x14f424b4b538562 0x119424e4b8988c6 0x2e3631b81531717) (w 0x1dea5c7c15311d5 0x269423847198e32 0x4ec428477b92ae 0x57e37d815e934b))) (q (q (w 0xb4a59ecb3d0ccd 0x2e4611e82b303fe 0x2e4e032806705e1 0x27e25cac42d0be5) (w 0x16622f2c5e50bce 0xa0c10c45e78aea 0x188452982ef172f 0xbbc5c98b969733)) (q (w 0x2e5e0a8849d05e2 0x2e6e28084470ae5 0x29a23e9c9bd0fa5 0x15b24decb9702a2) (w 0x2a325cbc53d09e6 0x171c3324a8d8112 0x17741d3859e973b 0x5ec01b8176973f)))) (q (q (q (w 0xb5418a8ab29743 0xe9c2cd4ab385ae 0x2e9610a82ec9747 0x199c3daca190f69) (w 0x2e9e4b287b09433 0xb6a5d4caa912ad 0x165a5d5c0370072 0x2541e94bad8bba)) (q (w 0x287e13e8a1e812b 0x12025d7c05f0b35 0xec2c44bb1823e 0x2ed630f82d29767) (w 0xb5a5dbc62d0b35 0x1b1c0054bb98c3e 0x2eee2a184988d8f 0x2ef62ba86330b35))) (q (q (w 0xda25dfc21705e1 0xd7c4c64bc1862a 0x28de1b38a36931b 0xd4a5e1c4e30ccd) (w 0x7ec16b4bc58486 0x2f2614282ec978f 0x18c432a83670d36 0x254414182f09797)) (q (w 0x28e43424bcd8562 0x2f462ef8373179f 0x183c32c8bcd048d 0x2e9631a8ba497a7) (w 0x2f025eac63512a1 0xf4a5ebc951179a 0x2d5c16b4bd98772 0x2f6e2a1898696af))))) (q (q (q (q (w 0x2f7629b835f17a1 0x2632366c6cd06e5 0x1d3a4c6c33909c6 0x1f741b9874f8ea2) (w 0x2f8651b895097bf 0x14dc4638aa90919 0xb525f2c64917c7 0x2f825ebc2b117ae)) (q (w 0x19243334be18c62 0x1f7e14f87de97cf 0x2fa61588bcb1575 0xb5c240839703fd) (w 0x54006812a97d7 0x2fb603182ec8257 0x2eb25f7c4fd08fd 0x4045bf4bf1874e))) (q (q (w 0x2fd62d4893497e7 0x1dea5fbc5750b2d 0x2d141b9477b88a6 0x2f7c4634bf98b8e) (w 0x1c325fdc35f0c92 0x2a044aa470d8ea2 0x2ff632486809503 0xdd25ffc649118d)) (q (w 0xd7c600c63b1492 0x24dc19c88389807 0x301e1aa869c980b 0xe3c1ec8ac50ea9) (w 0x2ffc1af8a3a958b 0x1a7c30786a09813 0x1a8629b89548d3f 0x197a020c0410155)))) (q (q (q (w 0x16fc2f740ab8b86 0xf0e1c183c28b87 0x15da2f7c5bf0be1 0xe142344577870e) (w 0xe961c083a488d3 0x17ca10cc1d70431 0x16f42ec45f18b7e 0x176e2de85da8bb3)) (q (w 0x7f20ffc1d503fd 0x75410041fd83aa 0x80e0ea82028403 0x18f22f9c62b16b9) (w 0x18ac59d465f8c52 0x287e0ea8a1e9677 0x173a5aec5bf1729 0x73c10345cf8b6a))) (q (q (w 0xe3e1bd838e840f 0x7a21d6c37d0759 0x20452d41e9839a 0x29ae44d8a6a94b7) (w 0x1d8a5a9c2fb16a5 0xbfc4f84763837a 0x2c8e31a8b22972b 0x2e4255cc5bd1571)) (q (w 0x184c5cc4245848a 0x28be1c18a2e9723 0x2ca22f2c5b70bc9 0x203456c4b298c6a) (w 0x1b0e361800a95b3 0x2a35cc6b90015 0x1b4c02b400b8d82 0x1b06391823680af))))))) (q (q (q (q (q (q (w 0x8da369c725046d 0x1cec18942378e52 0x1c8e3b083d88627 0xf62392c76707b1) (w 0x1dac1ec47298ed2 0xfee3b683fa87b3 0x1832258c7850961 0x1f0c329460d8f5a)) (q (w 0x194e3de86528e77 0x15a385c7d50e15 0x1f5425840578faa 0xc4e3e483128963) (w 0x1b82306c7c90c19 0x1e6c37c46e18f4e 0xfee3cd83fa8df3 0x1ba2384c7510e11))) (q (q (w 0x1efc36046e98f7e 0x1c8e3df87228d83 0x1ae2329c7bf0ca5 0x1f0436946b98f82) (w 0x1b963d786e48da7 0x1d52388c7af0e21 0x1ebc3ad47518f5e 0x2e3d1800a8eab)) (q (w 0x1c9211bc7a3046d 0x1e3c36c47258f46 0x1b763c786dc8db3 0x1d723abc78f0ead) (w 0x1e3c3c5475b8f1e 0x1b0e3c786c28ebb 0x1c52394c78f0e51 0x1d0c38047158e86)))) (q (q (q (w 0x1b7e3a186de8e03 0x7a1f0c3e1003d 0xe0400f4385870a 0x1d0e437801e8703) (w 0x7a3b0c8e7003d 0xe0c00f437986f2 0xe1e1c3801e8707 0x7a1eec3dd003d)) (q (w 0x228400f43e587ca 0x1da646e801e8ecf 0x7a3b5c8d1003d 0x23cc00f476d91de) (w 0x1e2e46a801e8f0b 0x7a3c7c8e1003d 0x236400f479b901a 0x1e9e45c801e8f47))) (q (q (w 0x7a3d6c7ed003d 0x741f3401f905e 0x1ebe43983e6803b 0xf9a009c01307cd) (w 0x223c3d740198032 0x15de0ed857687cf 0x1d823a1c1cb0e85 0x21c41bc4761911a)) (q (w 0xe1e0ed838686f3 0x1da23b3c8670ecd 0x21dc3b547699106 0x1db644b876c8ed7) (w 0x1e2a3c2c89b0f09 0x221c3c7478b90f6 0x1e6e402879a8f1f 0x1e9a3d1c87f0f45))))) (q (q (q (q (w 0x1f943d647a790d6 0x7e413801e8f5b 0x2b623d7cb2305d5 0x18dc4de47bd900a) (w 0x19a42e2858a8f7f 0x121424084c50c3a 0x11841cc83848f83 0x1f0e27e847f090a)) (q (w 0x404271832117e5 0xcc419988408643 0xabc15687388f93 0x1f561cb83d48e73) (w 0x4c00c801d11d5 0x5241c047e5927a 0x1b2c3a347ed829a 0xcc42718377101b))) (q (q (w 0x52447548278202 0x18d42cd482f829a 0x19da439c21110df 0x22862ec888f84d2) (w 0x121445cc4050c32 0x234627e898108fe 0x80a46ac27d0551 0x84c52d822b04b6)) (q (w 0x2d5c1a982d491b3 0xb5a46ec61b0cba 0x2832470c1f3056a 0x4743b348e7946e) (w 0x14bc39448ef821a 0x177c46148f38a6a 0x1fb41c183d0937b 0xb5a56cc149029a)))) (q (q (q (w 0x2e661588b2383e2 0x24ba605c5ad1181 0x16b44964c0d8b5a 0x30462d688f8981f) (w 0x304e19983391055 0x3056529820f0709 0x1014450c8a10ce5 0x260c32a8c1788fa)) (q (w 0x5243b34c1989fa 0x292431d4c1b829a 0x5340a487a69493 0x307e1088598983b) (w 0xacc610c04305a5 0x115455e4245848a 0x2d9423b445588ae 0x26dc52c82c488af))) (q (q (w 0x2cd43ba4abd9442 0x2cd632a869c8eeb 0x916159824505a9 0xf62528c51d14a1) (w 0x12725b2c437087a 0x3c40b34c238c32 0x147e28f8556984b 0x1bb2613c6fb0f51)) (q (w 0x155a0a3c1470016 0x131c28e8a51135a 0x30a62d7892a8ddb 0x14742ab4c2b8b66) (w 0x18bc59a4c2d898e 0x147e263851e985f 0x30c6074813502c1 0x26dc4c4895b08e1)))))) (q (q (q (q (q (w 0x30ce2ab87930f22 0x217a61ac6590ced 0x14ac42f4c3786be 0xcfc11b873c9873) (w 0x2e00586e6867f 0x1b9e089812706f1 0x11fa39ec3b30799 0x102433b4c3b824a)) (q (w 0x30fe1d78962987b 0xdd2620c50713a9 0x2ab2621c74f186e 0x14ac2ad879d0e9e) (w 0x311e07286c2988b 0x251400980190f09 0x27c04280c89893 0x313621e855c9897))) (q (q (w 0x5921b0c3610d05 0x1e12627c0710272 0x13542ae4c5182aa 0x16ec332893e98a7) (w 0x19245ce4c558b6a 0x31662dd866298af 0x2e3a62dc64d0ccd 0x9c43404b8f82aa)) (q (w 0xdec2374c5d84de 0x9c43424c5f86fe 0xac416c427184de 0x18cc1da849698c3) (w 0x31662da8c5898c7 0x316a632c24d0cd1 0x2c0834c5b8656 0x1cc07c81668017)))) (q (q (q (w 0x15e02b86f0820f 0x13b2633c6fb0f75 0x2c443c480e901ca 0x19fa634cb430e4a) (w 0x1a0a635c5bb0b6e 0x165a636c3590ca2 0xc941b84c6f876a 0x19fa638c67706aa)) (q (w 0x31ce293855b082e 0x30ea63ac35906e1 0x11c1c04c3b88ba 0xcac1ab837098ef) (w 0x7400c876898f3 0x9446324c7b8026 0x31f61f5846e98cb 0x58263fc45d139d))) (q (q (w 0x75463b4c818df2 0x4cc28c849898ef 0x32161ad83749907 0x208a643c6510d01) (w 0x100c28a4c898a16 0x741c14c8b8902 0x323e1af8856991b 0x324635182e90941)) (q (w 0x1caa63ac32b18e9 0x1e2a649c28f052a 0x243c00e80130032 0x1d144c48682921f) (w 0x325e3a08362992b 0x126a64cc6170d45 0x2faa64dc637171e 0x264c15a811316ae))))) (q (q (q (q (w 0xedc0aa849c97d7 0x1d3c1b84c9d8c6e 0x328664a8370993f 0xdc2651cc6d13f1) (w 0x59a652c7b70e92 0x26243424ad795ae 0x2f3e5e78374994f 0x32a628684f90fc9)) (q (w 0x19e2655c6fb020d 0x195c3f24cad8cb2 0x318e22e8c62995f 0x2f9a658c3b507a5) (w 0x41c5884a899512 0x2b02627cc4f1862 0x32d62958cb38c92 0x2bd265bc01918ed))) (q (q (w 0xdc257ac4dd0672 0x14743944b019602 0x3d4619451d8a4e 0x746244cb989ae) (w 0x329c3c84945928a 0x2bd63248af49893 0x329e4c485dd0d09 0x275a65dc9c50aad)) (q (w 0x1edc0ae4cbd8d4a 0x330626a8556997f 0xb4a661c4dd0aad 0x156a662c1d903aa) (w 0x33260b38cc785e6 0x332e250861d0b35 0x32361d783b71919 0x2492666c2fb1855)))) (q (q (q (w 0x44c1c14ccf8b5e 0x334e22e899299a3 0xcdc2e58b4506ed 0x33561da8498968b) (w 0xf4266bc07b07a5 0x216266cca1d074a 0x15da66dc8570b4a 0xec1e545778b82)) (q (w 0xe941e54cdd87a6 0xe1c344862299bf 0x1202344cb8d092e 0x29a45c84ce18226) (w 0x26e42384a69892a 0xb525c8c5571373 0x33343214c219842 0x17ba666cc2b0c52))) (q (q (w 0x30bc5588ce38512 0x30f661e8cbc985f 0xdd265ec05b0799 0x2aa531c64914c6) (w 0x55424c4ce5896e 0x11941c24ce7876e 0x155c4d6867e99d3 0xe961d283cc935b)) (q (w 0xb52675c6490cfd 0x27c2676c1250682 0xd7c5e74cef85f6 0x214c679c52b19e3) (w 0x33de2d7890899eb 0x10a42f84ccd999a 0x32161488c8499f3 0x155a67dc0f516fd))))))))) (q (q (q (q (q (q (q (q (w 0x33fe28c8cfd93ee 0x10d4680c9f70ab9 0x341662f88ce9a07 0x26dc2e6838b12b1) (w 0x1ac11445cd92ce 0x341e146822c92b3 0x3426104836705d9 0x19a2685c5290ab5)) (q (w 0x151c24b4d0d8b8a 0x34463d9863a9a1f 0x164c2cc4d13936e 0x189433e85970b27) (w 0x145c1ef85129a2b 0x145e4e187b88a27 0x15c268bc39703fd 0x1aac3204d198882))) (q (q (w 0x102c0d280ae8c83 0x304063825f007a 0x2be1da8b8c807b 0x696044811b02f9) (w 0x190212fc6310d15 0x13f4242440b8c56 0x34763ed86849a37 0x2eba5dfc635177d)) (q (w 0x25a42ac4baf80ba 0xbc402e817892d3 0x3486303848c9a3f 0x1232691c50b1051) (w 0x126a4d5c5571356 0x145c2ad4d2582a2 0x349e2d688a88a2f 0x862694c6071581)))) (q (q (q (w 0x165603382850b2a 0x34ae0a88a530939 0x26a696c05f0ecd 0x1fc1c246df8dbe) (w 0x34c629289aa9a5f 0x14ac699c5df0d09 0x16c0be4d3586be 0x181c4d54d3782ee)) (q (w 0xe6468b4d399582 0x2ee65dc85889a2f 0xe3a69dc435079d 0x19a269ecb670ea6) (w 0x19444fc4aef95de 0x1a14341841d0bc6 0x34fe4b289890916 0x18fa6a0c45f0905))) (q (q (w 0x4543b34d438c4e 0x6c42cc4d458212 0x1e0468e41b18b2e 0x351e292855a9a3b) (w 0x12326a4c5750b0d 0x15d42c24d4b92ca 0x2f261448bc89a9b 0x12126a7c45d0939)) (q (w 0x44c3b34d179a2e 0x85c5c04d51824e 0x18ac5f685f29aa7 0x181c6a54bed8562) (w 0x352e2ad8ad30f22 0x8626aac4310bdd 0x2b442ab421980c6 0x189c2ba81b095a3))))) (q (q (q (q (w 0x35662f0867e9aaf 0x11f26adc3b50795 0x189459a4d5d88ba 0x1a745e48afe9abf) (w 0x11f234fca370d3e 0x6540db4d61872e 0xd1e1a38ab4832b 0x353a55ac121178d)) (q (w 0x11644d54d6382aa 0xdda6b2c4c90a36 0x1a02632c33718ca 0x11c26b3c649133e) (w 0x18ea256c4a5095a 0x3ec5264d69974e 0x188a6b5c37b06fe 0x320439b4d6d8aea))) (q (q (w 0x11f4022847e9903 0x115e22b81609adf 0x317a6b8c0f509ae 0x11cc4674c5f89aa) (w 0x35d62ee8d569ae7 0x317a6bbc52316e5 0x1ec431d4c5f9a26 0x35ee1cc84849af3)) (q (w 0xe5c46d4d7d8246 0x36066b4848e9aff 0x360e1bf837d0266 0x18b42f483b10b2d) (w 0x2b226c3c5751b0b 0x36261bf837d1ad2 0x25d26c5c33306e1 0x18cc6374d8d814e)))) (q (q (q (w 0x237a6c7c57518df 0x4c1bc4d918b4e 0xe5c2404d93803a 0x365e08082c49b2b) (w 0x7f26ccc6330939 0xe5c3e04d9b84ce 0x367604981788f83 0xf424e7c633139d)) (q (w 0x273c46f4d9f876a 0x368e28586789b43 0x7a266fccdd19bd 0x15d45494da58e22) (w 0x36a61cb858c9b4f 0x1a946d5c6250c79 0x6ac01a81749b5b 0x17ec3424035822a))) (q (q (w 0x1e443ed83750ab6 0x1e0c4b287810e9e 0x12726d7c6bf0a46 0x126a6d8c49b0856) (w 0x1aac31e4db38c52 0x357e3528d5e9b6b 0x36de23f84030901 0xdd2645cc8b08fd)) (q (w 0x1aa431e4db98536 0x21326dec6251b77 0x19424d4dbf8a6e 0x12f40c74dc1892e) (w 0xef61de8498831f 0x12f6314845d1b81 0x236a6e1c0630939 0x3ec2394dc58b5e)))))) (q (q (q (q (q (w 0x18f26e3c37b06fe 0x1a726e4cbef0c26 0x1612671c69919c6 0x11746204dcb872e) (w 0x373e08c8a169b9b 0x186433b4dd188ba 0x317e62f88ec9ba7 0x2eda6eac3b907a1)) (q (w 0x2ede1dc85750426 0x227a6ebc0e31b29 0x111c2b54dd98b66 0x111c1c983cc9bb7) (w 0x131427f8d049bbb 0x377e0718a4e9a0b 0x12126f0c7b90c75 0x379608f8de3872e))) (q (q (w 0x42c15a846501c1 0x276400c4de78296 0x118423f49d9893e 0x37ae2d8889e9bd3) (w 0xdda6c9c0191b25 0x23946c94ded9492 0xef60a783bc9b27 0x53c1db8ddd13b1)) (q (w 0x9ac2ed49d980fe 0x37be22383d49bbb 0x16226f8c4611b29 0x14f452a4df38aea) (w 0x14f42a08d929beb 0x11f430c86729bef 0xf326fcc3fd0802 0xed42ce4dfb8112)))) (q (q (q (w 0xcdc582459d8c66 0x37f613485da960b 0x18126ffc3330cd1 0xccc1614e018f4a) (w 0x3816292884c9c07 0x273a703c7cf1bfd 0x26bc3424e0988ca 0x382e05180c8935f)) (q (w 0x3682706c63b11d1 0xe5c1e54da18b46 0x38460ee858c9c1f 0xf4a709c0931bd5) (w 0xd541b84e158762 0x386621383cc9c2f 0x386e0a7849900fe 0x387603e808706f1))) (q (q (w 0x8aa70fc5250aad 0xe5c6ae4e218426 0xf441da8d909c47 0x364631b870711d2) (w 0x11944e785ab11bd 0x24c03f889f06f2 0x1c1c47481511b22 0x118c24d4d918c6e)) (q (w 0x111c6c98df71c4b 0x16ac44f4df78c6e 0xf441da88df05fa 0x14647124e278112) (w 0x135c20085551b26 0x10c41688cf0b1a 0x5e40718115023a 0x10946fb88d71c4e))))) (q (q (q (q (w 0x2241ea83d1086a 0x23a40a8837b1b22 0x35ca2aac6370e0e 0xe41bc4d73823e) (w 0x187c15c805d0b12 0x16126c8c2ef05d6 0x18746c9c5891b36 0x23a417e8dd89b37)) (q (w 0x38142454dd98602 0xdf431d87b112ca 0x15546fbc8d306fe 0xcc41b84e0591ae) (w 0x233c08f88b71c4f 0x1ecc3a789b708e6 0x122c0da863b0f76 0x20b46bc8965091e))) (q (q (w 0x5e40df80e3109a 0xdfc1be8d8302f6 0x15544698dd906f6 0x34144d44d839c0a) (w 0xccc19888ed105a 0x36441aa8371064a 0x36fc4784d058c62 0x1eec3a78e051a0a)) (q (w 0x259424587b3136e 0x1554469837d0f62 0x15566c18dd906fe 0xdec1bf80e31ae5) (w 0x1fae14d87ea9a0b 0x7cc0e18377113e 0xb5416b8177064a 0x155445b82b11a0a)))) (q (q (q (w 0x1eec3a78e051bb2 0x155631d87b3136e 0x16c0a4808906f1 0x8aa2aacd830aaa) (w 0x4346f84d058422 0x360e03f817a9ae7 0x27c44744d91829a 0x347a2aacdd90aaa)) (q (w 0x177c5e74d1f829a 0x7d42c44dbf853a 0x28dc3d74e058aea 0xbd2714c8e510e2) (w 0x37ac4744e2b8c6e 0x36826f5c30105fa 0x84444f4da182a2 0x38b62d185b111be))) (q (q (w 0x37ac0a88da114a6 0x37ae18089f09b43 0x236a717c09307a9 0x37ac47485550b5a) (w 0x38c627e847c8aab 0xb5a719c21105e1 0x1140bc4e35823e 0x17c6954e378076)) (q (w 0x153271cc63700ba 0x14942454e3b87be 0x25b271ec37f06fa 0x28bc2cd4e3f8c6e) (w 0xbc446f889f0c3e 0x236c71685a30b62 0x190c47483970732 0x35fa716c55510e2))))))) (q (q (q (q (q (q (w 0x18d447488df0b46 0x38b62aa8e2d0c56 0x23a444f85b11afd 0x1554716830105fa) (w 0x35fc1cc87ec9aff 0x91a6bfc55510e2 0xbc417582b70512 0x2394438821103de)) (q (w 0x234c6ef81789c5b 0x15541bd83b5078e 0x27c44748d7f119e 0x23c3f5821e9c83) (w 0x1eec0bc872100d6 0x234c527863b01c6 0x81410b8379171a 0x23a41bd8e410b36))) (q (q (w 0x18d46bf88cf13e2 0x7742aa88710fda 0x65c1b847eb8aea 0x26dc0df846f105a) (w 0x1eec3d981770e9e 0xd54527863b01c6 0xae45c682ef11a6 0x39042cd821706f2)) (q (w 0x27c4474837b06fe 0x15d431a8d7f119e 0x65e2aa88710fda 0x23c42328d8911a5) (w 0x23945af8e291652 0x85c1bc8c5f0aea 0x35fc4678e410b36 0x155443887ed0aea)))) (q (q (q (w 0x18d40cb88d70fd6 0x8aa0cbc9f111d2 0xbc471682b91c3a 0x65c44f82110b32) (w 0x18d42aa88710fda 0x65e2aa839b0aea 0xde64f885ab11d1 0xde61bc8d9d113d)) (q (w 0x4cc0a8848f11a5 0x259423980e306f2 0x18ec3d987b1136e 0x233c1bd837f06fa) (w 0x27c447488df1afe 0x7cc08582d686f3 0x65e0cb83788fd7 0x38321bcc09302f5))) (q (q (w 0x11cc4db87b313e2 0xa3460048e581c6 0x36844744b2986aa 0x37dc0cb88db13e2) (w 0x22da62fc9f111d2 0x20b42398101158e 0x5f43be81bf136e 0x31dc01d8045091e)) (q (w 0x5340a487ed11a6 0x21c41be813302a2 0x233c2aa837b06fe 0x155662f88d71afe) (w 0x27c44748e1302f1 0x23942aa819711b6 0x35fc467837b06fe 0x155613281fc832f))))) (q (q (q (q (w 0xb520cbcdd9032d 0x7cc56348e585ee 0x22c1154c5f85ee 0x362604283cc9aff) (w 0x64009801d0ed5 0xf0467448ff91fe 0x33a631984990936 0x17c2383c6370e0d)) (q (w 0xacc1694da18502 0x18d41764dd983e6 0x36062298d809bef 0x31fa706c62d0b2d) (w 0x18d456d4c7f8c66 0x1354324896a95b7 0x387602381fc9c27 0x21ca714c2ff0c89))) (q (q (w 0x19244d64e2d8aea 0x32b2721c4d51c83 0x1b1a656c247068a 0x2d22722c0ef0206) (w 0x743cd4e4789aa 0x206e40d80130032 0x392623081130d91 0x37d627884631be9)) (q (w 0x392e22084470031 0x91a12fca3704bd 0x19dc3398269062a 0x1ce639c82c49c9b) (w 0x343e31784631a1d 0x29c6324833d14e1 0x1262727c11b16ad 0x13ec4ea4e5182a2)))) (q (q (q (w 0xb0c12b86689ca7 0x39564b38a210676 0x211272bc4130759 0x380a72cc9570a4a) (w 0x2bdc701c1cd03a2 0x219257bc8690666 0xa8414e87e3011a 0x39760a888789cb7)) (q (w 0xd7c0c280bb0371 0x1cec37f87e31806 0x20943948725037a 0x2dcc28f841307da) (w 0x270c2458d470aae 0x1ee4386860d12ca 0x18ec3dd87b30f62 0x74c00481d108a6))) (q (q (w 0x1494444886d046a 0x1d0c2308dce8177 0x23c044807f0392 0x153c05d887502f2) (w 0x396c601460d912a 0x21f4353889902f2 0x256a306c8950c1a 0xd7c6b4848d133e)) (q (w 0x317c44046ff8a6e 0x1cee2d585a310ca 0x2b023f1c13b1089 0x2f1a6b4c4dd0672) (w 0x5340a487430236 0x1a9459d4e5b8562 0x329665281609cbf 0x12725b5c57716d5)))))) (q (q (q (q (q (w 0x49c5914e6182a2 0x27ee0aa89fa9647 0x1d0a731c5431ca1 0x1fac178811b041e) (w 0x396e1588e5b18be 0x399617b811b1731 0x399e0a681490e85 0x8ac0f985a31101)) (q (w 0x46c3a1820f00fa 0xbdc67788910216 0x224439d8635110a 0x39a631a888519de) (w 0x3414735c5a31109 0x220473381f1010e 0x224417b8e691cb6 0x8447354e6d99de))) (q (q (w 0x22041588e6d05e2 0x224417b8e691cb6 0x15dc5934e5b99de 0x72c0f581f3048e) (w 0xc541694b279116 0x59a734c2f70562 0x1ac633c63b18ce 0x91c169825d045e)) (q (w 0x72c06b8b271cd2 0x38c72d88031116 0xbc41088951179a 0x33bc44882f70562) (w 0x91c12e8c20964f 0x7c401b822f1cd2 0x25441078b270e86 0x222c0e582f1179a)))) (q (q (q (w 0x8aa593c2f70562 0x3782734c1f1006e 0x39ae0b08de18df2 0x22445938e6d8266) (w 0x38c72d880319de 0x39be13e8226964f 0x211437fc13b0dfd 0x18dc44c88791ce3)) (q (w 0x33bc4488b270c62 0x55a593ce5b1006 0xbb4031821116d6 0x1d3c1b88355141a) (w 0xc944f2863b0f76 0x317c17b82b10396 0x22643188487164e 0x33bc44888450dfe))) (q (q (w 0xac416a8e5b1006 0x18c46848b2705ee 0xac442286ff1132 0x200c17b8cef1122) (w 0x2e643a149e59cb6 0x27ec59382f102a6 0x2dae158863705ee 0x2dac108873b1109)) (q (w 0x33bc44889e510f2 0x26244ad473b964e 0x2c9e28c848c93cb 0x22422f3c2150bcd) (w 0xed45de4b6b9ce2 0x34262d98864977b 0x1cee67788910e76 0x123272dc52b1865))))) (q (q (q (q (w 0x1d40b349d393a6 0x39ce00987429ce3 0x1d0a73ac5a71109 0x39de0098019003a) (w 0x2d7a73ccd091121 0x11746ca4e7b83ee 0x39fe30e8a929cfb 0x2242740c4350ab5)) (q (w 0x35d44424e838c76 0x34ea6bac67f16fa 0x13544c24d3b80d6 0x3a162188018930b) (w 0x380a5f5c46117d5 0x3a1e39d88691442 0x380e39d8e0310d1 0x2c62744c3970905))) (q (q (w 0x3a1c1998e8b8e8e 0xbfc432873b10d2 0x3a1c3d9863b1122 0x3a1e7438d109d1b) (w 0x1612747c40107a9 0x27c44484e918802 0x27f2743ce8d1d0e 0xbfc3214e8d8602)) (q (w 0x3a565048b4a9d27 0x3a544344e979122 0x1b441614e998e76 0x209431d83310f76) (w 0x21a40e681d1037e 0x281c1634e9b8e76 0x7340808e9d8c76 0x3a7e39d886903a2)))) (q (q (q (w 0x1a144e9835f0285 0x194c39185e10a66 0xfcc27587870dd2 0x1423884730952) (w 0x222443682350012 0x3a642a7898912ca 0x114c0e981d10f56 0x29ca002ce9f1d0e)) (q (w 0x16cc432800985fa 0x200c74d800501c6 0x4cc72c40059d32 0x24c0b9414382e6) (w 0x2247338176846b 0x31320a1c87d0286 0xbf473c44a989a6 0x3a6440189650286))) (q (q (w 0x21120a1c891000a 0x74474e40bb8176 0x194e39d8869039a 0x2ec0a186e981c6) (w 0x3a64401800510fa 0x22446bc88911d0e 0x582002c8911a26 0x1cdc37c80fb0fc6)) (q (w 0x200c39d88691696 0x18ac31f83010177 0x37ac4014143800a 0x1cec4348b4b0fc7) (w 0x3ec5b083ce90db 0x37ac10a880319f2 0x1ac4428d571702 0x87c1d385a91102)))))))) (q (q (q (q (q (q (q (w 0x1c7451f86bf0b5e 0x1cbc39a873712ca 0x7340e7829d10da 0x226439d886908a6) (w 0x2d2e31587989113 0x21f444488650176 0x140a186ab0d4a 0x19da002ce87112a)) (q (w 0x18ac31e40bb8a0a 0x2254444c6ab0287 0x142c4124c4d9d0e 0x35e619283310cee) (w 0x21940ad829d043d 0x181c5ca82c7091a 0x1b444b289891aea 0x73c3ce87910e42))) (q (q (w 0x1cec43481cd03a2 0x50c35288990a46 0x313443e8e87112a 0x2e5401b8d9a8e43) (w 0xe5c242847d07aa 0x156c2ab8435098a 0x1443a873b0e42 0x50c35288990a46)) (q (w 0x313443e8e87112a 0x21f65ca88648e43 0x1f8c39088810b5e 0x1cec6bc88688e43) (w 0x313650482c28fc7 0x3a0a6bac09302e9 0x18646e74d798e42 0x225419887e3104a)))) (q (q (q (w 0x21a400288751d0e 0x1b4416188030e76 0x7340e88d790f76 0x15ca3f1c73b10d2) (w 0xd7c1b84d79884e 0x18346bd8e669cb3 0x194c0718803108a 0xb0c19888250a16)) (q (w 0x1f8c31d87bb0da2 0x1cec43487211122 0x1443a81d1039a 0x38c5398e87112a) (w 0xbf439088910ca6 0xfb4276460d9006 0x22443068d088fc7 0x1c845b5460d8e42))) (q (q (w 0x181c5644b6b8c1a 0x179a684cc730826 0x282444845e78c6a 0x16b44404a098e42) (w 0xee41d88e729af7 0x3a24716845f08c2 0x174444585a7110a 0x142c2d988651af6)) (q (w 0x3cc19288251b46 0x282416382c301c6 0x18345b588990caa 0x1443a81cd03a2) (w 0x1c844488e87112a 0x274a002c73b10d2 0x1762306c491173e 0x1cec57b472184c2))))) (q (q (q (q (w 0x2bde1d383d09413 0x2e025b5c0e30901 0x31fc1da8e6785ca 0x16a45028881110a) (w 0x21f400288790b5e 0x380e70188949ce7 0x2e341e8839b0e85 0x1ac44283b51aa6)) (q (w 0x16bc10f88810b52 0x21e40e681cf053a 0x21f439a871d000a 0x39cc4368874839f) (w 0x222c73b41cf839e 0x1cd62ba89be8e3b 0x21b61cd808907a1 0x3a1243ec14b1c11))) (q (q (w 0x273c24c8a1d08c6 0x21f43a1814f175e 0x15d41da859710da 0x1443c888b0c66) (w 0x73c2d388908e87 0x22443a18e7490db 0x1472e4743839e 0x22443a18d7a937f)) (q (w 0xbf46ce4743839e 0x142c74a88749af7 0x1cec43481cf1122 0x7441928c4c9c13) (w 0x21a40e78891039a 0x17b42cb41d18e76 0x1744123871d0776 0x22140e8867b0ba6)))) (q (q (q (w 0x185c32c865710da 0x21e444581cb0c1e 0x1d0c4018e09000a 0x21b40e8867690db) (w 0x21b63a188031c12 0x117424183890afd 0x3ec3d988750f3e 0x734329863b01c6)) (q (w 0x2244002887903a6 0x171439d8869039e 0x21b444081d10cf6 0x7363a188031c12) (w 0x73441280f30ca5 0x73c44887431006 0x2fba0e6c73b10d2 0x73444a41d188ba))) (q (q (w 0x73c74b41cd9d0e 0x35ea0e9c73b10d2 0x285c44a457f937e 0x1174422835f1412) (w 0x74c0798875104a 0x21e4071857f1006 0x194c39d8869000a 0x5e22bfc1cf1122)) (q (w 0x3054374c0870dd2 0x22440e5815105fa 0x1443c8465039e 0x1e7c0e988028f3f) (w 0x1443c845d10ea 0x209450b8e028f3f 0x1eec07180f30da2 0x22443cf863b0ca6)))))) (q (q (q (q (q (w 0x21d439d8869039e 0x1ba41ee473b83a6 0xbac38e82b9041e 0x1a4c2a38549141a) (w 0x200c0a882fd130e 0x21e40e5879f0e76 0x7340e78891000a 0x375a0e5c57f1132)) (q (w 0x74c43a865308ba 0x16c43a188811006 0x73c44881cb10ca 0x202a002c00510f2) (w 0x10346ee4197832e 0x73617d8bec8397 0x65a0e7c45d1b65 0xbdc5cc41d39b8e))) (q (q (w 0x6c631381b08aff 0x37e2329cd6b032d 0x189c6b646e987fe 0x1cee31b8d628e3b) (w 0x1faa3a1c63713f5 0x195446e479f8606 0x200e00d8bea8fd7 0x34aa2e6c4df0b99)) (q (w 0x195461e480b8c6e 0x211600688d8904b 0x30ba432c6a71831 0xcf419048698c5e) (w 0x21b63178c908643 0x1a7a43ac2991689 0x148c6a5469f8c62 0x1a26318868890f3)))) (q (q (q (w 0x4b6096800f0261 0x2092098c2b50f3d 0x204422479f8d4a 0xf440228cd8904b) (w 0x16ac2d88924908b 0x22c404887f89103 0x22c404088ea910b 0x22460688b8a9117)) (q (w 0x225626384d307b1 0x226600280f1188d 0x284a46cc01d196d 0x2376285812512fe) (w 0x34f24bfc1e7058d 0x1a9c5584987800a 0x27ee51282ca937f 0x19d4262832508e2))) (q (q (w 0x15dc31146758ce6 0x2896202867a9413 0x255a558c44d0ae5 0x2dfa4bbc16112ee) (w 0x18243058667161a 0x2d161408cf8961b 0x188a5c5c92918f5 0x12325ccc6550c62)) (q (w 0x83c1154beb826e 0x16c445a4bed80fa 0x54006812e982b 0x30660938cd0825f) (w 0x2c842374c2f88fe 0x2c864b389b709be 0x30f60a5810b02ed 0x311e29585251229))))) (q (q (q (q (w 0x311c429852310c5 0x1a343438622988f 0x31ee26e883e8d1b 0x15b25c2c5bf1709) (w 0x141433c4c919af2 0x33463038d58996f 0x18ea472c2b111c9 0x19c24c4a199432)) (q (w 0x17c24c4cd980c6 0xed45c44d2b80b6 0xe646c44b898c66 0x193c296867e9a7b) (w 0x4ec297848c9a97 0x358e3af83ac9ab3 0x14296853313f1 0x258615689609ad7))) (q (q (w 0x35e622584450025 0x35ee45085d30ce5 0x592241c61d0905 0xfb42ab4d898276) (w 0x140c04db38ab6 0x179600285e48303 0x1ae25b3c00516cd 0x1422a46b9800a)) (q (w 0x1b1e00286c688ab 0x1b0a588c0051621 0x1439546c3800a 0x1cb6002872c8e57) (w 0x1b02393c0050e4d 0x1436946c1800a 0x8de00282368da7 0x328a0a3c005028d)))) (q (q (q (w 0x144fc4ca3800a 0x324e0028c9293f3 0x313a19fc005067d 0x146344c4f800a) (w 0x2e002800a98d3 0x1ce269fc0051a7d 0x147224739800a 0x371e0888766800b)) (q (w 0x375e03e820f0459 0x3776084811511d5 0xd7c2958b6315f1 0x380e17e881e9bf3) (w 0x1f8c704c7250f11 0x6e402886c69c8b 0x3f40c980eb036e 0x6dc02881b89cbb))) (q (q (w 0x3bc002818500a3 0x1c043c38e5d0fc6 0x36cc20b83d90e46 0x1c2c2db85570ab6) (w 0x1c063a689c30e8a 0x1f8e4848da71215 0x123272ec6c30e55 0x13145054e738282)) (q (w 0x155c46988cf1ceb 0x26dc4e18e3d03a6 0x1d1c3a6870112ca 0x37e407183710e8a) (w 0x255452886830ca2 0x1c06295835f0d0a 0x307a6fcc0fb15f1 0xb945184e3d8aea))))))) (q (q (q (q (q (q (w 0x2a5c63f83b51cef 0x1c0464f87dc9cf3 0x2d9c36b470186be 0x1b0c3894c9f80ee) (w 0x131c5c84e8383d2 0x148c3424e858a36 0x189431389389d0f 0x4c00c87a29d2b)) (q (w 0xf6248ec91d003a 0x54c24d4e978d8e 0x289274cc4650c6e 0x7841634a258806) (w 0x3a761ff83cc9d37 0xe446db8d6f006e 0x3a8630d86729d3f 0x6aa751c0f31061))) (q (q (w 0x2caa752c26b04d2 0xbe45e64b2b83ae 0x38fe0a88e3e9d4f 0x1e1e391878709cd) (w 0xb0c162802f1d05 0x3aa60fc858c9d07 0x182432482c51199 0x1ae44f04eab8cce)) (q (w 0x278609d89768d73 0x3ab611c8243069d 0x166a757c2f71649 0x3ac631982130782) (w 0x3ace290851b1685 0xbbc572c20915c9 0x3ad617f862b05d6 0x2b961758ae511cd)))) (q (q (q (w 0x288427181010ded 0xbe45e346f792ce 0x28dc3514eb78236 0x1024200856a8d47) (w 0x2b613580ac9d73 0x38ca135c3311b2d 0x4742424d978c6a 0xdc1e64e338732)) (q (w 0x2c8e17b8b229d77 0x3af629b813b0919 0x307a75fc6351c79 0x19c2cb4c1f8c6a) (w 0x1d541d64ec18b32 0x54417847559686 0x5ec068817c9d87 0x3b1e32489709d8b))) (q (q (w 0xbba764c5cb13f1 0x5f210cc2ed0432 0x47c5394ecb823a 0x2b1401982ca9d9b) (w 0x3b46316869a9d9f 0x2dd26b1c6c71ac5 0x16125bac2f5074e 0x8fc70ec5871c3a)) (q (w 0x5ca11fc5c10b7a 0x4340bc45bd822a 0x34c1c14ed38296 0xc946f64ed5808a) (w 0x45408483829daf 0x307a76cc1bd02ea 0x38c22dfc5c10b7e 0x11746b745c188ba))))) (q (q (q (q (w 0x126a718c4fd183f 0x26245074edb94a6 0xac41764a0f92ca 0xc9c197872c9dbb) (w 0x21c0f8822a9dbf 0x3b8e04783d29dc3 0xbd2772c33713f1 0x1c9a773c3550266)) (q (w 0x18541694ee98e22 0x370e0338dc29dd7 0x1992776c3331bd9 0x47c16a4eef8c92) (w 0x3bce14c89f89de3 0x22ba11fc2ff047d 0x3bd64f885af05fe 0x3bd44948cef047d))) (q (q (w 0x32ec1bb423f93e2 0x2b5e56b83769253 0xb0a555caab16f9 0x2f7c76341e183c2) (w 0x162e0ee858a97bf 0x321a65dc2ad0585 0x11342b54c8786b2 0x156c2648b6499df)) (q (w 0x4f43634ef58aae 0xcb43324ef7826e 0x19245be4ef98c9a 0x3bf65b2855a9df7) (w 0x15ba77fc389149d 0xd64395456f889a 0x114c5904f0186ba 0x3c0e1e3858c9643)))) (q (q (q (w 0x3c1611f85b31279 0x8fe11f85a71279 0x22bc11f85bf1265 0x105c4fc423f9e0a) (w 0x1c9c37281048b7f 0x16f604385bc8dcb 0x27e2457c11d02f1 0x40c58849338872)) (q (w 0x3c1619c8bc2927b 0x123a783c6a71669 0x3c2677b86c70756 0x13ae392878909d5) (w 0x592392ce570915 0x28623c4c13d00e2 0x2122785c4cd0c96 0x19343324f0d8276))) (q (q (w 0x3c4601489869e1f 0x58c20d80291589 0xa40b34f13891e 0x255c2568f129e2b) (w 0x114c238847307e6 0x31f663e855c9e27 0x1b1c78bc04f02c9 0x18d431889389e33)) (q (w 0x16ec4ee4f1b85e2 0x3ec4254f1d8b6a 0x3c8609d884a9e3f 0xb2a791c4130ab5) (w 0xdb20f2c32f03ca 0x1fc3b6436d9926 0x45c17c8a349e4b 0x3ca617c8a569e4f)))))) (q (q (q (q (q (w 0x2f4a787c32b1e1d 0x85c2cd4bd3847e 0x3ca61588f289e57 0x16e62dd85b90f55) (w 0x1eae0ef832f0595 0x1a0a1b0c65106c1 0xbd2186c651061a 0xfe42e746518c62)) (q (w 0x137c2668b428b9f 0x32ee1968cba9e5b 0x3cbe1ab835b0e4d 0x11c423983f3130d) (w 0x19ae33580e09e63 0x1c4a799c03f0aa9 0x1d5e1c787138eae 0x161279ac14d0ed9))) (q (q (w 0x17ac4df4f378c2e 0x174c0fe4f398c5a 0x91e11f82469e77 0x1eba561c23f1585) (w 0x8fc54747af847e 0xd1611f8344951f 0x2ada1a0c23f0681 0x8fc50f4ab7847e)) (q (w 0x28de11f8a36943f 0x2fa255dc23f1575 0x8fc5f04be9847e 0x239e11f88e697c3) (w 0x62009c23f0025 0x8fc00e4019847e 0x33b611f8cec803b 0x1a7a646c23f1919)))) (q (q (q (w 0x8fc4ec469f847e 0x393611f8e4c93b3 0x392a12fc23f04bd 0x8fc6564e4b847e) (w 0x35e611f8d78995b 0x3ad246cc23f11b1 0x8fc3514eb5847e 0x2cae11f8b2a8d47)) (q (w 0x1ae211fc23f15c9 0x1e9a066c197019a 0x743b64ae58026 0x110472580131e7b) (w 0x643c74f3f888e 0x2ee27a0c013003a 0x645724bb983e6 0x75416b4ae5803a))) (q (q (w 0x743b34f4383b2 0x3c7c4004f458026 0x18241614f1f8a4a 0x4c00c8f3c9e8f) (w 0xc9c197872a9e7b 0x3d2e19c88289e93 0x22fa7a6c1bf14e5 0x199a7a7c81301f6)) (q (w 0x140440d4f519e8e 0x2cd42f585e91c9a 0x1954402862d137e 0x82c1154f538d4e) (w 0x1ffc08088088417 0x3ec40a4f559616 0x2bdc2474f579182 0xc0c5394f598266))))) (q (q (q (q (w 0x3d760998d809eb7 0x195434e83671c99 0x18c47b0c6a71ebf 0x3d9609d81609ec7) (w 0x3aba508c14d1421 0x34ec2ad4f6783e6 0x40c0664d3b82ce 0x10ac2168698819b)) (q (w 0x10c42a54f698786 0x8fa2a5cb350d16 0x292c575423f946e 0x7400c801e8d17) (w 0x75c52b4a4b8026 0x4ec40f4a5783b2 0x10041e74f6b90c2 0x3dbe79088089edb))) (q (q (w 0x19427b8c0331e61 0xae46cb4f738c3e 0x6fc0e187e09eeb 0x3dde12583768fc3) (w 0x210a7a2c0191e89 0x3de607180f5146a 0x21ca7bdc2b11b2d 0xf627becd970c3e)) (q (w 0x30b46d98ef70826 0xdf429180f90ab6 0x3e06439878e9eff 0x91a7c1c2111bed) (w 0x18d47534f858646 0x3e2629b88489f0f 0x3e2e07480f90d8d 0x20da7c0c3871f01)))) (q (q (q (w 0x1a027c6c92d146a 0x2d7471e4f8f8bc6 0x212a71ec6351c5a 0x17dc1b74f918dfe) (w 0x2c1c7808f938d02 0x3e5632483330cca 0x6aa7cbcc5d06dd 0x365c4434f99868a)) (q (w 0x28bc7be4f9b83b2 0x3e761338246945f 0xb1c162825303d1 0x3d3608b8f4c9f3f) (w 0x20727d0cb5d0b31 0x1227d1c83f01ea 0x3e9e2c68fa58396 0x204a7d4c52510bd))) (q (q (w 0x1b0a7d5c83501ea 0xa245ae4fad827a 0x3df46cb896f05d6 0x3dfc2454f7d8422) (w 0x114c3c089c312ae 0x3ebe4178be09eff 0x26e25f2c13b17c9 0x26e62298d7709ae)) (q (w 0x3ec616a8abb1565 0x212a05dc6ab0175 0x3ece4db87931c3e 0x9f444580d105d5) (w 0x86c73482270456 0x2aec10481f318be 0x224c4a3892b1ece 0x3ed60f78b5e9cd3)))))))))) (q (q (q (q (q (q (w 0xa3415088850459 0x13cc3f24fb78436 0x111422587e49f73 0x20747d1885c9f77) (w 0x3efe2e982469f7b 0x2fe27e0cb5f048d 0x2ed47e04bf98542 0x8bc13d8abb1bb2)) (q (w 0x7cc0498dd98456 0x3f0e5d78e209f83 0x16242c384050bb5 0x3f1e3a787a89f8b) (w 0x37660f98a431bb1 0x1e0a7e4c2a117b9 0x204105415f82be 0x3f2e0408e208417))) (q (q (w 0x368467c83db0749 0x296c1dc8a310502 0x91a1d2c0810426 0xb5416d82b303d6) (w 0x3c227e6c3410567 0xea453f4fcf8efa 0x21727e8c521086e 0xe4c6fe4fd389aa)) (q (w 0x184477585890b0e 0x3b22775c1f30c86 0x23841c04ec98b92 0x727eacf431772) (w 0x36227ebc4f30a06 0x4ec42f4fd98df6 0x3ee62818fb89fb7 0x3f7629f85450fc9)))) (q (q (q (w 0x381a7cbc35d1f2d 0x2fce5f984e3147e 0x122a703cfdb1039 0x3f861e88fdf874e) (w 0xf441ea84250785 0x7d41cd858c9fc7 0x3f9e22387e49fcb 0x3f927f4c97b0589)) (q (w 0x3e960fa839b1f4a 0x259437c8a3f1e25 0x58a7f5c72f0e6e 0xcc0138abd0de6) (w 0x385e70b82ee9fdb 0x3f8a7f7c0331579 0x5340fa839b1a0a 0x3fc604982fd105e))) (q (q (w 0x25ba7f9c6110b11 0x8446cb82eb0d22 0x2e4e5c983829feb 0x21824dcc1011371) (w 0x2782511ca2313c2 0x25bc6fb4ff78a4a 0x3fee2f089f89ff3 0x23aa7fec42f0799)) (q (w 0x17846b14fff8572 0x400e21f855ca003 0x3cba6d2cda51e5d 0x1c942a950059622) (w 0x1c961508ad68aa7 0x248256bc53f0fc9 0x138c3ff4a239446 0x7540eb8226a00f))))) (q (q (q (q (w 0xeac1d48e96a013 0x402e5ae88729d2f 0x16f62de8fff1b2d 0x3afc71e828905d5) (w 0xcc47e44fff8422 0x70c49a883f0ff2 0x3f261bc8f7d037e 0x1a1420c82791945)) (q (w 0x1e0438687db0376 0x34c44ab83ed0f06 0x1bb4291845310f2 0x121c7f841bb86be) (w 0xa8c04f8f9884f3 0x10fc3fc81bd1896 0x25943c88d47086a 0x114c6988957098a))) (q (q (w 0x27e08a85251126 0x37dc15b8b8512dd 0x1adc04f883e8833 0x114c417885f0a4a) (w 0xa841ba409f8266 0x13145658d4690f3 0x1fe433c885f087e 0x8bc1c482a504ba)) (q (w 0x8fc2e981ef0b1a 0x2b2e32a889308a6 0xcbc3968e851df9 0x3ba40f44b8588a6) (w 0x328e3618f009897 0x1afa774c5e3179d 0x3fdc42f4f999e46 0x4f409b8f10a01b)))) (q (q (q (w 0x13c428087e4a01f 0x2e6e5cd891ea023 0x151429f85d70fc9 0x8fc2828f631306) (w 0x6ea2ebc89305fa 0x23a442f8701065e 0x1c2c0dc41bb9292 0x2c464281850e8a)) (q (w 0x1b0c588872b0dfa 0x50419783270dda 0x1fe442f870106be 0x26e441f88e9037a) (w 0x61608180ef1292 0x6aa37ec35f1a65 0x9b439649b9864a 0x174c569824716ca))) (q (q (w 0x19dc33d86470cb2 0x8d2699c89311d2 0x28dc2a54185830a 0x275c33b85d309f2) (w 0x3d8e29b89e08a97 0x2af47f68751071d 0x138437982cb1686 0x114c7de81611fd6)) (q (w 0xcc407d815911d2 0x3dc41654751907e 0x3dc651089b7157a 0x19ca7f5c3770e8e) (w 0x3cde2e883931e6e 0x21527f6c0270595 0x2162809c8131ec6 0xd1433b50158a4a)))))) (q (q (q (q (q (w 0x3ce42788e4ca02f 0x201432a8b351ea6 0x3d4e1d8859a9e73 0x195434d84311669) (w 0x57e0af8956a033 0xb2a80dc3250595 0x10dc634501d8da2 0x12a46168071203f)) (q (w 0x114c0b289ab0ab6 0x1e443c186fb01f2 0x30b6291895712ca 0x7f2810c57b08e5) (w 0x19b40d5502384c6 0x40962c48585007e 0x409e21b85e313f1 0x40961cd81152049))) (q (q (w 0x3cee2c28f3b0b11 0x1622814c07f11d5 0x23aa815c39b03f6 0x46c08583a5874a) (w 0x154c002875ea05b 0x349a002c45308e2 0x16cc41445538b66 0x305660a892e8ebf)) (q (w 0x219a693c5b31169 0x16b448b502f8b66 0x290e0498a42a063 0x2272819c5eb0b31) (w 0x201a81ac8c10b62 0x16cc44e50378b66 0x40ee2d988aaa073 0x179a702c39b1c09)))) (q (q (q (w 0x3e842cd42818502 0x40f61d88a309f43 0x40fe0e982af1e61 0x2e9e31d8ba712ad) (w 0x1eec4c386fb1e29 0x11a278ac63b149e 0x2d3c1655041896a 0x410e2d38924969f)) (q (w 0x18b41238b2b2065 0x2b361c98acca067 0x212a822cf6310bd 0x3d9442f50479ec6) (w 0x412e380885ea093 0xb1a814c0892051 0x3ec5c8504d96c6 0x4146307863ca09f))) (q (q (w 0x2162829ca3916c5 0x96c2c350559eca 0x13e433c50579c3a 0x3d8c42450598cae) (w 0x14144d4505b916a 0x417e7b28848a0bb 0xd60d580350aa9 0x155622985231721)) (q (w 0x2492830c5a91231 0x17ac1a250638b52 0x41c798506584be 0x1f743eb86fb136e) (w 0x419e2d489389e63 0x41a62ef8cf310ad 0x97a835c2e11461 0xd34832425f8bd6))))) (q (q (q (w 0x41be2d78836a0db 0x418a838c33114dd 0x41d657690738b5e 0x22aa83bc5251091) (w 0x22a457690798b42 0x311c4f05075a0ea 0x2d3283dc48710c6 0x215a5a6c6610b5e)) (q (w 0x249283ecf630b5e 0x2054834c94120d2 0x1b5483e829d0b5e 0x1b5683a86ab169a) (w 0x41a283ec5e31ff5 0x16bc48b8f57053a 0x41d435586d5169a 0x201c4a090788dab))) (w 0x3d5e454905b169b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3925396717713596383555582153961607545359867910),(4,92919471218836),(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(26,36557583422799868134201316216436605076),(30,66800826099900788803485832),(32,108313439240333),(40,10551960982613777399815),(43,84929621543246900267909127),(74,62871448287302216013889668),(79,42041865822749650357364025229243490357),(85,1144052860663316666),(86,1067465272343003277),(87,15503909011),(93,9335178538108174434461),(102,25691629156803867679301638),(131,1261054627659587589),(149,954848893111279751),(150,954862087519273109),(151,954862087519248519),(152,1031423831812808851),(161,2097401),(163,25994340227052891329839108),(175,28412966877232324765974536),(192,2150128559605231334346751075393563),(193,17047216301),(194,12756591099582859340787027069312485457361862306883128413839381),(196,9224371956933029240979),(199,122608030015634),(202,708130115659372115451963482134),(203,548888),(206,102265387180181),(210,828761847977156741),(216,1121527164602957921),(217,101715093651496),(221,5152346093858695571378451773825046),(229,16913375373),(230,136901949825159),(231,1121518367436087446),(232,1139534415213011092),(233,186922681524277),(240,11363649245956354228265),(242,1387164214124453908),(244,10773348923201055662084),(254,810742502202318980),(255,1026915284316102788),(256,1026919682362613892),(257,1026919682631049348),(259,1324114368627269638),(261,828758550046343303),(268,74357424264358696855126184),(282,6789163015433339715732),(283,1806001728584532012),(287,9408668234492650209430),(290,8412562077158187901096),(291,102266259734690),(303,77380661434351570115723426),(309,1387155418031472669),(312,1720444882952527919),(316,74961850186085227605983319),(320,127008962388143),(345,56826302738953897734586516),(352,227799103071384261606796066828),(373,104465954029718),(377,2892057),(390,1720444882952626235),(393,126035017979635242799349786),(399,1108009767241474203),(400,562996688168853533),(415,307041168527758110209454997532),(416,851279847053607069),(418,1139514621251829917),(419,1031425481885720733),(432,1720444882952609823),(438,122113314174700370147098665),(444,828755250907390102),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(455,1459221259950268420),(466,42208019475749999322772976451391094904),(470,1468229558850871302),(478,999917328669024391),(481,1035945575865442438),(492,15053020595190753755202),(494,923326993851793540),(496,932334193106534532),(498,986377388634980484),(499,119860593524899),(509,129661279064764051601522700),(515,12618009843414641926169),(517,139104932864184),(524,77077544251979759514599586),(529,117656267702335),(554,262468981064678267941168398340),(555,3394583752915957235732),(564,981902380739747986),(577,1022438075987951764),(588,122060220711062),(591,123709488226454),(596,193520556744781),(598,1531276106215890964),(599,62870046267194771252543621),(600,124826092304153396034289690),(606,1121518367436087431),(629,2515281263158786803703400460992540),(649,1135030266232471708),(651,207264452165712),(654,122408425186410819356295234),(655,1585320401255964703),(669,2555846082063747991168796903096350),(677,348491518001475304880847238265711334015133),(681,15302197369),(682,4685909894469455093780),(695,9445746397716004733073),(699,15436906723),(703,99517144924293),(709,1062975421309026341),(713,75264709141078651300274302),(714,131404995559591),(718,130857387614374),(732,227056332455986),(734,41210753561563853072449862780507439224),(735,2251609936497483573855380341899308),(736,1139534415213011140),(737,139654017630414),(742,1878069770868924493),(743,13429788191944442880044),(747,42540468506038860689894486414093107320),(748,130307430383788),(749,138554371571884),(754,314470321470415540720478142508),(755,130857387729071),(759,131407076245678),(760,139654017433774),(761,136901949825174),(774,63477573991950504935607605853692813334),(800,1139547611433017528),(808,1148522370530853014),(809,66526158282805),(815,17181909207),(821,5152252031876799858599500044206227),(826,5192923331761277002917761473871892),(836,636378257146731710388489994372),(837,13909281927475604398109),(838,9482775003198496850098),(847,77380661294714143345311906),(848,14093884498192089202719),(849,77078245480485829779751074),(858,98964569841716),(859,3579091735399373381661),(860,19948382936384840604368900),(861,153941627314198),(862,175930383605791),(863,12618144956902162473030),(864,1751958533056086060),(865,1823994134176776196),(866,3318039),(867,1842008532686258180),(868,7748447747163028619411),(869,15385147558008749203476),(870,187470893776944),(871,125358553333801),(872,3547445),(873,1769972931565568044),(874,626472923923199467674380443689),(876,3318025),(878,3318029),(879,15089778950056423038980),(880,3481873),(882,17613974810171790883760327713186004996),(883,959366236432547907),(884,1153060607123661005),(885,3579051201351513407517),(886,572010485097603134),(887,3514653),(890,2810177),(891,15385147554160458506269),(892,3514649),(893,3547417),(894,1720444883556876319),(895,572023678968258585),(896,572010483016966175),(897,3416349),(898,227806659927749087301724176396),(899,16711868569),(900,3547421),(901,3383583),(902,3547423),(904,3252517),(905,2662693),(906,3350821),(908,2810153),(909,3449129),(910,9224493560170953719986),(912,130307430383793),(913,14352044320389790793794),(914,270229722879893512),(915,1783483730447679532),(916,14942340130748496445506),(917,1819512527466643500),(918,1842030525603495980),(920,3579060210201847570461),(921,11400650838089163833364),(922,127008962699433),(924,51177427936563469212387987540404125700),(925,118211795796103),(926,936862535100989575),(929,968375086901174407),(935,3547457),(936,2765504760755326054958567280319180377501671446),(938,262474119257666047147430658054),(939,1319609671501783044),(941,3318087),(942,3318109),(943,92369446707228),(944,80273342496875),(945,7674552683927042113669),(946,27917795388),(947,756685010740740136),(948,1026900988382969956),(949,954843394345042004),(950,1134987379439861884),(951,1031448573777313925),(953,176473294159880),(954,4612100396326377136148),(955,1135011022027194523),(957,3468402264857574031380),(959,3449175),(960,3514711),(962,1143994578694602878),(963,2150173130585465956269840052797468),(964,1261055727171215367),(965,963850593599782998),(966,270242367599198228),(967,1035908187637710950),(972,136905707823257),(973,684627416702812184),(975,1148557009912176828),(977,1008886589873487968),(978,3481969),(979,810728206269186100),(981,1387137825308483604),(982,657604719426961424),(983,1040435979876663446),(986,3121529),(987,3449113),(990,9187163169526385188888),(991,69521167673649961417113753),(992,114856402431532421088256060),(993,9335065928322052685958),(995,562996686222671901),(996,138548934582325),(1001,3137845),(1002,125908377272456),(1007,684626311486185496),(1008,1013398437112283152),(1009,7896165820435117408342),(1010,1117012568181407864),(1013,9408969982265559056532),(1014,887298197302730884),(1025,959367887847751827),(1029,968382783885197465),(1030,11843372695856515293204),(1037,981897982155882520),(1042,8523422683936004055175),(1043,562996686222655517),(1047,1116976830361927800),(1054,3579091739247999762454),(1058,1026937276561793160),(1063,80273342496798),(1070,3394583760612538630164),(1074,9408979013657022865618),(1076,77380661434351023514378446),(1078,631424986680919950936589779111),(1079,127008761233574),(1081,127008761233577),(1082,8389361709),(1084,21475344401),(1086,127008022667411),(1088,126459139006505),(1090,1116968032187777040),(1092,16980582625),(1093,9150242661430939549736),(1095,9445872513899875238061),(1096,1108003719121903763),(1098,123314344747336099095494722),(1100,14942159953224739758086),(1104,9445872513899271258316),(1111,7859141721854412128389),(1116,77380587575316034992365765),(1123,1720444884831887391),(1128,9445872501804441968788),(1130,105015240130704),(1132,981897982156251301),(1134,1153060607123431581),(1136,8449437547607555735699),(1138,103366241099924),(1139,9408668237791386419350),(1141,1116972980930379896),(1143,7859069664260307075112),(1145,122407650373614628820762655),(1151,981901280825409620),(1159,981902380337037398),(1166,1008926177124515936),(1172,436900847075950640),(1177,17614238560735380151424580822902341649),(1182,119989023840511190087385094),(1184,16711999641),(1186,1144034165945630846),(1190,12618036870511105556559),(1191,37782510954692559136563222),(1192,1107989974287294614),(1193,6936804533563372576901),(1194,1720444885033271358),(1195,1540282755446382614),(1196,792726454291169289),(1197,1720444882952806462),(1198,1265563178176659478),(1199,3579060201952221798408),(1200,11363577188362718978073),(1201,1148536116574019782),(1202,3383639),(1203,3416445),(1204,1715924790651093072),(1205,4612235516962065334364),(1206,1108007568553975958),(1207,130857387319462),(1208,1720444884832018494),(1209,1153061708313116883),(1210,66498963579883003948712076),(1211,3468379745755899019284),(1212,1265563178176757782),(1213,1540282755446104086),(1214,2213848007114865426452),(1215,11363649242107861958661),(1216,9445872506202152935572),(1217,1153061709319864540),(1218,12544348973408069525524),(1219,30225949706249592599789572),(1220,3383679),(1221,3137917),(1222,4686035992510107738141),(1223,10330559503190271901704),(1224,117112082432133),(1225,117112082702469),(1226,11363464594523139842073),(1227,1387137825643929625),(1228,1148557009912430812),(1229,136905707921577),(1230,3137913),(1231,3137657),(1232,77379369968584137202663508),(1233,140754199847065),(1234,954810955395702807),(1235,1878034033519509524),(1236,1148557008301686972),(1237,3579091739247999860758),(1238,4686022494356415168604),(1239,4685968444013859700798),(1240,833250051756556328),(1241,140204713124071),(1242,1391681012522254396),(1243,3416405),(1244,8117288054694178029629),(1245,3448953),(1246,1035926878865449012),(1247,9408979023553500029150),(1248,1108012517094514854),(1249,3514721),(1250,2892097),(1251,176478126587984),(1252,2629941),(1253,169878707732528),(1254,1873550777609060432),(1255,127008023134358),(1256,3449173),(1257,115465033918161135642271766),(1258,120960574963917),(1259,1153061709319864508),(1260,1031448024155627655),(1261,1148541614467235975),(1262,1711436586065690677),(1263,1026943868463800416),(1264,3468379745756301697044),(1265,2287666510257906286612),(1266,1860056471401291838),(1267,689132662241525788),(1268,120960574922900),(1269,7748667831708851914846762539794462),(1270,136905774579798),(1271,6198795141428650868776),(1272,2039992),(1273,9150274193224595308596),(1274,959375034605666356),(1275,2891897),(1276,262470492037476332793191841836),(1277,1535760461839237140),(1278,17181909176),(1279,846777897163399315),(1280,959370087072440467),(1281,968383332164452484),(1282,16711868600),(1283,3088693),(1284,9224480048822248685746),(1285,120960709206164),(1286,1148522370933604502),(1287,15237582613719651237950),(1288,855785095612801159),(1289,9445872513898734067869),(1290,21476401200),(1291,1139527817807241364),(1292,563017031751532604),(1293,833251703238492188),(1294,13758939272),(1295,105015844151461),(1296,3416373),(1297,76170591335560848139821076),(1298,1153060606586691772),(1299,1711489362825265260),(1300,990909029164490899),(1301,117111746961555),(1302,125354527105048),(1303,8523224517304854429828),(1304,130857387475110),(1305,130857387475113),(1306,1139511872942481556),(1307,140200551743650),(1308,3137857),(1309,25703202864),(1310,20737130544),(1311,3514709),(1312,140204713124024),(1313,101166412488857),(1314,1153060607593250925),(1315,3449209),(1316,2629753),(1317,981897982155915292),(1318,544982289659494420),(1319,544983389372448788),(1320,1720444883154198590),(1321,116010826121366),(1322,9335052421375286984858),(1323,140200081907862),(1324,1531270607113969684),(1325,1040432680804884615),(1326,9445872513899069612189),(1327,77075810163451341560742024),(1328,77077544224949913936593032),(1329,572025879065509936),(1330,85838345315539249942134796),(1331,968375086901149846),(1332,69521167678161807784345734),(1333,1143998428126150782),(1334,37783433305389451108917273),(1335,454896551270359060),(1336,14020097521897922011165),(1337,828755250907390100),(1338,9076816019291618558130),(1339,563017030878797865),(1340,117111746961556),(1341,1445688469291941908),(1342,720660063086346385),(1343,3579091736498750930966),(1344,38388007008281438160666684),(1345,136901613223960),(1346,77682819070750989487849650),(1347,3121473),(1348,572025878327312444),(1349,21475328017),(1350,828750302903738501),(1351,76171514145718916993065096),(1352,175925887311889),(1353,125909249728676),(1354,1387154318989631508),(1355,16711999672),(1356,228704928907344),(1357,118211795779732),(1358,125354526449688),(1359,16712122549),(1360,684600476050317336),(1361,1585336894333091927),(1362,117112082825309),(1363,175930249445405),(1364,3137879),(1365,38387896242240905932324934),(1366,175930383663135),(1367,136905707921561),(1368,1153045214430232721),(1369,76169374120719644240347284),(1370,8449437547608159789189),(1371,1135033015347019972),(1372,9298226478423836270728),(1373,1139514621721690274),(1374,15384967400829514850324),(1375,1878069772278267964),(1376,4612235510914550038588),(1377,9298190461723391656069),(1378,262473514794756239832709087236),(1379,101167217803412),(1380,12618144956902162448454),(1381,2843689419778691437015474414944926715582537813),(1382,139103590695117),(1383,9335160511064610136211),(1384,4686022487209388245054),(1385,572024229395562527),(1386,9408947487359716966578),(1387,77078171598925695356076152),(1388,729667262408097924),(1389,1126026915603955899),(1390,3579091739247999860806),(1391,4686035998007800537158),(1392,1711437685778645084),(1393,1139511872942481555),(1394,981897982156111924),(1395,1139511872942481541),(1396,9335160511064878760114),(1397,12544222866021097578525),(1398,17181909223),(1399,4612172460519632535612),(1400,436900847075967036),(1401,9371909852130196578344),(1402,572025878662856733),(1403,13154451527),(1404,279256165802983444),(1405,37783433282890147018801172),(1406,1126035161941188755),(1407,1148555905367113890),(1408,563017030878871612),(1409,563017030878797872),(1410,208915598884909),(1411,1711436586065240109),(1412,193520556818449),(1413,810733700538114069),(1414,37782326446705681365180436),(1415,114860497212360430753120276),(1416,1787965337157812228),(1417,15790975927630359339028),(1418,12581251468754743345222),(1419,279249566853939220),(1420,21475328041),(1421,563000536660877337),(1422,4685909894469455069254),(1423,153941761531924),(1424,15385147574503235821645),(1425,959366238378991749),(1426,103366442524836),(1427,1540353673946349590),(1428,12819243129),(1429,1040433780048076967),(1430,136901345706132),(1431,436900847075950633),(1432,125909248548901),(1433,139653278580777),(1434,9445881522749001416894),(1435,54407860551667615931891737),(1436,563003285439946777),(1437,17181909173),(1438,37783433282889047305846804),(1439,37783433354950489835978772),(1440,1711436585126035539),(1441,14610298737421724516418),(1442,139654017458353),(1443,1711436584052219964),(1444,15385147558010427047996),(1445,16711491737),(1446,1121488672970309656),(1447,1265544484197007380),(1448,169876224376840),(1449,136901815607429),(1450,756674562896945192),(1451,828761849185280148),(1452,11363577184513824161817),(1453,136901815607460),(1454,139654017376430),(1455,1139536614974136484),(1456,1531332180906229780),(1457,1720444882952634419),(1458,15053020599039849799746),(1459,1751936540138848260),(1460,12544348967910376710164),(1461,117112082825237),(1462,16711999669),(1463,10331311656559005868052),(1464,125909249663140),(1465,1585320401457291293),(1466,846825343151766330858523050071),(1467,136904701288617),(1468,1008859098927800343),(1469,12544348967910376710169),(1470,1720444884832018526),(1471,12544348966810663755796),(1472,1121523316177813670),(1473,117657945956485),(1474,3925075450783760361640902047366122241029160980),(1475,9076811512392852299974),(1476,127008694296791),(1477,1026940575633997924),(1478,14430027923),(1479,1117010915222388856),(1480,3579091739247865643028),(1481,74356280539201229489848452),(1482,2039977),(1483,9445746396066401747101),(1484,1148557008368713906),(1485,77380587624842982482444384),(1486,1711436586065633340),(1487,9076838540034976899143),(1488,828750302635278469),(1489,1108012517094113351),(1490,1040435979876712623),(1491,544987237797502998),(1492,1724930340168572950),(1493,846777897163235461),(1494,1108012517094375535),(1495,1108012517093875847),(1496,959382182505652377),(1497,1031448570488758405),(1498,1022420481855627428),(1499,1148544913941799047),(1500,8449491592453157101716),(1501,1148541614467629206),(1502,127008962699430),(1503,1040432680938946695),(1504,139650796069038),(1505,14020088513048594579485),(1506,1135011021691650204),(1507,8449437547608159715461),(1508,1108016912322150575),(1509,9445881522744840306863),(1510,1107986675551035542),(1511,572017632124321840),(1512,4685936917165053018160),(1513,76473819184912146277613718),(1514,1040435979876737174),(1515,9372053976120003051668),(1516,127007552766087),(1517,1148541614467727510),(1518,4685936913316628004895),(1519,4686036001304657494064),(1520,9408668239440653861014),(1521,4686022481711024300054),(1522,4686035992509906411545),(1523,1711437685778513980),(1524,77380661434328480975593634),(1525,12617996332616565071891),(1526,828755251175825543),(1527,1139534415078768788),(1528,1108012517093662791),(1529,4612172453921891459101),(1530,136354877866025),(1531,1108016365720871110),(1532,4612140932571448442897),(1533,4686035992508430155807),(1534,1720444885033402430),(1535,1720444885033213983),(1536,8120680496),(1537,69827108929567),(1538,1135033560404377661),(1539,9445881521099733975103),(1540,572025877991653407),(1541,125356406153268),(1542,139653278580857),(1543,138553766936697),(1544,125358553636948),(1545,98966516506685),(1546,1144039660952993913),(1547,633901773896644841369205645522),(1548,7859209291242790887558),(1549,756688860172288040),(1550,810732055700734004),(1551,120960709206149),(1552,846777897163571333),(1553,1130538760830238870),(1554,1261023840260128773),(1555,3023129),(1556,136354743648297),(1557,16644866089),(1558,172884047579947010287395558667343909535765),(1559,66498779337645340180627590),(1560,1261054626988498963),(1561,38386973864503724162400276),(1562,1153060607593251003),(1563,136347965653055),(1564,1116962534630105183),(1565,990910129817165981),(1566,7932928713543084351635),(1567,140202162667727),(1568,139102516822221),(1569,1950194986617077808),(1570,572010484359102495),(1571,139652338819167),(1572,1589840494832894014),(1573,262473513614020486333089488900),(1574,544968543817842724),(1575,119996218156275477900419097),(1576,9371914346387263750270),(1577,1585335794821406800),(1578,208924121587772),(1579,1711437685778587708),(1580,208915598762076),(1581,208915598639163),(1582,1720444884831576111),(1583,125906229469332),(1584,103366241058964),(1585,127008492937429),(1586,1711543788650594349),(1587,66522131365896),(1588,168797668150216573936684183442075429158916),(1589,210015244607582),(1590,210015244501051),(1591,130857387704535),(1592,11807069267783719813311),(1593,14094897809210108289103),(1594,175930384293947),(1595,108312969494662),(1596,175930249535519),(1597,9150287690829337993309),(1598,106398016348957236963983437),(1599,127008023158934),(1600,169876224393236),(1601,118210788319255),(1602,175925014814737),(1603,210015244632123),(1604,1139532216054038556),(1605,76170591758968490734878868),(1606,8043748802220791185540),(1607,125352849211455),(1608,1153045214430617760),(1609,1819512527466668073),(1610,1445725307562344510),(1611,14757962747159198941214),(1612,9408947493957323702462),(1613,9150584977888807780472),(1614,14430126215),(1615,19948751844240868136501252),(1616,572024229194088508),(1617,314468808947960346194156240900),(1618,279256163923705876),(1619,1860118046267129918),(1620,9335169515514481582200),(1621,1950105370647273477),(1622,76473265944715673285705885),(1623,9335183041156771053688),(1624,127008023117960),(1625,4686035998008270356540),(1626,4686035998008135876639),(1627,9335178530961348853917),(1628,38386973864499874327928857),(1629,1387177408666705956),(1630,936857587298787463),(1631,1896029188494884872),(1632,1585335794821480533),(1633,1585335794821480477),(1634,103366442524835),(1635,154487894032464),(1636,3579091732646768836616),(1637,74357461301979076122427542),(1638,125356472975401),(1639,126459138850857),(1640,1720444882952806479),(1641,118211795656837),(1642,127008492937366),(1643,114362498031751),(1644,122060220457095),(1645,126459138351134),(1646,13960265861),(1647,1026937277233332422),(1648,959382182505652371),(1649,77380661420849021262217422),(1650,1144052860663341242),(1651,14899929223),(1652,8523395679379461947524),(1653,1720444885033402462),(1654,64382089111547529435299997),(1655,1013431976714305681),(1656,572017632124207135),(1657,572017632325533727),(1658,7895778481180013936688),(1659,125358687567913),(1660,139654017458350),(1661,12544348966810663755801),(1662,66526963810396),(1663,122603667464284),(1664,66526963794000),(1665,114907086069852),(1666,1040432680335081608),(1667,828755251309903921),(1668,945892588104301574292467490895),(1669,1585320400517718047),(1670,1711498158918041660),(1671,140202431144134),(1672,3407993),(1673,2793593),(1674,1148554810150936802),(1675,8117526753722108256404),(1676,1153045214564835488),(1677,1139534415078654100),(1678,1544804498559189054),(1679,9076626844463339307143),(1680,1540298698834763798),(1681,9335047913923944972316),(1682,1108007568553951385),(1683,139649252049017),(1684,4612122919274464043068),(1685,122060220211335),(1686,7342560826347343609896),(1687,7785255666367503343748),(1688,3579082729299630088214),(1689,191585055368480542020667614906882174242462238895341599),(1690,1720444883556900895),(1691,828750302635262087),(1692,37782510954696409709248534),(1693,871594419770074149619782328340),(1694,959381083127947397),(1695,562167573797991605099480959979389916266540),(1696,990912328840544404),(1697,140754200355000),(1698,6198813158030546354216),(1699,1585320400987488287),(1700,129757876101284),(1701,1720444884026613847),(1702,129757876101316),(1703,1108003720128938134),(1704,7859128219301800099880),(1705,1121523316177813639),(1706,131407076384942),(1707,1121527164602982497),(1708,12617982821817683009561),(1709,127008023118020),(1710,120960709206212),(1711,1148557009912316094),(1712,125908847075538),(1713,30830486412040401280090116),(1714,563003285842878486),(1715,572025880273862718),(1716,563017030140936221),(1717,2576128491667288936085707345477676),(1718,9224480049372071608498),(1719,120960574963845),(1720,3579051193653321211926),(1721,125908376821907),(1722,761196308224721044),(1723,12987079838376353505309),(1724,1013429776952729733),(1725,9445872513898734256301),(1726,120960574529669),(1727,828755251310133381),(1728,544983389372465174),(1729,828750302635278471),(1730,140203236540623),(1731,140203236565199),(1732,1261055726500126728),(1733,175930249560117),(1734,544759511306622050728527675525),(1735,130857387729111),(1736,101165808427143),(1737,8449626707038980866180),(1738,125908377288852),(1739,1040432680939102358),(1740,1040449725517054102),(1741,8449559153044570308740),(1742,828755250437603476),(1743,127008023019656),(1744,139654017433777),(1745,9335178530960543547549),(1746,262473513798478917671705632772),(1747,127008962683044),(1748,129757741752484),(1749,17181958393),(1750,17114833145),(1751,4685909891720541683774),(1752,1108003719927685270),(1753,193520556818509),(1754,139104933036257),(1755,117112082899092),(1756,175926021529617),(1757,140204444664033),(1758,17114800353),(1759,572013783833624617),(1760,1108007568553951367),(1761,1108003719927357575),(1762,15301369897),(1763,64381498707634834069553192),(1764,9445872513349314060436),(1765,129757741859029),(1766,139102651064525),(1767,1139527817807241369),(1768,1139528917520195737),(1769,1153060607593439420),(1770,127006747459719),(1771,828759099802067079),(1772,9335083926778918805640),(1773,1013431976714674336),(1774,9150292209824074612856),(1775,671102870770851908),(1776,2302073),(1777,125908847075476),(1778,1031445275242569881),(1779,968373436022988947),(1780,120960574455955),(1781,2039961),(1782,8120664112),(1783,123708817047688),(1784,125908376780947),(1785,127008962543780),(1786,1139534415481462938),(1787,1040435979876712614),(1788,3136225748696426758169),(1789,936857587298803845),(1790,138554371571901),(1791,1711436585126035509),(1792,1914090322020401200),(1793,1135008822265348120),(1794,127008962322565),(1795,1116976278525370391),(1796,12876304794493026664514),(1797,62871706577752443885592712),(1798,1148548762367180998),(1799,125908377272518),(1800,129757741613093),(1801,4686036004055785652309),(1802,127007553347720),(1803,11807024193849462538300),(1804,1004416529646256264),(1805,7933032305682778628231),(1806,8707894651362471149736),(1807,1585320401323089951),(1808,8523224517304988532871),(1809,125908847091925),(1810,1108007568822427798),(1811,175926021627933),(1812,17181909161),(1813,968378385436033174),(1814,127008962560169),(1815,114362364010649),(1816,1139534415213011077),(1817,120960574496901),(1818,7859141737249454194841),(1819,887310291930628229),(1820,968375085223190663),(1821,1144037465621381325),(1822,1144041314314469545),(1823,122060220833945),(1824,4686036005155297280092),(1825,4686036005155297280085),(1826,20605184100368234344513846969725632540),(1827,15385147560759206117436),(1828,959366236768223379),(1829,123709689569415),(1830,77380587633858430155210914),(1831,6789217068525815013509),(1832,122060220711065),(1833,123709354033357),(1834,15385147558008279416877),(1835,1468229559052197894),(1836,175930383761439),(1837,38386973855492675073204244),(1838,262463237744553761983627837444),(1839,140204713124021),(1840,1108003719927611545),(1841,1148541614467629209),(1842,99517144965253),(1843,9187519006128649740439),(1844,74960190033170583555866724),(1845,66522131382292),(1846,83021248274452),(1847,7047484994707095077028),(1848,1261030437329993745),(1849,12617996332616565121031),(1850,118211795386461),(1851,1071983718196256919),(1852,1121527164602867925),(1853,1139536614974202029),(1854,125908511531156),(1855,125908377297060),(1856,193528073035870),(1857,51177306242105847302383458256748167174),(1858,3579078225700204462100),(1859,14093884489946423287870),(1860,1031445275242807444),(1861,27917778985),(1862,17181909145),(1863,130305886814344),(1864,1031448573509214404),(1865,16712122537),(1866,136905774579814),(1867,2150190460839210870385628521054212),(1868,14899929235),(1869,11363649242107862130708),(1870,995408230879887496),(1871,959382183109771397),(1872,1153060608667254963),(1873,7822122094977765023765),(1874,8744747577974843482260),(1875,1107985025880760470),(1876,1062975419295572101),(1877,940927526516756041472816939028),(1878,103915929854108),(1879,103366241099940),(1880,1040455773166313607),(1881,119687567288493311217205314),(1882,9187334327205899813014),(1883,1031423832416788613),(1884,1067476821644779680),(1885,936857587298771077),(1886,12618144951404268347417),(1887,130857387729065),(1888,1108016365720846471),(1889,9076766459352000544921),(1890,828750302635253896),(1891,1720444885033345086),(1892,309517956961044677848063229998),(1893,7859141725702904152197),(1894,7859141737248850182297),(1895,419245490346004150271289601012829079904276),(1896,9445881521099197178046),(1897,7933059319581075726472),(1898,7342691439533838475398),(1899,12684566576),(1900,492749102924242514252317917318),(1901,9076798001592225022102),(1902,1107989974287294630),(1903,1842030525804879918),(1904,6789217063577542926469),(1905,114362498097297),(1906,2535563670948496279326199804018734),(1907,1107983376008601623),(1908,572008833883701295),(1909,9298280535363260162217),(1910,68727597342768),(1911,1711437685778645052),(1912,7859159753297432559769),(1913,262470492037476332793191866414),(1914,123323420671528301392281666),(1915,15089828501747556081668),(1916,1711436585125765173),(1917,1720444885033345118),(1918,123323420585954960468557890),(1919,887275652884635668),(1920,1819524075560099884),(1921,1062975419496824969),(1922,1711436586065502237),(1923,9408979023552627589310),(1924,8296352310013454361379438493581316),(1925,563016479982395452),(1926,756652568838610967),(1927,208915598770235),(1928,30225949706249592599814150),(1929,465562775817001839479646700767038520082452),(1930,20106601892634477058237805738774904838),(1931,1261046930004426759),(1932,1012719579562548998697247719428),(1933,6789203551128319410278),(1934,208915598762037),(1935,54407270129758117061894165),(1936,810695765172363287),(1937,1585320401457242183),(1938,9297848144166145523836),(1939,139100368904345),(1940,1148517421923115158),(1941,1108012517094375559),(1942,119688268305299409180672066),(1943,1783483730783207455),(1944,63638818749637804675283783426603368454),(1945,98967322140813),(1946,9297848146915528573052),(1947,1153060608197492941),(1948,5192928284428498101635479162257432),(1949,76473007717332334281031812),(1950,1135026966690889852),(1951,1135030815786934396),(1952,1035947774888738918),(1953,101167217795220),(1954,981897982156013608),(1955,1387176309222187044),(1956,1819512527668027438),(1957,756690507694317608),(1958,8301863595017879396505),(1959,8264952076524132671509),(1960,114859316620739711664037924),(1961,1108012517094449318),(1962,810733705034899477),(1963,628948804001716140498294734868),(1964,12618455734966553337938),(1965,815244452025278612),(1966,680110070025592902),(1967,77380661434359819607441570),(1968,77078356160943125211873442),(1969,4685864854621132103700),(1970,1261055726500126740),(1971,125906699329705),(1972,633902378359595182179548192902),(1973,1134990677303287831),(1974,1067465824917815432),(1975,810731501649297431),(1976,69288037731723697135210547218877661190),(1977,1148542712301273238),(1978,1040432680334966931),(1979,175925887344677),(1980,628950011304280844876661334037),(1981,1040432681140428950),(1982,1144041311294529686),(1983,8701468188776658409987367395074069),(1984,7305671841799350550630),(1985,1040435979876712617),(1986,619027450555899340452879679642),(1987,1040431031470203030),(1988,756674562762661928),(1989,15089819494548301324294),(1990,68915560935085892810080284),(1991,1720444884831682607),(1992,6641399890214407012377),(1993,115464222261428490498195516),(1994,1000371018179327176932072439861),(1995,14094753694022032130095),(1996,871613155500394659892387553359),(1997,828755251108692070),(1998,1067455377946484898),(1999,762659319474213650280250245124),(2000,9372054001961546399910),(2001,9150287705672744869909),(2002,9298190430382947631237),(2003,76170776127303093832450181),(2004,1116958684795887703),(2005,8264843990133075779605),(2006,122406949266701350246432772),(2007,5172628522807927705058730556031096),(2008,472948712273240629038416101524),(2009,12581490159535329566772),(2010,1139536614974136489),(2011,9150413815811247374385),(2012,9150598491985956544632),(2013,9150598490336890331256),(2014,614065413200864267834007109654),(2015,9335119980315284979874),(2016,76473007528172902856016025),(2017,74357461319976430255505543),(2018,1135033015346757796),(2019,3023169),(2020,2832532237709644473218602946668531813861203999),(2021,1040432680335081607),(2022,55617266207346879662104724),(2023,8438495061204280295303905735229444),(2024,463924093772226582),(2025,37782510914158511343714324),(2026,69217792390001096586739844),(2027,1013431426018943123),(2028,1950106469487812616),(2029,1116958684124225559),(2030,9408956494009484279928),(2031,1540340480276619346),(2032,12618455726717397557330),(2033,1035945575193837702),(2034,129757741392005),(2035,9150598490336890830968),(2036,846844077627690166491336065044),(2037,16617074155169874735957636249720864774),(2038,11363464594521126412293),(2039,126033652911562739270451205),(2040,74961850388756007065149560),(2041,135805055565988),(2042,9482774998797631430806),(2043,3579060210198559006740),(2044,1071983717659377830),(2045,2576140874392338474293128824471596),(2046,936862535101046920),(2047,9371986446864805601430),(2048,314470321433436478679359209476),(2049,193520556802065),(2050,262463237929012188374643032068),(2051,5756068766866458976280),(2052,101166882300067),(2053,9372022476764154806441),(2054,74957828471581697439375380),(2055,247614304797868557028076740617),(2056,9335169517714511872120),(2057,67705454280627576560590868),(2058,1035883995898568791),(2059,77380587633858429014261917),(2060,9445881522749001294014),(2061,1387212592636002324),(2062,1950091627557322772),(2063,1382790498151249048522658191463833430554361860),(2064,12544240880419606929428),(2065,851279296895164548),(2066,5213205735017699649397080919842949),(2067,21103746043024152918170034886351994924),(2068,1116976830026424440),(2069,125909249466501),(2070,345768095545343994452156277145637171142776),(2071,11275624569),(2072,125359358943328),(2073,77077544414110445611589794),(2074,1026919682362253364),(2075,92369178271768),(2076,98967321780276),(2077,126455112474726),(2078,130857387548838),(2079,6896266878942124191754822730432516),(2080,995413179621859474),(2081,126459139006564),(2082,74958086829581520802619412),(2083,54406347747512935403167764),(2084,10331293639961473130516),(2085,9150157083689821372469),(2086,945879281988037223644999745556),(2087,29319919527918515347955737),(2088,17181925625),(2089,1445725305683034163),(2090,10331212565272575811604),(2091,8707894651362471190696),(2092,1139540462795194525),(2094,1148557008301424797),(2095,10330933333846187515924),(2096,126458870366249),(2097,126459138834473),(2098,633902378470208070084587700381),(2099,139653412798505),(2101,1071983718196306105),(2102,77380661434351571055165597),(2103,125354794885148),(2104,454892702174257172),(2105,15436906537),(2106,140754200330408),(2107,756658070088245288),(2108,126455112310824),(2109,76771438561932525716054036),(2110,314470321581096005162735452204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a47ab80fb1699 0x1b5683a86a50daa 0x17442018e110ce9 0x2af43a346759e6e) (w 0x2d367f5837706f6 0x2e4279bc6591f7d 0x16a474a4f5788a6 0x4dc5a64fbf8c7a)) (q (w 0x2d36229878d027a 0x1aac352907b1245 0x416e13b86049fd7 0x2082834c5c50c09) (w 0x1a947f590759bd6 0x19542a54fbf9f7e 0x174428686728a97 0x41ee6f588009fd7))) (q (q (w 0x3ec0a186a520e9 0x36b445a4fbf9f7e 0x2c540e94fbf9f7e 0x205a58ac45306fa) (w 0x41d62ee85df1aae 0x201a83fc5a9102d 0x41c65150819bd6 0x1bec3a7829d06ea)) (q (w 0x4f4038815e9947 0x12347808d1c82bf 0x40c22980cd0d86 0x148c07d819701de) (w 0x2b2438c821e9a3b 0x14e02a8053009a 0x41ea38cccf31a39 0x1d5283dc70101f6)))) (q (q (q (w 0x2b242ad84370b52 0x31ac65187830f3a 0x134c09b832f1e62 0x57c7428977169a) (w 0x2c542918453209e 0x173c700415f853a 0x2e443d08b650f2e 0x1b043968b851d0a)) (q (w 0x148c330845306ba 0x173e193832f162a 0x37ac83a8cf31001 0x57e2bc815f053a) (w 0x1cb42f088951721 0x403c23947a18b9e 0x114c378877102ce 0xcbc57c4b8592ee))) (q (q (w 0x328e4c48d3f16c6 0xcbc1b58ffb0b9d 0x173e1ae8359162a 0x1e4c69fc72d1df9) (w 0x173c5a68f710532 0x2e14651835906ba 0x25dc269813d026e 0x148c229904f1d0a)) (q (w 0x57c4569081162a 0xcbc3d0415f8af2 0xd6458a852308a6 0x37ac80945cf86ba) (w 0x34fa0afc6ab02be 0x1f6c3428d4b06ba 0x12344b287810f22 0xc9c6798d1d00a6))))) (q (q (q (q (w 0x206483a82bf065e 0x65c2298deb20f6 0x1e8614e852301f6 0x1b0c7a485e30e31) (w 0x3ec0cb80ef0206 0x1e848404719865e 0x3d3a3d0c15f01f6 0x1aac0af87a11bd6)) (q (w 0x57e36a8fbf0286 0x233236ac5af1181 0x169446047a19b56 0x87c2d48206962b) (w 0xd7438b8f0104a6 0x56c1ba83770d86 0x30b43a6871f027a 0x19847bf80e901f2))) (q (q (w 0x212a103c523053a 0x1c5e4de825399e6 0x2bb438fc5a91185 0x23325a6c15f113a) (w 0x2a5a5c2c6a5208e 0x2e1438bc7171506 0x233435588bf053a 0x81c38b4b858d4a)) (q (w 0xa7445b88c5170a 0x1a9446686ab117e 0x57e0af889d169a 0x15ca103c4011141) (w 0x3cdc33d4717837e 0xd3a5a6c3450cee 0x26a46bd8b85862a 0x81c3394ca38caa)))) (q (q (q (w 0x34766a589f8840f 0x2d32700c2931e91 0x17ac2f34f318a0a 0xadc0c583229e6f) (w 0x17441238a370fca 0x2d327dfc6790ba6 0x3efa7fdc8931e6e 0x19544498f37068a)) (q (w 0x14945c884c51f7f 0x24d42ba8d8510be 0x1bac41f85a91856 0x114c46488b1053a) (w 0xd3470e46eb82be 0x2534767434d8cde 0x1d1c4b28a21157a 0x114c74283770e8a))) (q (q (w 0x1124051840e9d9f 0x14362e883930a1a 0x406429f8def0fc9 0x403e31686a7166a) (w 0x13c459a8ffb1945 0x19d46c287e50a7e 0x18b42d7892b0aea 0x1a9c32a88b108a6)) (q (w 0x23244a486eb123e 0x2b5c2b6467582be 0x22c433a8bf48dd7 0x32a47df467582be) (w 0x16bc49585751b0a 0x40441f89491162 0xdda654c15f1192 0x32a45fa49c7938e)))))) (q (q (q (q (q (w 0x19d60af86751162 0x148c6d78bf1179d 0x15d431a885f06be 0x32a614e85af1256) (w 0x173c2aa84d31d9d 0x32a449a85af1b7e 0xa74474893b0a46 0x57c2d788b08aab)) (q (w 0xf1c6ee81748b9f 0x32446574ca98772 0x6fc2828b9b0cee 0x1dc2657c91f103a) (w 0x32a42398597194e 0x15d479d882f0712 0x26e44f14ca78c6a 0x4542c481dd007e))) (q (q (w 0x14140df8ca70736 0x2be24dcc5751192 0x32a61b78ca7a0a6 0x20744dc883f0662) (w 0x217c29b8f6306be 0xa7422985cf1256 0x22c433a8555123e 0x22c22aac15f1192)) (q (w 0x26e649a85cf8b52 0x1e0a2aac15f0aaa 0x1c64029848d1886 0x148c14e893b08a6) (w 0x22c42aa904b057e 0x14e0af88c90cea 0xd40478b5f0081 0x20bc01ac1ab02ea)))) (q (q (q (w 0x15d465790251e76 0x22c419285af1256 0x247c0df850501c6 0x20fc07d881d00a6) (w 0x57c46485550202 0x122c80086848083 0x1d144b289891ce6 0x217c29b835f06de)) (q (w 0x23a4229858f0082 0x40c33a88b1053a 0x57c464855501de 0x1060af88b117ea) (w 0x393434e901915ad 0x26a43398ead0ba2 0x14e35386551126 0x37e06f84bf08d1))) (q (q (w 0xafe15b8adb0646 0x2b2191cc2b1161 0xac459140ad881a 0x12fe3148640881b) (w 0x28422aac2b11d6d 0xbdc7bd467585fa 0x284617e8bec8e33 0x3b8256bc2fd1bad)) (q (w 0xc0c7a64b238606 0x11561bf845497db 0x261a621c4591ab1 0xc0c766498786f6) (w 0x1a8e31886a2995f 0x3b6a665c6331995 0x65c35c4d598c6e 0x358e1be8d628d73))))) (q (q (q (q (w 0x3326d7c37d1e21 0xbfc7fa40cd81f6 0x375e1818fc09b7f 0x3f32739c40b1dd5) (w 0x22c7d24ead9e86 0xace66282b29d6f 0x2b12586c4e31619 0xdf43aa4ac586f6)) (q (w 0x331617b8e688eab 0x3a5a734c5b51d91 0x11647424e9786fa 0x3b267a18fb09d0b) (w 0x3d62766c62d1e71 0x188423f416f82de 0xd2c092850b05aa 0x36be0278dae9d9f))) (q (q (w 0x1bda739c3051ce5 0x1a9c76646f7867a 0x3b6e09d8d309d9b 0x2bb2366c3550d99) (w 0x1d3450a4ee18d56 0x18ac54f815e942b 0x3c4622683d29dd7 0x38a279ccfdf0b2d)) (q (w 0x2e547754f4d8d56 0x3d662d088569dd7 0x1bf27b1c13312ad 0x403448f46fd8a6e) (w 0x25227bdceeb103a 0x3bac40e8fa5a08a 0x28dc28c8b349f63 0x26a4339826913c2)))) (q (q (q (w 0x217c09d885d098a 0x3ec432a862d0d4e 0x20747bd889308a6 0x186c17a4fc19dd6) (w 0x3bac7d24fcd8c1e 0x1d441b38b4c9f4b 0x14bc29a84c5166a 0x2784318885d0a32)) (q (w 0x3e94353885f0276 0x3f0449a85a11256 0x3dec49d889308a6 0x1d4677588c9103a) (w 0x24d47be81330375 0x24ec464891f0b42 0x1043a882fd1dd6 0xdcc0ca883e9ef7))) (q (q (w 0x1e0c0df874f0e1a 0x10c3bd848d14e6 0x34147db8133105e 0x168449a82111efa) (w 0x114c17e8f7b0126 0xd7c29b80410ea2 0x656775885f1292 0xcbc26286b11a65)) (q (w 0x1bb46198325064e 0x14dc49d891f0e02 0x25240ca892b06be 0x1bb677588c910be) (w 0x252417e82791f91 0x23240ca892b0dda 0x3bac42f87510082 0x16f40de8a5e832b))))))) (q (q (q (q (q (q (w 0x844049809f107e 0x168449a86b7104a 0x1d44464845305fa 0x247c29281950082) (w 0x9e62bc8eeb10be 0x16f6049809f1595 0x247c17e82791256 0x3bac02088c90ea2)) (q (w 0x11c8074279832a 0x8b412d8a370406 0x168449a82111a0a 0xf4a35bc8930af2) (w 0x14c2b28d051ed2 0x175c1bc812f03de 0x24ac7f88d9d047e 0x195444980930d6e))) (q (q (w 0x9e431882fd0d4e 0x121c0208751032a 0x358a029ceeb08d6 0x41f20cac5e10bbe) (w 0xdcc3428329066a 0x1384267874f0fb6 0x12343bd87830f02 0xe340ca427988a6)) (q (w 0x25944db848b08e6 0x1d143a38141027e 0xa745e7837504f2 0x23a449d84531162) (w 0x24d209fc94906be 0x16844178179205a 0x15e409f8e650126 0x3c9c41f82f908d6)))) (q (q (q (w 0x3bac0298fb110be 0x15d431a8f38827f 0x177c3a2893512ca 0xa745e783750bba) (w 0x4fc4958cc51162 0x25241af84530cc2 0x14dc775805310be 0x4fe775894910be)) (q (w 0x9e622384410025 0xd2c4a989ff0749 0x15dc8208b98874b 0x7dc13382170cf2) (w 0x393c08582d311d6 0x2f845068ec91576 0xbe47938f291d4e 0x18c442f813b103a))) (q (q (w 0x224c23584870562 0x4fc32a80531dd6 0x3fdc40e45658266 0x2e4426b883f1e4e) (w 0x217c292805308a6 0x36147df45d79dd6 0x278440e46b78aea 0x9147ce46ed9dd6)) (q (w 0x2f2c5f482d313ae 0x224c2bc86ed05f2 0x1a9c02982b11dd6 0x7dc5f04245827e) (w 0x15545f4882f05a6 0x91449586ed05f2 0x14c1588eeb1126 0x3ef2122c13f0d4e))))) (q (q (q (q (w 0x275c1338b2505f2 0x28dc7268abb098a 0x91428c869d06ce 0x175c48f86a714ba) (w 0x224c229863110be 0x3bac09f865500a6 0x7ac59242458aca 0xbb41b38a371576)) (q (w 0x33142d089350422 0x1984158863105ee 0x14c09f85659126 0x4132029c2451dd6) (w 0x1d143a389891442 0x91664886ea827f 0x91480885451a31 0x91648f86a71736))) (q (q (w 0x1a122ebcca706e1 0x30b441446eb97e2 0x3de407a882d1076 0x1bb60718a350cc2) (w 0x1ffc29184d71355 0x28d422986ed1042 0x28d40998fab01c6 0x38c31582fb17ae)) (q (w 0x1bb66f5815f00a6 0xcfa3a8c39b07a1 0xdc41478295061a 0x324c10f429586ea) (w 0x4f417a86c3040a 0xa52186c13302b6 0x3dfc3a687db186e 0x198440e80fb01ea)))) (q (q (q (w 0x148c458893b00a6 0xd7c1b0836c852b 0x262402a86b90d86 0x1e4458e89ab0e9e) (w 0x35dc26b83250f3a 0x20fc16a80ff01da 0x114c17c8f270562 0x23a449d805301c6)) (q (w 0xa5402081590a46 0x1bb4458891f1292 0x59403583ce81db 0xa566d680ec81ff) (w 0x217a1b6c4531a61 0xa5419146b99db6 0xafc79b82468ddb 0x2fd43bdca370aea))) (q (q (w 0x224c32a846b090e 0x318437681f70696 0x14c0718fa30696 0xa5445880ed0082) (w 0x2f840998d308ddb 0x217c41f8b5709ae 0x114c17c8f270562 0x224c020805301c6)) (q (w 0xa5614a80ed0dda 0xac42aa8b571f5d 0x3452376c89305f2 0x247a4a9c5750bd2) (w 0x3b607682951b5a 0x2f5c5ab8b8303fd 0xa5617d82b1165a 0x275e40380f51051)))))) (q (q (q (q (q (w 0x57c07686ab1675 0x27863128db482bf 0x297646181011071 0x2f8a52fc15f0645) (w 0x2524565c85f0276 0xd2c509905d0c8e 0x3e8c07d85051192 0x3b40298453103a)) (q (w 0x38c3764a1382be 0x1045098a5f00a6 0x3e1c49a46ed82be 0x20bc1928abb17ba) (w 0xbe4158855505aa 0x38c14e86ed1292 0x297c458889300a6 0x1040af885f1426))) (q (q (w 0xdd437a89568ddb 0x217c09d853706be 0xa743538949103a 0x57c07686ed1162) (w 0x24d431a8bd68deb 0x177c17c8555105e 0x217c29b835f179e 0x297c02980e30dea)) (q (w 0x22c414e86a71292 0x1040af80ed0dda 0xe6c04083808083 0x3b65dc88e11bb2) (w 0x20e20afcb950081 0x102376c81701ea 0x176465646f585fa 0x3ec37a881c8bb3)))) (q (q (q (w 0x57c02988c90deb 0x38c099818491c3 0x148c07d881d1276 0x24d20c2c91f1292) (w 0x8d42d081bd14c2 0x38c2de809f1256 0x24c080883f123e 0x10402980fb103a)) (q (w 0x27e0af88c902be 0x238404f81850375 0x24ec02080531192 0x1cb204fc15f123e) (w 0x1020c2c2990526 0x25bc16a41bb85ee 0xd2c1d2820d0bd6 0x8d644980ed1d5a))) (q (q (w 0x26ac1d2c1330e31 0x135c22989490a46 0xace55d82b28b7b 0x8d441f85650b79) (w 0x3b449585a1126a 0x38c235809f0376 0x247c020889300a6 0x1bd4029409f82be)) (q (w 0x20740df8a7302be 0x232408080fb107e 0x57c020805301c6 0x3b60dd809f813e) (w 0x27c02980e31469 0x7c441741bb81da 0x6ec7d18d9d158e 0x14c071809f01da))))) (q (q (q (q (w 0x22aa020c15f0082 0x14e44088a90b46 0x40bc79b8abb0ef5 0x15d473d8d270caa) (w 0x27e2a985a72076 0x3c52076c5b3114d 0x16ac49c415f826e 0x16cc42441bb916a)) (q (w 0x40dc04f86ff046b 0x18e423584870616 0x270c79145658082 0x25942918ac90f72) (w 0x16f6229863b0f62 0x1426984c70ea9 0x16f4229848d00aa 0x26dc22985231592))) (q (q (w 0x270c3d889650f66 0x2362002c63b0f72 0x174c5af858520b2 0x19542ba83450ef6) (w 0x1a2c31d45bd9e6e 0x328c59a468b88a6 0x16cc7a2853f09e2 0x1d7c34580ed0d4e)) (q (w 0x11ac2438d850b7a 0x154c2ba8acd205e 0x40e42d3903b0c6a 0x31ac002468b8082) (w 0x18ec3d889890a46 0x293c59882ca800b 0x1eec36881010662 0x3f7c2cd46f58c76)))) (q (q (q (w 0x3cc42b682150a32 0x141431a857508a6 0x293c07180348ef7 0x409479d83890fda) (w 0x1d7c0df877b0a0a 0x1407685750dea 0x5640cb90391a4e 0x1a2c31d87b112ca)) (q (w 0x169c81d856505f2 0xd34020902f0aa6 0x1bd43af81bf0ef6 0x1ec44b2800501da) (w 0x40e43458d270c76 0x5640cb902f05f2 0x169c81d85750aca 0x22b201ac0410aa6))) (q (q (w 0x1bfc42b434d8b66 0x184430f82ee8acb 0xe9c7ae87ae8deb 0x8542f3859b0512) (w 0x122a3bdc5750c6a 0x1bae1af85370dd6 0x1ebe2298635046a 0x18ec3d8898912ca)) (q (w 0x40ec2ba868b1a4e 0x1a2e02085530b4e 0x1a2a440c3b90705 0x104243846b013e) (w 0x40ec2ba87ae813f 0x26244b285530b4e 0x10404f863b0f62 0x1a2e07d8160813f)))))))) (q (q (q (q (q (q (q (w 0x1ebe09983a71b01 0x236649785a31271 0x238646085a31185 0x2462509c2fd047d) (w 0xd5434249df93be 0x28c430f85dd05ea 0x12341d381330b36 0x18d44b289891592)) (q (w 0x30d41234a358a46 0x16b44c34a5f9576 0x59c09e81370052 0x11cc23883f302c2) (w 0x26dc3dd86fb08a6 0x3e32530c63b0f66 0x3d460582f70b5a 0x198453080e301f6))) (q (q (w 0x3d60208a2d013e 0x19da530c5ad2085 0x1ebc1e84b2d8c2e 0x80c02180471b3a) (w 0x24c682822d04b6 0x3d417e8a610422 0x3e02101c09f0082 0x39940a4814d0706)) (q (w 0xbf452182030e32 0x104530858f013e 0x16b441b40f581ea 0x36041c48af68407) (w 0xadc81947af949e 0x28dc6fb8af78c3e 0x16b44414b318422 0x2d7e1448e3c966b)))) (q (q (q (w 0x18d441182f50b7a 0x38b475f842d0422 0xb1c81988cc8b7b 0x14942de82ab056e) (w 0x7540ee85d109ae 0x37cc2c284710916 0x1b444db8965146a 0x1ecc3d883890266)) (q (w 0x18ec5278d810f76 0x844229846b090e 0xe9c02085751f6a 0x16f607a809f1c5a) (w 0x162d380051271 0x205c789813d02bd 0x25943dd86fb1262 0x11c41f9837b0f62))) (q (q (w 0x114c31d87b3136e 0x15e42de85a7149e 0x3c4a0afc04101ea 0x57c48d881316f2) (w 0x3d42bc8a4f06f6 0x1ecc4db87bb0df6 0x10431d87b112ca 0xe9c78f848a82bf)) (q (w 0x3d404f84531c5a 0x10431d87b112ca 0x230c07d881686f7 0x57c7a785a706f6) (w 0x169c461415f8082 0x4cc7cd8b3086f7 0x163c3bd8d811c7a 0x15d47da8e2d074e))))) (q (q (q (q (w 0x27c17e80f50082 0x1bd4594822e8b7b 0xbf411f8fb503de 0x169c04990151ec6) (w 0x5640cb80f5000a 0x259404f82fd1486 0x16f41bd863b0f62 0x2462002c04102be)) (q (w 0x16f400286f58b4e 0x3a0a002c04102be 0xbd20afc233064e 0xc9415589a916be) (w 0x37cc0ee82cb058e 0x293c2388389098a 0x84431a8ebf08a6 0x38b41d38d810266))) (q (q (w 0x1eec36880f5013e 0x10431d87b3136e 0x208437588008467 0x1411980fb1d9a) (w 0x14644c486350aea 0x18ec3d889650916 0x27c71683a70b7a 0x3dbc020845301ea)) (q (w 0x38b42de83a71b02 0x8ce07a809f0082 0x18ec3dd86fb20a9 0x4ba2dec0410b4e) (w 0xf0c6ce8379037e 0xf443d784410266 0x205c17e809307aa 0x293c1c485a70b7a)))) (q (q (q (w 0x1404f846b090e 0x222dec0410466 0x169c52e8817037e 0xdec2de80e301f6) (w 0x1404f80410466 0x82473782ec800b 0x76c337867114be 0x7cc2c4858d1fe6)) (q (w 0x3d9c1a482f70562 0x8cc1c48a4c8467 0x1407a809f08a6 0x38c62f40418082) (w 0x3d400280410b7b 0x3b9c0b04005813e 0xcc4825404186e2 0x3d661b85d6813f))) (q (q (w 0x19be7b2813b12f1 0x1bcc824477b90be 0xec483590188f5f 0x19dc27c88ff0bd2) (w 0x350c31a86550f3e 0x18d431e8322949b 0x25e64bc816094bb 0xb1a09fc13f06e9)) (q (w 0x2e6e15781371902 0x3c047a48a3d0f55 0x2e6c09f86c306ba 0x28f603980710a46) (w 0x2ee67808ee90e55 0x25e622d813712f1 0x3c045dc83271951 0x1cc51e81df0d86)))))) (q (q (q (q (q (w 0x148c4bc829d00e2 0x1d345568856947b 0x2ee25e5c29d0df2 0x59a5f0c327065e) (w 0x236c4938bcb147a 0x21225e5cb330b5e 0x9c09f8be386be 0x58209fcaf3116a)) (q (w 0x4f4027895d92ba 0x2f8409f86c297d3 0x2bcc45a88ad113e 0x256c3e9897e827f) (w 0x19bc42447d38c16 0xdac7a486c30fa6 0x22b444f813f0526 0x2bcc5f488b512f2))) (q (q (w 0x79c39c413f890e 0x34720f3c1e50596 0xddc21b85fb0532 0x270c3a38db30ab6) (w 0x1cbc39b8a211312 0x175c1ac835d03ce 0x22b444f8be9027e 0x4fe2438af3116a)) (q (w 0x1ca472b84a70915 0x38045f0436b8eb6 0x129c09e848c8fa7 0x175a1b5c72906d6) (w 0x10dc1b587d31e02 0x7942ab8db30ab6 0x1bec51089650f3a 0x4fc0b386f30de2)))) (q (q (q (w 0x22b445488b515e6 0x121c3528bcb113e 0x283a09fc3230b1e 0xdd45e78745032a) (w 0x10dc1b541958a46 0x4fc36a889c8647 0x3b8447b413f94ba 0x245a507c901094f)) (q (w 0x29762d7892b1b6a 0x36d44534bcb8c6a 0x18d409f8bcb1162 0x4fc54e8806827f) (w 0x19b40218d16827f 0x18f42c28f3b04ce 0x20c25e5c3971526 0x1a941928331149a))) (q (q (w 0x29344d2878c949b 0x352c69f4a4d800a 0x28844c4879d0f56 0xd7437986f10df6) (w 0x28f45e7816706b2 0x29344828a3d8a46 0x2f2c46788fd053a 0x17743138575000a)) (q (w 0xa7451e4a4d9aae 0x15d45e58a0e947b 0x145268a0f8c4e 0x117c3f24a4d827e) (w 0xec432c8be195b6 0x224c2f38597048e 0x2a4c1338acd0c6a 0x2fa62ba83970b0a))))) (q (q (q (q (w 0x3cdc6c28be1048d 0x177451e89490caa 0x2a4c2c2826717d2 0x24ec2ba8acd072e) (w 0x14480889311d2 0x3cec0218d1a97c3 0x2fa62ba83971526 0x144808be1123e)) (q (w 0x3d12526c13f149a 0x2f2a5f0c4f50a0e 0x22c44518bf18c4e 0x4fc2ba8005149a) (w 0x23245f888ba949b 0x4fc2ba8005149a 0x20745f8880e949b 0x1409f8575149a))) (q (q (w 0x4442308a16827f 0x2fc61798160949b 0x30b6292813b0ab6 0x1212619c6dd0e55) (w 0xe8c3b78c358086 0x3206002885098c3 0x212c651c13b1cd5 0x19544478982994f)) (q (w 0x32b63638b64911f 0x8d2640cca31901 0x358a651c13f1946 0x328c81b4cc5883a) (w 0x38041ba413f827e 0x34767808ca386e2 0x3482699c13b0469 0x3d22690c8c70a6e)))) (q (q (q (w 0x156c16285e306d6 0x274c66885571b66 0x262451a879d12f6 0x1bc437d8a2112ca) (w 0x148c09981610de6 0xbfc52089051efa 0x233c47e890111ee 0x334610880050b1e)) (q (w 0x34fe09d8b9510bd 0x3a4a6a1ce291f51 0x387c42f8d778c6a 0x34fc0b086fb0f3a) (w 0xbfc42f4d3f898a 0x186c099813b1b2e 0x25944c4860c9c03 0x38a44a481610de2))) (q (q (w 0x19dc6a186551c02 0x18361088635165a 0x325a6a1c4ab16c9 0xe443904c97846e) (w 0x77404883cf0452 0xe9c16387f91c5a 0x101c4bd8435087e 0x19e442f85251a8e)) (q (w 0x25943ce86b10caa 0x3f6c0b086f10df6 0x84469f860d1aee 0x1f92306c13f19a2) (w 0x1dea390c4f50a0e 0x8a23bdc2c50c16 0x9f41234cd19b42 0x35dc7d4877a9a7f))))))) (q (q (q (q (q (q (w 0x183609f860d064a 0x1cdc37c8b952091 0x247a306c13f0c1a 0x4fc31a860d1d26) (w 0x18345ca88c88c1b 0x17744e9460d827e 0x1e4451889651312 0x148c53f855b074e)) (q (w 0x38f67a68fda9c03 0x5843798a210ef5 0x191c46389488ef7 0x240427e86771352) (w 0x14643bd48c7800a 0x25241aa86550d3a 0x231c1928e59194a 0x1bc437c89890e9a))) (q (q (w 0x18d471e885f1eca 0x175a3bdcf4d1192 0x279437848c786be 0xd7c29b8f650cde) (w 0x1dec353894910be 0x183609f860d1e9a 0x19be27a85071495 0x142c41a8aa31085)) (q (w 0x3b9c1b8477b898a 0xb14155804093cb 0x59c14689588083 0x256616581dd06ee) (w 0x2d741448b1f1f99 0x19dc596859910e6 0x1bec10886350ef6 0x1dee3dc89c30f76)))) (q (q (q (w 0x1dec32a8c890ced 0x1bec7b28c810662 0x8444ac863b0f76 0x1eec37d86d10e9e) (w 0xc944ac477b8c76 0x1bec368877b1497 0x84431d87bb0e9e 0x2c7e14c8f008ef7)) (q (w 0x25941bb837106d6 0x18ec3dd87b10e9e 0x2a8c2ad8db3086e 0xdae2c7852313ee) (w 0x1023bdc77b194d 0x368c33740418662 0x77411482610cf2 0x25bc16390330bd2))) (q (q (w 0xaac0ec861f056e 0x8a2337c6550422 0x28dc6d1826704c2 0x19bc17a8823108e) (w 0x292c32a82110c6a 0x59c099806b10a2 0x18d4108804102c2 0x1d3c37d86d11eca)) (q (w 0x19be002863b0f76 0x15d4525c1f50edd 0x1ac43378ca6965b 0x4fc306877b0c72) (w 0x28c44b78b748cdf 0x256c33f83550bba 0x18d42918a350c0e 0x20c23bdc98912ca))))) (q (q (q (q (w 0x334251ac4fd0a0a 0xb1c43981dd085a 0x844155861f12de 0x17dc27483fa92df) (w 0x14b401480230bf6 0x1d7436186811ad6 0x3474149860916c6 0x213442d8863058e)) (q (w 0xdd4146822903ba 0xc9c4b782f506aa 0x4f40358959065e 0x5840b38133026e) (w 0x1ee42a780050cc2 0x1047b287b11312 0x1eec368874f0df6 0xfee31a82110c76))) (q (q (w 0x21ca274d00b0b31 0x13a22fbc3870706 0x84431a81db0482 0x25be5af8ebe89d3) (w 0x208c423826920c9 0x26a432a86a70ce6 0x3d940208a3507f6 0x1eec3a786fb0da2)) (q (w 0x84431a80050c76 0x19bc09f860d194e 0x188460b8ea08083 0x3d240f343fb8c36) (w 0xca419a872a83cf 0xdc458f83768c1b 0x19bc1188f488cdf 0x19ce36182319a3a)))) (q (q (q (w 0x2cb46b084610bed 0x20145168e2d0772 0x104002880f09fa 0x8443bd4b1f827e) (w 0x2dd615682c496bf 0x2cb45db8afd0f35 0x305e51686350aea 0x203c5af88210caa)) (q (w 0x204c31d87b1000a 0x18ec5af87b09903 0x4fc58f8c809913 0x187c6fb4b1f8082) (w 0xe9c2ee83550b3e 0x123424889d312b6 0x320631a89651312 0x10458f8b951039))) (q (q (w 0x4443d34041827e 0x2c7e08888ea827f 0x329e1978f770595 0x2342668c50b202d) (w 0x260268ec4fd1bc6 0x142c50b84851172 0x260637f88229173 0x23426b5c2a11bd9)) (q (w 0x1040718de301c6 0x1bfc42a4da389fa 0xe026d1cda3123e 0xe741f38019003a) (w 0x1c43394e3d8746 0x2142726c0e701ee 0x368c727c9010dfe 0xc8c1184da3800a)))))) (q (q (q (q (q (w 0x11643278aca8647 0x156c11884370e52 0x2d7c3a287911b66 0x148c644893b11d2) (w 0x1d3c1914acb9b46 0x262463589650f76 0x270c2918db30f62 0x2a8c2ad884d0f72)) (q (w 0x270c291858f0dfe 0x592191c63b0f72 0x1bc472682311f5a 0x2a8e07380f70e8a) (w 0x262442f813b1a41 0x23a44588aa312ca 0x10456583231276 0x4f433943239b46))) (q (q (w 0x2602339c0e701ee 0x1874439498181e6 0x1f0c50b8acb8772 0x38c4c084e91a43) (w 0xc8c33e86b10cfa 0x348441f49818082 0x3cc07189811126 0xc8c33e86b10082)) (q (w 0x1ac45f485529303 0x17626d1c3230cfa 0x1f946fb85ed0306 0x188430e845f0b3e) (w 0x2fbc10b83b90722 0x18d45f487c3090a 0xc2c6d18893107e 0x1ac451a80e31302)))) (q (q (q (w 0x10407983230cfa 0x14727430b800a 0x13c6b1430b8616 0x274c0388cc48647) (w 0x23222ecc1650922 0xc2e18585ed9f22 0xc2a4c0c45f15c9 0x2e8c2474cc59aee)) (q (w 0x29725d1c4510c3a 0x1477088a7141e 0x331418586270c72 0x285c8378828941f) (w 0x274c22885dd1aae 0x148c07980e3091a 0x2b2252ec98912ca 0xc321bec37d06fe))) (q (q (w 0xd64780871b03be 0xa7433981950e92 0x39c09e80f70d86 0xb74170884906fa) (w 0x297409d86430ef6 0x189c4b2898918d6 0xf9c1c1430d8a46 0xe641c8846108be)) (q (w 0xf5423f83b10772 0x75c1c2435987a6 0x1874230859b175e 0x11fc242803b078e) (w 0x10d41acc62706b2 0x1e442ab855b098a 0x10429180e3061a 0xc365078cc50616))))) (q (q (q (q (w 0x331a1bfc005094d 0x3dc2ec89d30bf2 0x26244b2852301ce 0x1c6c0ef821e8bf3) (w 0x1b0c0ca87491e02 0x17e409e815b0ce6 0xdfc551877b040a 0x39c07b858f053a)) (q (w 0x1445188fd119e 0x3314020830b061a 0x6c42148ae482b7 0xd6430e845f0722) (w 0x3b8445f8a17090a 0x1441588bb0a16 0x3cac1c2419581c6 0xe6430e8461078a))) (q (q (w 0x189c242847f06b2 0x176409e8898840b 0x1bec4b289891772 0x1e743c883350652) (w 0x81426285571252 0x3c45ca889d053a 0x23142c7819501ca 0x22fc291886b116e)) (q (w 0x38c00288bb1dc2 0x3960ad80410616 0x210c41a86a71a39 0x378c59988b481e3) (w 0x104071889b1a42 0x22e20adc50b01ca 0x56c353850b1bc6 0x21540adc04101c6)))) (q (q (q (w 0x38c07280f301e2 0x97c66841958082 0x87e32a850b111e 0xa846428f491bd9) (w 0x1eec3a786c3193e 0x62400e425f8c76 0x123c2288a168617 0x259410d825f009e)) (q (w 0x3cba186c63b0f62 0x3004588837f865e 0x229c14e80711bda 0x3dc0b28195061a) (w 0x1bec48d88d701ce 0x56c48f863b0f76 0x38c07980e501e2 0x3c40ad8b790082))) (q (q (w 0x10407180e501e6 0x14640e0856e81e3 0x13c03684910fde 0x37b41bf8c0082b7) (w 0x56c588825f053a 0x23f4467813b1b12 0x1ec44b287bb0df6 0x28d442889010c76)) (q (w 0x241441888f70d4e 0x3cc072800501e2 0x3c602080e701ee 0x97a0adcd271291) (w 0x6566c48407009e 0x3dc0ad821b10c6 0x1eec37d894301ce 0x23c431d87b112ca))))))))) (q (q (q (q (q (q (q (q (w 0x3c407280411292 0x97e21b8d6282b7 0x652186c0f30ebd 0x1ec44b287bb0df6) (w 0x86c41181958c76 0x20ec07380f7061a 0xc36079883f105a 0x123424785210645)) (q (w 0x18b45d18a168647 0xdfe31d87b112ca 0x166212fc04f04bd 0x188430e86510d22) (w 0x8443168133142e 0xdfe108837f043e 0x21c44468195108d 0x101a0cac21b06fe))) (q (q (w 0x1ec44b28d4704be 0x59411a87b91386 0x1eec37d80e701ee 0x163c0ca8d330c76) (w 0xc3407380f701c6 0x6560ad804101e2 0xe0c3488b830ca1 0x118443985990772)) (q (w 0x84450b86210c3a 0x87e449821f0c5a 0x87c45886b71855 0x65428580e3090e) (w 0x3c40ad8041061a 0x36cc027901e82b7 0x310c70f81650ab6 0x214409d8525080e)))) (q (q (q (w 0x1ee437d89651386 0x240431d87bb0f62 0x19840ad88cf11fa 0x3c402080f7000a) (w 0x226c071820501e3 0x3cc07288430a16 0x56e07889b30082 0x153c836854b0d9d)) (q (w 0x121c71488a3094e 0x20c435288770c4e 0x394482804101e6 0x3c60ad800501e2) (w 0x3a245668d851301 0x1040718c0b0aea 0x39446680051176 0x302a0adc0f11192))) (q (q (w 0x13d42838ae51b0e 0x233400288bb02b6 0x56e07888c901ca 0x56c07289b31199) (w 0x77c39340e581e2 0x65622c848c82b7 0x1b8c082421f8a5a 0x28b2082c19716ce)) (q (w 0x13f402080e31bc6 0x204c00280e5101e 0x40da12fc0e5103a 0x39431d87b116be) (w 0x394410825f103a 0xa74198892884bf 0x131428588070ffe 0x204c4028205172a))))) (q (q (q (q (w 0x204c29188091dc2 0x14407825f1dc2 0x394410804101c6 0x1460b880e8083) (w 0x207402090370caa 0x26cc02040e581ca 0x2e7c245404181ca 0x81617e8f7c81cb)) (q (w 0x97e14e82a10fcd 0xc3617e81491ee9 0xefc2cf843300d1 0x256c072868486ff) (w 0xff4214801881cb 0xff672c8854877f 0x11f2253c9cb03c1 0x15be27a854b88be))) (q (q (w 0x1bc451089651fd1 0x188a2ecc1610de6 0x7640ed83e708be 0x17e65a7816683b3) (w 0x260c45084050909 0x186423e46738caa 0x13d4283891c8d23 0x1b8e09d85d88d6f)) (q (w 0x1c6e27e811f0ce5 0x5a40b88b851419 0xfec33985730232 0x81c44789a90e36) (w 0x15a21fdc4fd0caa 0x34409446738882 0x20b622385688e37 0xe12438c60f1b69)))) (q (q (q (w 0x21c433b487387ce 0x2c9c34e487189fa 0xa3e1478374911b 0x3f7c1e6489986ba) (w 0x2286620808f08a2 0x3a2245cce1f1091 0x1a4433b495b81c6 0x1ee44e18557098a)) (q (w 0x1a4629183970c76 0x1d9c1e683b31e89 0x38cc04788a10ade 0x131421a83971ae6) (w 0x41dc450c5570ab6 0x1ee412f89651386 0x154c31d8ded0f62 0x169c4554981864a))) (q (q (w 0x16624e5c0411307 0x18b42f58ed10506 0x2aec2d3903b0aea 0x260432a88671396) (w 0x2282141c553116a 0x1ee412f89651386 0x16cc31d8ded0f62 0x40ea450c3250a46)) (q (w 0x228440385a706d6 0x16cc44f88ad0506 0x2f82141c3250aa6 0x40ec33b85751b0a) (w 0x16cc69385a70caa 0xa0c34882830aa6 0xf42141c0ed0aa6 0x3824276436b8766)))))) (q (q (q (q (q (w 0x1a460398ef689db 0x156a039c0731849 0x22864c489651a12 0x3cea4c0cc6b1285) (w 0x272e1cb8de51c66 0x122c24680550ea9 0x11242218f448eab 0x35846f28d9a941f)) (q (w 0x270c2ab84c51c66 0x208a51ac3970f72 0x122407f4a5d8232 0x28d431d40ff874e) (w 0xb347444a358aa6 0x641c242cd8c46 0x19b4166846108be 0x2b342c28d852056))) (q (q (w 0x15d43168da70082 0x1ac481d83970caa 0xa0c31c8a350b4e 0xb3681785530a9e) (w 0x6ee0dd85751b95 0x8d616685250469 0x156c2ab84cb16c9 0x12143f68178859b)) (q (w 0x2a8e1cb8e2e946b 0x2b32564c4431c29 0x39c3634b278c3a 0xe5c1e74b4f81ee) (w 0x7bc2e9858c96f3 0x211c42b86a3072e 0x10d428b48478caa 0x22041e845178c76)))) (q (q (q (w 0x2cb40498d73072e 0x2e0e6d381d51103 0x83411682a30391 0x24c5398ecf0566) (w 0x205a151c11f0606 0x2c9c62042b38b4e 0xf4421283c30032 0xe5c0498aa30ade)) (q (w 0x2e162d38838964f 0x2c9e5308b270565 0x406a5cfc0130709 0x185c241867901c6) (w 0x305e623848c9747 0x30960ea81db1525 0x1c3c5b388e30d81 0xab4157813d03d2))) (q (q (w 0x58465382cb04de 0x3cc6f68371058a 0x1b4437d874f0662 0x120a471c63b0f76) (w 0x238c5c2850b0246 0x86c01081f51526 0xe5c119837b0b5a 0x121c11a8b2714c2)) (q (w 0x238c7f68166998b 0x1b4437d833101e6 0xb1a471c63b0f76 0x256e155862112b6) (w 0x149407f8429108d 0x123424780190a32 0x114422f83850266 0x28dc57e86230ca2))))) (q (q (q (q (w 0xbd207fc6550c62 0x211e309861918e2 0xd54623868310c5 0xc9430486771f9a) (w 0x38c4ac8f65058e 0x256c24388471d12 0x3a242288c168d07 0x1a0c099816101c6)) (q (w 0x8844ad80ff0d62 0x153c31c8a9303ba 0x1eec36886fb0e9e 0x18ec3d8898912ca) (w 0x2e142858cc5184a 0xe5c119837b11c6 0x86c2d68487164e 0x29842e985d1046a))) (q (q (w 0xbd459482288443 0xe1c099806b041e 0x38c088816102ce 0x184430f85830906) (w 0x160e31d87bb0df6 0x1ac45a682090d05 0x1d3c2a78639047e 0x26243dd86d10df6)) (q (w 0x174c612863b0f62 0x160c54981dd0442 0x16b44718b850a16 0x8cc1bd8cc50436) (w 0x29842438b27072e 0x3fc6234221846a 0x11841c2848d041e 0x5840718e8908a2)))) (q (q (q (w 0x7744ad82210266 0x17442e985831526 0x25943dd86d10df6 0x3314612863b0f62) (w 0xdec4718b850a16 0x2c9c53083970466 0x8d410d85ad090e 0x16340ee8ba281ff)) (q (w 0x2e1428580ff0b0a 0x18ec3dd86d111c6 0x2c9c1cb823306f6 0x86c2438a610b5a) (w 0x2d7c60640ff846a 0x18ec0f687b11662 0x24c4128d050bee 0x153c17e830d0546))) (q (q (w 0x88659a80ff046a 0x3abc113827d1575 0x180c600423385ee 0x7ac5988c0d1c02) (w 0x37dc09983550466 0x10417b82b10e32 0x3fc1088b350442 0x7cc0204221846a)) (q (w 0x884119cda71706 0x15aa07fc23501fe 0x17c1e542218386 0x169c81d423587aa) (w 0x160e093879a8547 0x1242341c0e712f1 0x2faa38cc13d0756 0x704677445b88b6))))))) (q (q (q (q (q (q (w 0x256673f8d60908f 0xf520afc2ad02bd 0x1a9c1fd495b9c96 0x1e3c040895a87f7) (w 0x25642b7846103ea 0x13f453083971ac2 0x3fc15185a71232 0x256e07f903092b3)) (q (w 0x13a40498ad90409 0x13a62028678840b 0x84417b86351db9 0x75c7a981d8964f) (w 0x187456583910f86 0x2fbc68d86130c32 0x154c1fd820483b3 0x13f44ac80411c66))) (q (q (w 0x3c4446a420592b6 0x296c1dc808103d6 0xbdc59385f71f96 0x7640898127166a) (w 0x25644ad82050aa6 0x272c336828283b3 0xe5c2c2804117d2 0x7644ac82330aea)) (q (w 0x8cc07f80ec840b 0xf2a07fc1d912b2 0x44c1c28e4b0772 0x13f468b8d610ade) (w 0x174c10281fb01fe 0xe5c0ea85850466 0x25640ec85751b4e 0x76661b894881ff)))) (q (q (q (w 0xcc41bb89c903c1 0x8161aa8df683c3 0x22d419887011091 0xa0e0a889ce8467) (w 0x249a1fdc543092d 0xd361a685ad0e6a 0x19b666586971461 0x2c0234bcdbf1c51)) (q (w 0x29dc49f48d58666 0x25662dd85b50d4a 0x250c34b88ad15da 0xed47338a048d2f) (w 0xbfc2d788ac92b7 0x1a5c4ad8927152e 0x1a5c5b688c48d2f 0xd3449d4697921a))) (q (q (w 0xd3648689310d2e 0x318c73c868f15d9 0x256e17d8a048d2f 0xd32457c089115d) (w 0x49c5e349c98b4e 0x1ecc4b389dc9397 0x29de26a8a1894b7 0x272449d8a051219)) (q (w 0x23144ac865e964f 0x2ca617f82fb115a 0x250c59485a71275 0xd36593834d121a) (w 0x1f2a593c3331189 0x14ac42d49bb9376 0x1a041af885a9653 0x16ec31d87b11312))))) (q (q (q (q (w 0x1c1c49d8b358b6e 0x2e0e099816296bf 0x16dc42d835f1acd 0xc945a98b269747) (w 0x2c9c1af8b00964f 0x216c49f85bb0b6a 0x1a044c589dc978f 0xbec71588c506aa)) (q (w 0x33646e08d590c42 0x16ec2da876102aa 0x2f1c74c86370b6e 0x2e8c49d4bc7927e) (w 0x24341a6893f178e 0x2cd659a834c9747 0x2e8c59a8db51275 0x31aa5d1c90d0c6e))) (q (q (w 0x1aac32f4bc7933e 0x2f1e5e3893b17d3 0x1d8246ac35f11a9 0x20ec15889ff0e86) (w 0xc9419c8b27118a 0x259c17f8e5913ba 0x1f743eb88ad0e9e 0xd7c5e78685053a)) (q (w 0x24fc2db85bb0b6a 0x267c6754743978e 0x2f1c49f87431276 0x2e8c28c885b0b6e) (w 0x26022dbc90d069a 0x1ec44c4867d1652 0x24323a1c93b0c76 0x1d0e48d874312b6)))) (q (q (q (w 0x11c241dc35f0d09 0x16a4456499f952a 0xed44988a0505fe 0x259c5138d6e93ff) (w 0x31ac4a787d711fa 0x125c3b081330a32 0x16ec2da8c9d093a 0x253e31b89ff171a)) (q (w 0x23f407d84d5167d 0x16d44a7845108ba 0x2d8469d45bb8b76 0x114422e88fd01f6) (w 0x1f5c4db87dd0df6 0x3aea4a7c7db1386 0x15bc0098481084e 0x1a2c47e8dcd0732))) (q (q (w 0x127424b87610266 0x1f7437d894f193a 0x2e342dd893f18d6 0x24ec4ff8b290c6e) (w 0x246c3a188c5166a 0xd345af88190b6e 0x2d942ac434d921a 0x14a42ac45b78e5a)) (q (w 0x1d0e2e289dc8b77 0x2d0c79684d10209 0x782082c1971622 0x149442841e1853a) (w 0x253e3088ab69033 0x632434c6a710d1 0x19dc06c8317033e 0x195c6b08206831b)))))) (q (q (q (q (q (w 0x24044ffc45f09e2 0x2c9e7e38604944f 0x35aa594c5ad1211 0x13c432b8677064a) (w 0xd3c1678178966b 0x35ec18b8589033a 0xf141e48677040e 0x63424d84990c22)) (q (w 0x195c1ef84631bea 0x13c42b681bf0ad2 0x11340e2856c831b 0x169c3fb419d8ad2) (w 0x1fc45c48569089a 0x13c42b4844d166a 0x67c0e243c9800a 0x50c4888df50cee))) (q (q (w 0x15a42b68657089a 0x2cd61e4800509e2 0x140a1818d1221 0xd3a0c6cb350792) (w 0x19dc22681c51342 0x195c27883df1af6 0x375c2d988a28793 0xf2443b81c5069e)) (q (w 0x15b42618317033e 0x81c0c6844d13fe 0x19dc2b483df1af6 0x1fba0cfc65709e2) (w 0x18f451383251ad6 0x195c33b819f0c26 0x13c42b4844d13fe 0xabc7b8418d831a)))) (q (q (q (w 0x30cc04d419f8c16 0x22ec00288bc840f 0x3fc002876a869f 0x1fbe1d784968793) (w 0x1174718812917dd 0x19ce2a0867290ef 0x9962c382651c39 0xe123f7c5410fdd)) (q (w 0x339c74c89a199ba 0x18dc22083af0fde 0x150468c49ff8a82 0x2cd631b8e60944f) (w 0x2d7e487800511fd 0x3fcc5b0c61d092d 0x18bc4df4ba38b12 0xf9c1c085c0937f))) (q (q (w 0x35e447f8019003a 0x14f40c643e78896 0xfee31783fa91ff 0x3232307c60f1845) (w 0x2f1e448896d0966 0x2fae2f483bb1c19 0x305e0aa81530701 0x308e0b2802502c1)) (q (w 0x30ce31785431e0d 0x19ec33c86550d61 0x2fde3138bf698d7 0x31c671e84fb08f9) (w 0x11521a9c31706a5 0x11dc238804d0052 0x38223bc16102ce 0x331623282b902a6))))) (q (q (q (q (w 0x331e1c18385092d 0x332e14e8c0910a1 0x18fa668c3310e01 0xccc380463f8d5e) (w 0xdbe199836e99b3 0x55a684c29d17bd 0xec55c415781a2 0x18243a1858c8077)) (q (w 0xccc16582c503ba 0x284404385f68e87 0xc3417e82110456 0x1407f88f68bef) (w 0x31361998c4c9a2f 0x7222c5c58b0595 0x36440bc80bf0232 0xf447f1806515ae))) (q (q (w 0xbf41cb88811546 0x76c2cd40bf8126 0x18cc1da888183ae 0x151c572487b90f6) (w 0x3fc1a74d198a92 0x37ac4494d1b917a 0xfe43c34d21900a 0x26fe2a189be8f0f)) (q (w 0x290a699c35f109d 0x21ea521d02f05fa 0x140c6ed4d778792 0x20145218d209af3) (w 0x24f6077893c9487 0x2dc24cec99d19d5 0x161c2ed81db03aa 0x76e0ed81d50476)))) (q (q (q (w 0x6c2d38d77110d 0x4447580170022 0x220c0ed80170036 0x6c00888eb0b5a) (w 0x2441544b71802e 0x2dc2154c22b2012 0x8ec1544d21953e 0x75612081d703aa)) (q (w 0x189c690804110f5 0x75211dc15916e2 0x76a0eacb7105fe 0x16bc44388830476) (w 0x6c0ea87670b52 0x4652180170022 0x2d7200bc54312d9 0x189c5c085991b7a))) (q (q (w 0x28940d0857283ab 0x8ee31989c083b7 0x1e3a120c629092d 0x133433342a98b3e) (w 0xe141c183fa9107 0x1a9432f4a258022 0xe0404883d096e3 0xa743b380110706)) (q (w 0x21e643c83750f5a 0x188c24e82df1481 0x441c28383070e 0x23aa690c6550c5e) (w 0x1d245238d210c76 0x88c1e8487990f2 0x1e3c5c58a931382 0x16cc2d385ad0ece)))))))) (q (q (q (q (q (q (w 0xe0c1c083e5070e 0x88e00883dd07c2 0x441c283831cc1 0x35de55b8b8a9a43) (w 0x18bc59c82230ed5 0x289448e88790eda 0x441f283dd07c2 0x3d9c2d687688447)) (q (w 0xdd4192829d0ece 0x88c3d38a4906e2 0x88e3178d210f36 0x1a2659d82b10d11) (w 0x88c3f283850706 0x441ee83e507c2 0x32945b5876a8447 0x5442ab879b09aa))) (q (q (w 0x125c24e85190266 0xccc1b8874d1386 0xe0c1c082230f4e 0x289448e862f070a) (w 0xf941f088790eda 0x2e62111c01107ba 0x16b46bb48798562 0x21e434488eb16d7)) (q (w 0xe141c18381070e 0x441f283dd07c2 0x34862e381e88d13 0x259c61182c31bfe) (w 0x182438886fb0da2 0x3cbc14e879d0f26 0x21d449485571582 0xe043b08aa50666)))) (q (q (q (w 0x2ce43b58011070a 0x4cc0a8884f0f36 0xe0c24b849d0a32 0x289448e862f070a) (w 0x441f283dd07c2 0x88e34487a70446 0xe1c2d3859b0f1d 0x290447580110706)) (q (w 0xe1c31182e705be 0x1954008862f070a 0xe0c24e82230eda 0x88e008862f070a) (w 0xf942a7854d198d 0x88c314801107c2 0x17742ef82a885bf 0xb943b3829d179e))) (q (q (w 0xe1c25f86ab1c52 0x88c3c2884f06be 0x90428c8629093a 0xaa60088383070a) (w 0x298c5e78bad0f1d 0x441c18387053a 0x12fc7498766897f 0x90428c82a90eda)) (q (w 0x213c1af82df123a 0xf741f0838307ca 0x88c3c28011070a 0x169c7c042418c52) (w 0xe0c600829d0ece 0x88c3c28d330022 0x1b0a111c24111d6 0x17c2120c0e901f2))))) (q (q (q (q (w 0xaa62cd8597050a 0x11f216fc5b311d5 0x16bc3b444bf89fe 0xe1c5af854d956e) (w 0xf741f082230702 0x1532344c01107ca 0xe041ee83870cc2 0x2a14746454d8022)) (q (w 0x1d861c382ab0c56 0x1d840f08f3b1715 0x1db4285801f0252 0x1a24240847d0a9a) (w 0xaf41c28381070e 0xf941ee83e10436 0x327a00fc2df0022 0xe0423e41e1826e))) (q (q (w 0x113a16fc011070a 0x15361e583d10122 0xf741f083830702 0x1a2600f87670022) (w 0x13fc094809307a1 0xe0c1c084810d12 0x7c3b382bd070a 0x1c9216fc01105be)) (q (w 0x1e6c3d680fb0666 0xf4403580930122 0xb7c3b58b5f0eda 0xe0c1c0801f0ece) (w 0xf741f083e50446 0x16843b4401f8022 0x2a5c2a6878f1ce6 0xf8418283830702)))) (q (q (q (w 0x7c3d3801107ba 0x23ac1e48b6a85bf 0x243c1c0838705be 0xf741f083e50446) (w 0x21e415442df8022 0x2e2c3c78ab70c4e 0x16cc2d785a90fca 0x7c3d382df0ece)) (q (w 0xe0c1c083e5070e 0x441c283dd07c2 0xb7e3048a18803f 0x123a1e4c53d1b81) (w 0x1a9c0c643e58c0e 0x1a267488ab68a9b 0x100c27447618796 0x47424044038c2e))) (q (q (w 0x5240a6878a89d3 0x1e3e009801e8ed3 0x1eb62238e4b003a 0x15b464885730a7e) (w 0x3ec371484f8d52 0x21e65438b188dc7 0x2a1619c8a258cd2 0x3d42552c3b119bd)) (q (w 0x1e4c3688b6b92ce 0x182c59e4bad8f3a 0x1cce39982c90c12 0x252a59eca2116d5) (w 0x190a5b5c00509aa 0x1572663c47f0c26 0xbec4664cdf89b2 0x8024f8c94913e2)))))) (q (q (q (q (w 0x34ce2428de3008e 0x8041cb8d9b1ac1 0x22d2100cd330086 0xb2c51087471632) (w 0x210c079833103ba 0x2cf47454d339042 0x34cc285894b0666 0x34ce26288b503ba)) (q (w 0x17e261ac0471869 0x34cc10045f98666 0x34ce4a48deb057a 0x35de2e387d11bfd) (w 0x35ee71185a1125d 0x25244f88b951a65 0x13ec55b49f1920a 0x131459e8d109a67))) (q (q (w 0x12626c3c1dd186a 0x18dc3f74d919c32 0x117472984ef128a 0x368e31d89f0928b) (w 0x320e69d8c8302c1 0x20846b98c9d0f09 0x241473e804308ba 0x141c19e894a9a77)) (q (w 0x3440888bc71086 0xb2c31b8c9d0f0a 0x2f1e071845d1136 0x44c3c283b71905) (w 0x25144918bc7119a 0x1bec36889c31a76 0x7746d187bb0f72 0x10c0718e23072e)))) (q (q (w 0x125a021c9051cfa 0x251631985970862 0x10c621684310931 0x4a5e3c15318a1) (w 0x2e1a628c50909ee 0x4a5c3c6330776 0x320e61a84fb09de 0x27c269dc3031b39)) (q (w 0x37b2021c043181a 0x21ba6d1c25904a2 0x11846704dbf8aea 0x372e0f98c0c99c3) (w 0x241407f85c71295 0x375e4f88043122a 0x375c497821b0375 0x6ee48289f10b8a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(4,92919471218836),(5,207993875794555023565875363844),(8,163),(9,119860593524869),(11,9408947486809692741782),(12,119860593524871),(14,119860593524883),(15,9798992004),(26,1139512421825306709),(29,76171071311255214562287749),(30,66800826099900788803485832),(32,1139537711398584407),(33,1144032513926086740),(40,10551960982613777399815),(41,126459139391609),(43,84929621543246900267909127),(57,1261030437598470149),(74,62871448287302216013889668),(79,9150157083689821315101),(85,1144052860663316666),(86,130302598054029),(87,15503909011),(93,9335178538108174434461),(95,69219268278169971719422105),(102,3136185199805092503558),(111,117661972979867),(114,63477573991950504935607605853692813374),(118,123156577591392),(120,76473081297118850762317849),(122,74958086829585367415824404),(127,139102516093015),(130,20771337599837721755763337266649415684),(131,1261054627659587589),(149,954848893111279751),(150,954862087519273109),(151,954862087519248519),(152,1031423831812808851),(159,64381941429492603098791988),(161,2097401),(163,25994340227052891329839108),(171,963853893275656326),(173,119687567112829833253822501),(175,762601289780520574314646487046),(183,103370389533977742418829394),(192,2150128559605231334346751075393563),(193,17047216301),(194,224857241894961),(196,9224371956933029240979),(198,1153060607929073883),(199,122608030015634),(202,1540282755714834454),(203,548888),(206,9445746397716004700312),(207,8458012418422712550114701357514758),(210,828761847977156741),(216,1121527164602957921),(217,101715093651496),(221,9371689152659516457001),(229,16913375373),(230,136901949825159),(231,1121518367436087446),(232,1139534415213011092),(233,186922681524277),(234,75264155698221294521008294),(236,139654620708927),(237,5192923324204900888526354222653589),(240,1764733055693061634021262897496068),(242,1387164214124453908),(243,8194856082979735404881305390972934),(244,10773348923201055662084),(254,810742502202318980),(255,1026915284316102788),(256,990909028090839205),(257,125354795540508),(258,1040432680939077695),(259,262466260059102798556430442500),(261,828758550046343303),(268,74357424264358696855126184),(271,1540300897656692758),(272,8302034753246813429905),(273,118207298977924),(280,1819630179841818677),(281,9371702647511721508893),(282,13960249479),(283,1806001728584532012),(285,127008761372838),(287,9408668234492650209430),(288,14942245541958624911366),(290,9408979024647776305248),(291,102266259734690),(297,6641399884167764148272),(303,11275468849),(306,8707894651362471116941),(309,1387155418031472669),(312,1720444882952527919),(316,123709689569413),(320,127008962388143),(321,127008023134361),(327,175926021578793),(330,5152348607824438992526644725612692),(337,15436415097),(340,9372054001961546662086),(345,126454038732824),(351,619039843447665090482360778939),(352,227799103071384261606796066828),(358,123323420585954960468361245),(367,563016480049299507),(373,104465954029718),(377,2892057),(389,75566055071188231870718099),(390,127004935659667),(393,126035017979635242799349786),(399,1108009767241474203),(400,562996688168853533),(401,6936836653536546730996887590084612),(415,307041168527758110209454997532),(416,851279847053607069),(418,1139514621251829917),(419,1031425481885720733),(422,876630),(423,1139528367697461300),(425,1135011021490192539),(428,9187519001181854236820),(432,1720444882952609823),(437,113812607926407),(438,3579082729299831414806),(439,1441220604396478512),(444,828755250907390102),(445,126455917781044),(446,1540300898059345987),(447,609136323133350497794323972231),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(455,1459221259950268420),(466,127005741096983),(470,1468229558850871302),(478,999917328669024391),(479,1076480171736342663),(481,1035945575865442438),(484,9076811514592211124359),(492,15053020595190753755202),(494,923326993851793540),(496,932334193106534532),(498,1540298698364862486),(499,626465669999504546960073957460),(509,1148541614467727558),(510,1441275034584481852),(513,1139535514053419196),(515,12618009843414641926169),(517,139104932864184),(518,117110136447109),(524,77077544251979759514599586),(529,117656267702335),(536,131406069620886),(554,32039670540121858879045636),(555,3394583752915957235732),(557,1540282755445891091),(564,981902380739747986),(571,6896712543703496560642099014475796),(577,1022438075987951764),(588,122060220711062),(591,123709488226454),(595,30527664611779644701933609),(596,193520556744781),(598,1531276106215890964),(599,62870046267194771252543621),(600,124826092304153396034289690),(606,1121518367436087431),(607,1013427028241186973),(628,959382182505422981),(629,2515281263158786803703400460992540),(630,2515281262251981731506388558430236),(646,1139536613564719249),(649,1135030266232471708),(651,114907086069854),(654,122408425186410819356295234),(655,1585320401255964703),(669,2555846082063747991168796903096350),(677,120960977641668),(678,1148557008301703387),(681,15302197369),(682,125906229338245),(690,8412287321291396669465),(695,139102919499972),(699,15436906723),(703,99517144924293),(705,64381978300462753186365464),(709,762642399272778219490095046676),(713,75264709141078651300274302),(714,131404995559591),(718,130857387614374),(731,58488181990143066257563435993804423212),(732,227056332455986),(733,12986944727638283509791),(734,125906229469205),(735,2251609936497483573855380341899308),(736,1139534415213011140),(737,139654017630414),(742,1878069770868924493),(743,136350717116519),(747,4685896367176086364180),(748,28412966764657727445843988),(749,138554371571884),(754,314470321470415540720478142508),(755,130857387729071),(758,9150395778317691551769),(759,131407076245678),(760,139654017433774),(761,136901949825174),(763,1040424433662312601),(764,4611924729000525725704),(774,1819512527667970077),(775,138003139313814),(799,9372081033456257859768),(800,1139547611433017528),(808,1148522370530853014),(809,66526158282805),(815,17181909207),(821,5152252031876799858599500044206227),(822,77077544364577448055324822),(823,1819630179841818684),(825,1153045214430683343),(826,104464947290247),(833,423386197285609491),(836,1135033015347060932),(837,1261054628464893974),(838,9482775003198496850098),(840,123615875086324775648419849),(843,1148554809681043669),(847,77380661294714143345311906),(848,14093884498192089202719),(849,9408965508355497230498),(858,98964569841716),(859,9335061429123894853728),(860,74957828471584446353129497),(861,153941627314198),(862,175930383605791),(863,12618144956902162473030),(864,1751958533056086060),(865,1823994134176776196),(866,3318039),(867,1842008532686258180),(868,7748447747163028619411),(869,15385147558008749203476),(870,187479550820400),(871,125358553333801),(872,3547445),(873,1769972931565568044),(874,125356405588009),(876,3318025),(878,3318029),(879,15089778950056423038980),(880,3481873),(881,28412966877251568299925529),(882,17613974810171790883760327713186004996),(883,959366236432547907),(884,1153060607123661005),(885,7748727293939270622000969662742559),(886,8486204919017993052181),(887,3514653),(890,126458870571104),(891,1878069769794920477),(892,3514649),(893,3547417),(894,1720444883556818975),(895,572023678968258585),(896,572010483016966175),(897,3416349),(898,227806659927749087301724176396),(899,16711868569),(900,3547421),(901,3383583),(902,3547423),(904,3252517),(905,2662693),(906,3350821),(907,9445746396615687774361),(908,12618036868861837647879),(909,6641530511650326749316),(910,9224493560170953719986),(911,126455917215785),(912,9335169515514951745656),(913,14352044320389790793794),(914,270229722879893512),(915,1783483730447679532),(916,14942340130748496445506),(917,1819512527466643500),(918,1842030525603495980),(920,3579060210201847570461),(921,37782326446705681499455508),(922,127008962699433),(924,51177427936563469212387987540404125700),(925,118211795796103),(926,936862535100989575),(929,114859317089171251877290004),(935,3547457),(936,125907370049669),(938,6936846558568276579038940627583052),(939,1319609671501783044),(941,3318087),(942,3318109),(943,92369446707228),(944,1135033015346970820),(945,7674552683927042113669),(946,27917795388),(947,756685010740740136),(948,963854443031330902),(949,954843394345042004),(950,1134987379439861884),(951,1031448573777313925),(953,176473294159880),(954,4612100396326377136148),(955,1135011022027194523),(957,15238051027666000945239),(959,3449175),(960,3514711),(962,1143994578694602878),(963,2211045119104011747347490360803356),(964,1261055727171215367),(965,963850593599782998),(966,270242367599198228),(967,981897982155833478),(972,136905707823257),(973,684627416702812184),(975,1148557009912176828),(976,1153058405885132852),(977,1008886589873487968),(978,3481969),(979,810728206269186100),(981,1387137825308483604),(982,123709689569486),(983,15348808028010471170068),(986,3121529),(987,3449113),(990,9187163169526385188888),(991,69521167673649961417113753),(992,114856402431532421088256060),(993,9335065928322052685958),(995,562996686222671901),(996,138548934582325),(1001,14905541226990418763829),(1002,125908377272456),(1007,684626311486185496),(1008,1013398437112283152),(1009,7896165820435117408342),(1010,1117012568181407864),(1013,9408969982265559056532),(1014,887298197302730884),(1015,1108009217821393103),(1025,959367887847751827),(1029,968382783885197465),(1030,11843372695856515293204),(1036,954816453692547156),(1037,981897982155882520),(1042,8523422683936004055175),(1043,562996686222655517),(1046,1153045214564942029),(1047,1116976830361927800),(1053,1720444884026638367),(1054,3579091739247999762454),(1058,1026937276561793160),(1059,1013431976714281105),(1063,1148554809278431392),(1070,3394583760612538630164),(1074,9408979013657022865618),(1076,77078356088885531173904590),(1078,631424986680919950936589779111),(1079,127008761233574),(1080,9445872513349314060476),(1081,65894242622850078675615876),(1082,8389361709),(1083,626465669888815059372287918226),(1084,25568968745),(1085,15503482966),(1086,127008022667411),(1088,135255433986211),(1089,14020088513048997437500),(1090,1116968032187777040),(1092,16980582625),(1093,9150242661430939549736),(1094,6937217986827230880150140731670550),(1095,1153061709319733421),(1096,1108003719121903763),(1098,123314344747336099095494722),(1100,175930383654953),(1104,124834577955048839111696463),(1111,959367885968556165),(1116,12987264485961411256360),(1123,4685896366076104794132),(1128,9445872501804441968788),(1130,4686036011753104908319),(1132,1144040764491153529),(1134,1153060607123431581),(1136,1035953270701367348),(1137,36573695783999581769146393),(1138,103366241099924),(1139,9408668237791386419350),(1141,1116972980930379896),(1143,7859069664260307075112),(1145,122407650373614628820762655),(1151,1153060607929049303),(1159,981902380337037398),(1166,1008926177124515936),(1172,436900847075950640),(1177,17614238560735380151424580822902341649),(1182,14647097636781151133702),(1184,16711999641),(1186,8523413693781193121990),(1190,12618036870511105556559),(1191,1135042911152996548),(1192,1107989974287294614),(1193,1148554809681158351),(1194,1720444885033271358),(1195,1540282755446382614),(1196,9482775008688067747881),(1197,16711868597),(1198,3468379737509561810964),(1199,3579060201952221798408),(1200,11363577188362718978073),(1201,1148536116574019782),(1202,3383639),(1203,3416445),(1204,1715924790651093072),(1205,4612235516962065334364),(1206,1108007568553975958),(1207,1144041314314608809),(1208,1720444884832018494),(1209,1153061708313116883),(1210,66498963579883003948712076),(1211,3468379745755899019284),(1212,423386195406520339),(1213,1540282755446104086),(1214,2213848007114865426452),(1215,11363649242107861958661),(1216,210023767433310),(1217,126455112474664),(1218,12544348973408069525524),(1219,3689691126247949647876),(1220,3383679),(1221,3137917),(1222,4686035992510107738141),(1223,10330559503190271901704),(1224,117112082432133),(1225,117112082702469),(1226,11363464594523139842073),(1227,1387137825643929625),(1228,1148557009912430812),(1229,136905707921577),(1230,1697926886896549982),(1231,102770058275970783923052564),(1232,7785462856690447827078),(1233,140754199847065),(1234,954810955395702807),(1235,1878034033519509524),(1236,1148557008301686972),(1237,3579091739247999860758),(1238,4686022494356415168604),(1239,4685968444013859700798),(1240,833250051756556328),(1241,140204713124071),(1242,1391681012522254396),(1243,3416405),(1244,136354878259320),(1245,3121273),(1246,1035926878865449012),(1247,1148557009174143191),(1248,1108012517094514854),(1249,3514721),(1250,2892097),(1251,436900846270644272),(1252,69277353599062),(1253,8449568153646822473861),(1254,1873550777609060432),(1255,127008023134358),(1256,3449173),(1257,115465033918161135642271766),(1258,120960574963917),(1259,6198808653876867432469),(1260,1031448024155627655),(1261,1148541614467235975),(1262,1711436586065690677),(1263,1035953273654157408),(1264,140204713124065),(1265,2287666510257906286612),(1266,11807024190550121611287),(1267,689132662241525788),(1268,120960574922900),(1269,7748667831708851914846762539794462),(1270,136905774579798),(1271,6198795141428650868776),(1272,1144005023518097492),(1273,9150274193224595308596),(1274,959375034605666356),(1275,2891897),(1276,262470492037476332793191841836),(1277,1535760461839237140),(1278,17181909176),(1279,123709488226466),(1280,959370087072440467),(1281,968383332164452484),(1282,16711868600),(1283,3088693),(1284,9224480048822248685746),(1285,120960709206164),(1286,1148522370933604502),(1287,981899629007347752),(1288,92919739654279),(1289,9408614189647384486038),(1290,28724158512),(1291,1139527817807241364),(1292,563017031751532604),(1293,833251703238492188),(1294,13758939272),(1295,105015844151461),(1296,3416373),(1297,76170591335560848139821076),(1298,563009333223718953),(1299,1153045214095073440),(1300,990909029164490899),(1301,117111746961555),(1302,125354527105048),(1303,8523224517304854429828),(1304,130857387475110),(1305,130857387475113),(1306,544757999374593286346489528452),(1307,140200551743650),(1308,3137857),(1309,25703202864),(1310,21103725760614549155751579856371130388),(1311,3514709),(1312,140204713124024),(1313,1335320),(1314,1153060607593250925),(1315,3449209),(1316,2629753),(1317,1031448573777354885),(1318,139102516387987),(1319,544983389372448788),(1320,1720444883154198590),(1321,116010826121366),(1322,9335052421375286984858),(1323,140200081907862),(1324,1531270607113969684),(1325,1697925787183579189),(1326,959350843268907036),(1327,77380587498728999716487330),(1328,15436906617),(1329,572025879065509936),(1330,85838345315539249942134796),(1331,968375086901149846),(1332,69521167678161807784345734),(1333,1143998428126150782),(1334,37783433305389451108917273),(1335,454896551270359060),(1336,14020097521897922011165),(1337,828755250907390100),(1338,9076816019291618558130),(1339,4612235524108890841148),(1340,117111746961556),(1341,1445688469291941908),(1342,720660063086346385),(1343,3579091736498750930966),(1344,38388007008281438160666684),(1345,136901613223960),(1346,563009333223563293),(1347,3121473),(1348,572025878327312444),(1349,21475328017),(1350,828750302903738501),(1351,76171514145718916993065096),(1352,175925887311889),(1353,125909249728676),(1354,1387154318989631508),(1355,16711999672),(1356,228704928907344),(1357,118211795779732),(1358,125354526449688),(1359,16712122549),(1360,684600476050317336),(1361,1031441426616230041),(1362,8523422699331046203596),(1363,175930249445405),(1364,3137879),(1365,38387896242240905932324934),(1366,175930383663135),(1367,136905707921561),(1368,1153045214430232721),(1369,76169374120719644240347284),(1370,8449437547608159789189),(1371,1135033015347019972),(1372,9298226478423836270728),(1373,1139514621721690274),(1374,15384967400829514850324),(1375,1878069772278267964),(1376,4612235510914550038588),(1377,9298190461723391656069),(1378,32040223973969267557703684),(1379,101167217803412),(1380,127007485730952),(1381,127007754363015),(1382,139103590695117),(1383,9335160511064610136211),(1384,4686022487209388245054),(1385,572024229395562527),(1386,9408947487359716966578),(1387,96768365895815),(1388,729667262408097924),(1389,1126026915603955899),(1390,3579091739247999860806),(1391,4686035998007800537158),(1392,1711437685778645084),(1393,1139511872942481555),(1394,981897982156111924),(1395,1139511872942481541),(1396,9335160511064878760114),(1397,12544222866021097578525),(1398,17181909223),(1399,4612172460519632535612),(1400,436900847075967036),(1401,9371909852130196578344),(1402,572025878662856733),(1403,9408879907523628703906),(1404,279256165802983444),(1405,37783433282890147018801172),(1406,1126035161941188755),(1407,1148555905367113890),(1408,563017030878871612),(1409,563017030878797872),(1410,208915598884909),(1411,1711436586065240109),(1412,193520556818449),(1413,810733700538114069),(1414,4612068857384486019092),(1415,114860497212360430753120276),(1416,1787965337157812228),(1417,15790975927630359339028),(1418,1026919677999611945),(1419,279249566853939220),(1420,21475328041),(1421,563000536660877337),(1422,4685909894469455069254),(1423,74961259836229473207877752),(1424,15385147574503235821645),(1425,815244452427931781),(1426,103366442524836),(1427,1445715960773869616),(1428,125358687854678),(1429,1040433780048076967),(1430,1040457422299537541),(1431,436900847075950633),(1432,9408879910272407773346),(1433,139653278580777),(1434,118211594469529),(1435,54407860551667615931891737),(1436,563003285439946777),(1437,17181909173),(1438,15385147558008749203492),(1439,37783433354950489835978772),(1440,1711436585126035539),(1441,14610298737421724516418),(1442,139654017458353),(1443,1711436584052219964),(1444,15385147558010427047996),(1445,16711491737),(1446,77380587539282836839481501),(1447,15089733919008555704326),(1448,169876224376840),(1449,136901815607429),(1450,756674562896945192),(1451,828761849185280148),(1452,11363577184513824161817),(1453,136901815607460),(1454,139654017376430),(1455,9335034403677772824780),(1456,1108010317802823878),(1457,1720444882952634419),(1458,15053020599039849799746),(1459,1751936540138848260),(1460,12544348967910376710164),(1461,9371513496330056687701),(1462,16711999669),(1463,10331311656559005868052),(1464,140204713124055),(1465,1585320401457291293),(1466,1387141674538803220),(1467,136904701288617),(1468,1031441426616467592),(1469,12544348967910376710169),(1470,1720444884832018526),(1471,12544348966810663755796),(1472,1121523316177813670),(1473,1261090910469521416),(1474,126454307168284),(1475,1040455223410835663),(1476,127008694296791),(1477,1026940575633997924),(1478,14430027923),(1479,1117010915222388856),(1480,3579091739247865643028),(1481,74356280539201229489848452),(1482,2039977),(1483,9445746396066401747101),(1484,1148557008368713906),(1485,3209972179398599802899),(1486,1711436586065633340),(1487,65894242622850079749456006),(1488,828750302635278469),(1489,8449608703087040037028),(1490,1040435979876712623),(1491,544987237797502998),(1492,1724930340168572950),(1493,846777897163235461),(1494,13023964316573926596644),(1495,1108012517093875847),(1496,959382182505652377),(1497,1031448570488758405),(1498,1022420481855627428),(1499,1148544913941799047),(1500,122106193731505510311919660),(1501,1148541614467629206),(1502,127008962699430),(1503,1040432680938946695),(1504,139650796069038),(1505,14020088513048594579485),(1506,1135011021691650204),(1507,1144032512986611838),(1508,1108016912322150575),(1509,626472924587502962603959156904),(1510,1107986675551035542),(1511,572017632124321840),(1512,4685936917165053018160),(1513,76473819184912146277613718),(1514,1040435979876737174),(1515,9372053976120003051668),(1516,127007552766087),(1517,1148541614467727510),(1518,4685936913316628004895),(1519,4686036001304657494064),(1520,9335047913926496157736),(1521,92367500075048),(1522,4686035992509906411545),(1523,1711437685778513980),(1524,139104932864215),(1525,1148544913740849359),(1526,1013409433303359641),(1527,1139534415078768788),(1528,194065480204308),(1529,4612172453921891459101),(1530,136354877866025),(1531,1121527164602982598),(1532,4612140932571448442897),(1533,4686035992508430155807),(1534,1720444885033402430),(1535,1720444885033213983),(1536,8120680496),(1537,69827108929567),(1538,1135033560404377661),(1539,9445881521099733975103),(1540,572025877991653407),(1541,125356406153268),(1542,139653278580857),(1543,138553766936697),(1544,125358553636948),(1545,98966516506685),(1546,1144039660952993913),(1547,968382232652865668),(1548,7859209291242790887558),(1549,756688860172288040),(1550,810732055700734004),(1551,120960709206149),(1552,846777897163571333),(1553,153933305790469),(1554,15369674915),(1555,3023129),(1556,136354743648297),(1557,16644866089),(1558,3579060207449779937300),(1559,66498779337645340180627590),(1560,1261054626988498963),(1561,1148557008301646014),(1562,120960574595205),(1563,136347965653055),(1564,1116962534630105183),(1565,990910129817165981),(1566,7932928713543084351635),(1567,140202162667727),(1568,139102516822221),(1569,1540281106178498585),(1570,572010484359102495),(1571,139652338819167),(1572,1589840494832894014),(1573,262473513614020486333089488900),(1574,563016477431971876),(1575,119996218156275477900419097),(1576,995412629462950021),(1577,1585335794821406800),(1578,208924121587772),(1579,1711437685778587708),(1580,208915598762076),(1581,208915598639163),(1582,1720444884831576111),(1583,125906229469332),(1584,1031448574247477381),(1585,127008492937429),(1586,1711543788650594349),(1587,66522131365896),(1588,168797668150216573936684183442075429158916),(1589,9335169523762027266236),(1590,210015244501051),(1591,130857387704535),(1592,69219305189672520399831245),(1593,14094897809210108289103),(1594,175930384293947),(1595,108312969494662),(1596,175930249535519),(1597,9150287690829337993309),(1598,106398016348957236963983437),(1599,127008023158934),(1600,1022608294704956338390071697430),(1601,1013427027972497541),(1602,175925014814737),(1603,210015244632123),(1604,8523156940217947791447),(1605,76170591758968490734878868),(1606,8043748802220791185540),(1607,125352849211455),(1608,1153045214430617760),(1609,1819512527466668073),(1610,1445725307562344510),(1611,38085074311363110877102110),(1612,9408947493957323702462),(1613,9150584977888807780472),(1614,14430126215),(1615,19948751844240868136501252),(1616,572024229194088508),(1617,1819630178432172085),(1618,279256163923705876),(1619,1441321209106374676),(1620,38386863039906499495591956),(1621,1950105370647273477),(1622,262472608100405034158728986628),(1623,959366237774938265),(1624,127008023117960),(1625,4686035998008270356540),(1626,4686035998008135876639),(1627,9335178530961348853917),(1628,38386973864499874327928857),(1629,1387177408666705956),(1630,936857587298787463),(1631,1896029188494884872),(1632,1585335794821480533),(1633,1585335794821480477),(1634,118207835963539),(1635,1121517267790004372),(1636,3579091732646768836616),(1637,7821991513130841833513),(1638,125356472975401),(1639,126459138850857),(1640,572010482547023901),(1641,118211795656837),(1642,127008492937366),(1643,114362498031751),(1644,572025878662783007),(1645,126459138351134),(1646,13960265861),(1647,1585335794821365837),(1648,117111143178387),(1649,77380661420849021262217422),(1650,1144052860663341242),(1651,14899929223),(1652,8523395679379461947524),(1653,1720444885033402462),(1654,64382089111547529435299997),(1655,1013431976714305681),(1656,572017632124207135),(1657,572017632325533727),(1658,7895778481180013936688),(1659,125358687567913),(1660,139654017458350),(1661,12544348966810663755801),(1662,66526963810396),(1663,122603667464284),(1664,66526963794000),(1665,114907086069852),(1666,1040432680335081608),(1667,828755251309903921),(1668,4686036001304657494057),(1669,1585320400517718047),(1670,1711498158918041660),(1671,140202431144134),(1672,3407993),(1673,2793593),(1674,1148554810150936802),(1675,1139533859148005463),(1676,9408843898519966613556),(1677,1139528365549494324),(1678,1153060607929000084),(1679,9076626844463339307143),(1680,88256197008802908465307652),(1681,9335047913923944972316),(1682,1108007568553951385),(1683,139649252049017),(1684,4612122919274464043068),(1685,122060220211335),(1686,7342560826347343609896),(1687,7785255666367503343748),(1688,3579082729299630088214),(1689,76170776262444622657790148),(1690,1720444883556900895),(1691,828750302635262087),(1692,37782510954696409709248534),(1693,815244451555491988),(1694,959381083127947397),(1695,860289795288826018),(1696,990912328840544404),(1697,123314344747336098826960923),(1698,6198813158030546354216),(1699,1585320400987488287),(1700,129757876101284),(1701,1720444884026613847),(1702,129757876101316),(1703,1108003720128938134),(1704,7859128219301800099880),(1705,1121523316177813639),(1706,131407076384942),(1707,1121527164602982497),(1708,999917327125627030),(1709,127008023118020),(1710,120960709206212),(1711,1148557009912316094),(1712,125908847075538),(1713,3763487110841554223108),(1714,563003285842878486),(1715,572025880273862718),(1716,563017030140936221),(1717,8120664081),(1718,9224480049372071608498),(1719,120960574963845),(1720,3579051193653321211926),(1721,125908376821907),(1722,761196308224721044),(1723,1945623765279539253),(1724,1013431975707672733),(1725,9371936899574268936295),(1726,120960574529669),(1727,828755251310133381),(1728,544983389372465174),(1729,828750302635278471),(1730,140203236540623),(1731,64381387919070805742813237),(1732,1261055726500126728),(1733,175930249560117),(1734,544759511306622050728527675525),(1735,130857387729111),(1736,7933032305682778603656),(1737,8449626707038980866180),(1738,125908377288852),(1739,1040432680939102358),(1740,1040449725517054102),(1741,8449559153044570308740),(1742,828755250437603476),(1743,127008023019656),(1744,139654017433777),(1745,8121065517),(1746,262473513798478917671705632772),(1747,127008962683044),(1748,129757741752484),(1749,17181958393),(1750,17114833145),(1751,3689691127350883926025),(1752,1108003719927685270),(1753,193520556818509),(1754,139104933036257),(1755,117112082899092),(1756,175926021529617),(1757,140204444664033),(1758,17114800353),(1759,127008962560166),(1760,1108007568553951367),(1761,1108003719927357575),(1762,15301369897),(1763,64381498707634834069553192),(1764,9445872513349314060436),(1765,9371761233896812822649),(1766,139102651064525),(1767,1139527817807241369),(1768,1139528917520195737),(1769,1153060607593439420),(1770,127006747459719),(1771,9371689152659516596308),(1772,9335083926778918805640),(1774,9150292209824074612856),(1775,671102870770851908),(1776,2302073),(1777,125908847075476),(1779,968373436022988947),(1780,120960574455955),(1781,2039961),(1782,8120664112),(1783,123708817047688),(1784,125908376780947),(1785,127008962543780),(1787,1040435979876712614),(1788,3136225748696426758169),(1789,936857587298803845),(1790,138554371571901),(1791,1711436585126035509),(1793,1135008822265348120),(1794,127008962322565),(1795,1116976278525370391),(1797,62871706577752443885592712),(1799,125908377272518),(1800,129757741613093),(1801,4686036004055785652309),(1802,127007553347720),(1803,11807024193849462538300),(1805,7933032305682778628231),(1806,8707894651362471149736),(1807,1585320401323089951),(1808,8523224517304988532871),(1809,125908847091925),(1810,1108007568822427798),(1811,175926021627933),(1814,127008962560169),(1816,1139534415213011077),(1817,120960574496901),(1818,7859141737249454194841),(1819,887310291930628229),(1820,968375085223190663),(1821,1144037465621381325),(1822,1031444175731146949),(1823,122060220833945),(1824,4686036005155297280092),(1825,4686036005155297280085),(1826,20605184100368234344513846969725632540),(1827,15385147560759206117436),(1828,959366236768223379),(1829,123709689569415),(1832,122060220711065),(1833,123709354033357),(1834,15385147558008279416877),(1836,175930383761439),(1837,38386973855492675073204244),(1838,262463237744553761983627837444),(1839,140204713124021),(1841,1148541614467629209),(1844,37782953658532082238308398),(1845,66522131382292),(1846,83021248274452),(1848,1261030437329993745),(1850,118211795386461),(1851,1071983718196256919),(1853,1139536614974202029),(1854,125908511531156),(1855,125908377297060),(1856,193528073035870),(1858,436899197473169428),(1859,14093884489946423287870),(1860,1031445275242807444),(1862,17181909145),(1863,130305886814344),(1866,136905774579814),(1867,262474421489161483201370275844),(1868,14899929235),(1869,11363649242107862130708),(1870,995408230879887496),(1871,959382183109771397),(1873,7822122094977765023765),(1874,8744747577974843482260),(1875,1107985025880760470),(1876,1062975419295572101),(1877,940927526516756041472816939028),(1880,1040455773166313607),(1881,119687567288493311217205314),(1882,9187334327205899813014),(1883,1135033011521355909),(1884,1067476821644779680),(1886,12618144951404268347417),(1888,1108016365720846471),(1889,9076766459352000544921),(1890,828750302635253896),(1891,1720444885033345086),(1893,7859141725702904152197),(1897,7933059319581075726472),(1898,7342691439533838475398),(1899,12684566576),(1900,492749102924242514252317917318),(1901,3579082729299630088217),(1903,1842030525804879918),(1904,139104932913377),(1905,114362498097297),(1906,2535563670948496279326199804018734),(1910,68727597342768),(1911,1711437685778645052),(1912,7859159753297432559769),(1913,262470492037476332793191866414),(1914,123323420671528301392281666),(1915,15089828501747556081668),(1916,1711436585125765173),(1917,1720444885033345118),(1918,123323420585954960468557890),(1919,887275652884635668),(1920,1819524075560099884),(1921,1062975419496824969),(1922,1711436586065502237),(1924,8296352310013454361379438493581316),(1925,563016479982395452),(1926,756652568838610967),(1927,208915598770235),(1931,1261046930004426759),(1932,1012719579562548998697247719428),(1933,6789203551128319410278),(1934,208915598762037),(1936,810695765172363287),(1938,9297848144166145523836),(1939,139100368904345),(1940,1148517421923115158),(1941,1108012517094375559),(1943,1783483730783207455),(1945,98967322140813),(1946,9297848146915528573052),(1947,140203236565167),(1950,1135026966690889852),(1951,1135030815786934396),(1952,1035947774888738918),(1953,101167217795220),(1954,981897982156013608),(1955,1387176309222187044),(1957,756690507694317608),(1962,810733705034899477),(1963,3579091739247999885332),(1964,15301664798),(1965,815244452025278612),(1967,77380661434359819607441570),(1968,77078356160943125211873442),(1970,1261055726500126740),(1971,125906699329705),(1973,1134990677303287831),(1974,1067465824917815432),(1976,69288037731723697135210547218877661190),(1977,1148542712301273238),(1983,8701468188776658409987367395074069),(1985,1040435979876712617),(1986,619027450555899340452879679642),(1988,756674562762661928),(1989,15089819494548301324294),(1991,1720444884831682607),(1993,115464222261428490498195516),(1994,1000371018179327176932072439861),(1995,14094753694022032130095),(1996,871613155500394659892387553359),(1999,762659319474213650280250245124),(2000,9372054001961546399910),(2003,76170776127303093832450181),(2004,1116958684795887703),(2005,8264843990133075779605),(2009,12581490159535329566772),(2010,1139536614974136489),(2012,9150598491985956544632),(2013,9150598490336890331256),(2017,74357461319976430255505543),(2018,1135033015346757796),(2021,1040432680335081607),(2023,8438495061204280295303905735229444),(2024,463924093772226582),(2025,37782510914158511343714324),(2026,69217792390001096586739844),(2027,1013431426018943123),(2028,1950106469487812616),(2029,1116958684124225559),(2030,9408956494009484279928),(2032,12618455726717397557330),(2034,129757741392005),(2035,9150598490336890830968),(2037,9445872513899338244253),(2039,126033652911562739270451205),(2044,1071983717659377830),(2046,936862535101046920),(2047,9371986446864805601430),(2049,193520556802065),(2050,262463237929012188374643032068),(2051,5756068766866458976280),(2056,9335169517714511872120),(2062,1950091627557322772),(2064,12544240880419606929428),(2065,851279296895164548),(2067,21103746043024152918170034886351994924),(2068,1116976830026424440),(2069,125909249466501),(2072,125359358943328),(2073,77077544414110445611589794),(2074,1026919682362253364),(2075,92369178271768),(2076,98967321780276),(2078,130857387548838),(2079,6896266878942124191754822730432516),(2088,17181925625),(2091,8707894651362471190696),(2093,13577290070994679365679),(2095,10330933333846187515924),(2096,126458870366249),(2097,126459138834473),(2099,139653412798505),(2100,1657454962382864432),(2102,77380661434351571055165597),(2103,125354794885148),(2104,454892702174257172),(2105,15436906537),(2107,756658070088245288),(2108,126455112310824),(2110,314470321581096005162735452204),(2111,126454038077464),(2112,136900472274968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f41b188f312f5 0x1cac36986c30e7e 0x368c1bb837104de 0xb2c59e80f707f2) (w 0x233419982af055a 0x24bc0dd88b503e6 0x77447889431bae 0x1eec368874f0f66)) (q (w 0x252c31d87b112ca 0x10c48a890501fe 0x239469341bb93e2 0xce44668843024a) (w 0x19944ee8363864a 0x1ecc4b386090376 0x241407f894b0c76 0x6ee4f88043122a))) (q (q (w 0x7740dd8c4d06c5 0x10c48a80ff1296 0x27c46f6890513e2 0xd8c14e88b486c7) (w 0x6ec62688cd1b96 0x241407f894b03ba 0x6ee4f88043122a 0x122a1a9c3531c91)) (q (w 0x1cac4fc88f30752 0x24e412883f909a2 0x182c7c186651432 0x23c44a182ab0c12) (w 0x1ec44b287b312ce 0xd4c3c243638c76 0x7ac0f88ef114d6 0xd8c62688cd0562)))) (q (q (q (w 0xbf433a886318f2 0x6440dd882103ba 0x1d3c1b8826f06aa 0xce46f6863b0f76) (w 0x245448280ff1296 0x1e121a9c9f10086 0xd4c693436380fe 0x311c2ab435393e2)) (q (w 0x30546b983628ceb 0x19d21b1c0390126 0x248c31d87b91386 0x28ba33ac4c509fe) (w 0x226c46c8a6b05fa 0x19d633a81191bc6 0xa5c14886e50595 0x37b436882ad055e))) (q (q (w 0xccc31d87bb189a 0x19d401081f1119a 0x20844a581dd1286 0x10c48a80ff0376) (w 0xd4c42189f1120a 0x23341998d868523 0x245407f894b03e2 0xa5e48289f10086)) (q (w 0xa5c53582fd02e5 0x46414887fd037a 0x20841a9884306c6 0x5ce48289f10376) (w 0xa4608c8a6b02e9 0x321419b84c91265 0x31e470f8d471b66 0x218c62387fd1522))))) (q (q (q (q (w 0x250c0df81bd1246 0x25d214bc91511e2 0x218c70f84c51a82 0x3c31d87b91386) (w 0x30d233ac03f008e 0xa4433a892309fe 0x1ee43a789c3052e 0x5cc45a863b0f76)) (q (w 0xd4c421811906c6 0x3fc0dd88211296 0x27c44828043122a 0x69c3bb81aa8087) (w 0x69e29e8e2482e7 0x1ecc36889670e85 0xe6427441bb8f76 0xa5e08c88428523))) (q (q (w 0x5da1a9c4f708fd 0x44c23f43638602 0x92c16544e988c2 0x164c5fb4675849a) (w 0x24da2c9c5751d2a 0x3cbc14746c38b52 0x31e46328c4f0e4e 0x1e4c3a786fb12ce)) (q (w 0x1464660884b0f3a 0xa3e26a88c5116e 0xdb2369cf2f06e9 0x52c24e436d8276) (w 0x1cfe2918cb28dcb 0x1dde1da80411179 0x1e1664683af0025 0x27043d38acf1655)))) (q (q (q (w 0x381475886331f6a 0x302c81c837b0aea 0x18c06e89a08ffb 0xaa421889450852) (w 0x18a46ab85751702 0x10a4552489b876a 0x23962cb82a907b6 0x16bc479cb951139)) (q (w 0x2324435889b1182 0x26bc3018bce9137 0x250e2d488f29267 0x1aac45f889b1186) (w 0x2324314863d1b5a 0xdea44dc34f0ffa 0xbfc502494598c6 0x109c1ff8ae492eb))) (q (q (w 0x279c23f497b8966 0x268623584c509ba 0x1ad635a829d14c5 0x27061ef85031b19) (w 0x2a224f3c11502e9 0xa6c60449f186be 0x110c7fe87628537 0x36b446547638112)) (q (w 0x33cc2ee8e76945f 0x232c235889a94c7 0x22fc5318c7e9137 0x1047708777117a) (w 0x22ec51788cd1196 0xa74425871f1136 0xa741294777913a 0x1dde6f5877684a7)))))) (q (q (q (q (q (w 0x22fc4de82531139 0x232c3bb840b152e 0x94e5ca8a2f119a 0x2a12205c00d0251) (w 0x1fbc572477789c6 0x226e314845d1ca6 0x18a42ba89ff0551 0x33743d349bd876a)) (q (w 0x125c0aa81530ac2 0x239430e863d139e 0x2e241da889b137a 0x94a44dc62910d6) (w 0x1ad644e88c30d6a 0x161c2c484050075 0x13547ab403b83ea 0xaee15d80e0937b))) (q (q (w 0x188a517cc7115c9 0x35424d8a638976 0x36c31140d581a2 0xed44bd83ca94d7) (w 0x1314680497b98c6 0x2022544c4351c46 0xf54551806b18ce 0xe5c73e80e31512)) (q (w 0x25ec46185ab113a 0x5922d5c3971c46 0x24c404897b9bc2 0x273c0998cb100d6) (w 0x318c28c851708ba 0x145e2d588e1206a 0x25145c3853d145d 0x145c45f837b1816)))) (q (q (q (w 0xc9472c451788ba 0x238622e84968b57 0x34923fec7fd1a35 0x131468149458c6e) (w 0x304c6f64a2f917e 0x110457284f30542 0x28bc22687e907fe 0x2862517c7fd1196)) (q (w 0x15d455b4a198c92 0x25cc4b14a89872e 0xffc2208ae492c7 0x304c7aa8afa92e7) (w 0x25cc27784f31176 0x94c3248deb098a 0x22f24b9ca2f1192 0x28bc46489730cbe))) (q (q (w 0x23242b187a10ac6 0x258a2b1c8bf145e 0x23223d0c429084a 0x212a4b1ca2f1b56) (w 0x19242b1843515a6 0x23241298963119a 0x18a44704963945e 0x25ce4a689f891c3)) (q (w 0x250e51789431191 0x12d42cd82dd0d19 0x254c55b8ae5078a 0xffc54b8d570aea) (w 0x158c2a786af0c56 0x28bc46482530cc2 0x250c46186d512c6 0x28bc4648b95113a))))) (q (q (q (q (w 0x400c4e28a8a896b 0x250e30e8ab68ac7 0x143a4b1cd95072e 0xffc1f1842511c2) (w 0x145e28b88c88a1f 0x232241dc52b1075 0x1ff633082530ffa 0xf2a018c0311589)) (q (w 0x28be6e683970f0a 0x2a8e237803108e1 0x1282552c52b0ab5 0x1262567c62105ce) (w 0xa142cd4ad38f0a 0x17c431983b50aea 0x1fc1e645c38b86 0x2cae627884a95f7))) (q (q (w 0x34ba434c54310d1 0xf6c71d4b818112 0xe54053840e97ef 0x30561e08d98814f) (w 0x18dc15c815305e1 0x114c28d8aa298e3 0x28a61cb8a289547 0x32721b6c4d506d9)) (q (w 0x19344fc4c8d88ba 0x1abc33e889a9967 0x94c33e86610cbe 0x197c4ba86b48cbf) (w 0x4fe091813e8cbf 0x12f40e780d10705 0x197c28b44bd91c2 0x102e00a840a8d6b)))) (q (q (q (w 0x226e23e8ed50985 0x12124bac65b19c5 0x340e6468391027e 0x1ff441584dd1195) (w 0x22fc68c84c51a06 0x340e35a88cd0a86 0xdd41bb835b1dc9 0x12f45054d1b98f2)) (q (w 0x145c692c45d1ade 0x340e43584c51a06 0x1b440808a9515d5 0x2a563c989b70f3a) (w 0x31fa575c2890be1 0x2702697c399182e 0x27060df800f022a 0x1ca26a0c5751f69))) (q (q (w 0x199c2998f0107f2 0x352c67586810cca 0x1cbc36889890fa2 0x148c450472f8c92) (w 0xc5412e8d3e9143 0x4d409c900499d7 0x4d409c8b109a7f 0xd6c1ab86c09a97)) (q (w 0x70427f8ab09b0f 0x11c41f989869563 0x3fc4674d8d88e6 0xee47954d9991da) (w 0x119c53a4dab8c6a 0x22cc2d9894694eb 0x9a47b38b5b1b97 0x375e2ba81f70b0e))))))) (q (q (q (q (q (q (w 0xb8451b8aeb0b31 0xac431a82bf05aa 0xb5417286c89bb7 0xa2417a46c98562) (w 0xa2631a82150bce 0xbd421683151bb5 0xac42ba863510de 0x118430c823d0036)) (q (w 0x179e06e80d708ca 0xac418a82e105a9 0xd0c1678fc485c3 0x8f42ba82bf17aa) (w 0x37423284610c32 0xb842f38598862b 0x15d431a80d7062a 0x188c57f8fa085c3))) (q (q (w 0x18d42ba82b105c2 0xc5611e82430036 0x3445ea82d11f89 0xc6418e83150d92) (w 0xb84311831f0cb2 0xac42ba8635047a 0xf8c6c280aa85c3 0x20fc3bb88b0862b)) (q (w 0x259c57043199202 0x1d7c07687b309ba 0x15a418c863b1a4e 0x196c35682a9078a) (w 0xc5400e84b70976 0x44c06b8dd70c46 0x9a416c8b5b021e 0x16242c384050b8a)))) (q (q (q (w 0x85412381f71cf6 0xac42ba86350422 0x2baa18ac2e10036 0x35c17a86230d2a) (w 0x21bc21682b101a2 0x18d42ba83150b32 0x161c13482d88633 0x195c00e426983ee)) (q (w 0x311c4ce431d959a 0x3b669380ed0c76 0x247c4a48adf1221 0x2ffc42a431f9202) (w 0x3b6076831e896f 0x251c4818d811225 0x2adc1e2856901da 0x33941ef84bb185e))) (q (q (w 0x188c18e86ad0156 0xbec099815301ba 0x91c79b8bc90512 0x177418c8c5f04d2) (w 0x21bc2cc83a7085a 0x5400d82e1062a 0x5615885750c6a 0x166c154821707c1)) (q (w 0x15d431a902b1726 0x36aa076c0150562 0xd43c542e18aea 0xbdc00a82e10ed6) (w 0x4407685752056 0x3b637f8860806b 0x85c18ad02b0705 0x18d42cc859703ae))))) (q (q (q (q (w 0x3e120ebc0150aea 0x17ac51b80df1576 0x39ec01a8b990caa 0xd60eb82b10aea) (w 0x2adc2c38dab18ed 0x188c23483df0bb6 0xac42ba863515fe 0xe0201ac035002a)) (q (w 0x9a42c480451b56 0x54158857503ee 0xe0c1f082a881bf 0x542ba863505c2) (w 0x15d481580df006a 0x21bc0328314806b 0x15d401a82150512 0xd600880150562))) (q (q (w 0x75e2c4876f0701 0x165c10b838303f6 0x309400a85750b32 0x7a18ac635006a) (w 0x16220ebc1d703f6 0x188c0fb826908f2 0xbd45ae8695146e 0x85c43780650512)) (q (w 0x54158857503ae 0xc5431a8035184a 0x18d41e08f2a806b 0x161c1a185da83ef) (w 0x11463b83a105b2 0x88a022c5750702 0x91c022858903f6 0x166c440821501be)))) (q (q (q (w 0x7dc00a82b10c6a 0xd41da8575006a 0xd62318ae8802b 0x17c2022c7731631) (w 0x1a0206fc0ab07c6 0x14dc5e742699476 0x5345df428986be 0x2d5c4738bd6862b)) (q (w 0x48400f43198562 0x144084121821e 0x14452431d901e 0x1942cd431f9146) (w 0x1f1c0808b0c8687 0x22cc3e388288783 0x1448844799146 0x90c05545e79202))) (q (q (w 0x1d3c7c940ab96ba 0x27743d889890f76 0x1ecc4b383330c92 0x1b2615b8a1e8d2b) (w 0x24c6cb82eb045a 0x160a37fc5f705fa 0xe041e845838226 0x84437f43818706)) (q (w 0x9bc1f789f88dff 0x316c1bb83710cd2 0x1e2458843ef98ca 0x1974819407380e6) (w 0xad400f465d8c2e 0x7ee16d81fb05aa 0x3d8200bc62f002d 0x27ec239476b8a0a)))))) (q (q (q (q (q (w 0x13bc27d87e48ee7 0x1ade27e86b68f17 0x1da23e3c629155d 0x163c2c9476982a2) (w 0x153629f854c8b27 0x160a09fc125027d 0x1aac6e44583823e 0x21c6355887090df)) (q (w 0x1b921e4c4630791 0x15243d046e588ca 0xf9e22283e68f43 0xf02287c4270a1d) (w 0x15d40ea43c1867a 0xc667a1831883ab 0x3912440c0e71735 0x189c472499d87da))) (q (q (w 0xfbe62c83ee91cb 0x324060827f016d 0x287e1c983d493f7 0x302a51dce050701) (w 0x1bfc1088ad91646 0x168c4964adf8126 0x2ea43504ae1926e 0x3f2c51d46a18a6e)) (q (w 0x2ba62d988b29477 0x3602586c5a7126d 0x1eec37d81631b5e 0x1ecc4db847107e6) (w 0x58e52784530c76 0x2b12591c5a710b1 0x58c4ab80030836 0x18ec3d889651b02)))) (q (q (q (w 0x207c07d88ca8007 0xe0c06d8df682c7 0x3ffc108896f1b56 0x36e00885751c5a) (w 0x3ec5adceff0375 0x5481c4b938c76 0x145748b931733 0x154a5cdc5530546)) (q (w 0x18ea5ccc2a31732 0x17147084b5b96b6 0xe242368dff167a 0x6aa236c33312ce) (w 0x2ea6799817304c6 0x2efe0e58ea502e5 0x11bc2628ba90b0e 0x6fc5ad80e308da))) (q (q (w 0x2e6415e83210ebe 0x2ba42ba8b9b206e 0x26dc22985530546 0x1d7e002863b0f66) (w 0x2d6c58640098012 0xf441dc837b14c2 0x454527801f0712 0x2fb400480e30212)) (q (w 0x263af8093000a 0x2da41bd80e31eb5 0x114c5c28b0d0642 0x1431d87b3136e) (w 0x5ba190c0090ebe 0x11bc5398d750712 0x114c5b484e301c6 0x1ec44b287b3136e))))) (q (q (q (q (w 0x7a0b7c75f0c76 0x7cc098902b1c42 0x24c4158b998606 0x2e644654b9b8aea) (w 0x24c0028b9b02de 0xc842ba80090ebe 0xb2c0ee85f69733 0x2ea642087c90202)) (q (w 0x2d6c0718a1b14e5 0x445cc8ba90dee 0x18ec3dd86d10f66 0x243af821b000a) (w 0x5bc10143218642 0x140048321181e 0x4cc0d98d9c8013 0xe241e883a7091e))) (q (q (w 0x2da427180e308de 0x1ecc4db84530dee 0x86c31d87b112ca 0x35aa0b7c75f0126) (w 0x80c5cd87e10f92 0x28ea101c1bf170a 0x232c18181f30262 0x5bc6078b0d1752)) (q (w 0x24c00481bf0406 0x18ec3dd86d10022 0x2c32004c75f000a 0x4c60028c0f002a) (w 0x207c098816316dd 0x1431d87bb0df6 0x123c15c89e48263 0x18d46d583a70f36)))) (q (q (q (w 0xccc2ba8e2d0422 0x2d6c07180fb1d6e 0x25943dd874f08a6 0x24098863b0f62) (w 0xaca0b7c0050ebe 0x24098816f1726 0x67c09e800282df 0xb1452783f30af6)) (q (w 0x2c6c7858c550596 0x5bc516833301f6 0x259c3dd86d10ca6 0x4c4002863b0f66) (w 0xe94530416f8012 0x5bc6058e6b0407 0xc863af8009145a 0x3e40748f171ac5))) (q (q (w 0x36044ab841b0642 0x2984605858f0406 0x25943dd86fb145a 0x1d7c004863b0f62) (w 0xe9c716420382de 0xc86101875f1b02 0x11c425683f30005 0xc841bd85bd149e)) (q (w 0x1ecc4db845312ae 0x1d7c31d87b112ca 0xe101857902de 0x317c1a0820b0241) (w 0xdec0f98f6705ee 0x2dec00a8011170a 0x1ecc4db80090262 0x80c3af816f0c76)))))))) (q (q (q (q (q (q (q (w 0x5bc001813b1096 0xacc00a88088007 0x26101816f0012 0x37cc16c83891bbd) (w 0x7cc19282ab1262 0x231462a85b90b4e 0x5bc10180090006 0x1ecc3d889670ebe)) (q (w 0xe22980050c76 0x11bc2388c590061 0xc64c087548013 0x28da098cb490f65) (w 0x2c84004416f8022 0x24b42d888b28013 0x82e00a889c8407 0x2cd2190c2391789))) (q (q (w 0x266a1d2c383070a 0x129433343f38c52 0x150c7b0441b8c96 0x16e600288f88af7) (w 0x16f65ff8a391cb1 0x26523afc1dd13c5 0xe6c2c447e1867a 0x26562048ab69303)) (q (w 0x3d024cdc1111bd1 0x3fc47d49e38896 0x2e5c1f349e5800a 0xf9e0e085050ae6) (w 0x23ec2e08e3d14c1 0x33ba50dc9e51216 0x242c50d8a3b8a7a 0x286e28281c113ca)))) (q (q (q (w 0x1448585051475 0x11144f14a3b8382 0x24d42868a6093c7 0x15cc2a08f410d56) (w 0x141451d89e30ad6 0x278e002890b0382 0x286c22285410ad5 0x14141f386ab126a)) (q (w 0x2ac21f3c9e30382 0x242c07f89350d56 0xf9e4f188fb07ce 0x2fbc19280e3118d) (w 0x12e433b893910b2 0x3d0428c86570a9a 0x230c2828c910ada 0x279449a86ab11ba))) (q (q (w 0x1116485800511f6 0x111443781a110e1 0x279449a86ab0dd2 0x1116485800511f6) (w 0x15cc0d090510175 0x24d428286ab088a 0x24d4437890b13ca 0x242c00289e511f6)) (q (w 0x3d0437481da8343 0x17046928a0b0a82 0x1aac47f8505110e 0x325455641db8342) (w 0x10042b482a10a32 0x3d02222c35f0d56 0x24e422284b98ce6 0x2ec33d89a90c8e))))) (q (q (q (q (w 0x231c49c40bb90b2 0x14642a180fb10b2 0x141438b8569102e 0x230c19281a10d56) (w 0x76e0ed88fb0696 0x14140ed84470971 0x2ec0d086ab11fe 0x1fdc28286ab11fe)) (q (w 0x298205dc1a107ce 0x24d4282867b0ba2 0x325472c41db8176 0x21640ed832506be) (w 0x195449c882d0a32 0x29820edc5050c8e 0x76c05d89351fd6 0x68428288ff0972))) (q (q (w 0x2ec60189348343 0x68415086a71272 0x2ee42c83e70fee 0x7d41d184830b11) (w 0x22cc07f88a28343 0xd2e5ca88b283b7 0x279a1f3cc170939 0x16bc49644458112)) (q (w 0x11fc22f8f3e8973 0x2ab4430435986b2 0x170617d83188adb 0x1b0a339c5af0695) (w 0x288416581dd1b4e 0x19ee3e48b190e8e 0x13fc25f8d7d1b35 0xd2c10d83970cf6)))) (q (q (q (w 0xf7c23444bf857a 0x18746cd8ab7001e 0xe46f983c28cf7 0xf6c22383d50796) (w 0x15d4361400d801a 0xd2c0068ab70787 0xd2a006c673125a 0x364c339892d0786)) (q (w 0xaf41a5821b001a 0x15b2006c673125a 0xe2423987790e9e 0x252c1a5829d001a) (w 0x240c48984531b7a 0x36339892d097e 0x18ac0068a9f04a5 0xd2e2d4834a801b))) (q (q (w 0x187466e83e70795 0x2e244ff82a91e7e 0x36f43158897076a 0xd2e1a589368787) (w 0xd62006c00d0786 0x3cc481884109fe 0x207c5b688cb02c6 0xd2c00680e31bd6)) (q (w 0xd2e6bc8784801b 0xd6622f84ef1ac1 0x22821e1c6931419 0xf9e37886fb0f3a) (w 0x148c3c1879d1f31 0x17cc74d88ca897f 0xa44a38d8d193e 0x18241aa84730c76)))))) (q (q (q (q (q (w 0x1e043ed8c731d0e 0x10e43b887b10d7e 0x156c4508413082e 0x1b44291845311da) (w 0x3a6c4594417897e 0x251c2f98b951196 0x1824239863b1b5e 0x10744d7867f06aa)) (q (w 0x262452386bf0826 0x1e443ca89b712ca 0x12fc36884170f26 0x251a20bc52308a6) (w 0x3f8220ec00d0006 0xa42698b111d66 0x11c409b813d00d6 0x293c1c4816102ce))) (q (q (w 0x1bec22988ed127e 0x25943d989b70f76 0x24844a3863b0f62 0x131c6344439883a) (w 0x255c2ab80550826 0x24fc2458db30ab6 0x1074490845311da 0xc8c4bd44bf81f2)) (q (w 0x25942298ef71e12 0xf62191c63b0f62 0x146c191889518fa 0x3e407484bf0a42) (w 0x26dc4b289c30872 0x18ec3d987b10f72 0x248422988ed127e 0x251a191c947083a)))) (q (q (q (w 0x10e620e89211912 0x131c26988a10061 0x1bac02a80cd08e2 0x26244e186bf12ae) (w 0x1ec43dc89b712ca 0x5431d88cb0f66 0x18d421c82030aea 0x252c29184530b1e)) (q (w 0xc620e8921128e 0x1afc2c8883b10c1 0x24843d889651312 0xc449b863b083a) (w 0x8fa018c9471296 0x3cd45088ad704b6 0x380a066c8970eda 0x17dc58642038646))) (q (q (w 0xc345704439912e 0x10e40f681ef019a 0x284c0998ba6819b 0x225c4308525019a) (w 0x207c4a3841d1242 0x2ba410180310646 0x4dc4c34031928e 0x11cc3458789020e)) (q (w 0x1d1c3a489b70f6e 0x26dc54c40cd88a6 0x4dc77b8d8d16ca 0x114c3458789020e) (w 0x175455b42039d0a 0x26dc23983891a9a 0xafc12382030de6 0x134c0668b19064a))))) (q (q (q (q (w 0x114c23584871722 0x3532101c5750af2 0x196c79e85d50726 0xc364a9889715fe) (w 0x1a2c10186f91429 0xa7400a88cb02c6 0x23b449f881f0276 0x355c2f5830d112e)) (q (w 0x107449085250062 0xc445988611bd6 0x22cc36188b30972 0x41c74b86be8407) (w 0x41a186c6f30efa 0x363419389f907ce 0x28844db8f710f56 0x4f40668899061a))) (q (q (w 0x3a144bb897909a6 0x58c29184531722 0x2484476893f1196 0x2182066c81f083a) (w 0xb543a683251cb2 0x3dac4bb80e31efe 0x207c06682fb0562 0x22cc49f85a51bd6)) (q (w 0x2484101894b0a46 0x1de2066c031083a 0x27f2083cef71956 0x107401882030d5e) (w 0x207c0b18a3c861b 0x1774465830d0602 0x24fc4968d57002a 0x24dc459803111da)))) (q (q (q (w 0x2484101894b019a 0x105c0b3430d883a 0x4f4099897907ce 0x1074490852312ee) (w 0x3bdc65587828647 0x134c19183d90eaa 0x24fc5c88e8512ee 0x2484291845311da)) (q (w 0x37ac40f4323883a 0xc2191c0310646 0xa540b143e79282 0x121c19180e307ce) (w 0x18ac101894b1166 0x15e406689370062 0x22479240cd861a 0x58e4d1881e8113))) (q (q (w 0x107435786250f31 0xc40668163103e 0x3ec20e8a2282c7 0x2ddc129416382c6) (w 0x80e01880cd02c6 0x210426b8edb10c1 0x2ed43cc8341103e 0x225c3578a8f0c4a)) (q (w 0x9ec20e892108a6 0x7cc182822f0456 0x80c49b85a1125a 0x3340b1803104a6) (w 0xc459d825284f7 0xc942b1429582c6 0xad442082d309ae 0x7c7ea81210ff6))))))) (q (q (q (q (q (q (w 0x9ec04580810122 0x168449681f3052a 0x10744908203126e 0x3340b18253060a) (w 0x52479a40318062 0x1aba0b1c57f019b 0x34dc3b642038c4a 0x161213dc803034a)) (q (w 0x372a14ac3931eda 0xc1c6e54305952e 0xc365868946860f 0xc1c657811f04f5) (w 0x200c044427b995e 0x22608f81791b3a 0x2260448303060d 0x2acc19083050431))) (q (q (w 0x30d424081a30c26 0x5346108e3518ee 0x58c06682b10292 0x9ec044816d023e) (w 0x244c1f9830c8113 0x3f2c04489030062 0x46c085876d0606 0x3340f98844819b)) (q (w 0x46c085876d076e 0x240c01889130126 0x54469d40cd8112 0x240c0188913019a) (w 0x1f1c4a340cd8112 0x68e0a78d8282c7 0x2f6a10cc2b114cd 0x244a13dc14b08ca)))) (q (q (q (w 0x224481803102c6 0xf4a044c0cd15d2 0x145c45d40cd8766 0x4fc6098b2e82c7) (w 0x146468c8db7191a 0x340c4668163039e 0x4cc45d845d0d6a 0x1c402b878882c7)) (q (w 0x15e07c8f8b1dee 0x15c23881071fa5 0x324c1ba827304ea 0x114c1ec872913f2) (w 0xdd202bc51b0a42 0x9043958c9320b6 0x1d3c37d87a50f12 0x1e743cb83370656))) (q (q (w 0xfd41f58c5315de 0x23147d9847108de 0xd3c0188453116e 0xe3a083c8bb117a) (w 0x1e247c587590b5e 0x11bc08388b70df6 0x22ec229847101f2 0x16bc55141cf917a)) (q (w 0x73c3ce8cc10a42 0xd3c0188107118a 0x5820e7c8bb117a 0x146c24483d91f16) (w 0x330462d80570a42 0x1e4c3e78c650f12 0x26dc51f874f0df6 0xc408381cf0ef2))))) (q (q (q (q (w 0x22dc46288bb069e 0x1a440b34057917a 0x2d9466f410782c2 0x3bd4290851b07b2) (w 0x9061508aa6839f 0xa7445e8c091095 0x232c6de88cd0cbe 0x9ce5ca889d0ffa)) (q (w 0x15a13ac3b919ad 0x1b4a02bc46b09aa 0x313c7974303989e 0x135468188ba860b) (w 0xc361cf8484860f 0xc8624b861d0ec1 0x2b42191c4010b19 0xc1c12943378a56))) (q (q (w 0xcda183c273117e 0xd3e425833786be 0x1bec44c8b2b0e4d 0x964195879d0e9e) (w 0x20247098ac10aae 0x22fc45b88c50e0e 0x2e5444e830704e6 0x1ad445d86490a32)) (q (w 0x94a12cc253119a 0xa3e13988bf051e 0x58c22e86bb1b6d 0x2274404828f1176) (w 0x155c3ce86fb172a 0x146413988bf1a32 0xe7e129830704b2 0x127431083c31d19)))) (q (q (q (w 0x9641cf81510602 0x1ac65f42598c52 0x12d455383d50e92 0xa7409f847d1056) (w 0x36dc0718c8d0722 0x202414788bb02c6 0x9cc45f8d191bd6 0x124c5ca889d04a6)) (q (w 0x23c76c416384b2 0xd3c45f4259876e 0x2334324830704e6 0x12620b1c25302c6) (w 0xe6c58a425984b2 0x58c44e8e990f4e 0xed446183b7172a 0x305c1cd86d4851f))) (q (q (w 0x2274435828f0932 0x1c7a147c163172a 0x16bc4608321076a 0x227431482530cc2) (w 0x58e1478b9502c6 0x3aca147c649066d 0x152c572407380e6 0x1fa425a84250892)) (q (w 0x1ac03a83d507a2 0x94c0b180571176 0x39fa183c273117e 0x2a4a1a7c47d0402) (w 0xe7e30e8d9b0072 0x20ac37c874d154d 0x1204071813f02ce 0x383c1ea805f073e)))))) (q (q (q (q (q (w 0xa74460834f096a 0x15c45d821b0b5e 0x9cc45f825302c6 0x27d445d413f860e) (w 0x94c02b85af027e 0x23cc0b18273117e 0x15c6f5880880af 0x1e4c3038abe80af)) (q (w 0x4fe2928e1f15ba 0x17b20b1c1ed1afd 0x28ca129c8cd00ae 0x1ff44654273876a) (w 0x15c464835f1ace 0x9cc183c5dd1096 0x9ce4668253117a 0xe7e02b90391191))) (q (q (w 0x23046c783071199 0x22742d88253117a 0x94e02b88c904e6 0x9ce1dd85411ca1) (w 0x1b02183c21b073d 0x7d456f43b386ba 0x17dc02b88c9183a 0x227443582531012)) (q (w 0xc1c44e86ff060e 0x94e43582531012 0xc1e02b8c0b1191 0xec0f78fc30f4d) (w 0x187c15c83071a82 0x163c4358f1b047e 0x844129867d0c6a 0x34141308f028077)))) (q (q (q (w 0x38b459881ef044e 0x1ac683423f8422 0x3e0c1aa897b1802 0x30743d388090572) (w 0x8fc4128b3102c6 0x2324435803b0266 0xee108825300ae 0x58e11481ef060d)) (q (w 0x15c464897b00d6 0x3cbc0368b10847f 0xa3415283750fd2 0x1d3c37d8c23047e) (w 0x212c4bd863b0f76 0x84445b88c50266 0xec10d81b31012 0x32c12480571192))) (q (q (w 0x1ac1468162847f 0x22f4790897b1802 0x58e1aa80571192 0x58c183c3b50cd9) (w 0x94c15c823f0ca2 0xec0d988090422 0x2edc605403b8436 0x58e02b88c904a6)) (q (w 0x8a41308fe51815 0x58c3d381ed0116 0x15c46482110076 0x22f46c088ba8077) (w 0x38b439a8b2d074e 0x194409980571192 0xec51b821115ee 0x35b20b1c25310d6))))) (q (q (q (q (w 0x2edc0b187a701ba 0x2bdc328865d0c6a 0x21ac01d8a370422 0x15c4648c0b04a6) (w 0x91c57f8ada8077 0x8fe4ca858482c7 0x96201dc03b073d 0xec1bd425382a2)) (q (w 0x346a01dc0571192 0xfbc2ae40578526 0x3a5a12cc4dd0672 0xe7e248837b9846) (w 0x101c09d845b06f5 0x2d84637437b8a4a 0x25d21e1c633076a 0x9342df43e787c6))) (q (q (w 0x29441b08db30ab6 0x270c72c883b04e2 0x1ec43dc874f1312 0xfbe1af8c010f76) (w 0xfce29f8545121d 0xc621fac06707a1 0x16e220bc61305f2 0x1bfc2a9441d81fe)) (q (w 0x3e3c4fc443994c2 0x107e4aa8681083e 0x7a237cd2f07a1 0x43400f4489982a) (w 0x124e22e8bef1c62 0x3052186c4fb0619 0x1fac01d44b5829e 0xac417c8e34897f)))) (q (q (q (w 0x244c01889028a2f 0x152e2a383e68a8b 0x7a2b1c4d508e1 0x26422b6c1230222) (w 0x1924540457f8246 0x18f4314890a8b23 0x16e629189bc8b63 0xcb413b80551cb9)) (q (w 0x3bc0818ad10676 0x192439f8e431356 0x114c29185b9163a 0x624501405589aa) (w 0x7a0c4c65b0a8e 0x9de43e83b515f6 0x11140ba807f003d 0x18bc2a38e248b73))) (q (q (w 0xcf427189b48b7f 0x17b6084801e8bd7 0x7a2fbc4fb13d1 0x6960d28c3d0346) (w 0x1f8419e84dd05bd 0x13c1bd8d6285bf 0x101c2ad8db30826 0x1ec44b285251aca)) (q (w 0x308c0b287b91386 0x1efa209c7bb0df6 0x7c15c887d08ca 0x5440d183791742) (w 0xde600884388347 0xb7e31d8a0705bd 0x10e60aa8153003d 0x197601d8b0b1d45))))))))) (q (q (q (q (q (q (q (q (w 0x197e40780031021 0x19b648a80031209 0x19ce41980031061 0x17602e805b05d5) (w 0x25610b85950129 0x54c5c681a70f09 0x127c00c45958c6e 0xf2631b81550792)) (q (w 0x19fe485800311f5 0x207a340c2570595 0xdc1f040898112 0x13b66d984ec8d23) (w 0x241a35ac9e51215 0x107448446bf9a2e 0x1b065938376883b 0x203a369c32712c1))) (q (q (w 0x2bf447a46d59bd6 0x10246a646e99d32 0x15d46308ac30746 0xed41cd83208747) (w 0xb8400f83a311ea 0x1a1c34786270dd2 0x2bb435785750362 0x5401d8b390a9e)) (q (w 0x353413381628643 0xe8c1cd89810cf6 0x3cdc5ca80110aea 0x542a78aed0d5e) (w 0x1b1a374c321090e 0x7c08380cb01ee 0x270c6d58789039e 0x2c643a4874d0f6e)))) (q (q (q (w 0x15d446788fd1146 0x5401d8b390666 0x1bfe6d5801e8dd7 0x1ba4375871795fa) (w 0x1a1c5ca86270642 0x2bb435785750362 0xe8c00f43218a9e 0xe8e2ba862715fa)) (q (w 0x1ba61da839b0ec1 0xe8c2a28e990446 0x1a1c347832105c2 0x2bb435785750362) (w 0x15d437442e18a9e 0x19ec0fc81628643 0x15d41cd89810642 0x3cdc5ca8011002a))) (q (q (w 0x19ec1c9881a8643 0xae474c868d08ce 0x541d18321003e 0x15d40d886870d1e) (w 0x153c57686af12a6 0x36ac5ca8deb05c2 0x119c38e42e18aea 0x37475a43218cb6)) (q (w 0x175451b816303fa 0x741c98d4d1be6 0x15d44a98f370642 0x387206ec2b9002a) (w 0x2eb42ab43218bb6 0x1a3679b81628cf7 0x10fc7388c270c09 0xc1442946e9853a))))) (q (q (q (q (w 0x1ea43a786fb06ea 0x234c3608605065e 0x313c4294305853a 0x2d42375c8d30df6) (w 0x182c22a8b5900e2 0x2d0c375877908e6 0xc1421e8437158a 0x841d880130946)) (q (w 0x177447a80fb11a6 0xd9419282be860b 0x91c2f886c10cb2 0xf3c10a84350886) (w 0x1ba43f883050b36 0xc7447a829d01f6 0xe42e28d9f063e 0x26046a681dd03f2))) (q (q (w 0x17742bc86270736 0x2b3402080110362 0x5401d857505c2 0x245414e8cf483f3) (w 0x5402085dd063e 0x7e400f80dd015e 0x36ac17080110362 0x290406d40af8aea)) (q (w 0xb8405782ff1c0a 0xb8400a8041069a 0x2e545e540af9bd6 0x15d400a8627015e) (w 0x119438e40af85c2 0x15d40fb8c770572 0xe8c34386ae81b7 0x3762ba8dab15da)))) (q (q (q (w 0x99c0fe80391b3d 0x6c600a8d4d1be6 0x7e60d8839b0871 0x2d7210ac3a10025) (w 0x36c11c860f0d0e 0x542ba85871c3a 0x33c442a40db95da 0x16fc71289230a32)) (q (w 0xafe453829d123a 0xc84154823916b9 0x101415f86ab1b7a 0x1774576843101b6) (w 0x189c0d881f91b1e 0x36e05780150aea 0x229447a87771065 0x1d1c30489a68363))) (q (q (w 0xa7458c81f99606 0x2fcc41442a98666 0xec32e82a91146 0x1ef414e8bfa857f) (w 0xb8640388211002 0x3140e081b1057e 0x1144234800f012a 0xf8c21983a30c46)) (q (w 0x33e406f8d5305ba 0x9845ae81d50be2 0x72c1908239047a 0x15d431386ab001a) (w 0x2bb400a8deb152e 0x10435741b18b8a 0x10140d841cb920e 0xec32e85f88363)))))) (q (q (q (q (q (w 0xa7441342bf85c2 0xafc45288f51066 0x25403580c50382 0x354c21983a307a6) (w 0x7542f88cf901be 0x11c11c823d16ba 0x161c70e826503ba 0x1aac00681b120ae)) (q (w 0x37ac57685750396 0x2772023c0150076 0xb142e280958c12 0x77436887cf0b0e) (w 0x11cc3b98779147e 0x37e19980fb08a6 0x241c06f80dd11ed 0x36b435489211026))) (q (q (w 0xec6f58575008e 0x2ada023caed002a 0x7f401c85751d1e 0x37cc00a8d4d04ce) (w 0x104355890681bb 0xd7c3af85868363 0x3ec58188530b8a 0xccc14e839711ea)) (q (w 0x37ac2ba88a51022 0x192406e80150076 0x302440041d5801a 0x2142132c8070fbe) (w 0x99406f82bf8b7a 0x15ac09681c10666 0x1c7426084bb01c2 0xe0c00e8a7508ce)))) (q (q (q (w 0xe4c1cd83b1078a 0x442ba8627072e 0x340ea83890076 0x85c17282dd0396) (w 0x16642cb8d150b26 0x6c406e8389008e 0x189c6f58aed152e 0x2482023c0150aea)) (q (w 0xae450640dd801a 0x37e00887ed003e 0x11e05780db008d 0x12da057c64911a9) (w 0x2e5402340db9312 0x215c2298be4808f 0x3c3a070c909125e 0x8c20d8c6f312ce))) (q (q (w 0x266c00f41cb8a3a 0x146c4b541d59afa 0x16bc84042658c96 0x21e45f342dd972a) (w 0xb744a0881485c3 0x25416242dd808e 0xb966de88b4812b 0x22d432488d51091)) (q (w 0x171c2d783059b7a 0x24242de8856863b 0x36f41dc892f0e76 0xc8619984ff03aa) (w 0x704243884f01c1 0x33745c6801e81c3 0x242422683b504ea 0x38619088f901c2))))) (q (q (q (q (w 0x2c6a13ac0750e49 0x9d43fa80e1098a 0xc8447c80fb0666 0x2e54023831d1152) (w 0x2db401d40e185ba 0x171c18240e181c2 0x323c20f42759152 0xb1475582ad09a2)) (q (w 0x17244c48a2112ce 0xaa43a287470b96 0x24bc14e8649154e 0x16bc46d89271b7a) (w 0x41bc01d80f3067a 0xb745ca804704ea 0x3865b6803b01c2 0x3860708ee10019))) (q (q (w 0x255c3038d690015 0x1bec4d58c2302c2 0x1e444b2845b0f3a 0x10e4244400b8aae) (w 0x142c5268d6f04eb 0x1bec7b28c968553 0x199458187d10526 0x79430482ad1602)) (q (w 0xb762e38333058a 0x13dc7a28a0f1c29 0x1f9c64f804b03aa 0x73a182c06b113e) (w 0x1b43a686c71386 0x20a453c83051516 0x38c07b80e701e6 0x228c199889f115a)))) (q (q (q (w 0x3be40c2406d9672 0x1d1c3e881cf06ee 0x1cdc51086d11386 0x6c40b243058666) (w 0x325a0d8cef70e5a 0x1bec4b38d891df2 0x6c40e7879d0f26 0xddc6c582930532)) (q (w 0x3bdc0e741b18666 0x1d343db89c302ca 0x3dc03681b10e92 0x1abc33e830505ba) (w 0x3c445985c715da 0x227c4548807114a 0x3845ca8047115a 0x1b617d803b0602))) (q (q (w 0x1e240d8c6c7039d 0x1d243a687b71386 0x3c449683331632 0xc042d789271212) (w 0xbec01d80e701ee 0xec07884b885bb 0x73a182c2fb0602 0x1d343db89c3020e)) (q (w 0xccc4938b190e92 0x371401d83050b5e 0x371416e8cf705f6 0x1b454e806d008e) (w 0x282a036c301008e 0xed447242dd8a16 0x201c0238a9c860b 0x1a6218ecb950602))))))) (q (q (q (q (q (q (w 0x2e2c190c5490bd2 0x41b43cf867709f2 0xd9631386a50caa 0x273c0998c8f162d) (w 0xd9449783050c3a 0x44023829d0b5e 0x2a921b2c31d00da 0x212437d84350f3a)) (q (w 0x4cc21c868b19ba 0x3d121d0c3b5139e 0x1e7c33b84f90642 0x22d43528321a0da) (w 0x189c30b861d0742 0x195419043a38022 0xe8c18286270d4a 0x4402383651146))) (q (q (w 0x1b417d803b172a 0x2fdc2274321863a 0x125c1c38085084e 0x32746cf8d5b171a) (w 0x21630e8627076a 0xc8407d86cf1145 0xbec01d8b95008e 0x18741824321863a)) (q (w 0xd9645188b50742 0x35c4411835f1085 0x273c1c48133162e 0xa74182861d010a) (w 0x23e48388830810b 0x19744d98365010a 0x3845ca80470642 0xc7403682fb0076)))) (q (q (q (w 0x24bc6688856810b 0x41bc01d833114de 0x41ba182c2fb008e 0xec023830501e6) (w 0xaa2182c31d05f6 0x8cc41442a988ba 0xbec01d8b95060a 0x2dc403680850552)) (q (w 0x1a5c451408580da 0x1b2119c8b31672 0x2ce425c42a98d2e 0x11c11982a90d9e) (w 0x1b417d803b172a 0x2bb2036c085063a 0x214070806d0d5e 0x333401d406d952e))) (q (q (w 0x524041801e810b 0xd8c041c17d1a6e 0x5da0bec119037a 0xaf459b40838106) (w 0xaa626e8a848467 0xc1619880f314dd 0x1b448b85af114d 0x11e0238b9501c2)) (q (w 0x2122036cb390109 0x336442440e1996a 0xc8651c8954863b 0xd8e0028b390061) (w 0xd9600289850061 0xb621d0c41b04b1 0x27e21d1c2b50226 0x146c0ca43b18622))))) (q (q (q (q (w 0xf1615089c6832b 0xf4a202c5c915dd 0x106e1e88a31077e 0x41f2218c00510a5) (w 0x53c00f4433865e 0x741118b5e88ab 0x140427e80130032 0x115622a8ce88447)) (q (w 0x115622a814b19d1 0x2f621a9c45f06a5 0x13541474467975e 0x11a63528f5e851f) (w 0x28c213cc27919b9 0x392c5cf448995d6 0xf4225bc4470882 0x21ca25cc3b9175e))) (q (q (w 0x3d2c45940138026 0x16c031841a8977 0x106e00c878e80c7 0x13062818fd709e6) (w 0x4a20dc01d0835 0x31242ab40138032 0x13461938af88033 0x13e627a85070835)) (q (w 0x141e4838b3911e9 0x400a28ecbf118a5 0x315a179ce7105e6 0x6322c9cefb1316) (w 0x13fc4cd418d8d56 0x396451c8ec68b2f 0x17e642b85f186be 0x35841ea8461096d)))) (q (q (q (w 0x332307c39706b2 0x16c2066c41b1c96 0x11c49b88fb000a 0xb9617288a68b63) (w 0x189e0028b690061 0x3aa232cc50b1af9 0x18bc1f3465d84c2 0x13d444d847e8cef)) (q (w 0x350c00c44f58cae 0x6dc187872d135e 0xa643a7870d1cb2 0x34d467987dd0526) (w 0x21242ef835f0a56 0x229c09988ad113e 0x22d402388ab0d56 0x1fba187c8b30d4a))) (q (q (w 0xf9a32bc62908ba 0x14fe02386250a7e 0x23bc1ff83b715f5 0xe4422e8c8b08fa) (w 0x1a5e2928cfc8d0f 0x104a34cc11914f1 0x116c209c63b0276 0x1b0631d87b112ca)) (q (w 0x142427b8c3f1e89 0x308401d46c788ba 0x120630c84808d9f 0x111c22083591e89) (w 0x7f2374c8b10aa6 0x175427d876709d2 0xf542c28ab70072 0x1ba41cb8da70aea)))))) (q (q (q (q (q (w 0x1bae45885530546 0x9e2386c3af1c35 0x14ac1f7471d9712 0x1c7e07d847687df) (w 0x1b02392c1231b8d 0x17f433146c18a4a 0x25941f284910aa2 0x198e37986f112ce)) (q (w 0x22c42a98eed0415 0xbec0fd420b808e 0x38c454804b064a 0xf9433241fb8076) (w 0x1d143a3896512ce 0xccc0fd473586ee 0x4f433181610e6a 0x22ac15185a11162))) (q (q (w 0x13c2fe86030416 0x22ac02388b083f7 0x198c3dc83ab0c76 0x4f40fd81650df2) (w 0xf546308d2c83f7 0x11f4230861d0796 0x22443b3420b872e 0x17f622e8db71d3e)) (q (w 0x17f423e805b1d39 0x18bc7a28d4f0722 0x17f6687845d187e 0x22c2331c5a11151) (w 0x49401d47359b7a 0x198425d8333024b 0x16fc6d88f448e6f 0xc7618e88b48e77)))) (q (q (q (w 0x2cda19bc3371091 0x22cc45184d512b6 0x1d665a38cfa8e7f 0x14ec4fc874d00ad) (w 0x21d423b84ad0df2 0x192419b405789aa 0x12b645984d5066f 0x97c0de83010105)) (q (w 0x19c53440839252 0x5444a28d590932 0x11e46a280828a77 0xaac3108dc30666) (w 0x254417782eb0076 0x54429d85190d26 0x135431480470602 0x3a3440388b31146))) (q (q (w 0x201c45184ad116a 0x46434340838e7e 0x11746db83df0a9e 0x26244f542ab8106) (w 0x1d0432587c514da 0x8dc0c089f90cd2 0xc4414986010bf6 0x10dc43a8d8b06ee)) (q (w 0x8425e85190ab2 0xa4c39586dd0136 0x362c54583770622 0x29940cc86cb0e8e) (w 0x21d441486ef1386 0x357426285091626 0x219c456889f0722 0x36dc39b80e307d2))))) (q (q (q (q (w 0xd540e6409b88ba 0xedc2fe41cd86e2 0x1d144c48efb116a 0x354425e8519039a) (w 0x201c04d803b024e 0x11746db87370556 0x22ac45988670106 0x1edc82f409b808e)) (q (w 0x201c0e688a50e92 0x38c39b89ef1aa2 0x20a20e6c03b08d6 0x734661823794f2) (w 0x4cc31585c08557 0x259422d839e88f3 0xaac3ce87910df6 0x73423c8d65115a))) (q (q (w 0x11c455803b07d2 0x22944599077114a 0x184c55742ab8136 0xec15588071b6e) (w 0xaae459809b039a 0x4dc75980231621 0x59c6618a65027a 0x1bcc3c986ef02c2)) (q (w 0x137407986cb1626 0xab41378972873f 0x13246c583770c16 0x25943a682c5194e) (w 0x1bc437c8a210d96 0x417c256c3330de6 0xe7c4148a7901c6 0x11c45588ad113e)))) (q (q (q (w 0xec225ec33307d2 0x9bc28d8521049e 0xddc6618a650332 0x1d1c3c986ef06e2) (w 0xccc26e86cb1626 0x93c34c8828849f 0x201c1f488ad113e 0x4fc42443b1897a)) (q (w 0x146c6b444bd8666 0x3f425e8e970c96 0x22ac45684dd01d6 0xfa40718237008e) (w 0x22cc15588a50762 0x18ac18c42378136 0x2124155cd310266 0x114c31c803b1362))) (q (q (w 0x8dc45188b309aa 0x3a5a1d8c09b114a 0x149409f8ac10c96 0x1dd407781031092) (w 0xfa445683b10666 0x22cc26a80471156 0x26c45282371146 0x1e440fd8c52827f)) (q (w 0x3acc588848f12ca 0x26ac07c80e91d2e 0x2cdc23c885d1aca 0x22b444f813f100e) (w 0x114c02388ab07d2 0x8dc45188b309aa 0x22e2074c09b114a 0x13541b289b70f26)))))))) (q (q (q (q (q (q (w 0x45c01d413f914a 0xec6071813e83f7 0x3a225ec3330ee9 0x26c11b88a30762) (w 0xe84661409b9166 0xec08b88290976 0x1e4c3e7894d097a 0x26dc51f874f12ca)) (q (w 0x13541b287790ee2 0x22ac459889f08a6 0x66a074c0e3008e 0x1e4c377855d07e2) (w 0x137412786cb1626 0x27bc39b81191052 0x22b444f80e91146 0xc72074c0e31166))) (q (q (w 0x53c6d88f450a8e 0x27bc22e88ef1b82 0x135407042379146 0x3d142a483bc81c3) (w 0x53c07088b50b7e 0x45c08584bb0ece 0x135425e803b0236 0x3a44528629046e)) (q (w 0x386071809b1166 0x16fc7a2854915a5 0x105402b40e990ce 0x259c3ce8c5b0aae) (w 0x1bcc37d83eb136e 0x4cc22b81610a3a 0x22b444f867d01d2 0x22d202bc4d5090e)))) (q (q (q (w 0x22cc26a8057066e 0x38440380e30136 0xd7c295832080af 0x3a639b88491cb2) (w 0xa641ad81af0b6d 0x362c63c83770332 0x2c4c3a387930dde 0x145426284a30d96)) (q (w 0xec0918d6f1052 0x3440aa8d510ece 0x38c2a788ad113e 0x26c424873708ba) (w 0x1cec45980571146 0x228c22e80e9116a 0x26c459862900ae 0x3a62f9803a80af))) (q (q (w 0x149465285d906aa 0x228c39b88a50276 0x45e42480e3027e 0x1bcc25684d90d95) (w 0x22b444f81cd035f 0x1cdc45280471156 0x4fe071813f1146 0x4fc0b08133022d)) (q (w 0x384403805701c6 0x10f420240579166 0x16fc535876681c3 0x15dc7a283b70cb6) (w 0x39f461f83990bfa 0x18a40418a9b08ba 0x26e023809b00ae 0x282c26283371165))))) (q (q (q (q (w 0x26c45a80570106 0x26e15a803a8107 0x2b0208bc3011a3d 0x3cba09fc64b0992) (w 0x2bc4494867b0496 0x34c40a0893d0666 0x73626a84bd08a6 0x13541b68a830555)) (q (w 0x2a11bc03b08a6 0x2e292883d0756 0x2c26282fb198d 0x228c6f5880708f2) (w 0x22ac44f803b046e 0x1f04331400b808e 0x12443be89670402 0x22b426284d91d2e))) (q (q (w 0x4fc15e80471156 0xccc2ec80f701ce 0x8046948eda8403 0x73445183330276) (w 0x420444f88ad0a4a 0x20c45288490016 0xea005c8b300ae 0x474186405796a6)) (q (w 0x24fc07f88fc839b 0x8de2d388fa8403 0x3d1a127c0f3194d 0x368c1bb89dd0496) (w 0x53c63f424b865e 0x8a4168822c8557 0x1de43e88b0e856b 0x35c0688bda861b)))) (q (q (q (w 0x106c25b80a6863b 0x2f6c2df84c1003e 0x29e008849f13b6 0xa4c18881ad192d) (w 0x21d4553837102c2 0x1c240cc86fb0e9e 0x1c240cd41ad8672 0xea190c4e3061a)) (q (w 0xb4c01d41eb83d6 0xb5e16b803a85a7 0xea19bc9510075 0xbec01d42d585aa) (w 0x47e08f803a85f7 0xea16cc2d90075 0xaf409442db85b6 0x43e087803a8253))) (q (q (w 0xea085c10b0075 0x46c01d41138226 0x49e093803a8237 0xea168c2d10075) (w 0xbdc01d41f183e2 0xbe617c803a85ef 0xea158c2b10075 0xaf40fe41f383e6)) (q (w 0xd4615e835083fb 0xea167c2cf0075 0x2c9401d43498692 0xec6573803a86db) (w 0xea1a0c3410075 0x2ec401d43bd9756 0xfc65ab803a87d7 0xea202cab30075)))))) (q (q (q (q (q (w 0x2f3401d44579576 0x14765da803a895b 0xea29dc9930075 0x33b401d45b79aa2) (w 0x17ce61d803a8b83 0xea1a3c3470075 0x1b9c01d45fb9bce 0x19ee55a803a8c03)) (q (w 0xea343c2bd1b35 0x317c01d469399a6 0x1b76563803a8d33 0xea373cc2f0075) (w 0x306401d473791ba 0x4be15e812e8e77 0xea096c2bd0259 0x3a9c01d440d881a))) (q (q (w 0x15562aa803a8e7f 0xea3a0cbd30075 0x3ca401d475f9e4e 0x1dc67b3803a8edb) (w 0xea3b9cdd90075 0x40ac01d477595c6 0x3c615e80f08eef 0xea3beca5f0075)) (q (w 0xaf402047839cbe 0x1c6e15e871a8083 0xea3c7c2bd10ed 0xaf40b944e989d2) (w 0x1e5615e902282e7 0xea3cbcce10075 0xc6401d47999402 0x75e0eb803a8633)))) (q (q (q (w 0xea2c1c5830075 0xaf420541218242 0x1e7e4e5803a8817 0x2efa00ac0150075) (w 0x86401d47a7857a 0xaf615e834e8433 0xea1a7c5170075 0x22401d4517953e)) (q (w 0x6960d2803a8113 0xea20bc4170075 0x11e401d43a38746 0xee15a803a88f3) (w 0xad61c68a5912fd 0x9c239860b16b1 0x6ec31d438d8052 0x118456583848377))) (q (q (w 0x240402388fa8f53 0x40c7f782ca8f7b 0x1efe3dd86d10f66 0x1f0627b85090835) (w 0x16b44858a891211 0x24456447c78b4e 0x18744368a308fbb 0x15245f585e90c2e)) (q (w 0x168440b43bb8776 0x1fa66de881c8fbf 0x30cc43482e3093d 0x10c621888508fd7) (w 0x1fb63de80051215 0x15ea006c9e10019 0x26fc31785e92022 0x15ec4ff88688af7))))) (q (q (q (w 0x1a9c68e80110bce 0x258a006c00d128e 0x15ee2fb800d0cc2 0x24d23f8cb191161) (w 0x24ac3ee87fb8b42 0x1f7412087f88fbb 0x19a43e8874f0fe2 0x171c2b584c50f16)) (q (w 0x1f7641f83391256 0x1e2c3d4c7a908fd 0xf5456488b10732 0x1f740e287fb1856) (w 0x24ac2fb8fdd0022 0x22123eec00d0af6 0x13a205cc0b91856 0x199426286090fc2))) (q (w 0x1d1c51089670cd2 0x22c04088eb0482 0x2e43fc8c2b1162 0x20fc19c892b0b8e) (w 0x1f9422f847e8173 0x2e43ee84410f16 0x342bd85f70fd2 0x1b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123703179010133),(2,16979255381),(4,4650222659586080175621638772194707298239266894),(5,1135044006570106920),(6,631424381738354232869422006392),(8,163),(9,981900731069595794),(10,15504023604),(11,1148541614467752086),(12,4685968444013859799102),(14,119860593524883),(15,9798992004),(24,138546787311701),(26,9335160511064878801074),(29,6494015113552253222964),(30,66800826099900788803485832),(32,1139537709519003701),(33,139649050722388),(34,270238519308501000),(35,2040039),(40,10551960982613777399815),(41,126459139391609),(42,314474552821496187610827604021),(43,136901815214132),(46,104465953792135),(49,1040451373978804359),(54,68913383840948738905677849),(57,381133865190024195672912568119749062631442),(65,9298280527665604337704),(66,125350097354793),(68,138546787024920),(74,114859316620748507757060116),(77,12013690932),(79,9150157083689821315101),(83,77077728877063524991549586),(85,9372081034555299676359),(86,130302598054029),(87,572025879400980511),(93,1139537164662710374),(95,69219268278169971719422105),(102,1013429776617111687),(106,74357276821027540949966995),(109,15238019481027998384215),(110,138555176222816),(111,77076289873382745989759108),(112,563003285909905468),(114,63477573991950504935607605853692813374),(116,136901949571124),(118,9297731038480131874841),(120,9335092916379678318617),(122,74958086829585367415824404),(127,139102516093015),(130,20771337599837721755763337266649415684),(131,123622995624126564679229460),(133,84122639949876),(135,86321663205428),(137,117107988783156),(139,9187586532082493587591),(141,84122639835188),(143,117108257234996),(144,86321663098932),(146,117108525670452),(147,117107988668468),(148,5756068780064155664437),(149,954848893111279751),(150,954848893111279669),(151,954848892909838389),(152,13909408032113662918716),(159,563003286044237884),(161,2097401),(163,25994340227052891329839108),(171,963853893275656326),(173,119687567112829833253822501),(175,762601289780520574314646487046),(177,77077544414123639885365410),(183,17114325164),(185,623988277066311086771828523061),(190,9187437916593593720977),(192,2150128559605231334346751075393563),(193,17047216301),(194,224857241894961),(196,631415919036265032420110344324),(198,1139547610023706843),(199,122608030015634),(202,1540284404982276118),(203,548888),(206,9445746397716004700312),(207,8458012418422712550114701357514758),(208,8449599694786327117957),(209,118209849327769),(210,968375085693083700),(211,1108009218089869462),(214,1072094159796620629449015238676),(215,46691668915620048241965111133765804052),(216,7139717697535322614285582689419268),(217,101715093651496),(221,8449491560013536600084),(229,792320012448562785433919438901),(230,1013427027905290373),(231,123323420671528301392224322),(232,1139534415213011092),(233,186922681524277),(234,120960574529670),(235,69219342060614627840016436),(236,139654620708927),(237,6198664521646495924264),(240,1764733055693061634021262897496068),(242,1387164214124453908),(243,8194856082979735404881305390972934),(244,10773348923201055662084),(245,95119098552372),(248,92919806599220),(249,125905424130100),(251,127008761372807),(252,97020909196514167320084500),(253,86321931657268),(254,774711505958502453),(255,1026915284316102788),(256,558512881428783188),(257,1157563659411448032),(258,1040432680939077695),(259,262466260059102798556430442500),(261,8449599694788944527400),(266,1031444175261311109),(268,968375086095712308),(271,1540300897656692758),(272,8302034753246813429905),(273,1139534415615705294),(280,1819630179841818677),(281,50779496524210751244927001),(282,13960249479),(283,126458065264724),(285,127008761372838),(287,1135033015347159236),(290,9408979024647776305248),(291,102266259734690),(293,114859760166774358537576493),(295,11807303344999421419545),(297,8191322731717904769169),(300,7708187255893969360900892949757981),(303,11275468849),(306,4612172460519632625751),(308,572024230267830320),(309,1387155418031472669),(312,1720444882952527919),(313,1040455223410811033),(314,1040449725516628100),(315,8523364150336061382788),(316,123709689479301),(317,1148541614467260563),(320,127008962388143),(321,127008023134361),(324,572017631654445087),(327,572025878663045151),(328,117112082473093),(330,1031448573240721544),(331,9371905340287721914396),(333,4686035992507154948113),(337,15436415097),(340,563009333559107613),(341,1040449725718012039),(344,1466420),(345,126454038732824),(346,102770058316503180099354629),(349,7748474768760792842387),(350,8449599694788139221045),(351,7821991513130841833532),(352,227799103071384261606796066828),(358,123323420585954960468361245),(359,103916265316404),(360,101715899752500),(361,846777896962129972),(362,846777896961998900),(363,828760198978109492),(364,846774597487591476),(365,846777896022474804),(366,1139528917520195732),(367,4612231007312170688537),(368,572025878327296041),(370,1121488674648490024),(373,104465954029718),(377,3579082704007037354001),(379,12416524340),(380,12416393268),(381,16711622708),(385,53174799168554637821224831493932834841),(386,454892702174257177),(387,9408879927316113047702),(389,75566055071188231870718099),(390,15938549880221713530900),(391,9482747942563035971624),(393,126035017979635242799349786),(394,1040432680938971271),(396,1107986673470439476),(398,1148541614467227795),(399,1139528367697362984),(400,4612068857383009550348),(401,1031439227391869092),(411,1107989974287040564),(415,307041168527758110209454997532),(416,851275997957562420),(417,9076838540034977226887),(418,1139514621251829917),(419,1031425481348718644),(420,139100905906228),(421,557140121105158535093331165341),(422,876630),(423,117108995465268),(424,1135011022429847605),(425,120410818715796),(428,125909182669013),(432,1720444882952609823),(433,436896998315434009),(434,1531277205459083284),(437,113812607926407),(438,103366442385460),(439,1441220604396478512),(444,125354594451577),(445,56830176156968597781785874137180528665),(446,1540300898059345987),(447,609136323133350497794323972231),(448,729663413110751364),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(454,841892317138354110433968857093),(455,1459221259950268420),(463,20771337609743962153329685008660799513),(464,63145470000283397004522633042554486813),(465,959370085729984564),(466,7932829618957179732100),(470,1468229558850871302),(472,1139511871331672116),(473,14352138904777051815980),(477,140203236450511),(478,846777894210412596),(479,1076480171736342663),(480,68725181423645),(481,130857387671767),(482,436900846270644241),(484,123709488201863),(492,15053020595190753755202),(494,923326993851793540),(496,932334193106534532),(498,1540298698364862486),(499,9445881518899636977883),(501,959382182505422900),(503,113945944516667357480370207),(504,828760199582089268),(505,9408852910117939150934),(506,107763347816583),(509,1148541614467727558),(510,1441275034584481852),(513,1139535514053419196),(514,76169374120717993496444980),(515,12618009843414641926169),(517,702645114753835061),(518,117109330845748),(521,309521583738535051878432186386),(523,950343644082241588),(524,77077544251979759514599586),(525,14631420108),(526,1139536064412590180),(527,519972560685230347577418159904106148741164),(529,117656267702335),(536,139102583947294),(537,2576140874392338474293129025896501),(540,14429642884),(546,720662262310944901),(554,8523395679379461972100),(555,1139514621251829812),(557,1540282755445891091),(563,1108012517094457479),(564,77078356174465468966076578),(566,126038965866607537734197269),(567,8523364153084974743688),(571,6896712543703496560642099014475796),(572,136899130195991),(576,138003005079700),(577,1022438075987951764),(580,9371986434221361586342),(585,9335065929424986906758),(588,122060220711062),(591,123709488226454),(595,30527664611779644701933609),(596,193520556744781),(598,1107986675148177460),(599,62870046267194771252543621),(600,124826092304153396034289690),(602,1040449725516685447),(603,8302016733900568805522),(604,1108012517094359175),(605,1134999475543580712),(606,563000536660877332),(607,9408969982263881269300),(608,123709890871453),(616,279255616047169556),(629,2515281263158786803703400460992540),(630,479138177808791629520348145696749822427164),(634,626464763342024317485643481222),(636,139103053717710),(643,67707742059714627722715161),(646,1139536613564719249),(647,76171514123198172359172303),(649,1135030266232471708),(651,16712122420),(654,1022420481855488052),(655,1585320401255964703),(669,117112082309172),(671,1153061709051338971),(674,138552828133500),(677,9445881518899636953303),(678,140204712927451),(681,15302197369),(682,125904350126132),(689,12544348973407935283220),(690,8412287321291396669465),(694,117108525670534),(695,139102919499972),(699,15436906723),(701,9408870925615892693112),(703,117112082505861),(705,959348643239198744),(709,762642399272778219490095046676),(712,4686036004055584063548),(713,4686036001307275018300),(714,1013428127349883027),(715,123709353599123),(718,130857387614374),(725,175934545059871),(728,1153058408032600166),(731,7859069662060276514856),(732,5903665252851260752018),(733,12986944727638283509791),(734,572025877991751711),(735,140202431144086),(736,64382089098034530724585524),(737,1144045712361316558),(742,1878069770868924493),(743,136350717116519),(747,4685896367176086364180),(748,28412966764657727445843988),(749,138554371571884),(754,314470321470415540720478142508),(755,1139547059529613432),(757,11400650854581838192669),(758,707149264137011332),(759,131407076245678),(760,572025879065493535),(761,990910129816969268),(763,123709353992340),(764,8412287323490621358140),(765,968358592548855860),(766,9408807868623033270312),(768,959348643239321652),(774,1819512527667970077),(775,8449622216635707572360),(787,1531271707766267924),(799,9372081033456257859768),(800,1139547611433017528),(808,1148522370530853014),(809,66526158282805),(811,1121520016703529167),(812,139102516387973),(814,1031432078687051909),(815,8301998720047989596184),(817,125355600699432),(821,5152252031876799858599500044206227),(822,9371959417022582866041),(823,1819630179841818684),(825,8301998720048258031644),(826,1387137825576951828),(827,9445881510103007060183),(829,8449437545957482864692),(831,8486515701484524347494),(832,11363685274753373151252),(833,423386197285609491),(835,8449559153043764707381),(836,1135033015347060932),(837,1261054628464893974),(838,77077544427643237276418210),(840,7637681711578803675270),(841,118211795263540),(842,1697926886896156725),(843,544988887400505375),(844,125905423990836),(847,77380661294714143345311906),(848,38388006850642804671242262),(849,9408965508355497230498),(858,1139537163924217958),(859,1139532216055480416),(860,74957828471584446353129497),(861,153941627314198),(862,175930383605791),(863,1139533865389334624),(864,37783396452457892075003929),(865,138553901154345),(866,3318039),(867,77077175429704218657923112),(868,105015374389413),(869,15385147558008749203476),(870,187479550820400),(871,846777896961876020),(872,3547445),(873,1387155418434150425),(874,136903425425432),(876,3318025),(878,101166076821556),(879,15089778950056423038980),(880,3481873),(881,28412966877251568299925529),(882,1108003719121936531),(883,66498779337645338905329716),(884,9150598487588111450152),(885,76171477234209223366197288),(886,8486204919017993052181),(887,3514653),(890,126458870571104),(891,1878069769794920477),(892,3514649),(893,3547417),(894,1720444883556818975),(895,127008760807556),(896,572010483016966175),(897,3416349),(898,227806659927749087301724176396),(899,16711868569),(900,3547421),(901,3383583),(902,968387732492722311),(904,3252517),(905,2662693),(906,3350821),(907,9224480049371870306436),(908,12618036868861837647879),(909,5756068781163868618805),(910,1040455223410737285),(911,6896712543703496560642099014705177),(912,9335169515514951745656),(913,14352044320389790793794),(914,7859069666459330330664),(915,1783483730447679532),(916,14942340130748496445506),(917,1819512527466643500),(918,1842030525603495980),(919,6267579042081335271672296522612780),(920,3579060210201847570461),(921,37782326446705681499455508),(922,1148541611312873512),(923,1153060607123234868),(924,51177427936563469212387987540404125700),(925,7859209280796557885492),(926,936862535100989575),(927,1107981725869457460),(928,76473819184907197804101684),(929,114859317089171251877290004),(935,3547457),(936,125907370049669),(938,6936846558568276579038940627583052),(939,1319609671501783044),(940,940937193163656648729561374745),(941,3318087),(942,3318109),(943,139098758258740),(944,1135033015346970820),(945,7637834838364650610821),(946,27917795388),(947,756685010740740136),(948,84122774044758),(949,77078356160943125211398301),(950,1148509174713466932),(951,1031448573777313925),(952,125906699231284),(953,9335083926778113228852),(954,1139511871331786804),(955,125909249073204),(957,15238051027666000945239),(958,77380587498725151291490356),(959,3449175),(960,3514711),(961,140204713123892),(962,981902929958592674),(963,2211045119104011747347490360803356),(964,1261055727171215367),(966,270242367599198228),(967,626465669888815046177879900213),(970,851272699623800885),(971,117111142899764),(972,959370087072161844),(973,684627416702812184),(975,8449568153646620778548),(976,1153061706769506511),(977,1008886589873487968),(978,3481969),(979,76171071383292465822990389),(980,69823583609496907277303940),(981,1387137825308483604),(982,123709689569486),(983,15348808028010471170068),(986,3121529),(987,3449113),(990,116556286443604),(991,1697903792789823493),(992,121510330744989),(993,9335065928322052685958),(995,9298122900581550858326),(996,138548934582325),(1001,14905541226990418763829),(1002,125908377272456),(1007,126454038568984),(1009,7896165820435117408342),(1010,1117012568181407864),(1013,9408979014756534509753),(1014,9335088446873300566118),(1015,1108009217821393103),(1021,136354877866085),(1029,968382783885197465),(1030,11843372695856515293204),(1036,954816453692547156),(1043,562996686222655517),(1046,1153045214564942029),(1047,1116976830361927800),(1054,3579091739247999762454),(1059,1013431976714281105),(1074,9408979013657022865618),(1076,9408979014756534509774),(1082,8389361709),(1085,15503482966),(1086,127008022667411),(1088,391842307055493139),(1089,14020088513048997437500),(1090,1116968032187777040),(1092,16980582625),(1093,9150242661430939549736),(1094,6937217986827230880150140731670550),(1095,1153061709319733421),(1098,123314344747336099095494722),(1111,959367885968556165),(1116,12987264485961411256360),(1123,4685896366076104794132),(1128,9445872501804441968788),(1132,1144040764491153529),(1136,1121518367436087494),(1137,36573695783999581769146393),(1139,9408668237791386419350),(1141,1116972980930379896),(1166,1008926177124515936),(1172,436900847075950640),(1177,572017632325910590),(1182,14647097636781151133702),(1185,1135033014340387012),(1186,122060220809369),(1190,12618036870511105556559),(1191,1135042911152996548),(1194,1720444885033271358),(1195,1540282755446382614),(1196,9482775008688067747881),(1198,3468379737509561810964),(1199,3579060201952221798408),(1200,11363577188362718978073),(1201,1135033014474604692),(1202,3383639),(1203,3416445),(1204,1715924790651093072),(1205,4612235516962065334364),(1206,1108007568553975958),(1207,1144041314314608809),(1208,1720444884832018494),(1213,66522131382280),(1214,2213848007114865426452),(1217,126455112474664),(1220,3383679),(1221,3137917),(1222,4686035992510107738141),(1223,10330559503190271901704),(1227,1387137825643929625),(1228,1148557009912430812),(1230,2515281262251981731508037960089628),(1231,102770058275970783923052564),(1232,64383048216109430539526196),(1234,954810955395702807),(1238,4686022494356415168604),(1239,4685968444013859700798),(1243,3416405),(1244,136354878259320),(1245,3121273),(1246,4612122919274128515092),(1248,1013422626637553797),(1249,3514721),(1250,2892097),(1252,69277353599062),(1254,1873550777609060432),(1256,3449173),(1257,115465033918161135642271766),(1258,120960574963917),(1259,6198808653876867432469),(1260,1031448024155627655),(1261,1148541614467235975),(1262,1711436586065690677),(1263,1035953273654157408),(1270,136905774579798),(1272,572025878327296031),(1273,9150274193224595308596),(1275,2891897),(1276,262470492037476332793191841836),(1277,62871743399174749788635270),(1279,123709488226466),(1281,968383332164452484),(1282,16711868600),(1284,9224480048822248685746),(1285,120960709206164),(1286,1148522370933604502),(1287,981899629007347752),(1291,1139527817807241364),(1292,572025880273715260),(1294,13758939272),(1295,125908041703560),(1296,3416373),(1298,563009333223718953),(1299,1153045214095073440),(1300,1031445275242373267),(1301,117111746961555),(1302,125354527105048),(1303,76473007681313984837451938),(1304,130857387475110),(1306,544757999374593286346489528452),(1307,140200551743650),(1311,3514709),(1313,1335320),(1314,1153060607593250925),(1316,2629753),(1317,1031448573777354885),(1318,139102516387987),(1321,116010826121366),(1322,9335052421375286984858),(1323,140200081907862),(1325,1697925787183579189),(1326,959350843268907036),(1328,15436906617),(1329,9076816020391130185906),(1335,454896551270359060),(1336,14020097521897922011165),(1338,9076816019291618295955),(1339,4612235524108890841148),(1340,117111746961556),(1341,1445688469291941908),(1342,720660063086346385),(1343,3579091736498750930966),(1347,3121473),(1349,21475328017),(1350,828750302903738501),(1352,175925887311889),(1353,125909249728676),(1354,13023838211936069525533),(1357,118211795779732),(1360,684600476050317336),(1363,175930249445405),(1364,3137879),(1365,38387896242240905932324934),(1366,175930383663135),(1371,1135033015347019972),(1372,9298226478423836270728),(1374,15384967400829514850324),(1376,4612235510914550038588),(1378,32040223973969267557703684),(1382,139103590695117),(1383,9076798001593164652711),(1385,8191336271656999207062),(1386,9408947487359716966578),(1388,729667262408097924),(1390,3579091739247999860806),(1399,4612172460519632535612),(1401,9371909852130196578344),(1402,572025878662856733),(1404,279256165802983444),(1406,1126035161941188755),(1408,563017030878871612),(1409,563017030878797872),(1410,208915598884909),(1411,1711436586065240109),(1412,193520556818449),(1414,138553901154425),(1416,1787965337157812228),(1417,15790975927630359339028),(1419,279249566853939220),(1420,21475328041),(1421,563000536660877337),(1423,74961259836229473207877752),(1425,15436029982),(1428,125358687854678),(1433,139653278580777),(1436,563003285439946777),(1438,15385147558008749203492),(1439,37783433354950489835978772),(1440,1711436585126035539),(1441,14610298737421724516418),(1442,139654017458353),(1443,1711436584052219964),(1444,15385147558010427047996),(1445,16711491737),(1446,77380587539282836839481501),(1447,15089733919008555704326),(1450,756674562896945192),(1457,1720444882952634419),(1458,15053020599039849799746),(1459,1751936540138848260),(1461,9371513496330056687701),(1464,140204713124055),(1465,1585320401457291293),(1466,1387141674538803220),(1468,1031441426616467592),(1469,12544348967910376710169),(1470,1720444884832018526),(1471,12544348966810663755796),(1472,950348592085876873),(1473,1261090910469521416),(1474,126454307168284),(1475,1040455223410835663),(1476,127008694296791),(1478,14430027923),(1479,1117010915222388856),(1482,2039977),(1483,9445746396066401747101),(1486,1711436586065633340),(1488,828750302635278469),(1489,8449608703087040037028),(1490,1040435979876712623),(1497,1031448570488758405),(1500,122106193731505510311919660),(1501,1148541614467629206),(1502,127008962699430),(1504,139650796069038),(1505,14020088513048594579485),(1507,1144032512986611838),(1511,572017632124321840),(1512,4685936917165053018160),(1517,1148541614467727510),(1518,4685936913316628004895),(1519,4686036001304657494064),(1520,9335047913926496157736),(1521,92367500075048),(1523,1711437685778513980),(1524,139104932864215),(1525,1148544913740849359),(1530,136354877866025),(1532,4612140932571448442897),(1534,1720444885033402430),(1535,1720444885033213983),(1536,8120680496),(1538,1135033560404377661),(1539,9445881521099733975103),(1540,572025877991653407),(1542,139653278580857),(1543,138553766936697),(1544,125358553636948),(1547,968382232652865668),(1549,756688860172288040),(1551,120960709206149),(1553,153933305790469),(1554,15369674915),(1556,136354743648297),(1557,16644866089),(1558,3579060207449779937300),(1560,1261054626988498963),(1561,1148557008301646014),(1563,136347965653055),(1564,1116962534630105183),(1567,140202162667727),(1568,139102516822221),(1569,1540281106178498585),(1570,572010484359102495),(1571,139652338819167),(1573,262473513614020486333089488900),(1574,563016477431971876),(1576,995412629462950021),(1579,1711437685778587708),(1581,208915598639163),(1582,1720444884831576111),(1585,127008492937429),(1587,66522131365896),(1589,9335169523762027266236),(1590,210015244501051),(1591,130857387704535),(1592,118209849376915),(1593,14094897809210108289103),(1594,175930384293947),(1596,175930249535519),(1597,9150287690829337993309),(1599,127008023158934),(1600,1022608294704956338390071697430),(1601,1013427027972497541),(1602,175925014814737),(1603,210015244632123),(1605,76170591758968490734878868),(1610,1445725307562344510),(1611,38085074311363110877102110),(1612,9408947493957323702462),(1613,9150584977888807780472),(1614,14430126215),(1615,19948751844240868136501252),(1616,572024229194088508),(1617,1819630178432172085),(1618,279256163923705876),(1619,1441321209106374676),(1620,38386863039906499495591956),(1622,262472608100405034158728986628),(1624,127008023117960),(1625,2535605765745977991584529250631724),(1627,9335178530961348853917),(1628,38386973864499874327928857),(1629,1387177408666705956),(1630,936857587298787463),(1632,1585335794821480533),(1633,1585335794821480477),(1634,118207835963539),(1636,3579091732646768836616),(1637,7821991513130841833513),(1639,126459138850857),(1640,572010482547023901),(1642,127008492937366),(1644,572025878662783007),(1645,126459138351134),(1646,13960265861),(1649,77380661420849021262217422),(1651,14899929223),(1653,105016045478050),(1657,572017632325533727),(1662,66526963810396),(1663,122603667464284),(1664,66526963794000),(1668,4686036001304657494057),(1669,1585320400517718047),(1670,1711498158918041660),(1671,140202431144134),(1672,3407993),(1673,2793593),(1675,1139533859148005463),(1680,88256197008802908465307652),(1681,9335047913923944972316),(1682,9187478468785342161058),(1685,122060220211335),(1687,1040449725718372514),(1689,76170776262444622657790148),(1692,37782510954696409709248534),(1694,959381083127947397),(1695,262463237929012188375112933380),(1699,1585320400987488287),(1700,129757876101284),(1701,14647012049144898576388),(1703,1108003720128938134),(1706,131407076384942),(1708,999917327125627030),(1710,120960709206212),(1711,1148557009912316094),(1712,125908847075538),(1714,563003285842878486),(1716,563017030140936221),(1719,120960574963845),(1721,125908376821907),(1723,1945623765279539253),(1724,1013431975707672733),(1725,9371936899574268936295),(1726,120960574529669),(1730,140203236540623),(1731,1751958533391613983),(1732,1261055726500126728),(1733,175930249560117),(1735,130857387729111),(1736,7933032305682778603656),(1738,125908377288852),(1740,558512880086581315),(1744,139654017433777),(1746,262473513798478917671705632772),(1747,127008962683044),(1748,129757741752484),(1749,15503999111),(1750,17114833145),(1752,1108003719927685270),(1753,193520556818509),(1754,139104933036257),(1755,117112082899092),(1756,175926021529617),(1757,140204444664033),(1758,17114800353),(1759,127008962560166),(1760,1108007568553951367),(1766,139102651064525),(1767,1139527817807241369),(1768,1139528917520195737),(1769,1153060607593439420),(1770,127006747459719),(1774,9150292209824074612856),(1777,125908847075476),(1781,2039961),(1782,8120664112),(1783,123708817047688),(1784,125908376780947),(1787,1040435979876712614),(1788,3136225748696426758169),(1789,936857587298803845),(1790,138554371571901),(1791,1711436585126035509),(1795,1116976278525370391),(1797,62871706577752443885592712),(1800,129757741613093),(1801,4686036004055785652309),(1803,11807024193849462538300),(1807,1585320401323089951),(1809,125908847091925),(1811,175926021627933),(1817,120960574496901),(1819,887310291930628229),(1820,968375085223190663),(1822,1031444175731146949),(1823,122060220833945),(1824,4686036005155297280092),(1825,4686036005155297280085),(1827,15385147560759206117436),(1829,123709689569415),(1834,15385147558008279416877),(1836,175930383761439),(1837,38386973855492675073204244),(1841,1148541614467629209),(1844,37782953658532082238308398),(1845,66522131382292),(1846,83021248274452),(1850,118211795386461),(1854,125908511531156),(1856,193528073035870),(1858,436899197473169428),(1860,1031445275242807444),(1863,130305886814344),(1867,262474421489161483201370275844),(1868,14899929235),(1876,1062975419295572101),(1883,1135033011521355909),(1884,1067476821644779680),(1886,12618144951404268347417),(1888,1108016365720846471),(1889,9076766459352000544921),(1890,828750302635253896),(1893,7859141725702904152197),(1897,7933059319581075726472),(1899,12684566576),(1901,3579082729299630088217),(1903,1842030525804879918),(1905,114362498097297),(1910,68727597342768),(1911,1711437685778645052),(1913,262470492037476332793191866414),(1915,15089828501747556081668),(1917,1720444885033345118),(1918,123323420585954960468557890),(1920,1819524075560099884),(1922,1711436586065502237),(1926,756652568838610967),(1927,208915598770235),(1932,1012719579562548998697247719428),(1933,6789203551128319410278),(1934,208915598762037),(1943,1783483730783207455),(1947,140203236565167),(1954,981897982156013608),(1964,15301664798),(1967,77380661434359819607441570),(1968,77078356160943125211873442),(1970,1261055726500126740),(1977,1148542712301273238),(1988,756674562762661928),(1991,1720444884831682607),(1994,1000371018179327176932072439861),(1995,14094753694022032130095),(1999,762659319474213650280250245124),(2000,9372054001961546399910),(2003,76170776127303093832450181),(2004,1116958684795887703),(2005,8264843990133075779605),(2012,9150598491985956544632),(2013,9150598490336890331256),(2023,8438495061204280295303905735229444),(2024,463924093772226582),(2028,1950106469487812616),(2029,1116958684124225559),(2030,9408956494009484279928),(2035,9150598490336890830968),(2037,9445872513899338244253),(2044,1071983717659377830),(2049,193520556802065),(2051,5756068766866458976280),(2056,9335169517714511872120),(2062,1950091627557322772),(2064,12544240880419606929428),(2067,21103746043024152918170034886351994924),(2068,1116976830026424440),(2072,125359358943328),(2075,92369178271768),(2078,130857387548838),(2079,6896266878942124191754822730432516),(2096,126458870366249),(2097,126459138834473),(2099,139653412798505),(2100,1657454962382864432),(2105,15436906537),(2107,756658070088245288),(2108,126455112310824),(2111,126454038077464),(2112,136900472274968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2735175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c42d087a91269 0x3427f8d7d0b5e 0x362bd892b0022 0x3205cc80d1631) (w 0x11043d6400d9b7a 0x13a633188aa8483 0x15ee0238b9520e6 0x2a2a3c5c35b10bd)) (q (w 0x7e619982a103f2 0x15c41208b890ced 0x3f9c2b945718a86 0x15ce5138fb9172e) (w 0x1cec0eb861d1b29 0x1e5c1e583d500be 0xed46fd827680bf 0x19de26c80e084ef))) (q (q (w 0x1ea625983ff0fc9 0x1eb626e896914e1 0x11f23eecd7d163d 0xf441d7845d0f52) (w 0x1f8622e8c3e8f53 0x24d219bc2f9066d 0x2523f4c5a9002a 0xe0a3f8ca2112ce)) (q (w 0x12dc1e5840b006e 0xe5c3078de308c2 0xf721c1c3591ac2 0x25221eecd7d0222) (w 0x27542ca40f581ea 0x1e6a00dc45d0036 0x7a1d2ca43074a 0x6c22e8c9d183e)))) (q (q (q (w 0x102e65e8d4e8037 0x130a0cec6ad0339 0x298449a40d981b2 0x1e6e2d0892a896f) (w 0x34473e84b714c2 0x7432b849f170e 0x6c27d84ef08ba 0x24ac1cb8760803b)) (q (w 0x34ac34840d18b42 0x11741cb8d95079a 0x1a4453080d08d23 0x184434884b70022) (w 0x195c2a08b870fde 0x4420d82410f0a 0x13ec27784fd08ba 0x1e1200dc01d0036))) (q (q (w 0x2d0a00ec4f10a02 0x34607b8b111b66 0x2f0a018c0050061 0x19cc41f44b7867a) (w 0x28844db899e89df 0x19ce07180b88caf 0x1632348cc7313f1 0x18ac28b476183e6)) (q (w 0x242c2d488a48ffb 0x16844854803808e 0x2d2c4884809808e 0x11c2d4890a901b) (w 0x203445289111037 0xccc2368e46901b 0x18ea236c4d5097a 0x26c16a482587de))))) (q (q (q (q (w 0x20c608c8d949057 0x20a42ab85210741 0xe8645288a70976 0x35cc6128b810fa9) (w 0x14561ff85148fab 0x20ee19e84dd0d95 0xf4420084250025 0x117c30e83970b0a)) (q (w 0x1f546b98c251702 0x392c39e841a8803 0x35841cb835909f6 0xa446b9801f00fe) (w 0x110c39e47d58802 0x13e42598514908b 0xedc3868499079a 0xa8a24cc07f029e))) (q (q (w 0x1fc6ea8c25017e 0x35cc00f87d50932 0x10044188d610522 0x311c3d640bf872e) (w 0x247c41f89471292 0x2732386c63d07ce 0x251c42f883b0a4a 0x38c180891f107e)) (q (w 0x1acc38647ad901a 0x253c25987ad0c86 0xfac21284f90836 0x1fc6ea84c51b2a) (w 0x35cc00f87d50932 0x2fc1cb88310522 0x10046b083ff086a 0x35cc00f807f07a2)))) (q (q (q (w 0xf541cb84010522 0xe5c6b9801f00fe 0xf4203fc4010522 0x4a05fc3b71a56) (w 0x1cf2009c46108be 0xf3a148c3e10102 0x184464c43e18772 0x259c686858c87d7)) (q (w 0x10c62389548803 0x23aa212c355146e 0x103634c840d0226 0x270c22fce1f10bd) (w 0x244224cc6690f9e 0x4446f844b39f52 0x1ee03d88448d33 0x1c364b2898913a5))) (q (q (w 0x251c39ec3330171 0x222c262850b0f5b 0x36542bf847d01c6 0x15fe1cb861d0d32) (w 0x28a4284850b156d 0x99c0fe821b1116 0x15fc54985850072 0x142c4a1457f872e)) (q (w 0x4942428d9514f2 0x2212242c3970afe 0x1d341988b191516 0x1ac07981670df2) (w 0x1fc40e8485107e 0x22c4040840c890b 0x7a206c4850fd2 0x44c00f4485993a)))))) (q (q (q (q (q (w 0x8fa2bfce7d0d26 0x17a11fc9350aea 0xe5c61283590482 0x19c529847c8d33) (w 0x75a032c39700ca 0x1cec373848308c2 0xf441cb8c2500ca 0x2442032c40d072e)) (q (w 0x2074228845d0d72 0x131434c891f00fe 0x3ea4494406780ca 0x131415882d5064a) (w 0x1a6448f829d00ca 0x4dc3db80728d73 0x24a43c687490b92 0x251c19c8aa70552))) (q (q (w 0x23ac3fc884509f2 0x49c08982f3107e 0xe5c35c80e3024a 0x247c206893b11d2) (w 0x207403284c50d32 0x15fa039c29d00fe 0x19c0398911193a 0x1dcc2048ab880cf)) (q (w 0x19403388b10ec2 0x23aa032c40d072e 0xe8c01d812707ea 0x176c6fe826105b2) (w 0xdac475403b8812 0x1c8416c83a3024e 0x2a4c30f803b0ce2 0x10341cb81f30ec2)))) (q (q (q (w 0xec3f488b08077 0x148c2ef8e408077 0x24d417b85ce80cf 0x19603282d11b4e) (w 0xf3c14a84290025 0x30940eb83b91d82 0x4e2308613072e 0x4c4dc81f31525)) (q (w 0xe5c0328e890906 0xf52009c03b081a 0xe5c48f83590482 0x343c28a403b881a) (w 0x1acc1f34065879a 0xed41ea87a90a2a 0x153c20683970c5e 0x3841cf40738076))) (q (q (w 0x24440398064826f 0x20744748397026e 0x4c206893b00fe 0x13144a3803b0a9e) (w 0xa4c65940658322 0x3ea44948ac1027e 0x38449d88e910ea 0x1f84488803b128e)) (q (w 0x19441f87c10822 0x1e245a74065898a 0x310c1bd4073820e 0x251c199806481c3) (w 0xebc1e840658026 0x24d40338911020f 0x10341cb8ab70aea 0x252426289470076))))) (q (q (q (q (w 0x19e28487c100ca 0x262411f8c391df5 0x19c41f8a710f8a 0x4c1cb80651292) (w 0x2b72032c9470076 0x251c7d4896b0c0e 0x1c46564067874e 0x4ec292895f14fe)) (q (w 0x75e03981ce826f 0x22c4440813710bd 0x7c01081230342 0x1374264883f1452) (w 0x17141d383b900ce 0x2adc2c281dd052a 0x23a41cb85751b4e 0x4c4a3840d1276))) (q (q (w 0xec0328e231222 0x6c2033c07f103a 0x68637c89c31846 0x4dc0918eb71161) (w 0x12c00083ab11d6 0x359449a893b11d2 0xec4a3885f0276 0x2444033807f103a)) (q (w 0x60328a291c46 0x257453f80251959 0x12e292813b12be 0x13642e48b411db5) (w 0x1e0438c81a08247 0x463d883c826f 0x19c49a89470756 0x149403f881d0276)))) (q (q (q (w 0x388c488803b10be 0x10d45bc400180ca 0x2c441d380f7185a 0x48c5a180010096) (w 0x24ec47481370f9e 0x35942928013081a 0x251c42f813b1fa2 0xec0328e231222)) (q (w 0x19c49a807f103a 0x1fc40e80130d06 0x244401d885f0a4a 0x381a000c0651c46) (w 0x3a045bc404b80fe 0x257437d83a70f3a 0x3dc206804b1846 0xec03f881d0026))) (q (q (w 0x19639682cc8097 0x12e01d8fa90095 0x142c1d7871b1b21 0x244473e8e230e42) (w 0x1fc1cb80210096 0x12e0008013081a 0xe5c71181070e41 0x117a033c001081a)) (q (w 0x3cc0b086fb0f3a 0x2444262850b107e 0x4c01d800100ce 0xa42083c07f103a) (w 0x173c1cb8c251496 0x1fe421a850d0836 0x24d401d8b090ab6 0x4c033891101e2))))))) (q (q (q (q (q (q (w 0x1e4403f881d0002 0x38c4ce84830946 0x3d9470f8d471fa2 0x28a442f813b0a4a) (w 0xe5c23581910a16 0xec330893b11d2 0x244400080f1126a 0x4c3c886f100ce)) (q (w 0x782091c07f103a 0x59c58c8a8b027a 0x20fc079833102c2 0x12c00988e90246) (w 0x19c488807f103a 0x1c32091c6f10e8a 0x30b20d0c5230bbe 0x114421e8e8901c6))) (q (q (w 0x101c22d848d1d2e 0x41c0ca885f0a4a 0x24d401d804b1276 0x19c488800101e2) (w 0x2074009812312ca 0x19c4888fdb00fe 0xe82000c07f103a 0x1ee43a789671386)) (q (w 0x22c431d87bb0f66 0x229c44f88b30016 0x4cc4cb80e88077 0xd5430486d10342) (w 0x644d6879d0f22 0x1e0a025c5df0aae 0x19e6af83551c4e 0xa4c4e1832900c9)))) (q (q (q (w 0xa243ed8371049a 0x22d42ef86fd06be 0x22ac44f88ad00ce 0x149407f88b1008e) (w 0x137401d40659092 0xee2a781911166 0x2122033c03103b5 0xe5c11a40f198f2)) (q (w 0x18e437585530dd2 0x41e00d88a501fe 0x148422d84131091 0x1ec44b28067115a) (w 0x48e08388a70c76 0x3c342488c231e31 0x155c6d984c907b2 0x19c44f88ad08b6))) (q (q (w 0x1ec44b287bb0df6 0x229c31d87b91386 0x229c83b8123020e 0xfbc4244123820e) (w 0x227c45688e7116a 0x229c31d811f07e2 0x6cc1588867020e 0x14a0cac123100e)) (q (w 0x2e940ca8c1b0aaa 0x3fc01d88290b82 0x47c15883f1084a 0x48c403834f0366) (w 0x229c31d87b11312 0x219c2438067020e 0x10dc4fc403b88d6 0x36cc09f8c7904de))))) (q (q (q (q (w 0x351c1258eed06e2 0x22b442485250666 0x1b443a78067113e 0x270c3d989670f76) (w 0x41c453863b0f72 0x1c44690403b8076 0x1eec3a783711e5e 0x395407e863b115a)) (q (w 0x1374199883b167a 0x21246888107114e 0x13746ff86670c12 0x14e1998107114e) (w 0x1c946ca85a31151 0x11746318dc11156 0x3bf2033c03b114a 0x1cb40338519027e))) (q (q (w 0xddc137824b01e2 0x1ee43a789c31b16 0x3444510863b0f76 0x18bc19980531052) (w 0x229c44f88ad116a 0x14e01d88a5020e 0x13241288c750d21 0x27747cb8ded09b2)) (q (w 0x1d3c324833317ce 0x270c3d889890f76 0xd82033c63b0f72 0x22b403340f18a56) (w 0x14c08388a7113e 0x22d436385f280a7 0x227c4568849104a 0x229c029803b114a)))) (q (q (q (w 0x10546614053820e 0x1ee43a789c304b2 0x192c31d8d010f76 0x20a425d84dd0cce) (w 0x41c453889f00a6 0x2122029c9bb0cc2 0x48e44f88ad104a 0xedc3c2854709e9)) (q (w 0x22cc62088670bfa 0xec452845d00a6 0x227c45688248077 0xec45a8107114e) (w 0x3344414403b9092 0x22c2029c7250b6e 0x22a2083c03b16e2 0x22d402985a11b2a))) (q (q (w 0x22ac00d88a7020e 0xec458845d008e 0x1ec5f040539092 0x22a412f8e23072e) (w 0x22d42ef85a119e6 0x22ac00d8107114e 0x22c40298849008e 0x6c45340538076)) (q (w 0xec45880530106 0x20e2f8884880a7 0x1b4439787d1160d 0x9042b441078c92) (w 0x22c4355818d027f 0x1aa445a418d8076 0x113425d85690be2 0x22cc02388ab108e)))))) (q (q (q (q (q (w 0x1aa41f3813e832b 0x97c60488b50c4a 0x11c0c688b3032a 0xec4588053114a) (w 0x16f4172418d9092 0x13f427f88b30976 0x22c42a78849031a 0x63602988a50076)) (q (w 0x212403289c51c3d 0x3d7c2628053114a 0x2c35288670c4a 0xec458818d114e) (w 0x18341498bb880cb 0x1ca433783350652 0x1d143c8855b086e 0xcc453d8230832b))) (q (q (w 0x2534074872901e6 0x4cc304860706aa 0x26243868b7d0d0a 0x136c265819512ca) (w 0x227c45685df0096 0x14c45280471156 0x4204025c03b1162 0x14c01d88b115e6)) (q (w 0x19445a818d114e 0x196312846880a7 0xec458804709d1 0x145c343847c81d3) (w 0x18ac32c80e9072e 0x2c02988290a16 0xec458818d114e 0xaf40258d2280a7)))) (q (q (q (w 0x18ac6da8517114e 0x201c1cb80530a32 0x22c46d688b500fe 0x11c45586630076) (w 0x22c2025c03b1162 0x82a074c03b0286 0x229c074855f0ac2 0xec458804b0016)) (q (w 0x11c83c404b80a6 0xee01d80539162 0xee01d804b1151 0x704424825f1559) (w 0x20c19987fc8097 0x24ca074c5a71162 0x36d445385df17c6 0x22cc2d388b10c52))) (q (q (w 0x228c0748031114a 0x17447a240e98076 0xc7c4cc85490a8e 0x169c458800b00ca) (w 0x3a445a803b10ce 0x1e844168f448287 0x150c317854b0ad2 0x65615188b0831b)) (q (w 0x6520c6c58f0319 0x22d42c7818d0d52 0x6360a188a701d2 0x63445280030e69) (w 0x3a445a8143114e 0x22c2074c03b1146 0x228c26a804719fa 0x11b468841438076))))) (q (q (q (q (w 0xc0a188a6831b 0x11c45888a50062 0x29520cac03b1146 0x3d1412384630316) (w 0x31ac6c2868f0ba6 0x15d456680470d62 0xa144338345169a 0x22ac0ca8bbd1b1e)) (q (w 0x229c5b9882901d2 0x16520c5c03b1146 0x119c1e587670726 0x219c5c4824104f2) (w 0x6861da86330aea 0x10a401c8323089d 0xe6c66e83d1141e 0x12e41df84668363))) (q (q (w 0x15d45c681b10ece 0x6841da8d8f0c66 0x22cc4fb818a8363 0x229c02388b10286) (w 0x3a445581950342 0x14ac56a88b481d3 0x118c250884905ce 0x2ef431985750a32)) (q (w 0x6c40d088a7076a 0x2d54453414381d2 0x6560a182a28317 0x6c6314830f0935) (w 0x18a431e86ab0315 0xe6c3ca82ce8317 0x1e520edc5850b0e 0x111c1ea82cf0072)))) (q (q (q (w 0x76c6fe83930b12 0x57402589d683b7 0x1ac3a786fb100e 0x3ae41ea87d102da) (w 0x37f42c08665088e 0xec45183250b8a 0x12e09988b30c92 0xc5c1ea84c30481)) (q (w 0x1e5413183510072 0xe1a0aec58d059e 0xe4c1cd8f4501b2 0x126c6e0804b02ba) (w 0x76c30b861d0fde 0x3a428c818b0d5e 0x18a431e8a050cfa 0x126a025c1951162))) (q (q (w 0x366314861d0872 0x15c041c3330105 0x146430e81b101b2 0x18f40a188ab01d2) (w 0x12c0ca88b10c52 0x6c404185168097 0x50c45580e90a32 0x65445886290c7a)) (q (w 0x33429588a680af 0x2fc69583931092 0xe45d140bf8a32 0x3a3a066c39b0ea2) (w 0x3342c487850072 0x2fc1c2839b0b0a 0x12c02b846508c6 0xe6074851910ce)))))))) (q (q (q (q (q (q (q (w 0x219c032800b05c9 0x22c445a80e90a32 0x229a01cc039032a 0x2294074800320ee) (w 0x12e01d88a30072 0x22c40058dbd114d 0xec01c831f0096 0x12c7c488b48097)) (q (w 0xe60748039114a 0xc32025c98d0061 0x2d5400c4057835a 0x22ac2ef8039098a) (w 0x2f8c09188b1008e 0x187456685108033 0xc7c0a889450b7e 0x2fe01d80390a26))) (q (q (w 0x11da066c6571a21 0x1ecc25486fb136e 0x201c4eb863b0f76 0x2dcc28c8415017e) (w 0x6445a84c5115a 0xec2a780391146 0x13144fb855d1052 0x131467f40bf8072)) (q (w 0x94c40340d98072 0x12a421f871f0fce 0x155c20a8867115a 0x1ecc4db87bb0df6) (w 0x13144fb855d0c76 0x228c05f80d90072 0x544c140bf8076 0x270c45c40bf817e)))) (q (q (q (w 0x2fc452863b0f72 0x2a05fc039098a 0x22d405f88b11b5a 0x38c23c400b8032) (w 0x2f9c199895708e2 0x1f644db89670efe 0xe42628b7d0fae 0x192402388ab08a6)) (q (w 0x229c00188b105ca 0xec45180310016 0x26dc4b380088033 0x145a004c03108a6) (w 0x18ac59f880701f6 0x321c1ae8e691bd6 0x227c00487d712e2 0x114c01c84c50af2))) (q (q (w 0x22ac2ef80310c92 0x64299852d008e 0x228c00188b105ca 0x2600588a70076) (w 0x2445281a10545 0x22c200cc00b114e 0x1d6205fc01905f6 0xec45188290976)) (q (w 0x7424e40d98cc2 0x11c4459813308a2 0x219c4eb80d902c2 0x1eec37d8039098a) (w 0x18ec3d98967136e 0x229401d88a3100e 0x3a600588a70012 0x19ec1e485950ecd))))) (q (q (q (q (w 0x229c01c88670a06 0xac400488a50016 0x2814458863701d2 0x2fe00488a5017e) (w 0x1404278849f1e89 0x3640b088b30266 0x1bec01c84c513ae 0x1ecc4b389b70f76)) (q (w 0xec45188070c76 0x2c4538009114a 0x141411988b281b3 0xe4262803b1146) (w 0x2fc403800b114e 0xb9404188b28073 0xe406c88b117d2 0x22940d088ab017e))) (q (q (w 0x2e00588a70012 0x2c00487071149 0x2400c88b08013 0x22a42a980528013) (w 0x40c15a40098012 0x181c2f5826a8017 0x2c4c51f84750c16 0x1a9c2a6813e8033)) (q (w 0x13c411140398a86 0x14e22582208077 0x20e2d485b11855 0x28b205fc53d0fc9) (w 0x2ffa06cc2b3002a 0x40da074cc571316 0x19f451682b312de 0x50e3b880088247)))) (q (q (q (w 0x204a0aec64b1105 0x369c407865f031a 0x15d410881ef0476 0x28b406c82b3206e) (w 0x20140918821146e 0x5b624a86508247 0x1648280051229 0x25f20c5c3b507f5)) (q (w 0x2e54401419581f6 0x4c6098863a8343 0x214a00cc1010031 0x6c63dd874f1cb2) (w 0x220edc3310bad 0xa2c05a41e1845e 0x1a6034837f0b3e 0xb5a05ac1f30011))) (q (q (w 0xe020f9c10b0136 0x14ac67e420b90f6 0x88e085882a8443 0x1272117c1510e7d) (w 0x53c47542339406 0x206447b414b8296 0x8ee000892a829f 0x2211fc6d51201)) (q (w 0xac418a407d80fa 0x94e32484b684a3 0x96619e84dd0cd1 0x82a115c22b0011) (w 0x2472105c48710fa 0x13d43c2425f943a 0x9ae1db845d1b9a 0xdc4127826f0e71)))))) (q (q (q (q (q (w 0x1eec026874f0da2 0x18ec6338e6b1bda 0x215a127c0f30662 0x169c2d68859002a) (w 0x11c2d488588513 0xa465ca80088517 0xa26144885f0516 0xa2e2a385490835)) (q (w 0x3b7c4fc8b651a15 0xc46cc4295865e 0x80601882008547 0x14fa154c54307e5) (w 0x2dec01842b58d52 0xb3635a87ec857b 0x2b3a128c2f904a1 0x18bc2a542cf8c2a))) (q (q (w 0xb664de803085a3 0x11520bec30102f9 0x18ac08b42e58022 0x35606b80d4822f) (w 0x183a06bcc25145d 0xccc3f842e7984a 0x15602a803085e7 0x3e5a132c4c904c9)) (q (w 0x10fc1e2430d8c92 0xc5e15c866a861f 0x6207cc0f90719 0x295c4734019867a) (w 0xc261848008863f 0xa9400443238c8a 0x7b60f68008854b 0x220f5c1eb0011)))) (q (q (q (w 0x23400442ff85fe 0x2460488008811b 0x22049c0930011 0x1e40044087810e) (w 0x206040800880f3 0x220f8c1f10011 0xbdc00442fd85fa 0x826104800885ef)) (q (w 0x22106c20d0011 0x84400442138426 0x7be0f780088423 0x220fac1f50011) (w 0x83c004408b8116 0x89e1138008841f 0x22112c2250011 0x8a4004422d845a))) (q (q (w 0x7fe10d81fe8013 0xa9a0fec21b03f9 0xccc0d7421b8436 0x8a62da841e835f) (w 0x7f2153c2410795 0xca62c2858904ce 0xf4219ac2110b35 0x18c402143518126)) (q (w 0x18ec3048a5a86bb 0x18d419a4361989a 0x18ec3da8066866b 0x8441dc8dbe80cf) (w 0xdae5868c0f0b66 0xbf40438c71003d 0xdfe305903e86f7 0x2bf4230868d0155))))) (q (q (q (q (w 0x7bc55b801f07be 0x15146d3839703ea 0x36fc2ba8bbd0b32 0x225c58685b30c6a) (w 0xe06049822c8157 0xe1e17e80930455 0x8aa055c0ab181d 0xc1c0b782e303da)) (q (w 0xbf476142e38116 0x9c80e438d8c6e 0x18ec1278c670f76 0x2aa127c0f30662) (w 0x1c12055c21106d6 0xa401182c10c16 0x224c5694023804e 0x37fa013c3e307b6))) (q (q (w 0x83c405402989aa 0x5e46ee83b70583 0xdae17e809302a2 0xe3a1cfc4370b75) (w 0x8b21d0c5c90b8e 0xe6c7d343a38422 0x150405f43a783ea 0x285c64e87dc817f)) (q (w 0x217a1d5c45d0a16 0x18c4146894917ba 0x83c02e82ed044a 0x32402c80c4875f) (w 0x5ec0a6801e80b3 0x3fc40740c59d8a 0x3fc16643bf903e 0x3921e2c4870082)))) (q (q (q (w 0xbac17883550c3e 0x18d41088c810266 0x7a2072c98912ca 0x2340bd402f805e) (w 0x5dc71c85ec8793 0x2e840bdc15102f6 0x119c66e801e879f 0x363c2ba85c30852)) (q (w 0xb1a1edc3b50c66 0x2472163c0e7055e 0x1e5c3d143df9a1e 0x298c3c243e38d26) (w 0x1e8c6a785770572 0xe4460b8d2f0936 0x327431b887f0732 0x31446be43e788ba))) (q (q (w 0x29e41a9891c87e3 0x13dc0c443f3824a 0x6263f083f11a1e 0xfd60a68149003d) (w 0xed41dd8d0f04bd 0x16cc2d380931232 0x61e0c382ba84bf 0x38c07d8e7d11ed)) (q (w 0x22c040801e8577 0x118408b801e87f7 0x84c51841178c42 0x7c41a744078772) (w 0x5dc04681c8881b 0x1884119417782f2 0xb6c169811b02d2 0x7d43b742238446))))))) (q (q (q (q (q (q (w 0xed423742338aea 0x11f428a83cc85a7 0x343c48e8dcd0722 0x29d2209c7e108ba) (w 0x26c64583b50aee 0x280c39d857f0d6e 0x14ec20983b70dce 0x1f8422e862f10fe)) (q (w 0xe441e383de8827 0x16c6a743c78fc2 0x1c6a1efc3e3076e 0xf1c1ef44159ade) (w 0x1a221e3c62f0826 0xe5c321805f0c22 0xf7e1f383e280bf 0x544141821114a5))) (q (q (w 0x21f41ed43e385fa 0x104e76580c487cf 0x107e08d81f105b5 0x117464e857f07bd) (w 0xca630e832887bf 0x8b21bdc21106f5 0x109617582f10d92 0xadc1758209048d)) (q (w 0x41a15bc8e7146e 0x36c3d841078bbe 0x10a605a86dc81b7 0x1afc49080db0c75) (w 0x37ac48f80db890e 0x20d468986268897 0x38c08f81fb11ee 0x2dd2227cdeb123e)))) (q (q (q (w 0x8442cc432d865a 0x37ac2d9891e88ab 0x11861088dbe88bf 0x24841b085ff1dd9) (w 0x37ac48f84870d7e 0xa3417e81e086c3 0x77415087f3011a 0x2232231c45f06c2)) (q (w 0xadc32386070266 0x9263188249160a 0x1e8c42a80211b49 0x119e48d814d0292) (w 0x84434e8d550d35 0x283417582390c36 0xbf41248467056e 0x118c1b783550c62))) (q (q (w 0x259c4b2845f06c2 0x1eec3d987b10e9e 0x112c491887f0c76 0x247c35f86b31242) (w 0x1b72124cdeb090e 0x92422780b50366 0x37ac48f85b3122e 0x9266f5891f0b5a)) (q (w 0x2041b0c4250455 0x33ac113436f841e 0xd6c779442585da 0xab4652878d09be) (w 0x3ec25e85350a5e 0xccc09d86e3032a 0xe5c194847c832b 0xe400e8e628653))))) (q (q (q (q (w 0x7bc2c3444b8022 0x99c0f0444f8ba6 0x7ac1b6426184c2 0x524085831888bf) (w 0x83c03c82248293 0x83c0aa821880f3 0xd2422f415585ee 0x924483434985ee)) (q (w 0x6160c283d888bf 0x1a9c3b58feb0551 0x48421444638caa 0x7a233c15505ee) (w 0xe4c1cd87850dca 0x298431781ef0b1a 0xdbc15b85bf04c2 0x18bc00882fd02a2))) (q (q (w 0x10dc68544698126 0xa540c2837688db 0x1ca4651835b06ae 0x1eec3a784a908da) (w 0x147c3d989b703a6 0x1c9a14ac7b91386 0x4e46a58c9f190a 0x11de07c846f9862)) (q (w 0x134c01987571f3d 0x18ea238c47108e6 0x11da239cb23052a 0x3ec65386d303a6) (w 0x1d3c37d89b703a7 0x319c73587bb0f66 0x11ca23bc0fb0c76 0x11da239c487069a)))) (q (q (q (w 0x215431d87bb0da2 0x121c1a684731026 0x4541d3446988d2 0x27641e0801f170a) (w 0x24c2258a61161a 0x7a21d3c46904f6 0x95c2be838f0e26 0x1efc1658abd09be)) (q (w 0x1ecc1998b1b05e6 0x7a607d87bb0da2 0x21a41cd81bb1619 0x339c74c89ff003e) (w 0x3ec53085430022 0x8dc23483a70566 0x243414a88528377 0xb340c68936852b))) (q (q (w 0xe3e53085a71232 0x117c49081e91025 0x6ec1c743a78d7e 0x31654680c4871f) (w 0x112e0df809305fa 0x19fa0f4c1e90c75 0x8dc0dd838f0b4e 0x1b3c10484568377)) (q (w 0x239c0b7843905da 0x18bc15882f70692 0xf4c279834a871f 0x113404888470382) (w 0x17bc1f5434b8022 0x442a1877713fe 0x18bc17b82ed0412 0x33ac0f043eb8562)))))) (q (q (q (q (q (w 0xbdc008814307d6 0x3a6400f81f10116 0xd021f5c54302aa 0x2d40a184250412) (w 0x3b5a1a0c2f70562 0x6940f08223051a 0x4431780930366 0x6960dd8a61016a)) (q (w 0x15a0d9c46714c1 0x135c1c78b0d180a 0xacc0d98b850dda 0x4448c8931034a) (w 0x15e0dd867d0b4e 0x26dc4b38b470ac5 0xfac53041a589aa 0x1ad202bc0570376))) (q (q (w 0x18c41a041b38b4e 0x1002111ca610022 0x18ec09887b30712 0x88c5c284e30672) (w 0x298405a81b30a8a 0x15e11b80570376 0x4c61748ceb0449 0x204a0ddc0310529)) (q (w 0xdec1b0422388be 0x7dc108815105fa 0x18840b642958aea 0x15d4227816f02c6) (w 0x58e1088dbf1e6e 0x5b60a882fd1ab1 0x343c1dd8a1d0835 0xbd21a0c3b50126)))) (q (q (q (w 0x11c217ac62d060e 0x39b417a437ba042 0x2ef430f8a2d01f6 0xd041da8211066a) (w 0x6340dd42f580ae 0x6ee17a863b074e 0x8b412d816f0831 0x84404982fd070e)) (q (w 0x96c0dd8a2c84b7 0x2ca21c7c01100ae 0x6ec8188b390062 0xe120ddc2f5071e) (w 0x2eec13c846500c6 0x62e5c483b50316 0x9e6008825b00ad 0xec56682a91ebd))) (q (q (w 0x7a42a2403b8d4e 0x18b42ba8d850076 0x4402b818b0006 0x62c13c88111652) (w 0x6ec001801100ae 0x37dc171801e8077 0xbdc1088c7102aa 0x6ee01d80570562)) (q (w 0x8ac16d808102ad 0x37dc51b81eb084a 0xbdc108825b05e2 0x15c008862d0562) (w 0x62a01dc1bb0076 0x2ef460841bb8022 0x7a601d80570422 0x32ec19685c7005d))))) (q (q (q (q (w 0xa4c38a872d1e1e 0x1d3c6f681cf0496 0x1ecc4b387bb0da2 0xccc31d87b91386) (w 0x96e108859c805f 0xf1447a81631821 0x9e402b858f0022 0x182c62641638076)) (q (w 0x13c004848f03ba 0xddc0358c9f051a 0x3d946c48c2301ce 0x259437d88cf0276) (w 0x1d3c1998a8b0f62 0x844428863b0f76 0x23d40b1890300ae 0xec13c880f03d2))) (q (q (w 0x15c00a8c1082c7 0xee2d981630076 0x58e14e87ab0605 0x106c2a382cf0069) (w 0x7a62ba8acc806b 0x9e6060827f0435 0x337213fc0711621 0x153401c8241003a)) (q (w 0x150c74c8ce7003e 0x9de1c48276803b 0xaa62ba84450dfd 0xcda167c32f1bd9) (w 0x9ac24b42e382a2 0x11743178dcd0516 0x1aec240426b8022 0x18bc4b68ce30266)))) (q (q (q (w 0x1f84168841b0722 0xcb60718e6a85eb 0x280c00f80810799 0x11f43cb87c10a2a) (w 0xe44008845d0d26 0x3b4c50143378836 0x54404988af093a 0x2e121c7c45d05fa)) (q (w 0x298416f8e230f82 0xe3c15983a7961a 0xb4419b862f0022 0x9ac3f086390d66) (w 0x6c168c6f50076 0x7d40f043378076 0x2e740af43eb8116 0xec631833682bf))) (q (q (w 0x280c5158784866f 0x443f083f10312 0xcde2d983368313 0x34208ec11d003d) (w 0x59c0b280e70272 0x5962308a2c81a3 0x150c1688341076a 0x1c6a168c5b3066e)) (q (w 0x22c1ff847f07ba 0x31fc1e883cb00c6 0x441c8845d076a 0xec6e683a700c7) (w 0xcdc2a485470836 0xb462d982d102b2 0x1454501840b003d 0x36dc23e8797024a))))))))) (q (q (q (q (q (q (q (q (w 0xb443498dcd0722 0x150c01d845d0c5e 0xcdc2a485470836 0x97c03142d18022) (w 0x15242a3841b0dea 0xec19b854305a2 0xfcc1e340638b66 0x150c2a482d100c6)) (q (w 0x1632031c03b066e 0xbf440e425f83ea 0xab426842d185fe 0xcde0238858855b) (w 0x1a2a1d3c1511001 0x1bec36889b703a6 0x33243ce87930e9e 0x59a1e3c0fb0ab6))) (q (q (w 0x28844db87b701f2 0x2c5c3a387491a96 0x1ca45a181851946 0xb221e5c0fb055a) (w 0x28840f3819f03c6 0x1e343a381391a96 0x6144fc8edf06ee 0x10dc5b287291686)) (q (w 0x3b7c3c6413981f6 0x14a40da8895030a 0x6120cfc139078e 0x10cc4d78bcf086e) (w 0x20720dac2ad0bae 0xf1a0f3c29106d6 0xb2621b885f0a52 0x329a019c0331589)))) (q (q (q (w 0x19e21e3c74f0da2 0x79401943dd8c36 0xce5108abd0596 0x22544fc8edf0eca) (w 0xfc615684d3098e 0x24ec0f380fb0592 0xd5c0cf42c991d2 0x217c07d84d3098e)) (q (w 0x23a449d82c903ce 0x217c09a8b66833f 0x23a41bf8f9f0e1e 0xc1c7b9413581f6) (w 0x24d41da8211066a 0x3e402681350b42 0x28844db87b702ce 0x2c5c3a387490266))) (q (q (w 0x1e2c0f380fb06ea 0x181209ac19f0526 0x178c3d28345148a 0xfc40c2874b04da) (w 0xab429385510396 0x134c26384c5036a 0x79c07d8c370022 0x153c09a89490d62)) (q (w 0x4d614888e91276 0x4d609a83ab1201 0x28120cfcd7b1271 0xa4409a41b585fe) (w 0x79e04f8948826b 0x24d411dc5a10475 0x43425a801e84db 0x1c6c63f42c988ba))))) (q (q (q (q (w 0x35bc23f826d0592 0x20fc26b890108ba 0x4d61488135098a 0x35620d857701a9) (w 0x4a46d88dcd1c46 0x353a164c45d0e36 0x25243178189171e 0x20fc6be885f0e02)) (q (w 0x13740c4c3331202 0x4d4262894709aa 0xe4414586ae826b 0x4d2183c6290c7a) (w 0x44424241358522 0x336c22e8cd91086 0x35bc71183910516 0x11746928d5d1416))) (q (q (w 0x2d0a088c011008e 0x39c23680d104fe 0xa2c1c9874301ee 0x288446788fd0a32) (w 0x1d243db874712ce 0x23e458c874d1386 0x135466c89050b4a 0x137426c84c90222)) (q (w 0x112068c333098a 0x2d0c6a58b1100e2 0xe6c3a180e708da 0x339c74c801f0042) (w 0x28844b389c301a2 0x23e458c87470e9a 0x233c47e83330b4a 0x137426c84c90222)))) (q (q (q (w 0x1ef442884d5098a 0x135426e81890222 0x205a010c4c5026a 0x20da022c8390232) (w 0x2082038c8150232 0x297440040d1852e 0xe7414580d119b2 0x282c02285a500e2)) (q (w 0x440238d251aba 0x13740c48021047e 0x8609a84c509aa 0x20fc01083ab128d) (w 0x42d2892a808b 0x282c20a8c7e80e3 0x3460c8845d02b2 0x11406880711269))) (q (q (w 0xd2022c135098a 0x15d40f48bbd17d6 0x1ac401ac3b50c66 0x363c5de8285169a) (w 0x135c41f854f1856 0x251c0228901126a 0x4426281350042 0xf6a022c1350b52)) (q (w 0x21f42d7892b006a 0x251c09a8935006b 0x116022881d0042 0x4d2038c1bd14f9) (w 0x11602280d18b52 0x1943528feb0515 0xf3a032c0110caa 0x388c66741118602)))))) (q (q (q (q (q (w 0x1940414189808e 0x19602389370d4a 0x33cc1978327204d 0x24e442c8701188a) (w 0xa7446f893100ca 0x134c26384c50312 0x1ef402384d71072 0x8409a84c50312)) (q (w 0x442010c0d1008a 0xd5c09c404582a2 0x19621b83cb06b6 0x11745058d6f0591) (w 0x2462041c629008e 0x11c2d480bb8176 0x215a068c021036a 0x44628c8333118e))) (q (q (w 0x4442c988c710b1 0x38f40cf85190666 0xc1c2a0853d0a86 0x34946ae8a0b01c6) (w 0x44600880dd008e 0x4d619985f110a1 0x1aa415a8543027d 0x23dc09a89050273)) (q (w 0x37408881358f7a 0x44601084c501a2 0xa4409fc04720c1 0x34220cfc0210313) (w 0x231a0f4c80106be 0x16a440b885901f6 0x8fe19980470a32 0x28844b3839b0e85)))) (q (q (q (w 0x3a646738747003e 0x7a407d829d06ee 0x8a20f4c23f0666 0xab43a285cb1312) (w 0xa741af8aad015e 0x237c40b885901f6 0x7a6324804703d2 0x333c19985af0bf1)) (q (w 0x24e20f4c04703d2 0x11c0f485a91b7a 0x34406e84df099a 0x3460cf81110042) (w 0x67c06881bf0089 0x2fa447b4045836a 0x352041c0dd0106 0x4a46d88e230722))) (q (q (w 0x35745058d6f0e36 0x346314804708ba 0x20e06881350105 0x6243148db501b9) (w 0xccc2f8882281a3 0x210c27180471072 0x62409c80d109c6 0x842628083098a)) (q (w 0x2402022cdeb008a 0x11448f80838036 0xf6c61540d18042 0x16a449a83b5171a) (w 0x2206ac0450cfa 0x7c14081f51766 0x18dc2ba81f71f42 0x70470540098422))))) (q (q (q (q (w 0xa3415088850ff2 0x14f405f8bcf0482 0xfe430241118a32 0x14e43d284eb07da) (w 0x2ab45e7874b094a 0x44442387f90542 0x23a449d891f098a 0x100a094c35f0322)) (q (w 0x31bc05f820d068a 0x2e241e18a31054e 0x17742ef8935076a 0x247c330885f0252) (w 0x4406a80450042 0x17941e189348253 0x2ff416585dd04ae 0x1d143a389891442))) (q (q (w 0x2bc72c82ad0a32 0x23a442f80f506be 0xccc33e881d01f6 0x251c06884df099a) (w 0x2e0a094c0450252 0x3a643fc80a700ea 0xbcc3db85c5108e 0xccc58c87470e92)) (q (w 0x150c07d8039128e 0x4a401c894880eb 0x1142628021123e 0x17141cd825e814f) (w 0x7c2d081f91256 0x339c49a8e990ff2 0x29c4a3818b108e 0x4a44a4854300ea)))) (q (q (q (w 0x131440e80d101f6 0x440228021123e 0x32a4071807080eb 0x252442f835f0a32) (w 0x150c05f89c10296 0xa7403a8021123e 0x86c02c4071808a 0x63c6ee823d0486)) (q (w 0xc940d481ab01a6 0x131403a81bf00e2 0x2fc051853d1f76 0x1660228021123e) (w 0x3044fd80611dc5 0x3eec0518059011a 0x2fc29e8541037e 0x11403a8021123e))) (q (q (w 0xc4c49e815a80b3 0x1865108ca90586 0x174413a8619196d 0x16bc0a2892b0196) (w 0x18419287d30d8a 0x193c25581b700a2 0x19846e884eb1202 0x644474893b090e)) (q (w 0x2fc4e083e902b2 0x1c2c2f085e30e8e 0xa845e785df126a 0x36e43a2898916c6) (w 0x217c1af80590ff2 0x150c4a4851900ea 0x1860228021123e 0x251c32485f51605))))))) (q (q (q (q (q (q (w 0xd7c28c8bcf00c2 0x247c42f85431292 0x1643fc82a10042 0xb440bd4059808a) (w 0x270402c806182b2 0x247c03a81bf017e 0x335202cc0450042 0x1642d4893502a2)) (q (w 0x18202cc04500ea 0x56416881511742 0x247c03a81bf00b2 0x3d202cc021008a) (w 0x3cc19885190a86 0x20a030c83f103a 0x3d82038c94709c6 0x11fa03ac0110c5e))) (q (q (w 0x240422e8017082a 0x252403a894709c6 0x18441f80d5002f 0x1314010891f00b2) (w 0x244954075808a 0x25c44fc893503ca 0x37e436986091f1e 0x3a643c7890109c2)) (q (w 0x129429c89891442 0x396446387450e8e 0x23a449d885f06be 0x20fc40e80f30662) (w 0x8448f805900c2 0x674022867d00ea 0x8448f805900c2 0x5c022867d098a)))) (q (q (q (w 0x8448f84c500c2 0x260228059107e 0x76a00bc1c30791 0x1d642f835f0a32) (w 0x38c08081d11201 0x124c25a826c8107 0x5b2053c90108ba 0x1cac49a81df0422)) (q (w 0x1ca47c789710596 0x182429c89891442 0x175c15687450e8e 0x217c1af8e2715f2) (w 0x2fe19888e91276 0x1d405384cf09c2 0x2402c883f0106 0x20e0108045123e))) (q (q (w 0x14434284210209 0x1d1438589890372 0x389c07580fd0326 0x146442f835f0bae) (w 0x240ac83311276 0x20fc041894709ca 0x2471f804500b2 0x20c4a384e31202)) (q (w 0x260228059107e 0x244a4803900e1 0x11448f8059107e 0x41a2004c4c50042) (w 0x401c40740218f4a 0x251c0d68d76808b 0x217c668894904d6 0x24ec00480011256))))) (q (q (q (q (w 0x1ce2028c81d01e6 0x13401187790da2 0x59c38f82990526 0x1bcc21b837702c2) (w 0x195c254855d0e8e 0x3cc0288901152a 0x23a449d80090662 0xbd44a44023903a)) (q (w 0x155c16985190396 0x1d3c37d89c3110a 0x1f443e7843d087e 0xccc2e38dff15de) (w 0x44a386b31256 0x23a449d80090756 0x396a028c011123e 0x147c032405986be))) (q (q (w 0x59a032c4a90aba 0x1b444db868b03a6 0x1e743c9874f0df6 0x240407d885f00ca) (w 0x24011883f00a2 0x247c40e88e91276 0x14669f83708047 0x1c601180011851)) (q (w 0x1d3c37d86d102c5 0x217c041c0650f3a 0x24038890101f6 0x247c40e88e91276) (w 0x69c20d40238046 0x19742ed4071893e 0x91a053c3eb0b1a 0x4422b40c18022)))) (q (q (q (w 0x3460088ad88197 0xe12069c0110f85 0x442e040d58022 0x3d6008878481d7) (w 0x1a8a07ec0110d3d 0x443a041058022 0x4d6008877c8253 0x27fa09cc0111469)) (q (w 0x445c041458022 0x56e0088cea8297 0xe0a0b1c0111a5d 0x44501416d8022) (w 0x62e008846282f7 0x17a098c0110261 0x44169405f8022 0x64e0088424831f))) (q (q (w 0x720cec011056d 0x441c7401d8022 0x121c317818a8023 0x163422680ac8317) (w 0xe6c0fa804907aa 0x187464d40498116 0x2e3c0388061159a 0x4b402480230c6e)) (q (w 0x27e2024c0230036 0x3e3c0f284750716 0x182c4c48a21136e 0x1d1c29885390c12) (w 0x231c1568df90e8a 0x217c07d835f1cb2 0x2074474893b0012 0xcc4011801b1202)))))) (q (q (q (q (q (w 0x126024892b107e 0x7b404882e90449 0x71424f801f054a 0x339c74c816f0fd6) (w 0x30cc0dd857110d2 0x1244a485430d4e 0xfdc10340498046 0x6640cd8311005a)) (q (w 0xa4c3a386ef06e2 0x6437b8b130542 0xcc449d8875104e 0x20fc0248019928e) (w 0x6c48080fb0012 0x82016c81d0046 0xf542c6874b086a 0x22c1cd81f506ea))) (q (q (w 0x3a643fc801f0542 0x177c088884719ce 0x5142e18d8f126a 0xe44a4885f06be) (w 0x86011802d0a0a 0x168449a83b50e39 0x1266738e99003e 0x17742ef825b1269)) (q (w 0x8449580490222 0xe44a4885f06be 0x8601680230a0a 0x15cc35685430695) (w 0x1d1c54587f90382 0x844a383330d96 0x6c48080fb0012 0x86016881d0046)))) (q (q (q (w 0x5fc66283db17e9 0x2c643a387030332 0xcc409680210cfa 0x6c48080fb107e) (w 0xb6004881d0046 0x64016801d1291 0x6c48080fb107e 0x76004881d0046)) (q (w 0x207400e83051255 0x2fd200ec83f0042 0x62c0a285c31b1e 0x76010801d0046) (w 0x240407d80090f59 0x8440e80230036 0x8c00e8c2a8047 0x2a1c6ff401d8042))) (q (q (w 0x9840f7858c8043 0x9e2a480268047 0x2dc05284490185 0x72415280270fca) (w 0x25240ce85bf0472 0x440bc812f013e 0x18dc04982fd0346 0x7441f891f02a2)) (q (w 0x79a013c9350b52 0x9da016c01d0682 0x4042ac8475086a 0x335422889010a32) (w 0xa0c4db89c318fe 0x2c643a3874d02a2 0x247c1988027005a 0x9e41f801d0012))))) (q (q (q (q (w 0x28842e882150b15 0xddc53787471256 0x1d44a282e50c3a 0x9cc20d829d0662) (w 0x18dc00e8151034e 0x6400d89010202 0x2400d89010202 0xd7c2988bd08033)) (q (w 0x1fe415080bf10be 0x7403a901100a6 0x25c2016c3e90662 0x19243e28989186e) (w 0xb44a382530073 0x52c1ea402d8202 0x7c1ca844717b6 0x54403889db04f6))) (q (q (w 0x24d401689490c6e 0x1c424f801b1202 0xb631b801d02a2 0xf8c00c8e631291) (w 0x74013802d076a 0xdac00e4019907e 0x24d42d480198032 0x741f38c2a804f)) (q (w 0x62016c019004e 0x7600e8027006a 0x17141c98e111679 0x2c64512892b0e8e) (w 0x744a383330b5e 0xb41dd8d0f0fca 0x6401383b50012 0x7619986728033)))) (q (q (q (w 0x2382013c33305c1 0x13e406b80f5084e 0x31041cb8e230ade 0xa4400c402d88ba) (w 0x1263e081d4806b 0x1f042b6850f0469 0x14e71183971cfa 0x2162030c04720e5)) (q (w 0x205c47d80fb00b2 0x1abc01685a9008e 0x1842a786290c7a 0x16600c80350012) (w 0x1d3c37d83c70605 0x3ec43180650f3a 0x18f4357802d120a 0x153c243834d0c52))) (q (q (w 0x2ccc14e882111e2 0x6401a800900b2 0x11c3559060805b 0x37202cc6290c7a) (w 0xd40168059004e 0x352013c0090032 0x9c833402d88ca 0x9e01a8019008e)) (q (w 0x2e402cc0470d85 0x39f402980e30f92 0x18a431e86a50a9e 0x3ec041886080a7) (w 0x23ea032c8ed1206 0x14c0328b390b52 0x11c31e86a512b2 0x1f0441b40538c52)))))))) (q (q (q (q (q (q (w 0x2e407180f31416 0x23e203ac3330b5e 0x2102036c5af00da 0x1d449683050092) (w 0x1f8422e826b193a 0x36b403680648093 0x121c029834d0092 0x1a9439e80dc8093)) (q (w 0x18a431e8dbd0576 0x41fa024c57b0092 0xd40138049008e 0x646f580190012) (w 0x663a783fc8013 0x24da013c0fb10a1 0x2aaa01ac8fb1672 0x3bea024c3a90a66))) (q (q (w 0x114c29b8ebd1552 0x10413685e680a7 0x1960048911128e 0x3f3a01fc03f02e5) (w 0x2f7c780803303c6 0xb141658185055e 0x3ec19981070da6 0xce1ec872908a6)) (q (w 0x252419985bd10bd 0x19603280091222 0x1b605485d5081d 0x29fc3ce804f1fb1) (w 0x25943aa40758ab6 0xddc58187450c0e 0xf645a780750c06 0x20e19985d904ca)))) (q (q (q (w 0x1d43ce8c9f1fb1 0x217c041843708da 0x23a42ec80f701ce 0x24ac2e385af1276) (w 0xc3c59c89010002 0x2448889470666 0x207426c84b31fb6 0x244888041128e)) (q (w 0x24ac2e38499126a 0xccc59c89010002 0x244449a8041128e 0x58203ac81d0012) (w 0x242594083835e 0x8ec1b189008123 0x2074004891100ea 0x2444020826c80eb))) (q (q (w 0x15d422a409f8012 0x171c17987ae814b 0x4006892b01c6 0x2440e80651222) (w 0x27c4a38075123e 0xc40ca885e801b 0x24ec474800d1202 0x3640e80091222)) (q (w 0x19245f387870cc9 0x85c30f806880cb 0x43447583150772 0x18d47198139105e) (w 0x1d617e80e480d3 0x192414e8c9506e9 0x2a6086811c813f 0x142c08c86590271))))) (q (q (q (q (w 0x373c3588dd2815b 0x20fc19289010a16 0x33443808055128e 0x24ec474885f19b2) (w 0x153c00680091222 0x98c1ee40559292 0x83c03c82f104ce 0x4e40ce80a9054a)) (q (w 0x24c3188e33105e 0x11ec03d407985fa 0x284061407b8152 0x10bc2158105054a) (w 0x5e44178d3d085a 0x1e4390844300f6 0x1e632a82fd0126 0x104c03c80ad0391))) (q (q (w 0x12c203cc09305fa 0x2d940c0864b08b2 0x15641ad872d087a 0x270c7138c79073e) (w 0x1f443e287cf0e9e 0x1ee26e825910ea 0x38cc1bb84c50041 0x5e43fc882f0542)) (q (w 0x1ec41f8119037a 0x24488893b11d2 0xbf4209885f0122 0x251c2e383330126) (w 0x342a7805500f2 0x24ac2d780011256 0x1d4c1d040018002 0x259c5a48b670052)))) (q (q (q (w 0x1e4c07781030282 0x135466082d91a72 0x217c010c0310666 0x23a404880011202) (w 0x2a2000c0091222 0x8b2014c17906de 0x40f202ac3d3168a 0x13f403440798bd2)) (q (w 0x3a45ee8947126a 0x70c3fc82a110be 0x20bc18f40698826 0x1a9c7198621111e) (w 0x1ee3ea84fd10ca 0xa617e80930051 0x159c2408c0717f1 0x38cc1cc8fdd098a))) (q (q (w 0xa44178169039a 0x2524318807b128e 0x70c19887f900d2 0x24443ea84131256) (w 0x20fc04982fd0012 0x34000891f0896 0x37c36684748053 0x1fea034c3891c6e)) (q (w 0x2fe41aa82eb0422 0xa8403480231256 0x5c0bc87f9025e 0x138c0808453033a) (w 0x12c4a48031067a 0x20fc17e809310be 0x34000891f0896 0xa448080091222)))))) (q (q (q (w 0x7d46f780a6802f 0x8447fc40238736 0x168430289350bba 0xd541ad81810876) (w 0x23a41508bf90132 0x12ba034c5c71276 0xf340e189fb085e 0xe2403487f9089a)) (q (w 0x66423a809707ee 0x1c244e887a50336 0x37fc3e887cb0f9a 0x534011892b0b8e) (w 0xcf442f8017105e 0x114c018810109c6 0x20fc01489010bce 0x2448880930896))) (w 0x3417e8001123e 0x2f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136347495702581),(1,123703179010133),(2,1144053407936053374),(4,14429388853),(5,12545173134338767101957),(6,136349643374645),(8,1108003720128569384),(9,1117018615964434484),(10,15504023604),(11,136347495342120),(12,1950181792477347900),(13,15101255893),(14,671105070129389609),(15,9798992004),(16,29319919505400516137361439),(17,76170776257918477337141288),(19,954792260074151957),(22,118211661054084),(23,309521583738535051880781226024),(24,8322211925),(25,1416267478904515293914065579888879709154877465),(26,76170813092814747005788185),(28,14057535946701644169319),(29,17114497145),(30,66800826099900788803485832),(31,5111711965727404903791303578394677),(32,1139537709519003701),(33,139649050722388),(34,7822122132365992763416),(35,2040039),(36,4686022490507453284431),(37,572004987136368669),(40,6490633536406352867387053267148804),(41,38388006922701499764301849),(42,76775607981010078189813800),(43,1148544363044741160),(44,138555176222761),(46,104465953792135),(47,9298280535365206343732),(48,16711974953),(49,17114521721),(50,517250301749823222766139517874676651491356),(51,38388007003776739223027765),(54,69219120677191388044304541),(56,1108009217821343894),(57,123622995624126565484666905),(58,124830113960093084386254888),(60,140203236384934),(61,631425893744233053080287125624),(62,84121834545192),(63,15369674905),(64,9195020328),(65,20771337624602265345131650651827388436),(66,125350097354793),(67,84121834528808),(68,138546787024920),(69,9195003944),(70,84122371432488),(73,10268778536),(74,114859316620748507757060116),(77,12013690932),(79,572025878461530153),(82,1108016365720870952),(85,1135034108012863528),(87,572025879400980511),(90,125905154768936),(92,4612100382582011928596),(93,1139537160098857056),(96,12483674284),(98,828750302903738504),(101,139100905914420),(102,4464526443736700723220),(104,84122774077572),(105,1139534415078260870),(108,83571004309528),(109,1008876143640313943),(110,138555176222816),(112,6937277362911205783907758458003481),(114,124830114099704672834740264),(116,4686036000206823587871),(117,7859141735599918260276),(118,9297731038480131874841),(120,1720444883153936415),(124,102770058244427991996243973),(126,9445881505702410076332),(127,139102516093015),(133,84122639949876),(135,86321663205428),(137,117107988783156),(139,9187437931436732219524),(141,84122639835188),(143,117108257234996),(144,86321663098932),(145,860271100101074968),(146,117108525670452),(147,117107988668468),(148,9335183005970116821044),(149,954848893111279751),(152,57733181584610906826932264),(154,9445872497402972569652),(155,583945312973955005568754307003337012330514),(159,136904230830121),(161,125906698272808),(162,15101255887),(163,25994340227052891329839108),(164,1107986673671757876),(167,1008922871139590228),(170,118206560108584),(171,963853893275656326),(173,12819341489),(174,1711436583985127484),(175,517280375533267461500970534320334558085126),(177,127008023158981),(178,8523287558351036416024),(182,69219305198679716030251061),(183,17114325164),(187,67706635002884023475404840),(189,118210855846020),(190,1121513415740956817),(193,17047216301),(195,7748474770410060284051),(196,16711942240),(198,8449171802239359688757),(199,127008023158920),(201,74355911604319755567398952),(202,309517049565681167479139983385),(203,548888),(208,16711860310),(210,15385147560759206051860),(211,1108009218089869462),(216,1697974715786379324),(217,139103657705593),(218,16711868456),(231,123323420671528301392224322),(235,58491711198742370810111272035281084441),(236,139654620708927),(240,828759099466383400),(245,95118829191208),(248,90718635196456),(249,828752501658509364),(253,86321931657268),(254,774709854475821097),(255,1026915284114505769),(256,68177841971287),(257,1157563659411448032),(258,1040432680939077695),(260,11745419304),(261,8523364120095464931460),(263,11208286248),(264,15503515688),(265,127004801294376),(268,968375086095712308),(271,1540300897656692758),(272,572023679639846943),(273,123159664394264),(274,6789194543930004275240),(275,828759099600830504),(277,828753601908244520),(278,828759099600601128),(279,1108003717578432564),(280,1819630179841818677),(281,1040457422299242536),(282,13960249479),(283,126458065264724),(288,15101280465),(290,9408979024647776305248),(292,123155570753623),(293,114859760166774358537576493),(295,4464589483685653487641),(296,127003861770292),(300,14020088505352818434077),(304,1067454278367510568),(308,572024230267830320),(310,136354878627960),(312,1720444882952527919),(316,515036557656636758719470829609),(324,426014),(327,572025878663045151),(328,2039848),(330,9076838541687533019176),(333,4686035992507154948113),(337,68177841807427),(340,69823915412192856124866706),(341,1040449725718012039),(344,1466420),(345,126454038732824),(350,1531271707766267929),(351,7821991513130841833532),(352,7932991765586665070632),(355,1387137824704372755),(358,1139537163924963430),(359,66524010643501),(362,846777896961998900),(363,828760198978109492),(364,436900846740611092),(365,846777896022474804),(366,1139528917520195732),(367,4612231007312170688537),(369,1108003718585065524),(371,1031448024491663496),(377,1878069771338424340),(379,12415565864),(380,12416393268),(381,16711622708),(382,12416393256),(383,16711622696),(388,136901614051368),(389,75566055071188231870718099),(390,14094753694022233456687),(395,628937015609942896494368686227),(396,1107986673470439476),(398,1148541614467227795),(400,4612068857383009550348),(401,140754199715880),(404,8449599694783843311657),(406,81921736646678),(411,16710942750),(415,307041168527758110209454997532),(417,9076838540034977226887),(419,1031425481348718644),(420,139099831173160),(422,876630),(423,117108995465268),(424,108864805740584),(425,120410818715796),(428,125909182669013),(430,135800760025172),(432,9076626837866068115496),(434,1531277205459083284),(438,103366442385460),(444,125354594451577),(445,56498437043202909633437706374795796500),(446,1540300898059345987),(447,841829452995734164010535272452),(448,828759099600740392),(451,91270472212520),(454,968371787560853544),(465,1040432680804614184),(466,968354193227153432),(467,118207633670168),(470,1468229558850871302),(471,337591680882874970804481794962437762940968),(472,1139511871331672116),(473,14352138904777051815980),(478,846777894210412596),(479,5608368711287790272536),(480,68725181423645),(482,9334737114967692730421),(492,15053020595190753755202),(493,1144041314314805394),(495,1008924528325951540),(496,1040445876286324871),(497,127008022667304),(498,1540298698364862486),(503,113945944516667357480370207),(506,10268893316),(509,9799016488),(514,76169374120717993496444980),(515,130857386958888),(518,959350842195345448),(521,959367886438342792),(523,950343644082241588),(525,14631420108),(526,1139536064412590180),(527,6936804518167793008680),(529,117656267702335),(532,1031425479670136872),(536,139102583947294),(540,14429642884),(549,123705595469864),(557,1540282755445891091),(559,123159664861280),(560,127008962560040),(566,193520556695583),(567,29233154995239700612029283079731514669373145030660),(580,9371986434221361586342),(595,30527664611779644701933609),(598,1107986675148177460),(607,9408969982263881269300),(608,123709890871453),(630,479138177808791629520348145696749822427164),(631,9150598488138068492316),(643,67707742059714627722715161),(654,1022420481855488052),(674,138552828133500),(682,125904350126132),(690,8412287321291396669465),(699,15436906723),(701,2040036),(703,1031442526463115316),(705,959348643239198744),(712,4686036004055584063548),(713,4686036001307275018300),(715,123709353599123),(725,175934545059871),(732,5903665252851260752018),(734,572025877991751711),(742,1878069770868924493),(755,1139547059529613432),(760,572025879065493535),(763,123709353992340),(765,968358592548855860),(768,959348643239321652),(799,9372081033456257859768),(800,1139547611433017528),(809,66526158282805),(812,139102516387973),(815,8301998720047989596184),(822,9371959417022582866041),(826,1387137825576951828),(827,68725986926652),(829,8449437545957482864692),(831,8486515701484524347494),(832,11363685274753373151252),(836,1135033015347060932),(837,1261054628464893974),(842,1697926886896156725),(843,544988887400505375),(848,38388006850642804671242262),(858,1139537163924217958),(862,175930383605791),(864,37783396452457892075003929),(871,846777896961876020),(872,3547445),(873,1387155418434150425),(874,136903425425432),(876,3318025),(879,15089778950056423038980),(880,3481873),(890,126458870571104),(893,3547417),(907,9224480049371870306436),(908,12618036868861837647879),(913,14352044320389790793794),(920,3579060210201847570461),(921,37782326446705681499455508),(923,1153060607123234868),(935,3547457),(941,3318087),(942,3318109),(943,139098758258740),(945,7637834838364650610821),(948,84122774044758),(950,1148509174713466932),(954,1139511871331786804),(955,125909249073204),(957,15238051027666000945239),(972,959370087072161844),(973,136354743648359),(975,8449568153646620778548),(979,76171071383292465822990389),(987,3449113),(991,1697903792789823493),(992,121510330744989),(995,9298122900581550858326),(996,138548934582325),(1002,125909182619801),(1007,126454038568984),(1009,7896165820435117408342),(1022,2039860),(1028,136903559782486),(1030,117658012811350),(1037,136903559659561),(1042,4686017988557764313119),(1043,562996686222655517),(1047,1116976830361927800),(1059,1013431976714281105),(1082,8389361709),(1090,1116968032187777040),(1092,16980582625),(1128,9445872501804441968788),(1132,1144040764491153529),(1137,36573695783999581769146393),(1172,436900847075950640),(1194,1720444885033271358),(1200,11363577188362718978073),(1201,1135033014474604692),(1202,3383639),(1203,3416445),(1205,4612235516962065334364),(1213,66522131382280),(1220,3383679),(1223,10330559503190271901704),(1232,64383048216109430539526196),(1234,954810955395702807),(1243,3416405),(1248,1013422626637553797),(1249,3514721),(1250,2892097),(1252,69277353599062),(1261,1148541614467235975),(1262,1711436586065690677),(1263,1035953273654157408),(1270,136905774579798),(1272,572025878327296031),(1273,9150274193224595308596),(1276,262470492037476332793191841836),(1282,16711868600),(1284,9224480048822248685746),(1286,1148522370933604502),(1292,572025880273715260),(1295,125908041703560),(1296,3416373),(1298,563009333223718953),(1300,1031445275242373267),(1302,125354527105048),(1311,3514709),(1316,2629753),(1318,139102516387987),(1328,15436906617),(1339,4612235524108890841148),(1349,21475328017),(1352,175925887311889),(1357,118211795779732),(1360,684600476050317336),(1366,175930383663135),(1371,1135033015347019972),(1374,15384967400829514850324),(1402,572025878662856733),(1406,1126035161941188755),(1408,563017030878871612),(1411,1711436586065240109),(1412,193520556818449),(1414,138553901154425),(1416,1787965337157812228),(1417,15790975927630359339028),(1420,21475328041),(1421,563000536660877337),(1425,15436029982),(1428,125358687854678),(1436,563003285439946777),(1441,14610298737421724516418),(1458,15053020599039849799746),(1461,9371513496330056687701),(1465,1585320401457291293),(1471,12544348966810663755796),(1476,127008694296791),(1478,14430027923),(1479,1117010915222388856),(1486,1711436586065633340),(1504,139650796069038),(1507,1144032512986611838),(1517,1148541614467727510),(1523,1711437685778513980),(1530,136354877866025),(1536,8120680496),(1540,572025877991653407),(1542,139653278580857),(1543,138553766936697),(1544,125358553636948),(1557,16644866089),(1563,136347965653055),(1564,1116962534630105183),(1569,1540281106178498585),(1573,262473513614020486333089488900),(1576,995412629462950021),(1579,1711437685778587708),(1581,208915598639163),(1582,1720444884831576111),(1585,127008492937429),(1590,210015244501051),(1592,118209849376915),(1596,175930249535519),(1599,127008023158934),(1601,1013427027972497541),(1611,38085074311363110877102110),(1616,572024229194088508),(1624,127008023117960),(1628,38386973864499874327928857),(1632,1585335794821480533),(1637,7821991513130841833513),(1639,126459138850857),(1644,572025878662783007),(1672,3407993),(1675,1139533859148005463),(1689,76170776262444622657790148),(1700,129757876101284),(1716,563017030140936221),(1724,1013431975707672733),(1726,120960574529669),(1730,140203236540623),(1731,1751958533391613983),(1732,1261055726500126728),(1733,175930249560117),(1744,139654017433777),(1747,127008962683044),(1748,129757741752484),(1749,15503999111),(1757,140204444664033),(1774,9150292209824074612856),(1777,125908847075476),(1781,2039961),(1787,1040435979876712614),(1801,4686036004055785652309),(1803,11807024193849462538300),(1817,120960574496901),(1825,4686036005155297280085),(1836,175930383761439),(1844,37782953658532082238308398),(1845,66522131382292),(1850,118211795386461),(1854,125908511531156),(1858,436899197473169428),(1876,1062975419295572101),(1910,68727597342768),(1911,1711437685778645052),(1915,15089828501747556081668),(1922,1711436586065502237),(1933,6789203551128319410278),(1934,208915598762037),(1964,15301664798),(1970,1261055726500126740),(1994,1000371018179327176932072439861),(1999,762659319474213650280250245124),(2003,76170776127303093832450181),(2004,1116958684795887703),(2005,8264843990133075779605),(2030,9408956494009484279928),(2049,193520556802065),(2064,12544240880419606929428),(2068,1116976830026424440),(2072,125359358943328),(2097,126459138834473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2735175 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa649587d51201 0x18243ea84a71255 0x12c1af8ca11202 0x3442f85370662) (w 0x24444a48001123e 0x5c3fc829f0012 0x20bc2dc404b907e 0x179c32c8a4d0232)) (q (w 0x1a414d894680d3 0x244402581bf10be 0x247c00680170012 0x12e3fc89490002) (w 0x242f387d51855 0x34000891f002e 0x11d41c483d48123 0x4042718b13147e))) (q (q (w 0x24ac3ea890108a6 0x2444a3833d0b5e 0x244888017107e 0x23c000891f089a) (w 0x251a048c00d0096 0x1a6006800900d2 0x25e29b835f013d 0x5c048806910be)) (q (w 0x70c00489111292 0x34000891f0096 0x16bc41380288097 0x1ec0b888d08053) (w 0x179c12286a70faa 0xa448f407b923e 0x5c14f807b128e 0x2400680010096)))) (q (q (q (w 0xa203dc83f0ff2 0x70c1228947053a 0x5c006883f00f6 0xa60258001123e) (w 0x24ac0b582a917e9 0x5c81480c50b5e 0x448f8029037e 0x3aa401f407b801a)) (q (w 0x5d4417839b1f4e 0xc2c814807b0f4e 0x15ac12084410cb6 0x91400b85af1256) (w 0xa40df8d790096 0xfe000891f001a 0x2c404e806f0179 0x2d0c4fc86db1622))) (q (q (w 0x3bc08185c90e46 0x289443a8c5b0822 0x64426284c10172 0x5743a586e1053e) (w 0xccc548874712ce 0x34084807a80df 0x1e9c2c6407b8052 0xe4c03681fd00f6)) (q (w 0xfc7ee84471382 0x23a43fc885f00de 0x24ac3ea89011276 0x1a402582450b5e) (w 0x247c00b8029037e 0xf201fc00d0002 0x1d8a01ecddd0166 0xf40ba882f0736))))) (q (q (q (q (w 0x23c22681bf0982 0x1b413c80c8807b 0x211c7ee80a30726 0xfc226808f007a) (w 0xa40df85af1256 0x448f800d002e 0x240d040018096 0xa44000400d8002)) (q (w 0xb2c10e8166802f 0x1d1c3a48a210f6e 0xa619880f31632 0x1fc492403d802e) (w 0x16bc2d4803f902e 0x1b5414880470097 0xf60008031007a 0x32014c0290521))) (q (q (w 0x95436f403d807a 0x10fc21e8b650056 0x1cc474283210e66 0xae26e833d0202) (w 0xac51f87cf1e39 0xa42015c10106ca 0x11c01586d50096 0x340008029032e)) (q (w 0x16a4148400d807a 0x75a014c0471072 0x1d243a687b71386 0xa4000402b9632) (w 0x624000400d801a 0x2034408400d801a 0x70c04684128053 0x344448000807b)))) (q (q (q (w 0x34000854f01ba 0x2e4262816c8097 0xfc492815901e6 0x16a42d7833d008e) (w 0x5c025800d0002 0x37ac58d8816801b 0x16a402388fb09c6 0x400b804b001a)) (q (w 0xfe2d48016801b 0x4023800d1072 0x19641948cce801b 0x342d4850b008e) (w 0x2025c0170002 0x35f4194405980b2 0x5c025805880d3 0x11fc6be81168097))) (q (q (w 0x13b42ab40598232 0x11c01f82cc80db 0x684018804b1206 0x201fc0090002) (w 0x19340af404b866e 0x116c1378299192e 0x362c1bb871901c2 0x1bec368896712ca)) (q (w 0x1e743c987910e9e 0x2037c3330cee 0x258a03dc0091036 0x1a42628509003a) (w 0xf643db8072803b 0xccc58c86770e92 0x24c446f851b0a42 0x13140344073808e)))))) (q (q (q (q (q (w 0xa742d78929124a 0x1ce02380730666 0x3c740eb80e11099 0x25944b387b71386) (w 0x1d143a387490e9a 0x1cc1998b190cee 0xfc006800100f6 0x400b813f002e)) (q (w 0xa4550822280e7 0x23603f885680f7 0x234004807300f5 0x88c29280170b5e) (w 0x1ee00480730052 0x16bc330801d1029 0x2a444e28558803b 0x1643fa84c5087e))) (q (q (w 0x1ec00e807f02fa 0x400b83330b5e 0x1cc111803f001a 0x80c321401d8012) (w 0x214a02cc3090646 0x1a42bd40738be2 0x7427f8001002e 0xd448c400d801a)) (q (w 0x23f44d28082803b 0xfc0068b39119e 0x240a78506806b 0x1a601f8b39001a) (w 0x1ee330867d0c7d 0x4dc3a6860306ed 0x1bc0e7855b1dee 0x18ac199806900f6)))) (q (q (q (w 0xbfc01a80e701ee 0x198400e88fd119e 0x340048507008e 0xac000803f1672) (w 0xccc59c88fd119e 0x2401f800d0a0e 0x23dc0ca8854803b 0x141c00e88d71236)) (q (w 0x7601f800d0012 0xae00686d50001 0xd60238deb102d 0x198402c801d1001) (w 0x8202cc001007e 0xa401580590a4a 0x740cb80090446 0x400e80350b52))) (q (q (w 0x24c40ca8858803b 0xca010c04711be 0x12458d84cd09be 0x216c42684530c92) (w 0x242a015c3330b7a 0xfc199800900e6 0x12a019c001008e 0x5c14e80331812)) (q (w 0xac6654049807e 0x5c00680330092 0x27b46dd402b807e 0x8447d4033922a) (w 0xac01985a9008e 0xfc00b800d0012 0xd2004c01d0002 0x400b80090b52))))) (q (q (q (q (w 0x2619982be8003 0x24da006c6350149 0x3fc41940178d6a 0x312c165401d9082) (w 0x824176402192c2 0x447188388057 0x352447188368067 0x2e7433285c50066)) (q (w 0xb14165860903ba 0x215a019c0010666 0x93c00040359eca 0x1264128852807f) (w 0x12e49c80631215 0x248a02cc2110ef5 0x23c2034c90700c6 0x2482037c8d300c6))) (q (q (w 0x1a0404a407b9a2e 0x2ec41c40838676 0x904658408d926e 0x18c484408f9712) (w 0x28a400f4091925e 0xfbc42c40958466 0x155c0718e748133 0xfec0c788ce813b)) (q (w 0x234c1da8b8d0ca6 0xdea04fc00111be 0x51c15782c7019e 0x232050c04d01f2) (w 0x18ec04f803f0132 0x2740b0408d8002 0x31fc63181330a32 0x27623088f88133)))) (q (q (q (w 0x3ec34580a102cd 0x27c1f7809910a2 0x26dc3dd86d10df6 0x18ec3dc89c30f66) (w 0xf6a04cc08d0002 0x18c00d9031171a 0xecc1ba40a1876a 0xdfc7cf82a10e1e)) (q (w 0x1b6402680f900ee 0x1d3c118816102ce 0x3ec3d989b70df6 0x18ec3dd86d10da6) (w 0x28404e80a38002 0x28600083b50b5a 0x51c16380cf2041 0x5840b3804d08de))) (q (q (w 0x2e00586d301f6 0xd3404680990141 0xed42308c0c809b 0x4026804b00c6) (w 0x15d46d58094809b 0x243404f8048811b 0x2ca204cc001009a 0x14142cb83fb05ce)) (q (w 0x24342bc80a28143 0x28c00589088147 0x1b444db80a111ea 0x1ecc419874f0df6) (w 0x27c31d803f0f76 0x2644838001121a 0x1c5a005c04d1226 0x16b404885750466))))))) (q (q (q (q (q (q (w 0x245401d86550c5a 0x242c489800b0133 0x2005c001009a 0x36143e0404d81da) (w 0x1b2046c575011a 0x2184621852508da 0x270c3d889650062 0xa8c01f863b0f72)) (q (w 0x106a036c0010402 0x38c2fb807906a6 0x1b403d88611eca 0x252c01f801d0422) (w 0x15143dd86fb009a 0xa8c1e280170c76 0x400584870402 0x23ec16e88388017))) (q (q (w 0x7607180fb01e6 0x1eec3688675059d 0x24dc00e803f8c76 0x39ac000401d8002) (w 0x2a6a026cc7f0266 0x13602680e302c6 0x3964013803f0001 0x1eec3a7804d065e)) (q (w 0x4005801d0c76 0x63c0458bc6804f 0x3ec01f404d98fe 0x18c013804d120a) (w 0x76005801d0002 0xcbc00081b10c75 0x2c02080990082 0x2ac000801d002e)))) (q (q (q (w 0x2e000801d002e 0x2c00ec5b30001 0x9e100834c8017 0x201fc8250861) (w 0xec00240418b4e 0x2e020800a800b 0x18c491801b1209 0x19c1be809e80db)) (q (w 0x1ec44b389651e3a 0x4005863b0f66 0x210c031883280cf 0x18c026890480f7) (w 0x2342d68090809b 0x2ce40268507122a 0xb7c2a7804b00f6 0x13603380010016))) (q (q (w 0xba033c03b1209 0x259c78e86c1109a 0x2c026863b0f66 0x20a017c0410002) (w 0x1ecc4b387bb0da2 0x13600d88508083 0xf9429a8e6913b9 0x1dc003804f0922)) (q (w 0xdc41498d870dae 0x310c0128eed0496 0x362463c8f650276 0x1ec44b286d10df6) (w 0x2a2c3d989671e3a 0x431d87bb0e9e 0x4f41d640078666 0x14b422c821f0916))))) (q (q (q (q (w 0x1efc010402587ae 0x1d7401284e701f6 0x2c1c47185c90eb6 0x286462b8eef1f2a) (w 0x1d3c1998649061a 0x26244b287bb0da2 0x1ecc4b38f1d0f62 0x215a012c0010c76)) (q (w 0x208c27f8de30b5a 0x36a401a404f8002 0xb2c2e285c703ba 0x1bec02780e305e6) (w 0x18ec3dd87b30da2 0x400180670666 0x3cc0194035800e 0x1eec36880350322))) (q (q (w 0x431d87b312ce 0x169c003802510aa 0x1e005802f0002 0xd7c2fa85ff04d1) (w 0x214a012c649015e 0x2c012c025009a 0x1f1a019c0fb000e 0xcc03680670bee)) (q (w 0x2c01786610002 0xce07d80e3000e 0x259c298853900c9 0xd7c3a385b51942) (w 0x3ec1998e59015e 0x1a442a864901e6 0x2c000803311ae 0x82019c007005e)))) (q (q (q (w 0x2624165857d061a 0x1d3c36882f3157a 0x1ecc3d88041069a 0xccc31d87bf0f76) (w 0xcc00380250002 0x643dd40218016 0xbc00080210c76 0x200cc00b0666)) (q (w 0xe5c69940218b5a 0x84048857502da 0xbc034800b0cc2 0x9600380010032) (w 0x9401ac5a70095 0x64400080070032 0xec1e08904804b 0x640058001004a))) (q (q (w 0x2340108090804b 0xd400d89150002 0x1d3c02840218002 0x39ac3dd80410f7e) (w 0x218c19980010c76 0x1ec010803b120a 0x27240378069004a 0xbc00380330032)) (q (w 0x1e00e800b0002 0x2005c4d70199 0x1c40883b502ca 0x6600380010566) (w 0x13ec11a809502d9 0xe5c1ac8ab70482 0x121c32f80ff0aea 0x28b400380010032)))))) (q (q (q (q (q (w 0x204c15980070002 0xf82010c0070002 0x9643ff80950102 0x2adc34485c50812) (w 0x259c2ba83970b0a 0x4010863b0f66 0x2012c0070cc2 0x960038025145a)) (q (w 0x9401d80591041 0x8431d87b1000e 0x415980010032 0xc41df4021800e) (w 0x1c00c8021004b 0x1e00085b30002 0x1c53083e31211 0x8b200cc0010b5a))) (q (q (w 0x1f54049803b1b42 0x118414a842d08be 0x431a8211001a 0x287a010c00705fa) (w 0x24c0d380710482 0x246448581510c6e 0x6600380190042 0x1a52010c093011d)) (q (w 0xa84604402f8846 0xbf401e87f510ae 0x400385ad0067 0x303c00380190492) (w 0x3044000801901fe 0x6400382490006 0x320c06840358002 0xde40498079070e)))) (q (q (q (w 0x303410880070002 0x400180670002 0x1c00c8249006a 0x106003807f006b) (w 0x12e00082a11dd9 0xe02026c2130685 0x844006842d1b42 0x15e4003809d05fa)) (q (w 0xd402080010076 0x1c12480010006 0x12c3fb400d8032 0x19fc00b82fd007a) (w 0x340038249090e 0x2006c0010032 0xe6410540359652 0x24c1da82ab06a2))) (q (q (w 0x1c03f8007006a 0xddc62887c8806b 0x10c1468e3300f2 0xd841c3822d01a2) (w 0x11ac17e82110c6a 0x18ec3dd874f01fe 0x1c0498001006a 0xd431d87b100b2)) (q (w 0xd6000858f001a 0x148c00380750f61 0x431d858f001a 0xbe017863a807b) (w 0x218a013c027007d 0x241448a8b6b0d2e 0xd42c7800d0076 0xbc01e803f8002))))) (q (q (q (q (w 0xfc00080350a8a 0xbc3308026805f 0x1c0ac8197007e 0x401a858f001a) (w 0x2984006c00707c6 0x9e000800700fe 0x2362017c5a7002d 0x19b4018845f031a)) (q (w 0x340138057120a 0x214201ac0070002 0x41998cd914ee 0xf601a8649004e) (w 0xf422f80030011 0xd400380270002 0x260068001005e 0x241c1e0844b1065))) (q (q (w 0x192447a833314ee 0x1c0138057122a 0x26000800d0012 0x9c2a2800d0365) (w 0x2092004c0010012 0x1c0ac8197069a 0x9e0008009090e 0xb0200cc5a70031)) (q (w 0x42408a83a502f6 0xbf4049817902b2 0x8241b4402f82a2 0x1194638818705de) (w 0x1a01ac6370572 0x2c8a017c009005e 0x640068001004e 0x6600484870002)))) (q (q (q (w 0x9041ea839314c1 0x69c006809300e2 0x2431b800702a2 0x38c005400d8002) (w 0xcc40bc89051246 0x1ec0498011001a 0x18c243802f0032 0x54431b82fd0002)) (q (w 0x600e8009000e 0x39f408983db1619 0x1e000891300c6 0x2d42d38da7002d) (w 0x16cc0008007090e 0xedc04083d0800f 0x2600083970afe 0x2d42bc85a70fc5))) (q (q (w 0x400380ff0012 0x1e00080130b66 0x1c004c0010ff9 0x2e28e8586800f) (w 0x404d811305ad 0x8ac0ad805c801b 0x410782f7044e 0x50c006879f003e)) (q (w 0x415880b505ee 0x400d83de801b 0x4c2d9800c8023 0x198402f400d8002) (w 0xbec000800d000e 0x2a003c001001a 0x2d40f0825d04c2 0x188424d400b8002)))))))) (q (q (q (q (q (q (q (w 0x1ddc0168622801b 0xc40d040138002 0x6e00082d68033 0xb6a00ec00105a9) (w 0x409240278002 0xbe000810a805b 0x46a01ec0010225 0x4093403f8002)) (q (w 0x10e00082b08083 0xdb2025c00113e5 0x41d8404f8002 0x15e00083bc80a3) (w 0x32a02cc0010809 0x4256405d8002 0x196000851c80bf 0xcfa034c001097d))) (q (q (w 0x4042406d8002 0x1c600080ea80df 0xd1a03ac0010d9d 0x42fd40778002) (w 0x1ee000860080f3 0x1cda03fc0010cf5 0x42aa40838002 0x22e0008128810b)) (q (w 0x1db2046c0010ebd 0x43ba408f8002 0x25600081348123 0x1e6204cc0011341) (w 0x418c409b8002 0x27e0008582813b 0x86200ac0010029 0x41a740a18002)))) (q (q (q (w 0x22600080888147 0x43a052c001082d 0x417c40a78002 0x2ae00082fa8153) (w 0x47a056c00103f5 0x409040af8002 0x2ce00080b48163 0xa2205ac00101b1)) (q (w 0x412840b78002 0x2ee00081f08173 0x7aa05ec00105ed 0x411740bf8002) (w 0x31600081f28187 0x10a2064c0010285 0x420f40cb8002 0x33e0008148819b))) (q (q (w 0x552068c0010691 0x420640d58002 0x600082e281af 0x179a06cc0dd128d) (w 0x240200cc5450032 0x1874009406780ce 0x276c5ed800d0c32 0x2082006c5430c5e)) (q (w 0x19b2009c81d0076 0x1d3c70b40dd8076 0x18ec73587bb0266 0x38c06483250086) (w 0x7a06fc0bd0196 0x2f40598085018a 0xbbc4f883a6810b 0x1c40e80130246))))) (q (q (q (q (w 0x32419280bd0086 0x4e06a80850c6e 0x10c03f80a7003d 0x8da03fc0bd0196) (w 0x2402053c007002a 0x29e00380a70522 0x21431b80df0169 0xdc09840b581aa)) (q (w 0x82402f82ed171e 0x10c05a894700ba 0x2f406580c90166 0x11400940378c6e) (w 0x35403f8085000e 0x3f40ec83728027 0x22140f0800b051a 0x1e4c66090030a32))) (q (q (w 0x20fc26b81a50e8e 0x1acc00980df123e 0x2cc02180370cc2 0x32c07180c9064a) (w 0x35403f8637017a 0x181c782400b814e 0x1164db896716fe 0x2e05e8a050015)) (q (w 0x8a01cc03917cd 0x3418e8b8f07f6 0x25240da80bd0196 0x24d441f84e30072) (w 0xdc330801301be 0x1fc00581b5014e 0xc9400a863701aa 0x169c485400b8192)))) (q (q (q (w 0x5400380310032 0x3442006c0a70016 0xc9400a86f5034a 0x2f406580e30192) (w 0xb62009c0a7001a 0x4c488891f1f52 0x2c05e80cb01c6 0x1cc06e4013814e)) (q (w 0x5400380030cfe 0x29c00580c9064a 0x892011c013001a 0x1f410783af02b6) (w 0x2f40598043010a 0x5449a80c9064a 0xde00580231222 0x34053805310bd))) (q (q (w 0x2c4888015126a 0xe60118037103a 0x1dc058816f075d 0x2f406580b30086) (w 0x5449a80c9064a 0xe44a4800b1222 0x17fc1b940538046 0x19a40ab8a0d06aa)) (q (w 0x11451f87470f9e 0x13bc09582bd09c6 0x207401c894900a6 0x4c0118911006e) (w 0x3241928043000e 0x2c05e80cb01c6 0x1e14880a7001a 0x14ac0788b7300d9)))))) (q (q (q (q (q (w 0x151400280188017 0x542d98bf4801b 0x2da003c009000e 0x11fa009c34d104a) (w 0x88406a84c500f6 0x1174009884d00de 0x233c4124013800e 0x4e1a6801310a2)) (q (w 0x5601e8041003d 0x6602080bb0035 0x2e3c00f803d0139 0x1bc05e80d50032) (w 0x10c31b80131202 0x1244884013800e 0x4e1a6801311a6 0x7c01e81530139))) (q (q (w 0x10c05e80d50032 0x44483401b8c6e 0x5da008c01311ee 0x124483401385fa) (w 0xbc01f801e8047 0x2f40a8809302f2 0x2fc060403781aa 0xbc03c80270636)) (q (w 0x7fa017c0cd003e 0x17401f804f0306 0x2a400080c3013a 0x2a01cc0070c6e) (w 0x2ab472c8271049a 0x1eec3a78cc1016e 0x1ee44e187b11312 0x14ac05b400b8c76)))) (q (q (q (w 0x2e008834d0016 0x22201bc0371025 0x16cc01b40398072 0x2554138806c806f) (w 0x7a01ec24d18da 0x27e201fc09100a2 0x192419585cd18ba 0x14e4298803f1242)) (q (w 0x2ab472c824d007a 0x245c0c8885506be 0x1eec3a787b311ae 0x2f431d87b11312) (w 0x277a01ec00701aa 0x39ac09980a10422 0xd3405e803d1f56 0xdc2d9800702b2))) (q (q (w 0xba005c0110016 0x405480d51782 0xbe31b881d0186 0x29418b902902f1) (w 0x40a880a9015a 0xde31b881d0186 0x2bd40a8867d0071 0xd540178037107e)) (q (w 0x19f431b881d0002 0x217c14789468003 0xbe06a80bd007e 0x20fc61b8c391971) (w 0x247c000806f005e 0x600380110016 0x234c488890d0045 0x2ec01340018002))))) (q (q (q (q (w 0x2a008c01f0017 0x42005c01f0082 0x26c00540118162 0x6840da80008017) (w 0x6003806f0002 0x7a009c3f50025 0x2e431a80d7019e 0x8e00382fd124a)) (q (w 0x824107805d0015 0x9440e400b817a 0xbe31d8946804b 0x224057808d0025) (w 0x2f40218019004a 0x107449640138002 0x5a012c0071256 0xbc2d387b101ca))) (q (q (w 0x5e05e8487128e 0x9f41438885018d 0x1fe42628435012a 0x2c242ab855b038e) (w 0x24d40728df70f22 0x20c00580d10b42 0x4c0ac801701fe 0x19f43588523017a)) (q (w 0x424380250086 0x4c0038c2a8027 0x4c2d689008027 0x42438031004a) (w 0x20542d380228027 0x26200bc0071256 0x35c4b583f5014a 0x171c2d6881d0096)))) (q (q (q (w 0x19240008523002e 0x24aa00bc46b0026 0x24d2011c0070aca 0xc942c98591040a) (w 0x1c40168209003a 0x35a402180bd107e 0x5c01185c70b5a 0x4c32480010a46)) (q (w 0x240200bc0071856 0x17d470940239c26 0x1c29188f91c86 0x171c2d68022805f) (w 0x148c0098017005e 0x36c004c0090002 0x62448f40018002 0xcc000c0090002))) (q (q (w 0x2822004c007102a 0x54c638808b0422 0x34403a801f08ca 0x10c31b80bd01aa) (w 0x82402e4013800e 0x8e00a80d2802f 0x3004035828d0745 0xd54178813312f6)) (q (w 0x2f431a821105da 0xd400f402f8086 0x35405880bd171e 0x74016883e8067) (w 0x207200ec3250672 0x169c495402d8b5a 0x249201ac5a1000e 0x1c48488150042))))))) (q (q (q (q (q (w 0xa40108934806f 0xb400080370b5a 0x30ac01a8001006e 0xa66f58021800e) (w 0x11c01487df1029 0x217a010c0070042 0x16ac05b40298d7a 0x1c607802d8026)) (q (w 0xdc35e80b6806f 0xa401640379492 0x42a7803701b2 0x2ec03581308053) (w 0xbb40998b8f131e 0x17441f820900be 0x6c009803f1202 0x18dc02180bd01aa))) (q (q (w 0xa43a487b71856 0x42a7803701b2 0x37da010c0070042 0x51410883b50912) (w 0x10c000867d14c2 0x1c6158007017a 0xcc00780108053 0x2c041928339107e)) (q (w 0x19f405e80d5186e 0x1c49585c70c92 0x8401480071856 0x418a008c1b5001f) (w 0x11c00885af000e 0x16b4488400f801e 0x2024003800f1212 0x3e003800f1212)))) (q (q (q (w 0x92008c0bb0261 0x18e400784870b5a 0xc00488f88043 0x1c010800f0002) (w 0x16b4003800f0aca 0x15420340038b66 0x20433e82130772 0xc413689008013)) (q (w 0x8a010c00f0006 0x8405e80010012 0x2404000854f01b2 0x30ac00780030062) (w 0x3a442f4009800e 0xc495800f003a 0x1c05e80430012 0x24350800e803b))) (q (q (w 0xbc4099801d1202 0x2f410882ed06aa 0xd449a86350086 0x76001885f0006) (w 0x740048097001d 0x362004c00310be 0xc000854f0c82 0x6004862b0156)) (q (w 0x3d62001c2910011 0x3c001829d1812 0x11c42c80070002 0xc14e8c090012) (w 0x2082000c001001e 0xe000881100c6 0x6448a8769011d 0x2f4021801b0016))))) (q (q (q (q (w 0x5c1c640098002 0x24033800d0026 0x404480430006 0x121c07f80048007) (w 0xe00080890006 0x1600f806915f9 0x8241078071013e 0x48c410863105da)) (q (w 0x402180bd0032 0xfd41ae809c8013 0x6400480af0146 0x405e804308d6) (w 0x2e01d88d88013 0x163c2bb80030012 0x92006c001000e 0xaa007c01b0b46))) (q (q (w 0x18c405e804306ce 0x1600a80048027 0x56003800111b1 0x162002c6310009) (w 0xbc41768133065a 0x4c0388005041e 0x3c33080150c62 0x10c2c785770032)) (q (w 0x2c003800d017a 0x2e00380010b1e 0x5bc05f8131009d 0x83c17882ed00b6) (w 0x10c00c8071000a 0x160098631017a 0x2e003800b0f35 0x15dc49c80090075)))) (q (q (q (w 0x332004c0070002 0x48c1fa80870022 0x241088f1b1bee 0x405e80430006) (w 0x24e4002803a8007 0x1600380010aee 0x2ec115819300ad 0x84431a80bd0086)) (q (w 0xc01780048013 0x4c406640038016 0x1605e83f5010e 0x84478d80090871) (w 0x405e8043126a 0x19402681568013 0x140048631004e 0x37dc4a4816f017e))) (q (q (w 0x10c49a82111e36 0x40058003017a 0x37dc0b780bf0326 0x252449a86310422) (w 0x2c02180bd0006 0x30aa000c2910002 0x3800100c2 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3919 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,Z933,(R u101 Z1934 101),(R u56 Z2875 56)⟩,⟨⟨(R u100 Z177 100),Z4001,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1159 85),(R (R Z2167 u108 108) u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z478,Z4121,Z478,Z478⟩,(R u91 Z1430 91),Z2369,Z3449⟩,⟨Z621,(R u101 (R u65 Z1692 65) 101),Z2573,Z3722⟩⟩,⟨⟨⟨Z35,Z3939,Z35,Z35⟩,Z1017,(R u37 Z1974 37),(R u121 Z2944 121)⟩,⟨⟨Z285,Z4021,Z285,Z285⟩,(R u56 (R u32 Z1202 32) 56),Z2222,Z3262⟩,⟨⟨Z502,Z4139,Z502,Z502⟩,(R u85 Z1493 85),Z2387,Z3515⟩,⟨Z709,Z1757,(R u56 (R u52 Z2648 52) 56),Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1065 85),(R u100 Z2042 100),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z401,Z4042,Z401,Z401⟩,(R Z1309 u28 28),(R u101 Z2322 101),Z3323⟩,⟨⟨Z530,Z4159,Z530,Z530⟩,Z1532,Z2413,Z3610⟩,⟨Z818,Z1811,(R u101 (R u85 Z2745 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3979 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),(R u121 Z2100 121),Z3158⟩,⟨⟨Z455,Z4090,Z455,Z455⟩,(R u91 Z1372 91),Z2347,Z3395⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1569,Z2469,Z3661⟩,⟨Z898,(R u101 Z1894 101),(R u56 Z2814 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3923,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z967 91),(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨(R u100 Z182 100),Z4005,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1170 85),Z2188,Z3240⟩,⟨⟨Z486,Z4125,Z486,Z486⟩,Z1440,Z2373,Z3458⟩,⟨Z651,Z1712,(R (R Z2591 u116 116) u122 122),Z3746⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3943,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1038 u116 116),(R u101 Z1987 101),(R u121 Z3028 121)⟩,⟨⟨Z293,Z4026,Z293,Z293⟩,(R (R Z1232 u96 96) u120 120),(R u37 Z2284 37),Z3296⟩,⟨⟨Z506,Z4143,Z506,Z506⟩,(R u32 Z1503 32),Z2391,Z3522⟩,⟨Z721,Z1782,(R u56 (R u52 Z2654 52) 56),Z3832⟩⟩,⟨⟨⟨Z87,(R Z3963 u79 79),Z87,Z87⟩,Z1076,(R u100 Z2050 100),(R u57 Z3106 57)⟩,⟨⟨Z405,Z4047,Z405,Z405⟩,(R Z1313 u58 58),Z2332,Z3328⟩,⟨⟨(R u91 Z541 91),Z4166,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1544,Z2425,Z3616⟩,⟨(R (R Z827 u79 79) u96 96),(R u100 Z1851 100),(R u56 Z2767 56),Z3875⟩⟩,⟨⟨⟨Z139,Z3983,Z139,Z139⟩,(R u85 Z1111 85),Z2112,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z463,Z4097,Z463,Z463⟩,(R u91 Z1384 91),Z2352,Z3422⟩,⟨Z592,(R (R Z1603 u79 79) u96 96),(R Z2482 u108 108),Z3668⟩,⟨Z906,Z1905,Z2849,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z971 91),Z1958,(R u121 Z2936 121)⟩,⟨⟨(R u100 Z186 100),Z4011,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u32 Z1190 32),(R (R Z2195 u44 44) u59 59),Z3246⟩,⟨⟨Z492,Z4130,Z492,Z492⟩,(R u21 Z1461 21),Z2377,Z3491⟩,⟨Z671,(R u100 Z1749 100),(R u52 Z2600 52),Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3950,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R u101 Z1998 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z308,Z4031,Z308,Z308⟩,(R u121 (R u91 Z1265 91) 121),Z2299,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z511,Z4148,Z511,Z511⟩,(R u32 Z1512 32),Z2398,Z3564⟩,⟨Z741,(R u100 Z1797 100),(R u52 Z2662 52),Z3858⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3970 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1080 21),Z2064,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z434 65),Z4082,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1328,Z2339,Z3339⟩,⟨(R u91 Z548 91),(R Z1548 u96 96),Z2437,Z3620⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2796,Z3879⟩⟩,⟨⟨⟨Z149,Z3991,Z149,Z149⟩,(R u21 Z1133 21),(R (R Z2140 u44 44) u58 58),Z3204⟩,⟨⟨Z470,Z4101,Z470,Z470⟩,(R u91 Z1391 91),Z2358,Z3432⟩,⟨Z603,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2486 u108 108),Z3707⟩,⟨Z923,(R u37 Z1909 37),(R Z2855 u120 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,(R u37 Z1962 37),(R u121 Z2940 121)⟩,⟨⟨Z261,Z4015,Z261,Z261⟩,(R u56 (R u32 Z1197 32) 56),(R Z2218 u108 108),Z3258⟩,⟨⟨Z498,Z4134,Z498,Z498⟩,(R u85 Z1482 85),Z2382,Z3508⟩,⟨(R Z694 u16 16),(R u100 Z1753 100),(R Z2642 u116 116),Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),Z2020,Z3052⟩,⟨⟨Z353,Z4037,Z353,Z353⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2313 101),Z3319⟩,⟨⟨Z517,Z4153,Z517,Z517⟩,(R u32 Z1516 32),Z2402,Z3570⟩,⟨(R Z748 u16 16),(R u100 Z1801 100),(R u37 (R u21 Z2719 21) 37),Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3974 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1339 u122 122),Z2343,Z3357⟩,⟨Z565,(R u32 Z1557 32),(R (R Z2459 u16 16) u64 64),Z3641⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R Z2802 u120 120),Z3883⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,(R u21 Z1145 21),Z2152,(R Z3209 u122 122)⟩,⟨⟨Z474,Z4116,Z474,Z474⟩,(R u91 Z1423 91),Z2365,Z3437⟩,⟨(R Z615 u108 108),Z1659,Z2541,Z3715⟩,⟨Z928,(R u37 Z1913 37),(R u56 (R u52 Z2865 52) 56),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3920,(R u1 Z5 1),(R u1 Z5 1)⟩,Z934,(R u101 Z1936 101),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z178,Z4002,Z178,Z178⟩,(R u85 Z1166 85),(R Z2168 u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,Z1434,Z2370,Z3452⟩,⟨Z622,(R u101 (R u65 Z1698 65) 101),Z2574,Z3724⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3940 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1018,Z1983,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z288,Z4023,Z288,Z288⟩,Z1214,Z2276,Z3263⟩,⟨⟨Z503,Z4140,Z503,Z503⟩,Z1496,Z2388,Z3517⟩,⟨Z713,Z1758,(R u52 Z2649 52),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3960,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u100 Z2044 100),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨Z402,Z4043,Z402,Z402⟩,(R (R Z1310 u28 28) u58 58),Z2325,Z3325⟩,⟨⟨(R Z533 u27 27),Z4160,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1533,Z2414,Z3613⟩,⟨Z821,Z1817,(R u101 (R u85 Z2746 85) 101),Z3871⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3980 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),(R u121 Z2102 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z459,Z4091,Z459,Z459⟩,(R u91 Z1373 91),Z2348,Z3412⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1579 u27 27),Z2475,Z3663⟩,⟨Z900,(R u101 Z1895 101),(R u56 Z2815 56),Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3926,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨⟨(R u100 Z183 100),Z4006,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1171 85),(R (R Z2191 u44 44) u59 59),Z3241⟩,⟨⟨Z488,Z4126,Z488,Z488⟩,(R Z1446 u96 96),Z2374,Z3460⟩,⟨Z654,Z1729,(R Z2592 u122 122),Z3747⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3944,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1039 u116 116),(R u101 Z1995 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z296 u69 69),Z4027,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,(R u37 Z2285 37),Z3302⟩,⟨⟨Z507,Z4145,Z507,Z507⟩,(R u32 Z1504 32),Z2392,Z3524⟩,⟨Z723,Z1785,(R u52 Z2656 52),Z3833⟩⟩,⟨⟨⟨Z88,(R Z3964 u79 79),Z88,Z88⟩,(R u21 Z1077 21),Z2052,(R u57 Z3111 57)⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,(R (R Z1314 u28 28) u58 58),Z2333,Z3331⟩,⟨⟨Z542,Z4167,Z542,Z542⟩,Z1545,(R Z2430 u79 79),Z3617⟩,⟨Z830,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u56 Z2768 56),Z3876⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,(R u85 Z1112 85),Z2117,Z3187⟩,⟨⟨Z465,Z4098,Z465,Z465⟩,(R u91 Z1388 91),Z2353,Z3424⟩,⟨Z594,(R u32 Z1608 32),(R Z2483 u108 108),Z3670⟩,⟨Z920,(R u37 Z1906 37),Z2850,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3931,(R u65 Z23 65),(R u65 Z23 65)⟩,Z972,(R u37 Z1959 37),(R u121 Z2937 121)⟩,⟨⟨(R u100 Z187 100),Z4012,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u56 (R u32 Z1191 32) 56),Z2207,Z3247⟩,⟨⟨Z495,Z4131,Z495,Z495⟩,Z1470,Z2378,Z3495⟩,⟨Z678,(R u100 Z1750 100),Z2636,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R u101 Z2000 101),(R u121 Z3039 121)⟩,⟨⟨Z333,Z4032,Z333,Z333⟩,(R u121 Z1268 121),(R u101 Z2304 101),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,(R u32 Z1513 32),Z2399,Z3566⟩,⟨Z742,(R u100 Z1798 100),(R u56 (R u52 Z2665 52) 56),Z3859⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3971 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u57 Z2067 57),Z3129⟩,⟨⟨(R u65 Z437 65),Z4083,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1336 u122 122),Z2340,Z3340⟩,⟨(R u91 Z554 91),(R Z1550 u96 96),(R (R Z2456 u44 44) u64 64),Z3632⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2797,Z3880⟩⟩,⟨⟨⟨Z155,Z3992,Z155,Z155⟩,(R u21 Z1140 21),(R (R Z2141 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨Z471,Z4102,Z471,Z471⟩,(R u91 Z1392 91),Z2359,Z3433⟩,⟨Z612,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2487 u108 108),Z3708⟩,⟨Z924,(R u37 Z1910 37),(R Z2856 u120 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨⟨(R Z270 u5 5),Z4016,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1199 32),(R Z2219 u108 108),Z3259⟩,⟨⟨Z499,Z4135,Z499,Z499⟩,(R u85 Z1487 85),Z2383,Z3510⟩,⟨(R Z697 u16 16),(R u100 Z1754 100),(R Z2644 u116 116),Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1061 85),(R u56 Z2021 56),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z363,Z4039,Z363,Z363⟩,(R u121 Z1280 121),(R u101 Z2316 101),Z3320⟩,⟨⟨Z519,Z4156,Z519,Z519⟩,Z1518,Z2408,Z3591⟩,⟨(R Z749 u16 16),Z1808,(R u37 (R u21 Z2720 21) 37),Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3975 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z446 65),Z4087,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1340 u122 122),Z2344,Z3372⟩,⟨Z567,(R u32 Z1561 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3645⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R Z2803 u120 120),Z3885⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3998,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1156 85),Z2161,(R Z3210 u122 122)⟩,⟨⟨Z475,Z4117,Z475,Z475⟩,(R u91 Z1424 91),Z2366,Z3439⟩,⟨(R Z616 u108 108),(R u37 (R u1 Z1666 1) 37),(R u52 Z2557 52),Z3716⟩,⟨Z929,Z1931,(R u56 Z2869 56),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3921,(R u1 Z10 1),(R u1 Z10 1)⟩,Z936,(R u101 Z1937 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u100 Z180 100),Z4003,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1168 85),(R (R Z2169 u108 108) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z481,Z4123,Z481,Z481⟩,Z1435,Z2371,Z3454⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1703 65) 101),(R (R Z2588 u116 116) u122 122),Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3941,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1036,(R u101 Z1985 101),(R u121 Z3026 121)⟩,⟨⟨Z289,Z4024,Z289,Z289⟩,Z1220,(R u37 Z2278 37),Z3291⟩,⟨⟨Z504,Z4141,Z504,Z504⟩,Z1500,Z2389,Z3519⟩,⟨Z715,Z1763,(R u52 Z2651 52),Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3961 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1069 85),Z2046,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z403,Z4044,Z403,Z403⟩,(R (R Z1311 u28 28) u58 58),Z2329,Z3326⟩,⟨⟨(R Z536 u27 27),Z4161,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1536,Z2416,Z3614⟩,⟨(R (R Z824 u79 79) u96 96),(R u100 Z1845 100),Z2753,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3981,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),(R u121 Z2106 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z460,Z4092,Z460,Z460⟩,(R u91 Z1375 91),Z2349,Z3415⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u91 Z1592 91),Z2476,Z3665⟩,⟨Z901,(R u101 Z1898 101),Z2823,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3927,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z184,Z4007,Z184,Z184⟩,Z1182,(R (R Z2193 u44 44) u59 59),Z3242⟩,⟨⟨Z489,Z4127,Z489,Z489⟩,(R u21 Z1449 21),Z2375,Z3467⟩,⟨(R (R Z665 u69 69) u79 79),Z1732,(R (R Z2593 u116 116) u122 122),Z3752⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1040 u116 116),(R u101 Z1996 101),(R u121 Z3036 121)⟩,⟨⟨(R Z297 u69 69),Z4028,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1242 57),(R u37 Z2287 37),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z508,Z4146,Z508,Z508⟩,Z1507,Z2394,Z3525⟩,⟨Z736,(R Z1788 u36 36),(R u56 (R u52 Z2658 52) 56),Z3835⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3967 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),(R u100 Z2055 100),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z408 1),Z4049,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1322,Z2335,Z3333⟩,⟨(R u91 Z546 91),Z1546,(R Z2432 u79 79),Z3618⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1866 100) u108 108),Z2770,Z3877⟩⟩,⟨⟨⟨Z146,Z3989,Z146,Z146⟩,Z1129,Z2135,Z3198⟩,⟨⟨Z466,Z4099,Z466,Z466⟩,(R u91 Z1389 91),Z2354,Z3427⟩,⟨Z597,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R Z2484 u108 108),Z3677⟩,⟨Z921,(R u37 Z1907 37),Z2851,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z980 91),(R u37 Z1960 37),(R u121 Z2938 121)⟩,⟨⟨Z188,Z4013,Z188,Z188⟩,(R u32 Z1193 32),Z2211,Z3252⟩,⟨⟨Z496,Z4132,Z496,Z496⟩,(R u85 Z1475 85),Z2379,Z3496⟩,⟨Z681,(R u100 Z1751 100),Z2639,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3952,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1053 21),Z2011,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4033,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u121 Z1271 121),(R u101 Z2307 101),Z3317⟩,⟨⟨Z513,Z4151,Z513,Z513⟩,(R u32 Z1514 32),Z2400,Z3568⟩,⟨Z743,(R u100 Z1799 100),(R u37 (R u21 Z2710 21) 37),Z3860⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3972 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1082 21),(R u57 Z2070 57),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z440 65),Z4084,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1337 u122 122),Z2341,Z3341⟩,⟨(R u91 Z558 91),Z1553,(R (R Z2457 u16 16) u44 44),Z3635⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2798,Z3881⟩⟩,⟨⟨⟨Z158,Z3995,Z158,Z158⟩,(R u21 Z1143 21),(R Z2142 u58 58),(R Z3206 u122 122)⟩,⟨⟨Z472,Z4114,Z472,Z472⟩,(R u91 Z1393 91),Z2361,Z3434⟩,⟨(R Z613 u108 108),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u121 Z2516 121),Z3710⟩,⟨Z925,(R u37 Z1911 37),(R u56 (R u52 Z2860 52) 56),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3937,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u52 Z1005 52),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨⟨(R Z272 u5 5),Z4017,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u56 (R u32 Z1200 32) 56),(R Z2220 u108 108),Z3260⟩,⟨⟨Z500,Z4136,Z500,Z500⟩,(R u85 Z1488 85),Z2385,Z3512⟩,⟨Z698,Z1755,(R Z2645 u116 116),Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3956,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1062 85),(R u56 Z2025 56),(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z374 u16 16),Z4040,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1288,(R u101 Z2317 101),Z3321⟩,⟨⟨Z521,Z4157,Z521,Z521⟩,Z1519,Z2409,Z3602⟩,⟨Z814,Z1809,(R u101 (R u85 Z2736 85) 101),Z3865⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3976 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u121 Z2093 121),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z447 65),Z4088,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1369 91),Z2345,Z3378⟩,⟨(R (R Z586 u16 16) u28 28),(R u32 Z1562 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3649⟩,⟨Z883,(R u101 Z1890 101),Z2806,Z3886⟩⟩,⟨⟨⟨Z175,Z3999,Z175,Z175⟩,(R u85 Z1157 85),(R (R Z2164 u108 108) u122 122),Z3211⟩,⟨⟨Z476,Z4118,Z476,Z476⟩,(R u91 Z1428 91),Z2367,Z3445⟩,⟨(R Z617 u108 108),(R u37 (R u1 Z1672 1) 37),Z2560,Z3718⟩,⟨Z930,(R u101 Z1932 101),(R u56 (R u52 Z2871 52) 56),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3922,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z962 u27 27),(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨Z181,Z4004,Z181,Z181⟩,(R u85 Z1169 85),Z2170,Z3239⟩,⟨⟨Z484,Z4124,Z484,Z484⟩,Z1436,Z2372,Z3456⟩,⟨Z650,(R u101 (R u65 Z1704 65) 101),(R (R Z2589 u116 116) u122 122),Z3742⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3942,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1037 u116 116),(R u101 Z1986 101),(R u121 Z3027 121)⟩,⟨⟨Z291,Z4025,Z291,Z291⟩,(R (R Z1230 u96 96) u120 120),(R u37 Z2281 37),Z3293⟩,⟨⟨Z505,Z4142,Z505,Z505⟩,(R u32 Z1501 32),Z2390,Z3521⟩,⟨Z719,Z1765,(R u56 (R u52 Z2652 52) 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3962 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2048 100),Z3105⟩,⟨⟨Z404,Z4045,Z404,Z404⟩,(R (R Z1312 u28 28) u58 58),Z2330,Z3327⟩,⟨⟨(R Z538 u27 27),Z4165,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1543,Z2420,Z3615⟩,⟨(R (R Z826 u79 79) u96 96),(R u100 Z1848 100),(R u56 Z2764 56),Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u121 Z2109 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z462,Z4093,Z462,Z462⟩,(R u91 Z1381 91),Z2351,Z3417⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u91 Z1597 91),Z2477,Z3666⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2824,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3929,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z970 91),Z1957,(R u121 Z2935 121)⟩,⟨⟨(R u100 Z185 100),Z4008,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u32 Z1187 32),(R (R Z2194 u44 44) u59 59),Z3245⟩,⟨⟨Z491,Z4128,Z491,Z491⟩,(R u21 Z1455 21),Z2376,Z3488⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1735 u36 36),Z2594,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u116 116),(R u101 Z1997 101),(R u121 Z3037 121)⟩,⟨⟨(R Z298 u69 69),Z4029,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),(R u37 Z2291 37),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z510,Z4147,Z510,Z510⟩,(R u32 Z1511 32),Z2395,Z3563⟩,⟨Z740,(R u100 Z1796 100),(R u56 (R u52 Z2660 52) 56),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3968 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1079 21),(R Z2061 u120 120),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z421 1),Z4081,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1325,Z2336,Z3337⟩,⟨Z547,(R Z1547 u96 96),Z2435,Z3619⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u100 Z1867 100) u116 116),Z2778,Z3878⟩⟩,⟨⟨⟨Z147,Z3990,Z147,Z147⟩,(R u21 Z1131 21),(R (R Z2138 u44 44) u58 58),Z3199⟩,⟨⟨Z469,Z4100,Z469,Z469⟩,(R u91 Z1390 91),Z2356,Z3428⟩,⟨Z599,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2485,Z3680⟩,⟨Z922,(R u37 Z1908 37),(R Z2853 u120 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z982 91),(R u37 Z1961 37),(R u121 Z2939 121)⟩,⟨⟨Z247,Z4014,Z247,Z247⟩,(R u32 Z1196 32),(R Z2217 u108 108),Z3257⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,(R u85 Z1481 85),Z2381,Z3505⟩,⟨Z690,(R u100 Z1752 100),(R Z2641 u116 116),Z3761⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3953,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 Z2019 56),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4036,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2310 101),Z3318⟩,⟨⟨Z516,Z4152,Z516,Z516⟩,(R u32 Z1515 32),Z2401,Z3569⟩,⟨(R Z747 u16 16),(R u100 Z1800 100),(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩,⟨⟨⟨Z113,(R Z3973 u79 79),Z113,Z113⟩,(R u21 Z1083 21),(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z441 65),Z4085,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1338 u122 122),Z2342,Z3351⟩,⟨(R Z560 u79 79),(R u32 Z1556 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3639⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),Z2799,Z3882⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3996,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1144 21),(R (R Z2143 u44 44) u58 58),(R Z3207 u122 122)⟩,⟨⟨Z473,Z4115,Z473,Z473⟩,(R u91 Z1422 91),Z2362,Z3436⟩,⟨(R Z614 u108 108),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2537,Z3713⟩,⟨Z927,(R u37 Z1912 37),(R u56 Z2863 56),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3938,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1010 u28 28),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨⟨Z284,Z4020,Z284,Z284⟩,(R u56 Z1201 56),(R Z2221 u108 108),Z3261⟩,⟨⟨Z501,Z4138,Z501,Z501⟩,(R u85 Z1490 85),Z2386,Z3514⟩,⟨Z700,Z1756,Z2646,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1064 85),(R u56 Z2031 56),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨Z399,Z4041,Z399,Z399⟩,Z1305,(R u101 Z2320 101),Z3322⟩,⟨⟨Z525,Z4158,Z525,Z525⟩,Z1525,Z2411,Z3608⟩,⟨Z816,Z1810,(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3978 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),(R u121 Z2096 121),Z3155⟩,⟨⟨(R u65 Z450 65),Z4089,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1370 91),Z2346,Z3380⟩,⟨(R (R Z587 u16 16) u44 44),(R u32 Z1563 32),Z2464,Z3651⟩,⟨Z894,(R u101 Z1891 101),(R u56 Z2811 56),Z3895⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4000,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1158 85),(R (R Z2166 u108 108) u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z477,Z4119,Z477,Z477⟩,(R u91 Z1429 91),Z2368,Z3446⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),(R Z2566 u58 58),Z3719⟩,⟨Z932,(R u101 Z1933 101),(R u56 (R u52 Z2872 52) 56),Z3918⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
