import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2753221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369446043676) (lf 57349) (lf 57349)) (lf 55528894341157) (lf 1695823) (lf 1135037413527748780)) (node (node (lf 112710479126669) (lf 126459138850916) (lf 112710479126669) (lf 112710479126669)) (lf 1433773) (lf 990910679573102740) (lf 8255135803)) (node (lf 117108525703317) (lf 3557187603) (lf 121510733455517) (lf 3227925)) (node (lf 981886983818403986) (lf 12819325111) (lf 56631493189671) (lf 3342673))) (node (node (node (lf 9463472261) (lf 117659019165736) (lf 9463472261) (lf 9463472261)) (lf 1026915284316102788) (lf 1712209) (lf 16040714415)) (node (lf 6493974569610265067656) (lf 15906218149) (lf 118211594469526) (lf 141304224653501)) (node (lf 47832446984199) (lf 29140413874196) (lf 53332690034775) (lf 3195173)) (node (lf 103914386137229) (lf 55531042021381) (lf 62129454243941) (lf 3309923))) (node (node (node (lf 4765048839) (lf 116560447045686) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 1080987069898670224) (lf 132507057856689)) (node (lf 12013723795) (lf 16040468655) (lf 1794139) (lf 16779165886)) (node (lf 12282159239) (lf 105015642742935) (lf 1153045214430691536) (lf 3326251)) (node (lf 87971266216078) (lf 118211393151111) (lf 136905372803301) (lf 3195259))) (node (node (node (lf 9740061023700435124228) (lf 123159530176596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 468400752277372964) (lf 1744981) (lf 2056419)) (node (lf 46732801155093) (lf 7583703085) (lf 53332555767885) (lf 3227907)) (node (lf 119307817394313) (lf 16845856923) (lf 59930162274341) (lf 3342661)) (node (lf 10805813401) (lf 7315529805) (lf 68726792429613) (lf 131951059927056)))) (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (lf 10773348927599370608644) (lf 6375989319) (lf 61029808201775)) (node (node (lf 9731956871) (lf 131956831289446) (lf 9731956871) (lf 9731956871)) (lf 1417261) (lf 52232641372183) (lf 16980598971)) (node (lf 99516339626117) (lf 11289668611578937106450) (lf 123709890928797) (lf 3211543)) (node (lf 144131132739452940) (lf 12819292335) (lf 468430992672604198) (lf 3244381))) (node (node (node (lf 11074117765) (lf 131952670539816) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 53331750395921) (lf 62129856716849)) (node (lf 7674638256168252850312) (lf 8707709976289488437388) (lf 136904298930391) (lf 1153060609606910140)) (node (lf 10268893331) (lf 99517749035156) (lf 1843297) (lf 3326245)) (node (lf 8117414157133615939724) (lf 117111747289221) (lf 62129454243881) (lf 3244397))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 127005875364007) (lf 6107603027) (lf 9445818464107210014896)) (node (lf 1220629) (lf 12819226767) (lf 6376087635) (lf 17249018097)) (node (lf 1253401) (lf 104465886920854) (lf 1153045214162190496) (lf 3309875)) (node (lf 104463940632718) (lf 126457663250566) (lf 1117024664621465828) (lf 3342715))) (node (node (node (lf 92919001325703) (lf 136353669906516) (lf 92919001325703) (lf 92919001325703)) (lf 128104447402149) (lf 46734747664404) (lf 1859763)) (node (lf 46732801122309) (lf 91882494582086001678942224) (lf 53332555702301) (lf 3318163)) (node (lf 972861642219094152) (lf 139100906021021) (lf 486445941139210276) (lf 3260743)) (node (lf 15100813465) (lf 7315628109) (lf 139104396091621) (lf 92369177608216)))) (node (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 6375989263) (lf 16175194343)) (node (node (lf 13892722831) (lf 138554572243056) (lf 13892722831) (lf 13892722831)) (lf 3020201997) (lf 51682885550102) (lf 68727732019293)) (node (lf 7822122132367603810436) (lf 12550856883) (lf 139103053717709) (lf 3162395)) (node (lf 103914654638235) (lf 4161142816) (lf 127008828350631) (lf 3211615))) (node (node (node (lf 13221798021) (lf 116560312827956) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 123709085573265) (lf 508967238012370992)) (node (lf 3422724115) (lf 7449485359) (lf 123709622493337) (lf 17249034479)) (node (lf 12282175639) (lf 34638307680279) (lf 53332622934096) (lf 3260711)) (node (lf 10805797007) (lf 125358017388676) (lf 66527500738601) (lf 3211631))) (node (node (node (lf 13356032135) (lf 1753174) (lf 13356032135) (lf 13356032135)) (lf 1035923583082487942) (lf 12470404365078758055954) (lf 9445818463007429755056)) (node (lf 29139004465171) (lf 1450033) (lf 16846119067) (lf 141304224751841)) (node (lf 18143619751945) (lf 8254906427) (lf 194620404039779) (lf 3309887)) (node (lf 53328528777241) (lf 181425459019852) (lf 1117024664621449384) (lf 98965710602256))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 121510599237829) (lf 140754200363224)) (node (lf 86321931657363) (lf 97318390276241) (lf 68725718556701) (lf 3211529)) (node (lf 1270064576834273307) (lf 139100905906333) (lf 130307497435301) (lf 3195211)) (node (lf 123705863938193) (lf 15906513101) (lf 139104396091565) (lf 116558433779736)))) (node (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 16040714439) (lf 132507191861423)) (node (lf 927837190414786694) (lf 12685025453) (lf 118761685926086) (lf 68727664902236)) (node (lf 30238247673863) (lf 1482805) (lf 9298167940976811344076) (lf 3211553)) (node (lf 103914386186381) (lf 4161142816) (lf 1044962122311188646) (lf 3342687))) (node (node (node (lf 2617319431) (lf 131953475846196) (lf 2617319431) (lf 2617319431)) (lf 10847144912193109417990) (lf 132505178579089) (lf 132507192107217)) (node (lf 5570224147) (lf 4058562945784431820814) (lf 1008925627905638552) (lf 17181917422)) (node (lf 118209782161559) (lf 34088551858198) (lf 123709890961617) (lf 3195179)) (node (lf 10403111055) (lf 56630687883271) (lf 128108608659625) (lf 3309935))) (node (node (node (lf 22541666164743) (lf 1966192) (lf 22541666164743) (lf 22541666164743)) (lf 26940786663433) (lf 14698602707) (lf 811091)) (node (lf 29139004497941) (lf 7583703087) (lf 68725987057755) (lf 3162371)) (node (lf 17593863929864) (lf 16845873339) (lf 59930162520133) (lf 3195205)) (node (lf 53328528744465) (lf 14631420108) (lf 62129722662957) (lf 117657408552976))) (node (node (node (lf 9887797121271134789636) (lf 126458870415456) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 385069) (lf 990910679573217476) (lf 140754200363224)) (node (lf 117108525670547) (lf 1080961229026328744) (lf 123709890978005) (lf 3244301)) (node (lf 14698127515) (lf 1564735) (lf 1062975421309026468) (lf 3342667)) (node (lf 55528357437477) (lf 13758931085) (lf 130307497500845) (lf 126454038577176))))) (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 5436465223) (lf 1957999)) (node (node (lf 95118293049477) (lf 131956697071716) (lf 95118293049477) (lf 95118293049477)) (lf 1532077) (lf 1761367) (lf 1702428837122097210)) (node (lf 99516071190661) (lf 3959873587) (lf 139103053766813) (lf 3277077)) (node (lf 1286173) (lf 12819325111) (lf 61029808136231) (lf 3162451))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 62128917192783) (lf 1080995317645164718)) (node (lf 7674566190327676371080) (lf 12684992653) (lf 123709622509781) (lf 141304224522429)) (node (lf 10256632912558071889926) (lf 3557064724) (lf 53332690001999) (lf 3227941)) (node (lf 6936696433977169445004) (lf 1459212463857246212) (lf 66527500755045) (lf 3342691))) (node (node (node (lf 10134560903) (lf 117659958689846) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 1080987069898653840) (lf 141303419347121)) (node (lf 14161207443) (lf 12819226791) (lf 6376104027) (lf 17249050873)) (node (lf 14429642887) (lf 104465887019174) (lf 1013430876934635680) (lf 3178801)) (node (lf 104464343318678) (lf 127007486173319) (lf 132506789388457) (lf 3219847))) (node (node (node (lf 9740061028098481635332) (lf 125358553464916) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 468396903785332744) (lf 51132995510293) (lf 2056403)) (node (lf 29139004465157) (lf 3288670225) (lf 68725987057749) (lf 3252619)) (node (lf 720660063086346376) (lf 9224227824150620029082) (lf 486445941139456068) (lf 3162439)) (node (lf 10805813393) (lf 6241755205) (lf 13429734148748914294828) (lf 136349106503696)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 7449731143) (lf 1648379043718676558)) (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 3288703013) (lf 51682885648454) (lf 2056411)) (node (lf 117108525670533) (lf 12282405043) (lf 139103322218701) (lf 3277079)) (node (lf 414348759850500116) (lf 1564855) (lf 495453140528185382) (lf 3277149))) (node (node (node (lf 13221601413) (lf 138549740404776) (lf 13221601413) (lf 13221601413)) (lf 30239321546759) (lf 62128917192721) (lf 62129722499121)) (node (lf 7674638256168252833928) (lf 1433647) (lf 123709622509721) (lf 1153060609606779068)) (node (lf 100615582834835) (lf 846776247694688404) (lf 53332690051153) (lf 3162407)) (node (lf 8117414155484147122316) (lf 125907840311429) (lf 66527500754985) (lf 3260781))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 127005338427527) (lf 5704933395) (lf 8892402629997261095088)) (node (lf 15944596496403) (lf 16040583343) (lf 8255168603) (lf 17249018081)) (node (lf 18143619768341) (lf 855784546461073558) (lf 9445746396616225063072) (lf 3162431)) (node (lf 1318945) (lf 647245) (lf 1080992019110461608) (lf 83572547584016))) (node (node (node (lf 84122371432581) (lf 138552693194836) (lf 84122371432581) (lf 84122371432581)) (lf 128104447385737) (lf 50583239688212) (lf 1728691)) (node (lf 83417800140907063963435012) (lf 97318524493969) (lf 68725987057693) (lf 3326211)) (node (lf 972865490711134344) (lf 103915996946589) (lf 130307766132933) (lf 3293511)) (node (lf 15100813457) (lf 7315496973) (lf 132507057823949) (lf 98966247473176)))) (node (node (node (node (lf 872488965) (lf 131951865233436) (lf 872488965) (lf 872488965)) (lf 125906229469349) (lf 14027448519) (lf 132507192058031)) (node (lf 11745222791) (lf 7315234853) (lf 119311441748119) (lf 68727664902236)) (node (lf 1237015) (lf 12282388627) (lf 121510330736797) (lf 3195163)) (node (lf 121506840682651) (lf 507952) (lf 131407143297191) (lf 3277151))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540137479) (lf 132505178595473) (lf 508966138500743216)) (node (lf 5570207763) (lf 4228243495) (lf 136903762026649) (lf 17249034431)) (node (lf 14429659287) (lf 30239992635415) (lf 53332622934048) (lf 3309863)) (node (lf 12819112091) (lf 1630279) (lf 66528037642281) (lf 3244399))) (node (node (node (lf 7305658333200028598407) (lf 1835104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1035927981531652230) (lf 14430150867) (lf 1007715)) (node (lf 46731190509587) (lf 3288719401) (lf 1126020867820241050) (lf 141304224686305)) (node (lf 17593863946260) (lf 549473243359494170) (lf 15504023779) (lf 3326271)) (node (lf 2214830097) (lf 1695949) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 756688309476966532) (lf 131955757547606) (lf 756688309476966532) (lf 756688309476966532)) (lf 1044928033423917192) (lf 121510599237781) (lf 17181909224)) (node (lf 99516071190675) (lf 132503030833321) (lf 105180088500219139439820828) (lf 3227913)) (node (lf 1270064576834265106) (lf 851282596235411612) (lf 1062977070778040516) (lf 3244363)) (node (lf 123705863905425) (lf 14027432077) (lf 132507057627309) (lf 117657945423896)))) (node (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 13893165199) (lf 16040911055)) (node (lf 44533509398537) (lf 15906250925) (lf 118761685926038) (lf 8389492828)) (node (lf 47830433718279) (lf 29140480991253) (lf 8265136760400524181660) (lf 3244321)) (node (lf 121508719730843) (lf 393248) (lf 1071984270166769830) (lf 3162467))) (node (node (node (lf 4764803079) (lf 136351522422836) (lf 4764803079) (lf 4764803079)) (lf 100617059377319) (lf 132506252353681) (lf 132507192074417)) (node (lf 3025491222364862709779) (lf 11879702695) (lf 1117012018962530456) (lf 140754267521214)) (node (lf 12282159251) (lf 30239925518358) (lf 123709890961569) (lf 3244331)) (node (lf 12819062927) (lf 1468220762757849094) (lf 136905372803303) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 2031736) (lf 22541666164741) (lf 22541666164741)) (lf 26940786647049) (lf 14430134419) (lf 811059)) (node (lf 46731190542357) (lf 3288703017) (lf 53332555816989) (lf 3187075)) (node (lf 88520954929301) (lf 12819325083) (lf 59930162520101) (lf 3227973)) (node (lf 6509830169) (lf 1679437) (lf 68727060930637) (lf 123154966773776))) (node (node (node (lf 86321394720901) (lf 131956428636256) (lf 86321394720901) (lf 86321394720901)) (lf 483373) (lf 990910679573217428) (lf 2056315)) (node (lf 117110136283283) (lf 1466419) (lf 139103322218715) (lf 3293453)) (node (lf 120407060603027) (lf 4228341815) (lf 1062977070777794724) (lf 3178833)) (node (lf 29139809902597) (lf 15906611405) (lf 139104127393965) (lf 131951596797976))))) (node (node (node (node (node (lf 155655) (lf 100066027552796) (lf 155655) (lf 155655)) (lf 10773348923201055662084) (lf 6376005711) (lf 62129856897103)) (node (node (lf 112711552966797) (lf 136354743648356) (lf 112711552966797) (lf 112711552966797)) (lf 1532079) (lf 52232641470535) (lf 2072827)) (node (lf 117108257235077) (lf 3691405331) (lf 123709890928845) (lf 3293461)) (node (lf 18143888236565) (lf 1564859) (lf 495453140528414790) (lf 3178845))) (node (node (node (lf 11074084997) (lf 125355600674856) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 53331750412305) (lf 1974385)) (node (lf 7674638247921714299016) (lf 15906349229) (lf 136903762043093) (lf 139104127525053)) (node (lf 10256777027746147745798) (lf 103366241173668) (lf 1576312652513886286) (lf 3260709)) (node (lf 8117288054694580748428) (lf 1459221259950268420) (lf 57731273498665) (lf 3178861))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 1728595) (lf 141303419314353)) (node (lf 12013756563) (lf 11745419407) (lf 6241869907) (lf 17249050865)) (node (lf 14429905047) (lf 104465887019158) (lf 1153045214430691488) (lf 3211569)) (node (lf 104464343318670) (lf 127008023044231) (lf 136904835899561) (lf 3277179))) (node (node (node (lf 84122371432583) (lf 126458065109076) (lf 84122371432583) (lf 84122371432583)) (lf 468400752277372936) (lf 50583239802948) (lf 2056371)) (node (lf 46731190509573) (lf 7583703081) (lf 53332555767837) (lf 3260675)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 486445941139456036) (lf 3211591)) (node (lf 15100813469) (lf 7315497029) (lf 13429788193594314162220) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 95119098552453) (lf 5302181903) (lf 1648379043718479918)) (node (node (lf 113809185431687) (lf 138553901154406) (lf 113809185431687) (lf 113809185431687)) (lf 3288702989) (lf 51682885648406) (lf 2056379)) (node (lf 117110136348821) (lf 12550840499) (lf 123709890863261) (lf 3293463)) (node (lf 414348759850500108) (lf 1564847) (lf 131407277777095) (lf 3293533))) (node (node (node (lf 11074183301) (lf 100067638165556) (lf 11074183301) (lf 11074183301)) (lf 56628540153895) (lf 12396716465226540220432) (lf 508967238281003088)) (node (lf 1204243) (lf 3288719399) (lf 136903762043033) (lf 1139548160517701820)) (node (lf 118207768879251) (lf 103366241058964) (lf 53332690051105) (lf 3211559)) (node (lf 8117414157133615890572) (lf 125908377182341) (lf 66528037642341) (lf 3309933))) (node (node (node (lf 11208417415) (lf 138550679928886) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 6107619411) (lf 9445818464107209818288)) (node (lf 29138736029715) (lf 16040452239) (lf 6376087579) (lf 17248952545)) (node (lf 13745439023113) (lf 4228341811) (lf 1859683) (lf 3211583)) (node (lf 18143888220177) (lf 745549) (lf 1117020816129425576) (lf 85771570872336))) (node (node (node (lf 92918464454789) (lf 123159664394326) (lf 92918464454789) (lf 92918464454789)) (lf 792726454291169416) (lf 121510330785989) (lf 137454121795762)) (node (lf 83418980732527781374738436) (lf 132503030849705) (lf 68725718556749) (lf 3350935)) (node (lf 972865490711117960) (lf 139100905971885) (lf 130307766132901) (lf 3342663)) (node (lf 88521223381137) (lf 14027432133) (lf 132507057823917) (lf 100065759117336)))) (node (node (node (node (lf 1409359877) (lf 136349911810076) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 16040730831) (lf 16175194319)) (node (lf 13892706439) (lf 486415151055273996) (lf 119311441649815) (lf 8389607532)) (node (lf 30238247673875) (lf 12550824083) (lf 139103053717661) (lf 3244315)) (node (lf 86322065875085) (lf 507936) (lf 1071984270166999238) (lf 3293535))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 10846928735012546469894) (lf 132506252353741) (lf 132507192107241)) (node (lf 1812127763) (lf 7449468967) (lf 136904298930329) (lf 17248936127)) (node (lf 100615582834823) (lf 34638307581975) (lf 53332622835744) (lf 3326247)) (node (lf 10805764239) (lf 56630687948871) (lf 132506789404901) (lf 3260783))) (node (node (node (lf 1122313) (lf 1867876) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 14698586323) (lf 1007699)) (node (lf 46732801122323) (lf 26941189333009) (lf 1810525) (lf 141303956250849)) (node (lf 13745371906056) (lf 12819341499) (lf 15436906723) (lf 3350935)) (node (lf 6509830173) (lf 1794253) (lf 68727060930661) (lf 1179664))) (node (node (node (lf 9887797112474236461060) (lf 136353804124246) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1044931881915957384) (lf 119311307415701) (lf 17181909208)) (node (lf 117108257235091) (lf 132503030833297) (lf 105181121531399715726917660) (lf 3326217)) (node (lf 10537361555) (lf 1135011022429913260) (lf 1062977070778040484) (lf 3260747)) (node (lf 1351717) (lf 14832738501) (lf 139104127590605) (lf 123155503644696)))) (node (node (node (node (lf 4630683653) (lf 1376296) (lf 4630683653) (lf 4630683653)) (lf 125906229436549) (lf 16040714383) (lf 16040911023)) (node (lf 2951623176328392572936) (lf 12684992677) (lf 972895731106496662) (lf 141304224768221)) (node (lf 47832447000599) (lf 3557179428) (lf 9298167940976811278492) (lf 3293473)) (node (lf 103914654638229) (lf 1613893) (lf 1071983720075411622) (lf 3195235))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 1080987069898670284) (lf 141303419347177)) (node (lf 10134659219) (lf 12819243183) (lf 1117015867454570648) (lf 17181917374)) (node (lf 14429642899) (lf 34088551759894) (lf 141302345441489) (lf 3260715)) (node (lf 12819030159) (lf 1468229558850871302) (lf 132506789404841) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 2064508) (lf 22541666230281) (lf 22541666230281)) (lf 57727649128485) (lf 14698569875) (lf 679987)) (node (lf 29138736029701) (lf 26941055115281) (lf 68725718605909) (lf 3195139)) (node (lf 119307280507029) (lf 16845889723) (lf 55531981545509) (lf 3260741)) (node (lf 6509830161) (lf 5436448837) (lf 68727060930605) (lf 125353990062096))) (node (node (node (lf 95117487743109) (lf 136354475212896) (lf 95117487743109) (lf 95117487743109)) (lf 483375) (lf 972894631594852500) (lf 8389615707)) (node (lf 86321931657349) (lf 3691421747) (lf 123709890977949) (lf 3178773)) (node (lf 12550627475) (lf 4228309039) (lf 1892455) (lf 3211601)) (node (lf 55528894308389) (lf 15906480269) (lf 1080994217999302828) (lf 136349643374616))))) (node (node (node (node (node (lf 141838207991812) (lf 1277980) (lf 141838207991812) (lf 141838207991812)) (lf 10773348927599102173188) (lf 7449747535) (lf 62129856897071)) (node (node (lf 918828892453707908) (lf 138553766936676) (lf 918828892453707908) (lf 918828892453707908)) (lf 12483674284) (lf 47834326425623) (lf 16980599003)) (node (lf 117110136316053) (lf 3959840787) (lf 139103322218709) (lf 3326229)) (node (lf 51129505521685) (lf 12819292335) (lf 495453140528414758) (lf 3195229))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 25841275035655) (lf 62128917192781) (lf 62129856946225)) (node (lf 7674638256168252850316) (lf 15906218125) (lf 119311441764505) (lf 1153060609606910172)) (node (lf 10256777044238822162438) (lf 103366241173652) (lf 1576312102422495310) (lf 3309861)) (node (lf 8117414157133615939732) (lf 125908377247941) (lf 66528037642343) (lf 3195245))) (node (node (node (lf 13355786375) (lf 125356540198966) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 5839167571) (lf 9445818464107210014928)) (node (lf 7748434236364146507923) (lf 16040452263) (lf 8255152219) (lf 17249050849)) (node (lf 118209782145159) (lf 100617260679318) (lf 1153045214430625952) (lf 3227955)) (node (lf 104464343285902) (lf 117661570228358) (lf 136905372803241) (lf 3309947))) (node (node (node (lf 92918464454791) (lf 131955623329876) (lf 92918464454791) (lf 92918464454791)) (lf 468400752277356552) (lf 50583239802900) (lf 1859795)) (node (lf 46732801187861) (lf 7583703057) (lf 68725987057741) (lf 3293443)) (node (lf 972865490711134356) (lf 139100906021045) (lf 468429893160960036) (lf 3227975)) (node (lf 10805780625) (lf 5167947789) (lf 13429788191944442740780) (lf 85772107743256)))) (node (node (node (node (lf 9798992004) (lf 125354795368476) (lf 9798992004) (lf 9798992004)) (lf 125905692598437) (lf 7449862223) (lf 1648378493358686254)) (node (node (lf 11745239183) (lf 136355548954736) (lf 11745239183) (lf 11745239183)) (lf 7315267629) (lf 47834259308566) (lf 2072701)) (node (lf 117110136283269) (lf 12148170899) (lf 139103322218653) (lf 3326231)) (node (lf 414348759850450956) (lf 4228259873) (lf 128108608413863) (lf 3342685))) (node (node (node (lf 13221666949) (lf 1474612) (lf 13221666949) (lf 13221666949)) (lf 56627600613383) (lf 132506252353743) (lf 508967238281003056)) (node (lf 1543675923) (lf 4228259887) (lf 136904298930389) (lf 1153060608667254972)) (node (lf 10268893319) (lf 1499191) (lf 53332689952801) (lf 3227943)) (node (lf 10805797015) (lf 116561924366468) (lf 62129454227497) (lf 3342701))) (node (node (node (lf 13355901063) (lf 1736788) (lf 13355901063) (lf 13355901063)) (lf 819750800968704134) (lf 5839151123) (lf 9445818464106941382832)) (node (lf 46730922074131) (lf 8781505959783715618958) (lf 16846135515) (lf 141304224751857)) (node (lf 18143619768329) (lf 4228341787) (lf 6913040483) (lf 3277119)) (node (lf 2214830105) (lf 745551) (lf 1117024664621465768) (lf 92368640737296))) (node (node (node (lf 92919001325701) (lf 125358687682646) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957412) (lf 117112149942421) (lf 2039929)) (node (lf 83418980840616371454885892) (lf 132503030849681) (lf 51132995575837) (lf 3178761)) (node (lf 1270064574820999186) (lf 139100905971869) (lf 128108474179749) (lf 3162443)) (node (lf 123705863938201) (lf 14832771277) (lf 139104396091597) (lf 1245208)))) (node (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 14027448463) (lf 16175194287)) (node (lf 13892968591) (lf 11879686309) (lf 118211661586583) (lf 8389607516)) (node (lf 47830433718291) (lf 837769598330101906) (lf 139103053652125) (lf 3326235)) (node (lf 103914386186389) (lf 4161142816) (lf 1071984270166999206) (lf 3318163))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 10847144907794660253702) (lf 123709085556881) (lf 141303419363565)) (node (lf 3422740499) (lf 7449600047) (lf 1117015867454570708) (lf 16846282943)) (node (lf 118207768879239) (lf 34088551858214) (lf 53332488618016) (lf 3162411)) (node (lf 12819112087) (lf 56630151012359) (lf 136904835916005) (lf 3285391))) (node (node (node (lf 13745036271623) (lf 1884262) (lf 13745036271623) (lf 13745036271623)) (lf 26940786663461) (lf 14295916691) (lf 1007667)) (node (lf 15944596496389) (lf 3288719377) (lf 53332555817045) (lf 1157563659344281824)) (node (lf 17593863946248) (lf 12685107355) (lf 1876069) (lf 3178821)) (node (lf 2214797329) (lf 1794255) (lf 62129722662989) (lf 116557896908816))) (node (node (node (lf 9887797121270329483268) (lf 125359358771296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1044931881915941000) (lf 121510330671253) (lf 16712007896)) (node (lf 99516339626131) (lf 132503030800529) (lf 105181121517887267174711324) (lf 3178765)) (node (lf 12550643867) (lf 1135011022429847708) (lf 1044961022799544484) (lf 3293515)) (node (lf 29140078370853) (lf 15906480325) (lf 139104127590573) (lf 125354526933016)))) (node (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 810742502202318980) (lf 1071971074416623758) (lf 131407143362735)) (node (lf 2951695233922430500872) (lf 11611185293) (lf 118761685827734) (lf 139105067180221)) (node (lf 47832446984211) (lf 3557179412) (lf 9298154428528259072156) (lf 3178789)) (node (lf 121508719763613) (lf 55531042086981) (lf 1908841) (lf 3228003))) (node (node (node (lf 4764917767) (lf 1490998) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 1080978823360118928) (lf 132507057856721)) (node (lf 14161191059) (lf 11879702671) (lf 1117015867454554264) (lf 17181819070)) (node (lf 118209782145171) (lf 100617327796375) (lf 141302345441441) (lf 3309867)) (node (lf 855771900466610318) (lf 127008023109831) (lf 136904835915945) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 117661971955796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 216195324652584968) (lf 981902380739747986) (lf 67076786634802)) (node (lf 46730922074117) (lf 3288702993) (lf 51133398294557) (lf 3219847)) (node (lf 119307280507017) (lf 12550824091) (lf 59930430971973) (lf 3293509)) (node (lf 10625756950164750401552) (lf 6241787981) (lf 68726792429645) (lf 126453501706256))) (node (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 163831125229612) (lf 990909030104334484) (lf 8389615675)) (node (lf 99516339658901) (lf 3959857203) (lf 139103053766869) (lf 3195157)) (node (lf 14698373275) (lf 1432179320012849198) (lf 57731273252903) (lf 3293521)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 1135039063399170220) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x224e1da85230915 0x225642485a71095 0x19444bc06b001d 0x85c1b5832c9133) (w 0xc2c1a2489b8212 0x424108832c913b 0x2286223848c913f 0x228e349865508c9)) (q (w 0xbf4452c0e1063d 0x162432d833a914f 0x22ae07081529153 0x22b602c805b000d) (w 0x165a457c2cd0131 0x4740a948b18cd2 0x84c10585fc9167 0x19ac23783f70656))) (q (q (w 0x22de33186b8916b 0x11ec2f4802f0761 0x115434386a708f2 0x22ee32e848c9173) (w 0xbc45ec0f9001d 0x11ea45fc47908f6 0x230e35388c18cc6 0x1a9a462c2fd0671)) (q (w 0x111c23348c78d0a 0x232e099849a9193 0x3cc466c103001d 0x2346097800e919f) (w 0x235603d88d38252 0x197446bc0d9063d 0x1cc63db873091b3 0x20e441e85e91069)))) (q (q (q (w 0x23760f4816a91b7 0x213a46fc54f0b09 0x238e42d88e18966 0x12d442948e58fde) (w 0x23a63f788e790b6 0xb3a475c10708f5 0x1f0c3b848ed8c2e 0x1eae3db87aa91df)) (q (w 0x1aaa478c6850d55 0x23ce363868506da 0x19c247ac38d050d 0x169c31848f78d86) (w 0x214c255885091f3 0x23f61c5834891f7 0x1aa247fc38b0689 0xc2c47f49018d0a))) (q (q (w 0x241610582869207 0x21da483c6c711e1 0x1f0c38949098b46 0x242e38481228e27) (w 0x20220dfc1e1037d 0x492486c803020e 0x7840e0490f8e12 0x244e17e83209223)) (q (w 0x135448ac5d30d59 0x2466361885c922f 0x213c48dc107105d 0x247e2f486ae923b) (w 0xcda374c6e90e19 0x1e5c3bb470d8446 0x248613f83d10e7e 0xc9a491c617050d))))) (q (q (q (q (w 0x249e07d8925861e 0x1d02494c0fb001d 0x11ea3a0c27f0dda 0x9041a4492b88a6) (w 0x24be32d8566925b 0xa1a498c36f0d55 0xde41cc49338d12 0x3fc0808830926b)) (q (w 0x145423d4831921a 0x140428983d8921b 0x1c3e376870e926f 0x1aba49cc297050d) (w 0x214249dc5170bde 0x16b43fb493d895a 0x90c2cd493f8ff6 0x250e1b783269283))) (q (q (w 0xa1a4a2c23b0691 0x19ac23f49478706 0x1b0c33949498656 0x253622384689297) (w 0xd1a4a7c1ef02c9 0x1a1c26949518cd6 0x255628183d892a7 0x9fa4abc65d08d1)) (q (w 0x7a42a4473f8e7e 0x256e287893092b3 0xf624aec1790381 0x5ec269495f87ea) (w 0x13ac0c7417b88ba 0x250e185894288bb 0x258609a812b001d 0xc7a4b1c3bf10a1)))) (q (q (q (w 0x13ac34b496585fa 0x22fe49b88be92cf 0x24a24b4c1fd0645 0x25b6417896b821e) (w 0x25be08280f5001d 0xe6a4b8c2e50731 0x3c400749738396 0x17fa4bbc0fd12eb)) (q (w 0x197418f497987ee 0x25f605e800e92f7 0x1441e38453117d 0x260634286b892ff) (w 0x1cec4c1c7bd0dc1 0xa842ff4985800e 0x9da4c3c5730aee 0x26262ff829b0542))) (q (q (w 0x262e1b3836d050d 0xf4400389830ee5 0x263600f82629307 0x1c36e86df1215) (w 0x263e27385308dbf 0xca24c8c6650d81 0xeb44c34993920a 0x265e09d800e932b)) (q (w 0x1dca4ccc2fd0639 0x194c2b2499b8f7a 0x267e1858328933b 0x26860bc850309a5) (w 0xcda4d1c30d050d 0xbf419b49a58cb6 0xda41b88286934f 0x255628b89549353)))))) (q (q (q (q (q (w 0x1baa4d5c1fd0acd 0xc3c06346eb8dda 0xa6c32189788ddb 0x84c2ba82770aee) (w 0x119432c85628c87 0xe0414e8286935b 0xc2c44e8329064e 0x42407b800e935f)) (q (w 0x26ce188866c9363 0x26d6232839d0ae5 0x250a492c0f71249 0x7f413049b781ee) (w 0xc4414349b98b5e 0x26f608489429377 0x119a4dfc6870cd9 0x14ca4e0c4e501ce))) (q (q (w 0x138c34b49c383b6 0x104c2f983d8938b 0x27124e3c64f0c92 0xa6c32349c98cf6) (w 0x129433849cb8c9e 0x273e0ed8394939b 0x272c30049d186f2 0x1a3414349d38c8e)) (q (w 0x275e172881c93ab 0x177434a49d98736 0x27760ed89d893b7 0x14d24efc2d10735) (w 0x36c40149e18856 0x2796210853693c7 0x1a4a4f3c58f0ce5 0x1b8400349e98ba6)))) (q (q (q (w 0x197423349eb8dc6 0x76c0ac49ed8642 0x27c60bb81c293df 0x27ce42a85d510b1) (w 0x87a4fac05d02ad 0x1d043dd49f78062 0x27ee089815293f3 0x20724fec3e50d25)) (q (w 0x26ec1a249ff8486 0xc2c1924a018492 0x2816070882e9407 0x227c503c30f001d) (w 0x8fc1434a09864e 0x28360bb82869417 0x280a4c2c98504fd 0xfdc1d74a0f8432))) (q (q (w 0x15d42bb80271423 0x97a321c2130c86 0x21643ea82e500ba 0xb1415d80a5103a) (w 0x1a34364828704bf 0xc3c1f683f90cda 0x3c1d7807308b6 0xc40fa82130432)) (q (w 0x14411185730aea 0xff41f8825e9427 0x1b2434685ff050e 0x116c187866d0446) (w 0x86410e800f00e6 0x97e347805103ea 0x93c14086c90bfd 0xfdc1d7802f133e))))) (q (q (q (q (w 0x284c321825f0aee 0x15da12fc68f00a2 0xc7a321c1f5073a 0x1a5c0708a138cae) (w 0x285e271882f142b 0x285a50cc4e31429 0x1fbc2c8858f04be 0x1fba12fc9e708c2)) (q (w 0x9fa50bc4e3142a 0x1954349473b8e76 0x195c3494a1b88ce 0x286e2718a1a943b) (w 0x287e42c88550baa 0x287a510c6530ac5 0x1dcc1e84a1f8d92 0x97c50f89e69447))) (q (q (w 0xdac1b28286943f 0x281a504ca09144b 0x289e19683270422 0x264a514ca25100d) (w 0x289a4c9c66506b2 0x28a6028823f1452 0x1194515c6550d2d 0x28be33e8692945b)) (q (w 0x1dcc211842707a2 0x992370c6e10dc6 0xb9429b86e1115a 0x20744f981db0b5e) (w 0x88c364885510b2 0x33c0648a2909c6 0x285c50f882f01b6 0x97e3f789e704be)))) (q (q (q (w 0x134a370c98110b9 0x1dce34586e382f2 0x1b8648c85930dc1 0x26e2456c4e508d5) (w 0x78c055491985ca 0x287e06d88069373 0xc9a514c9350689 0x940394a31805a)) (q (w 0x28ce14e832680e7 0xc5a4f1c0e113c5 0x1bbc03040c5818a 0x28d600386d90db6) (w 0x1b8251bc42b0fa9 0x5dc1b1425f84be 0x28ee2fb85749473 0xb9451ec1db0735))) (q (q (w 0x25a2520c7ef147f 0x1b3c3394a4381c2 0x291e2708464948b 0x1b6636d86d9000d) (w 0x119a36dc1db02ad 0x30c3364a4989ca 0x293625c86769497 0x123a527c4e50a65)) (q (w 0xe2c3604a51823a 0x29562238a5094a7 0xe6a52bc68b0d81 0x28ac2334a5985ca) (w 0x93a52ec4e314b7 0xe742324a099412 0x298608c815694bf 0x2932531c17907b1))))))) (q (q (q (q (q (q (w 0x97c230858f0a52 0x299634286ba84bf 0x562533c3790679 0x12944284a6981ba) (w 0xcea536c84f14d7 0x97c4274a6f85fa 0x32426a847a94e3 0x29d627f83d894e7)) (q (w 0x29de23e847b07ea 0x126a53cc51114e9 0x1b0c4f34a7b88a6 0x12942298a7694fb) (w 0x9c0074a77878e 0x9dc335830f08fe 0x289c10582990652 0x115c0074a7f92d6))) (q (q (w 0xca433682111503 0x147453f89a312d6 0xf1c1e983d71412 0x289c33b8993094a) (w 0x16442c78243047e 0xcea504c05112d6 0x15da53fc48f0cba 0xb9442c4a83875a)) (q (w 0x47453f4a858736 0x88c1d98851150f 0x92441f8a898fde 0x114c45f83769517) (w 0x14454583bf094a 0x22fe142828114fa 0xc9a545c031001d 0x25ac2c98a8d9322)))) (q (q (q (w 0x22fe02888bf0586 0xa1c1ac83550d81 0xc2c4cf8327053a 0x25ac50488bf049e) (w 0x29f42c980510a52 0x69a12fc25f109e 0x1441e348bf82ea 0x29f603f80a69413)) (q (w 0xc7c547c6570d2d 0x1c463df87109523 0x25fe50484a512fd 0x2a22504c2771039) (w 0x20fc538897f077e 0x20fc17e88d7100e 0xbec1a2497f8fde 0x2a4e17a80a69513))) (q (q (w 0x1a5a54ac3ad0901 0x1acc1a24a9789aa 0x76c4fd86b38cca 0x265a54cc7ef12fe) (w 0x198c23f89f3075a 0x1a5c34a84d50d92 0x2a6406486b30cf6 0x1b844bf8a7100a2)) (q (w 0x115c189866c8d67 0x25fc3598a5294e3 0x5d406346b38b26 0xc4c54cc0f912ff) (w 0x1acc4174a9b88ae 0xe14360425f84be 0x97e12f89e68d67 0x28405480810879))))) (q (q (q (q (w 0x13944644a9d83da 0x12b433b4a9f81ce 0x2a8e12f858f1543 0x28a552c13102c5) (w 0x12cc33b4aa780d6 0x2aae4fb85729553 0x69a556c6c31301 0x39c18f4aaf82f2)) (q (w 0x2ace2ea86929563 0x2ad627581d50a65 0xd861b0835f0cd9 0x149c1e888ef0f21) (w 0x2ade03d8aa691df 0x1aca1bac35706e9 0x1bc00746b38d1a 0x2aee16280989573))) (q (q (w 0x70255ec1dd0fa9 0x2adc00788d302ea 0x201c55fc4130836 0x97c0288abd078e) (w 0x2afa560c1d50396 0x79c54f880700a2 0x97c4288051078e 0xe5e17383969587)) (q (w 0x1f54562c42b0a6d 0x2b1e42c86e109c6 0x1f4a564c2e30735 0x2b0c5634acb85ce) (w 0xf1a560c6c91582 0x122a561c0510836 0x2afc3eb4ac78caa 0x72c0ea81dd1012)))) (q (q (q (w 0x2b36173839a957f 0x29fa567c1e70fae 0xde456781c70226 0x219c1e38abf134e) (w 0x1441d982231552 0x1b2412f858f1586 0x264447f4abf9582 0x2aa442081310716)) (q (w 0x2afc12f85930b1e 0x2aa442f4abf9582 0x2b0412f858f157e 0x20bc12f858f1542) (w 0x714094818090bf 0x2b0614e8376957f 0xca413b830f1571 0x2b0e554884e9573))) (q (q (w 0x2a32567c25f0b1e 0xc9c185824f0586 0x174c34d4a27944e 0x2b4633d8696951b) (w 0x138c554845f0cda 0x884364898695a7 0xca4569800b075e 0xa04161823f1322)) (q (w 0x2b3c1eb8aa90b22 0x233c55183c707a6 0x164c347885f04be 0x1b8637080510b1e) (w 0x19b450080c308bd 0xa74143835906aa 0x16462c8830b133e 0xa1c14e82991571)))))) (q (q (q (q (q (w 0x93c4c986c106aa 0xf5c51386e10b22 0x2aa442f88cf078e 0x164c2c780511546) (w 0xd1212fc9e704be 0x2a5c2a345918262 0x175434a46e18396 0x70c20d8a6290bf)) (q (w 0xfdc2ba4991838e 0x2a5e1ce8480944f 0x97c4f386cb10a5 0x2a8e229847c93cf) (w 0x1a5a55cc1cf0735 0x196c2b24acf89e2 0x192256ac32115a7 0x19da56bc64f07e2))) (q (q (w 0x19642c24ad9894a 0x36c4024adb891e 0x2b7e27888c895bb 0x12a433a4ae181b6) (w 0x25e04b81c495c7 0x119a572c08f0151 0x12bc33a4ae789e2 0x16ec36a867295d3)) (q (w 0x2bb62a9859895d7 0x1fc0d64aef8b6e 0x2bce30e828695e3 0x28c61858a311405) (w 0x3a57ac4590931 0x1743ea4af7827e 0x2bee2a7858695f3 0xc923acc7c30eb1)))) (q (q (q (w 0x2bf6141830d0442 0x2bfe0278051068d 0x6b2580c51f0a81 0x19642c44b03853e) (w 0x2c1e2a98596960b 0x40c0b680250651 0x2c2e21785489613 0x59a586c4fd0a89)) (q (w 0x1202587c16b0046 0x16dc33b4b1189aa 0x2c562dd86789627 0xd545604b178daa) (w 0xcb2560c329064e 0x19941934b1981fe 0x2c7612483429637 0x29ea582cb05091d))) (q (q (w 0x5dc0d34b1f8946 0x2c8e2d588569643 0x24e2592c5e90d51 0x11c2cc4939857a) (w 0x2ca6083847c964f 0xc92595c6610d75 0x19a41944b2d8cd2 0x2cc61fe8086965f)) (q (w 0x220a375c6eb000d 0xd1a599c5b30b62 0x23c0e34b35849a 0x251e1c48946966f) (w 0x1a6a59cc28506ed 0x8741944b3b89e2 0x2cfe1638342967b 0x2d0634283890d76))))) (q (q (q (q (w 0xc2c44e82c3068d 0x28ce51983289687 0x1f825a2c6030d81 0x22725a3c2e505c6) (w 0x153c2c44b49928e 0x2d3614b82f89697 0x262a4d7cb43135d 0x2825a7c30b1682)) (q (w 0x4425a8c0450092 0xd0a5a9c00d0012 0x141c23d4b55809a 0x2d660738ae696af) (w 0x11f25adc5530b29 0x4c40b34b5d804e 0x1af430b89d496bf 0x1a2c1ec4b618d7e))) (q (q (w 0x266c3ad4b638d72 0x2d961d2899b87a2 0x21625b3c5d50bb6 0x4c447f4b698b66) (w 0x2d825b6c30b16d7 0x18443598b6f91ea 0x2dce330857896e3 0x275414383850d79)) (q (w 0x24ce49986aa96eb 0xa7e014829f0441 0x2aea457c41d115d 0xd7c0624abb8092) (w 0xd7e0f68ab6818b 0x1a4c8c1e51321 0x1b7400346e78dce 0x1e37280068dbb)))) (q (q (q (w 0x9fa372c73704fd 0x1cf413f47378e72 0x1ce63a3830884ff 0xf42184c7490611) (w 0x1dc41e8473d8ede 0x1d263ba83d08e8f 0xf423b7c77707a1 0x1e0c22843d18ef2)) (q (w 0x1dc63cf855088a3 0x15423bac7a30aa1 0x1e842a847778f3a 0x15463cd85508ef3) (w 0x1a0a3c1c7c50d05 0x1f04341479b8f92 0x1a0e3e386828f3b 0x1caa3a5c7bf0e95))) (q (q (w 0x1efc3b1472b8f7e 0x1b963df86e48ec7 0x114239ec7bf0e79 0x1efc2a844518f7e) (w 0x1bfe3e186fe8aa3 0x1e1a390c7c30e41 0x1f0c3d347878f86 0x1b763e186dc8f3f)) (q (w 0x1d1a39bc7c30e6d 0x1f0c3bb47478f86 0x1e763e1879c8eef 0x1c02379c7bd0de5) (w 0x1ef439147018f7a 0x1cbe3de872e8e47 0x1d9a3adc7bd0eb5 0x1ef439c47678f7a)))))))) (q (q (q (q (q (q (q (w 0x1dc63de87708e73 0x1ed2392c7b70e49 0x1edc3ae47a18f6e 0x1da63db87688ebb) (w 0x9fa003c7b7000d 0x1edc3a4427f8f6e 0x1bee3cb86fa8e93 0x1c72382c7970e09)) (q (w 0x1e5c3af471d8f2e 0x1dae3cb876a8ebf 0x1e323bfc7970efd 0x1e5c3ca478d8f2e) (w 0x1b9e3cb86e68f2b 0x1d4a3b7c7970edd 0x1d5439447538eaa 0x1c5e3aa87168e53))) (q (q (w 0x1bd239ac7550e69 0x1d5438346f58eaa 0x1d5650083488e0f 0xc823cbc3d51171) (w 0x7f456a47a38cb6 0x1a6c2e985788f4f 0x11f426a86670f6b 0x7f42b447b78902)) (q (w 0x7f4497831c8f7b 0x1f062d888548f7f 0x1f0e18082ff1309 0x1f16191831f03f6) (w 0xca451980250441 0x1f2612185988f8f 0x1aaa45ccac10685 0x28062fe892f854a)))) (q (q (q (w 0x11ec24083f70cc6 0x2b062838ab79186 0x1a345198377064d 0x251c1a24ad58cca) (w 0xa3c1f2892096ef 0x19225bcc5650ace 0x2df62de8b7b8c22 0x212a5bfc2110651)) (q (w 0x21525c0c8470b5a 0x16b44444b838b5a 0x28043534b858b46 0x2e1e54088ea9403) (w 0x2e2623c83f71401 0x2e2e30885bd1161 0x2e3630882430b2d 0x11fa5c7c1fd0639))) (q (q (w 0x195c5c74b91873a 0x2d441a34b9390be 0xb41924b95828e 0x2bf657e830d172f) (w 0x6b25ccc7570745 0x1a4a5cdc32d053e 0x260a5cec5650ca6 0x14da5cfc44b0892)) (q (w 0x255c18f4ba1884e 0x2e8e252867492af 0x2e96114822f1309 0x18ba5d3c6850d79) (w 0x2eae2e98ba98c06 0xc9c01682a10441 0x1abc3558665064a 0x2ebe1118260975b))))) (q (q (q (q (w 0x2bf61868afd064d 0x161a5d8c11513d5 0x109c1e84bb3845a 0x2d40b74bb58846) (w 0x17f433286ac816b 0xa7c03f80810656 0x35c0ac4bb7835a 0x2eee1168afa9773)) (q (w 0x2ef6003870b024d 0x245e29b89170c65 0x2efe39b874d06fd 0x26825e0c30d1471) (w 0x31a4d0c68708b2 0xc3c063c45b027a 0xf625e1c0f702ea 0x1eb42f34bc5811a))) (q (q (w 0x4643754bc78ede 0x5640ab80df019e 0x45406781529793 0x16c02c86ea9797) (w 0xce25e5cbcb1792 0x2f3e08a8bcd860a 0x22162d985af1109 0xce25e8c4d708c9)) (q (w 0x156432f4bd38cba 0x2f5e04481c697ab 0x1c0a5ecc4e11741 0x7fc1d14bdb800e) (w 0xec25eec5630aca 0x201a5efc3f70062 0x8b42c44be18a2a 0x1454086847a97c7)))) (q (q (q (w 0x2f9e1fd86aa97cb 0x1b9a5f4c10f08f5 0x8ac19d4beb8196 0x2fbe26a846697db) (w 0x2f5a5f8c5d30c59 0x1fc0504bd78286 0x18b25fac08917e7 0x4645d84bf7881e)) (q (w 0x2fe627185369763 0x2fee2ea84e31739 0x2ff62b2854f0471 0x138c5ffc5d50d35) (w 0x300e33f86969803 0x301609e8143001d 0x1b6257bc14715ed 0x15840ab8263007a))) (q (q (w 0x119402e80df019e 0x1dfc224842d08ce 0x17943d287ad0e7a 0x14dc29983e1080a) (w 0x30263a3877c980f 0x1640ab803d04c5 0x3026604842c9817 0x1b14606c38b174d)) (q (w 0x1cf43d285e4981f 0x301e1478c069823 0x2f2c609cc0f107d 0x2164171842d0f02) (w 0x14dc2998405073e 0x76c42e8c07135a 0x16c1314c07947e 0x30461478c10982b)))))) (q (q (q (q (q (w 0xcda60bc01d0ad1 0x158c2b4865b04ae 0x306e14785e49833 0x30761d186eb0ec1) (w 0x1b144c04c1f803a 0x2124611c6111843 0x96419d4c259096 0x740ac4c2782ae)) (q (w 0x7fc02d85691853 0x309c08a81190dba 0x1e7c60d8bdd0cb6 0x2f76216877d0eb2) (w 0xc2c33686110aa9 0x114c34286c51302 0x30ae42c884f107e 0x1cea616c6c5174d))) (q (q (w 0x262a39cc34d0e72 0x28fc6154c2f858e 0x1af41bc8c189863 0x1b1434283dd07c2) (w 0xb8c618885917ba 0x14cc2028c07147e 0x301e42e81db0a6e 0x306615782ad0679)) (q (w 0x1a6a618c54f0cbd 0xe7c4d64c338bc2 0x1dfc2164c358bbe 0x28843494c378e7e) (w 0x30da61cc5df07ba 0x300c29b8c39080a 0x30de0ed8c3305a6 0x30da5edcbdb01dd)))) (q (q (q (w 0x301e6038a3f05c6 0x270a61bc1f50659 0x30944264c07980e 0x30e601f8588984b) (w 0x30ee15882ad15f5 0x30f602d80df02b1 0x2e7a61fc54f0ac9 0x3106233846b073e)) (q (w 0x1024621c40f0b09 0x30a602d8c28988b 0x5640ab80af0dd5 0x30e2623c25b03fe) (w 0xe2c35e4c39807a 0x312e1ee83a29893 0x193a626c379066d 0x153c2b14c4f8c22))) (q (q (w 0x305e0ff8c1698a3 0x1ebc36c8c471829 0xf342164c158f4a 0xfa42b44c47879e) (w 0x32c27b4c5387c6 0x27ac3c58c55819e 0x1aaa62bca230e92 0x1eba62cc32b0cca)) (q (w 0x3ba62dcc1b0e82 0x23ba62ec4d709b6 0x118c60f4c5f8986 0x318e1f4856298c3) (w 0x224444686110d7d 0x1d6c3c484f698cb 0x118c63083a30196 0xc14630856698cf))))) (q (q (q (q (w 0x302c61381530cb6 0x1b144094c2798a6 0x2174195836f18c3 0x2172634c0c909ca) (w 0x30941858c691856 0x31a62a78c389857 0x1d1a632c38b18c9 0x10b43be86ff18ba)) (q (w 0x3176229847e8dff 0xde41a58c2f14c9 0xc2c62c8c2f872a 0x2ef46348c2518ca) (w 0x31a46154c6b8226 0x28fc63580af177a 0x7fc0fa8c0709aa 0x55c0ac80af0192))) (q (q (w 0x317a615c1db04b6 0x306c2b44c5f98a6 0x1df43ac879f0746 0x14d437f842d019e) (w 0x16c0a98c5318be 0x1e3462a46ff82ae 0x15a460d87ad182a 0x96437f83cf18ce)) (q (w 0x302c0ab815300b6 0x135c3a346ff98a6 0x1e7c60d85691896 0x314c216877d0eb2) (w 0x1cb460d8bfc8efb 0x2bc37586dd0f5e 0x14d25fec26302b2 0x21623becc5f0efa)))) (q (q (q (w 0xe5260ac85d0d8a 0x317e5d38c5586f2 0x2d2c6128c1518ca 0x30bc3554c678812) (w 0xc2c60a8c650d0a 0x14d42018b4b184a 0x2ff412c877d18ce 0x44c6298c0b09aa)) (q (w 0x76c17182d30dfe 0x1cac11c477d8632 0x159c60d854f0f4a 0x16c61482630ad2) (w 0x30ac6058c530efa 0xb4c0ed8c07147e 0x2ff61bd873a8efb 0x45408c89eb072a))) (q (q (w 0xb4c12d81ff02ae 0x118c0ac4c1585b6 0xdec19b8259183a 0x15a42b2865b0e7e) (w 0x1bac37387af1836 0x309662982db05a6 0xf3c2618bdd0a69 0x306c3d6878d09ee)) (q (w 0x30a40ac856901ae 0x454612805b187a 0x30546058c530dfe 0x301c51f83190efa) (w 0x197a37fc2e303b6 0x1a523bec6910ab6 0x924512478d9442 0x201c1968bdd90ae))))))) (q (q (q (q (q (q (w 0x305641f830b0696 0xe543c6834d0ef9 0x138c27383a30dca 0x1bf438184510eba) (w 0x55c0ac80af01de 0x96c0ff81db05a6 0x13ac26c83190516 0x2bc5ed40ef89c6)) (q (w 0x31740f187d688a3 0x2f7460a829f035a 0x201c41f830b0696 0x2f7612688568ebb) (w 0x2f7460a8a8b0eb9 0x1d7641f830b0696 0x2f743ae8109001d 0x201c1ca83790696))) (q (q (w 0xe523aec83f0616 0x1cdc3a68bdd86fe 0x19fc618875c982b 0x2b405c80b7182a) (w 0x138c2758255177a 0x44c0ed8c0b09aa 0x1ccc37481268173 0x98c2b3854f0472)) (q (w 0x2e4001805b1852 0x1d7205cc1db1816 0x135427184eb028a 0x49c33f8c30824f) (w 0x2cc058883f182a 0x54c02d8bdb015a 0x95418c80b902ae 0x76c60584e309d6)))) (q (q (q (w 0x196c1bd83368173 0x5642b3873f04b2 0xb4c2288c1d0dce 0xe52093c11505b6) (w 0x49c02d8263066a 0xb6c60580b9184e 0xc640ed82e305a6 0x3bc27184eb09ce)) (q (w 0x2e642a8c070dfe 0x98a077c05914c1 0xa3c34d41278036 0x1b0430886d684b3) (w 0x16c13346ff8d7a 0x2e41cd475d83fe 0x114c086847e8173 0x2e60ed80b894c3))) (q (q (w 0x26b61ee83e11359 0x14725dec5610d35 0x2602603c47d07ea 0x17c44804c0b8c2a) (w 0x29a60ec36d182b 0x1f92612c0910866 0x23c2613c7cd0a2a 0xf844514c298d8a)) (q (w 0x1eb42f14c2b87ba 0xf844904c2f8ede 0x21443e080b89863 0xb4c16d873e8173) (w 0x4341b7832c98cb 0x31ae3628c1c98cf 0x1b0205cc0b910b5 0x251c35e4c6d8cc2))))) (q (q (q (q (w 0x1a143628c1d18df 0x31ce22984a098e3 0x119263ac22304c5 0x102c2c44c778892) (w 0x8b42a785a51776 0x311c4d68c0898f3 0x19ca5e5cbcb0f02 0x31ee2dd8c478d92)) (q (w 0x2e525d1c6c91745 0xbd408881e300fe 0x944143800d0012 0x2d0c4d783470702) (w 0x31ec5d18145113a 0xc2c57c82550292 0x11f41fa83b08703 0x2c07d8b9588f6))) (q (q (w 0x14740f180a298fb 0x31fe1eb80910866 0xf242dd86c91399 0x31fe294868f18fe) (w 0xa1c4c586890d51 0x29417a82ef0c82 0x29dc4e680910866 0xac63f885d0d9e)) (q (w 0x43c23d847d07ea 0x12640278c7d001e 0x190622984a50936 0x198434589c70b29) (w 0x2dc430882f50d72 0x2f2a4e6c6c90b76 0x10142994a778b4a 0x273442b853714ee)))) (q (q (q (w 0x2be402e862509c6 0x26041658b74939b 0x307660e8bcb974e 0x213c4e6885d0d9e) (w 0x2be402a80b90c82 0x2e41c0883f10aa 0x26bc06481588703 0x882320c83f028a)) (q (w 0x1aa24e6ca031462 0x31f6143898b0be2 0x257e23d895f08f9 0x55a320c3810c81) (w 0x114c252849b0226 0x1ae4330859698ff 0x32062dd86c90c22 0x320e35c86610b29))) (q (q (w 0x16ec640861104be 0xe345b04c818d92 0x2e463f884e990b 0x180c57d43818702) (w 0x8b42d283790d7e 0xe641718a7698ff 0x138c2998537080a 0x215c63f8c1d10ba)) (q (w 0x29de31286c91902 0x2f42293c4c30a4d 0xdbc62c4bd18892 0x2e453b885498ff) (w 0x11ea05cc6410702 0x14ca1c0c453094a 0x51447f464189c6 0x3206361890094ef)))))) (q (q (q (q (q (w 0x2162643c6c3174d 0x17543194c89947e 0x2e605c8c889917 0xd1a646c4290a6d) (w 0x19941944c7598ea 0x44c1d984a0991f 0x2e60ed80b89923 0x16642ca82c7049d)) (q (w 0x2e5e5cb83269927 0x188a64ac5170359 0x2e9c4c08c978596 0x326e5f38c809933) (w 0x274a64ec45b001d 0x2040d649d38c2a 0x17bc28888c6993f 0x328e1c686ba9943))) (q (q (w 0x2d3c4e64ca58c2e 0x32a61c38b1c994f 0x32ae0868a25064d 0x28205cc0b910a1) (w 0xa845014cad8112 0x1a145a78ca70d52 0x1b243384ca78d86 0x32c661d8398995f)) (q (w 0x32ce17982ed050d 0x14d265ac3f70761 0x1d7c3d64c45988a 0x228a65bc5e3074a) (w 0xcda65cc5df073e 0xcea65dc37d0462 0x1b9c5d88cbd8466 0x161265fc73f0e76)))) (q (q (q (w 0x3114660c4070806 0x330e17d865e988b 0x33160548021014d 0xd0a16fc2df0735) (w 0x16f45c64cc78476 0x1b043018586971b 0x332634b867b0ca6 0x279e2ca89e70b2d)) (q (w 0x1634665c4190791 0x333e27c83d8999b 0x12b433a4cd18a0a 0x1b943d285e299a7) (w 0x2a4010808699ab 0x7545274cd7814e 0x336e089834899b3 0x70c0e082c90131))) (q (q (w 0x337e368867499bb 0x1a9a670c6cb0ce9 0xa844804ce38da6 0x339e25a8cde99cb) (w 0x1a9a674c5070901 0x15ac5004ceb8bd2 0x33be0ba800e99db 0x3382593c045164d)) (q (w 0x4e424d4cf1896a 0x20942d6882899e7 0x33de035816c99eb 0x258267cc065001d) (w 0x4bc44b4cfb80d6 0x4bc0b548978252 0x5b267ec06503ce 0x15da67fc1670086))))) (q (q (q (q (w 0x1d5c1d24d01965e 0x22bc3604d038db2 0xca451982209a0b 0x342603f80aa9a0f) (w 0x15d2682c6651a09 0x19ca685c5ed0432 0x97c2cb4d0d8b76 0x154c2ba4d0f8b2a)) (q (w 0x344e2e086729a23 0x1ac0b14d158d92 0x154c2b94d1781fa 0x346e2e98d198b6e) (w 0x3a59fc2cb167d 0x347e09d8d1d8282 0x2272690c24d15dd 0x344a5aac30b16aa))) (q (q (w 0x1341284d138d9e 0x16dc2a98d0e9a47 0x349e2db86729a4b 0x2752694c3d30a35) (w 0x251c35f86bd167e 0x34b6251892a9a57 0x283a697c5070d5d 0x42459e4a0f86d6)) (q (w 0x34ce0a083469a63 0x159269ac2e70c61 0x14ca69bc54f0b42 0xe6a69cc4d90a42) (w 0x13242334d3b84b2 0x154c33644c98986 0x11e4017847a9a7b 0x350615283769a7f)))) (q (q (q (w 0xcb4193830f1515 0x351606c81529a87 0x11fa6a3c1db02a5 0x36c4564d499a86) (w 0x352e30b86be915b 0x353635f82cd038d 0x151a475c4b111d5 0x84c1964d4f8876)) (q (w 0x354e30886b89aa3 0x355622984a71195 0x1afa6abc4210a85 0xa8410f4d598c2a) (w 0x35762b8847e9ab7 0x256a6afc5150d59 0x17d43564d618d0a 0x35963428ca49ac7))) (q (q (w 0x359e342838d0d79 0x1b444ad4d698da2 0x35b6252849a9ad7 0x58a6b7c38d038d) (w 0x11f26b8c1e700e2 0x11ea6b9c47b07ea 0xefc24c4c07980e 0x35de28284809aeb)) (q (w 0x126a6bcc1eb0a91 0x17f26bdc499009e 0xf0424f4d7d87ee 0x35ea6c0c1431aff) (w 0x12826c1c453094a 0x1b543384d858286 0x15126c4c4a91b0f 0x15ac3384d8b83ca))))))))) (q (q (q (q (q (q (q (q (w 0x71a6c6c8c319d2 0x325c35e4d8f825e 0x3243db4c978d72 0x364618e831f03ea) (w 0x24321e0c3c10941 0x174c6af4d938202 0x365e3318d7a9b2b 0xe526ccc2fd0cbd)) (q (w 0x115c23d4d9b839e 0x367e15e864c9b3b 0x17fa6bfc1371afd 0x154c2bb4da1854e) (w 0x36960e781529b47 0x1afa6d3c68b09a5 0xa942ff4da9882a 0x36b622c8d7a9b57))) (q (q (w 0x18c26d7c5bf0ced 0x2040554db185ca 0xdbc5924db38872 0x1b146b24db58d0a) (w 0x36de3628c1c9acb 0x15ea6dcc0c912c9 0x18643244dbb83ea 0x36fe0ea839a9b7b)) (q (w 0x5926e0c1d50729 0xf2424c4dc38266 0x371e6d4864c9b8b 0x24aa6e4c4e308c9) (w 0x126a495c107094e 0x174c3194dcb88b2 0x373e1c5834a9b9b 0x247a6e8c1dd0735)))) (q (q (q (w 0x1b143534dd38da6 0x18326eac6850bd2 0x1b0c33a4dd7856a 0x376e25986749bb3) (w 0x11e26eec0510791 0x1b1c4634ddf8a0e 0x90c1a34de18a0e 0x37960f481669bc7)) (q (w 0xca26f3c2fb063d 0xe4a6f4c21301e6 0x1cbc11c4deb86a2 0x37be1a883949bdb) (w 0x15da6f8c213133d 0x10bc4e9447588ea 0xcea4e9c6cd07a6 0xe145e04df39176))) (q (q (w 0x2f0614389d5144a 0x32726fac2f505de 0x327624f849b078a 0x26126fbc0fd001d) (w 0x32ec19d837b015e 0xc341924df9866e 0xbb413a4dfb8426 0x111c2474dfd847e)) (q (w 0xfa426183d09bff 0x380e25786709c03 0x27de2b9829d13ed 0x247c35386610aea) (w 0x8d2702c6cf0bd2 0x381e2c28589056a 0x1baa704c5530f91 0x28b2705c0d501d2))))) (q (q (q (q (w 0xa9c0534e0d89c6 0x3ec3764e0f8536 0x11644a946ed88ae 0xd6c0c0495389f6) (w 0x384e4a38a649c23 0xa9470ac355050d 0x9b270bc6ab0d4e 0x9b2010c0290042)) (q (w 0xc7a70cc02d0046 0x38440e047c38f86 0x386e25b81669c23 0xbf4180801f0dbd) (w 0x3876231831f0646 0x387e09c84ab093d 0x3822710c5f90af1 0x2fb41024e098b72))) (q (q (w 0x1cec37387230242 0x132c3cd4e238e7e 0x197c18f88a11c16 0x1a6a712c4470b02) (w 0x1cfc2768e278526 0x35470586e707a2 0x389418f831d01d2 0x160432f84cb0812)) (q (w 0x389645084471bfe 0x38a6166841d0c45 0x123a715ce270639 0x38b6090833b0082) (w 0x58a717c4030779 0x1a0a718c0c903ce 0x1d1c4854e338ede 0x386614c8e189217)))) (q (q (q (w 0x312a5bfc10f16fd 0x924583499b9336 0x38d62e98564960f 0xca271bc05d02b1) (w 0x86451d4e398cd6 0x38f61bc8ba69c77 0x374271fc61114c9 0x180c35f4dd185ce)) (q (w 0x390e2e38c469c83 0x1b04722c6630941 0x3926331849a9c8f 0x19ca725c4a919c1) (w 0x138c4644e4d8d96 0x39462f186949c9f 0x15d42bb83f71311 0x395620c83c69ca7))) (q (q (w 0x1a40b14e578b2e 0x395c3e44e59826a 0x397630889e69cb7 0x397e1fe82a70bf9) (w 0x398603086f51769 0x11fa238c4711a31 0x32454b4e638cc6 0x39961758ae4952f)) (q (w 0xf7c27b4e6780e2 0x39ae0a081c69cd3 0x397251cc3111471 0x10ec2a44e5d8b76) (w 0xff46d04e6d83e6 0x35b62298d6c9b43 0x2d2a71fc6c51c7d 0x168c57d4b4b8b46)))))) (q (q (q (q (q (w 0x31a62d18c689cdf 0x37f26dac6c51b69 0x13fc3cb4dfd8b7a 0x2b563428ad48f2f) (w 0x32e2738c5a3187d 0x1a1464d4cb989da 0x39ce170839a9937 0x110622183d30881)) (q (w 0x2eea221c30f1bd1 0x1b0c64d4bbb8b4a 0x30d62768c349937 0x38124d6c3df1359) (w 0x13b46154de98b82 0x16ac2d888809857 0x1f742d187de9c0b 0x39de0fe89129ceb))) (q (q (w 0x39e626b84e107a1 0x2faa4d5c54f1355 0x198c6ae4beb81ae 0x145435586af18b2) (w 0x11fa6aec10d06de 0x3164357866317be 0x1454086836f1262 0x3166591881c97bf)) (q (w 0x26aa73dcaf90fdd 0x397c0d64e7d8b46 0x183273fc6af1cbf 0x1ece3d9873b0bb2) (w 0x2602740c2030641 0x1b346a74e838d8e 0x3a165f786a69a9f 0x1eb2743c5c71489)))) (q (q (q (w 0xfdc3574e898efe 0x113c08b848e9d17 0x3a3e2e386729d1b 0x161a748c4bb0a89) (w 0xac415789a5934a 0xc42b783b09d27 0x3a5e08e81549d2b 0x1aba74cc6850cd9)) (q (w 0xf6274dc5f106da 0x3a7e27d8e9d8a16 0x2132736c4ab1cd9 0x3a8641e87ff16da) (w 0x3a8e034824104e5 0x45c752c3b51305 0x1492753c8a10916 0x3aae3a38ea98f22))) (q (q (w 0x71c0e481e10301 0xf4426e84648303 0xcea756c6eb1a06 0x1192757c11f060a) (w 0x183a4fec4ed13fa 0x1bf40754eb1856a 0xa2c1044eb38db2 0x3ade38f82089d6b)) (q (w 0x37ca67bc10319ed 0x2e0c42c4df3823a 0x1ac6358866c9d73 0x217a75dc61d0d81) (w 0x4a4007499d933a 0x2bce579859c9d7b 0x179275fc42b10b1 0x19642b385630526))))) (q (q (q (q (w 0x47c0908eb29d83 0x14342a34ec3823a 0xad43184ec5886a 0xa3c5e34ec7855a) (w 0xc9a764c62d0c62 0x75c16f4ecb8616 0x25e1c680969d9b 0x69c16482a31c29)) (q (w 0xa8e0e18911034a 0xce419b803d0249 0x134028849e824b 0x10c023849e8593) (w 0xf942ec89209223 0xef270ac5670aca 0xbfc4524ecf8eda 0x10dc21883d89da3))) (q (q (w 0x3b4e3638c0c886f 0x14ca76ac66708fd 0x19c276bc53507be 0x171433b4ed98d9e) (w 0x1b9c39982369db7 0x211c2d188489dbb 0x3b863a4878a9dbf 0x1ccc11a4ee39cd2)) (q (w 0x22c41a34ee58dce 0x90c2dc85969dcf 0x1c41364ee98aa6 0x3bb670583d09dd7) (w 0x1c9a777c6d90ddd 0x5aa778c2050dce 0x8d2779c1ed00e2 0x337a77ac73b0e5e)))) (q (q (q (w 0x131c7194cdf8952 0x260a620c65f1882 0xdec6324e338806 0x161a77bc3950736) (w 0x126a77cc33b0cb6 0x3a2a77dc45b027e 0x7f41904e8b87ea 0x9d4012826e9dfb)) (q (w 0x3c0606c88089dff 0x3c0e15382a50359 0x5922cdca0b0b35 0x29ea488c1371222) (w 0x1e142794f058272 0xf2424f44f38e7a 0x6c7784f07993a 0xdca784c31d063e))) (q (q (w 0x1f0a785c281050a 0xc8c08d80170516 0x3aca786c15302b2 0x14845114f0f815e) (w 0x8ec4dd4f118a46 0x2a424ddc34916ee 0x2cf2789c4f101ce 0x251c3604f158206)) (q (w 0x3c66087847e9e2f 0x3c6e17e811d0671 0x244a78ec047078d 0x16d42cb4f1f8192) (w 0x165c02885949e43 0x288c3b383bc9e47 0x36161e28d849e4b 0x5b2793c139068d))))))) (q (q (q (q (q (q (w 0x269a794c16b017a 0x8b46f94f2b845a 0x3cb611682649be7 0x348e1a18d230689) (w 0x3b3a797c10502d9 0xbc1d74ecf8dd6 0xcec32e8a509e63 0x2aae55585749e67)) (q (w 0x60279ac11f0919 0x3cde006804f0096 0x3402680490301 0x3cee09c816a9e73) (w 0x260a79ec6df091d 0x2f4c5284f3f880a 0x114c69f4bd3823a 0x254424d4f418a0e))) (q (q (w 0x3d1609883489e87 0xd0a7a3c37d1241 0x122419e4f498616 0x4cc0b14f4b9696) (w 0xbfc1808ba49e9b 0x243e36e890e9e9f 0xd2a7a8c1fb04cd 0x17a7a9c3790226)) (q (w 0x4845824eef9dde 0x76c1cc4b058772 0x3d5e391873a9eab 0x3d6633e84dd0d25) (w 0x37ce1168f4b1be5 0x336a7adc0d50dbd 0x181c4904cdb86f2 0x3d7e0fa83229ebb)))) (q (q (q (w 0x24827b0c44708c9 0x32727b1c5d90bae 0x7a47b2c133161e 0x3da602583c89ecf) (w 0x3747b5c0cd197d 0x3dbe016821e9edb 0x150a7b8c2ff0639 0x31a43734f738946)) (q (w 0x3dce2848f729eeb 0x99a7bbc4dd18ed 0x2a627bcc1f905b6 0x2a6622b83130276) (w 0x45c7bdc0cf02a9 0x7fc1d085669efb 0x8bc1dc8b4a9eff 0x3e0e07089569f03))) (q (q (w 0x27aa15ac2b50e81 0x18ca7c2c73b0456 0xb941c94f8785ca 0x19f426186929f13) (w 0x22840a588c89f17 0x14d426c8bb49f1b 0x46c3754f8f8a66 0x19fc34a4f91822e)) (q (w 0x3e561bc86be9f27 0x179a7cbc5610639 0xb841c94f9987c2 0x18c4147862c9f37) (w 0x3e7e1ce894c9f3b 0xd4a7d0c11d1141 0xe4799416f82de 0x2432799c11d0076))))) (q (q (q (q (w 0xd3c0b84fa3897a 0x3e9639b872c82e3 0x18b27d3c3df0c65 0x3e9411b4fa98baa) (w 0x3eae0a28b1e9f4b 0x27f27d6cc691bfd 0x3fc70d4faf888e 0x3ece32985869f63)) (q (w 0x32327dac5211241 0x95c4d34c8d89ce 0x5aa7dcc3931f6f 0x8cc5824fbb896e) (w 0xacc15b85869f7b 0x494003870a9f7f 0x3f060fe8998824b 0x3f0e558865d1381))) (q (q (w 0x18c27e2c0e913d5 0x38bc1de8fc78816 0x45c08d86dd0eca 0x3f2622388a10916) (w 0x3f2e02c811b02a9 0xec7e6c04104c9 0x3f462478fcf877a 0x1d1c1e887651f22)) (q (w 0x3f1e2018fc69fa7 0x3f5620784050c61 0xe5a7e9c4c91fa6 0x2243e7439783ae) (w 0x3f6601f8f0e9faf 0x3f6e22388a10916 0x7fe00a81ff04cd 0x11a41f18fd31f91)))) (q (q (q (w 0x1ffa7e4c44708ce 0x1d943a384dd1da6 0xf8c2458fc71f9e 0x11a41d08fc908ce) (w 0x3f547554fc7888e 0x3f243fa8fc70992 0xe8423383e305ca 0x99a7e3c44708d2)) (q (w 0x10242474fd3803e 0x4843754fdd9142 0x3f863638ba69fbf 0xe6a7f1c14b0735) (w 0x11927f2c26502a2 0xf847008fe79a06 0x3f942c188f90c5e 0x123c7ea83b90dd6))) (q (q (w 0x37c2238fe31142 0x123a2c1c2e5019e 0x23e67c886eb0772 0xe947f2c4c318ed) (w 0x37fa7f4c76107a2 0x8bc1dc8265006e 0xc241a68392845f 0x119470085629fd7)) (q (w 0x10242658a23073e 0x111c7f188a1091e 0x1b9c4f58feb0cbe 0x33c06f844711f2) (w 0x1192117c54f045e 0x1832631c39f18c6 0x95c57d8b4b0816 0x1ebc3dd8c1b1ce2)))))) (q (q (q (q (q (w 0x3fbe47c8fed9876 0x31fe369850f18fd 0x288c1ca814b1fb9 0x300c32f84dd069a) (w 0x1b9c4f5873f0cfe 0x3f7606780df088e 0x197a7f8c60d0b0d 0x3fac27a8ff3898e)) (q (w 0x3fd647c86e70f1e 0xf4475383b51885 0x3aaa621c44711f2 0x3fe62478ff78812) (w 0x137462181171142 0x3fee7c0854f088e 0x1827d6c3b91f59 0x30447384ffd83ae))) (q (q (w 0x123c12d84c90812 0x3fbc08b8f7d1142 0x11a41d0846707c6 0xc1c32f4fff888e) (w 0x10247388b790d22 0x3df4450848f04b6 0x3ffc26e8c43022e 0x119c1f1854f1f02)) (q (w 0xb4c22384690742 0x310c26f8ff4860f 0x1e2c27a4c43888e 0x13240e787498e92) (w 0x45c45081531faa 0x1e3c27a4ff59886 0x123c2458f910992 0x111c233846907c6)))) (q (q (q (w 0x400630889809fff 0xe4a801c3cf09e9 0x1cb4802c2390566 0x554132811b0dba) (w 0xef2803c3a11efa 0x1e3c7ff84f5079e 0x46c7c881cf0eda 0x11a41f1815502b2)) (q (w 0x310a804c44708ce 0x11a41f183191efa 0x152a621c44708ce 0x3df657c843b03d6) (w 0x3fec42e86d31886 0xf8c26a8625060e 0x120c25d83a108ce 0x214c23081490cde))) (q (q (w 0x3e042a7844708d2 0xb947fd8ff49887 0x153c7c08c4310b2 0xe8423383e30632) (w 0x3df2621c44708d2 0x135442e90090da6 0x3df6429844708ce 0x2be47fac43b0a85)) (q (w 0x1f527fdc4d5200e 0x7947fd82e31fea 0x13547be8adf100e 0x120c25d83a108ce) (w 0x214c23081490cde 0x3f2225dc44708d2 0x310c25d885905ca 0x12ee22384690742))))) (q (q (q (q (w 0x3c4429a8e2f0915 0x119c1f18a3d060e 0x45c7c8876d13d6 0xe840ed81530236) (w 0x39e2183c44708d2 0xc1c1728fc91126 0x119c0ed81531f22 0xc1e22384690742)) (q (w 0x3fba25dc81d0976 0xb9416d82d31fba 0x153c7c08c63045e 0x37c18c822f888e) (w 0x3f32621c4bb019e 0x3e44375848f00b2 0x8e415983909c5f 0x3df60a5814d04ca))) (q (q (w 0x3f2624784090779 0x228424784091f9d 0x38bc3b68fe3088e 0x3f3606780df088e) (w 0x3fbe4088c7f1119 0x18441c586cd0d7d 0x38fa7fdc84d1feb 0x31fc40290078716)) (q (w 0x21e263fcfef1ff6 0x31fc422887f200e 0x53463fc26303ea 0x36c06488a11fdf) (w 0x3f240648fee9ff7 0x1db439682391ff6 0x36c22386eb0dba 0x3f2616980cf01be)))) (q (q (q (w 0x164247804118fd 0x3242238fc90236 0x1a5263fcfcd01b6 0x3f7413186530ab6) (w 0x46c36e872d0472 0xb6c06780df029a 0x19f434b4fc985a6 0x3fee7558fef89ba)) (q (w 0x2284804c48f0812 0x111c63f8c351f92 0x30d47e44c7f9f9a 0x21ec4258ed31122) (w 0x402e4508fe305ca 0x212c806ced31121 0x1cb47be82e510f6 0x30da7bec11b0dba))) (q (q (w 0x204c448826306de 0x3b3c17280590082 0x3df424784091f9a 0x33c06f80c9088e) (w 0x310c63f80db2016 0x3f247f14c378976 0x30dc61a9009186a 0x310c63f900b088e)) (q (w 0x37c1174c378976 0x135c511422f819e 0x122c76b85330806 0x14da621c4470a6a) (w 0x148c7888e79135a 0x46c7c889eb1886 0x16476749ad83b6 0x228424781570a46)))))))) (q (q (q (q (q (q (q (w 0x8bc0ed8447135a 0x33c06f8319186e 0x143c5cd422f8976 0x8bc40e44bb86de) (w 0x8b47578982845f 0xe847998f25135b 0x11a474b84c907c6 0x111c528840908ce)) (q (w 0x39c261bc11d1142 0xdf43d9873b03f2 0x37cc5dd89eb06f6 0x102476747b39f02) (w 0x99263fc0cf01be 0x8ac02c833d071e 0x33c3d98c7f01de 0x29442048c3701be))) (q (q (w 0x207408e88a1088e 0xd3418440ef845e 0x99c1568238845f 0x102439e430984c6) (w 0x132427a8fff0f0a 0x111c233846907c6 0x54c7c88e788f67 0x111c233852d0a46)) (q (w 0x1bac02c8154986f 0x1041314c7f9f22 0x46c02c848f1be7 0x7340b880ba9efb) (w 0x1bac0308bcf060a 0x3ccc1e887170dea 0x3a5c26483e30742 0x102423384691166)))) (q (q (q (w 0x474450844714a2 0x3f263c284f4839b 0x46c7e6c1171a05 0x373a804c3e31fff) (w 0x36d4425500b8616 0x402c807c847100a 0x88c809c2e52023 0x30f41318267039e)) (q (w 0x44c6818019003e 0xf8c08d8117023a 0x394633f8e50a02b 0x137439e89210f4a) (w 0x4066805884ca02f 0x8a417282db202e 0x7c13182670446 0xf8c1da8d030032))) (q (q (w 0xf3c7c984f4a037 0x1dac2f183bd0e6e 0xb9416d87870f3e 0x73c156872d0e66) (w 0x98c184826703b6 0x402400c801f187a 0x11a41f190152036 0x44c223848b08ce)) (q (w 0x228408d8117023a 0x99413c82388f0f 0x40561848eb50412 0x9ec13c837f0721) (w 0x1a5a80dceb50412 0x40647ee867f09da 0x160416d8c652022 0x98c13382230452))))) (q (q (q (q (w 0x1c9c80a85832036 0x1b74373872d0e9a 0x36c06f814b029a 0x44c07783190f0e) (w 0x228408d8117023a 0xc223c3c4470916 0x405c7e4501b8e6a 0x2d41a94fc98e7a)) (q (w 0x1e9438886e5202f 0x196c32986950bc6 0x3f2420785852032 0x404c17282db071e) (w 0x88c29684890226 0x98c08e81cf055a 0x30f400c801f04ce 0x13247e583e31f9a))) (q (q (w 0x111c23380ef08d2 0x404480c50138f0e 0x178c39b8f93039e 0x1cb43cf82e505b6) (w 0x47408990130612 0x98c1568223187a 0x3f3400c801f04ce 0x3bc7e5846707c6)) (q (w 0x2d92808c44708d2 0x123c0aa840900b6 0x11a426483e32022 0x1e1c077844708ce) (w 0x319416d8e50a023 0x3c4427a85831fc6 0x1e143d689eb01b6 0x1b9c39390150db2)))) (q (q (q (w 0x37c06786dd0e5a 0x130c18c811d0236 0x13842924583829a 0x1e1c26185830796) (w 0x37c06786dd0f22 0x160e077811b2022 0x14dc08d86dd1d51 0x3ffc1e583cd07ba)) (q (w 0x3bc223858308ca 0x52c06780df0f0e 0x3ad47be4583a022 0x38be3948e2f0dd6) (w 0x1492754c5810cbd 0x1e1c24784090986 0x33c2c18e2f0f32 0xc64077901101be))) (q (q (w 0x33c7178e79088e 0xc64077901101be 0x111c2c1848f0812 0xdbc4834f7d8f0e) (w 0x14941e68fe89fff 0x38bc3cc848f0812 0x1e1c22380df019e 0xc6407790110b06)) (q (w 0x3cb475a82628b07 0x1b9c7678727045a 0x14dc1ee83a48f0f 0x38bc3b0858303b6) (w 0x3bc80880df019e 0x111c7be84650632 0x98c75a826481df 0x3ad61f18d028b07)))))) (q (q (q (q (q (w 0x340a077c0ef1039 0x645b24f7d8032 0x404624781550812 0x14b4809c01902b1) (w 0x111c2348467186e 0x22842649010986f 0x111c233846907c6 0x25a447f882ca02b)) (q (w 0x3b3c2a7865f05f6 0x406627a83cf098e 0x20e480ec6cd1d21 0x20cc75381e51f8e) (w 0x406426e8969105a 0x52424184610cde 0x135408d811d0226 0x1e3c233846907c6))) (q (q (w 0x45c223848b18fe 0x228480481831142 0x31fe223846708d2 0x20f4753ced31065) (w 0x4744b48fc7905a 0x25a440150199142 0x402463f901915be 0x111c23384691142)) (q (w 0x1f446a7883898ff 0x75c17283231066 0x7c61e82670396 0x11a426a8c7f0032) (w 0x20e263fc44708ce 0x1af47f186cd05ca 0x20cc47f86650716 0x44c63f80e1105a)))) (q (q (q (w 0x31fe07788a1023a 0x3f367e58fcd2021 0x3f8e0778969105d 0x11a41f184c91f99) (w 0x31fc7f1844708ce 0x3f360f28e9098ff 0x31fc07080ef105d 0x3a5c47e882c98ff)) (q (w 0x98c11181550226 0x111c06f8469003e 0xc8c63f805b01de 0x31fc06f8469003e) (w 0xc1c8044c7f888e 0x111c23384691142 0xc1c0ed8c3c860f 0x291e1cf8a46860f))) (q (q (w 0x37c4f5814b1885 0x228408b811b060e 0x3e4402c86da860f 0x148c78883d113d6) (w 0x30dc06780df0a42 0x291e2238a47060e 0xf7461ec1db0a6d 0x38bc1e88e7908ca)) (q (w 0x30dc06f80cf148e 0xc1c2908523088e 0x38461b4a4798fe 0xc1e63f8307148e) (w 0x23fa523c2010645 0x7c1914c7f9bce 0x20640708c7e9c5f 0x228408e881b0226))))) (q (q (q (q (w 0x3ff27f1c30701de 0x123c0aa81530076 0x31fa7fec6f51f22 0xf44204848f0226) (w 0xe840e6881b1ffa 0x111c233846907c6 0x20640708fe30992 0x206a7f1c30701de)) (q (w 0x4054089811d18fe 0xc1c40c80e11fc6 0x7e413040ef81de 0x1ffc3638d609fc7) (w 0x35863f587f50fce 0x1bac7f582e51fd9 0x153c32f80b70dce 0xb8c80282609fd7))) (q (q (w 0x1bd42ae830900be 0x2dc3b6865f0e6a 0xfc7f58ecf077a 0x3fb61f1848b1fd7) (w 0xcc41818c650725 0x1b9c767854f0cbe 0x122c01f8fed023e 0x111c1e784c709ba)) (q (w 0x3fb61d088a101de 0x29927feced30fd9 0x1fba802c61d071a 0x3b4c41f500981de) (w 0x39c412b8afaa023 0x40661728c110c1a 0xe4a80fcb6d1089 0x310413e83512032)))) (q (q (q (w 0x2dc1de854f0cbe 0x1d1c37587670f62 0x119c1f183d11446 0x111c23483a1007e) (w 0x408e5a48804a043 0x1b1c42b900110b1 0x1a9c2e9862d204b 0x2174813c6c70d0a)) (q (w 0xed4205840309aa 0x119c2348fed2042 0x40a6223848b1142 0x1b146148ca51315) (w 0x21fc3428db110f6 0x4084201840b2052 0x3fb426a848b1142 0x4086223846708d2))) (q (q (w 0x20ba814cdb11071 0x2db441f5021a042 0x3fc1b58b9aa057 0x20fc4038b4903de) (w 0x2e6e2ab84d50226 0x7bc3088ec516c5 0x2164366880710ae 0x102c1da8fa9205b)) (q (w 0x1bac1e884010806 0xfc1f18b9b023e 0xe8445084470916 0x2b7c4298fed105e) (w 0x11a423390092042 0x3fc4a14b9b888e 0x47c8088ea09287 0x407c1f1803f1a06))))))) (q (q (q (q (q (q (w 0xf8c681811f1f8e 0x403c4264fed807e 0x1a146755021868e 0x20d441c86c7205f) (w 0xbec8105031907a 0x408626384df0cbe 0x1dd2818d0311065 0x406e13185812036)) (q (w 0x1ccc374c6e90245 0x408448583b50612 0xfc08984472036 0x99c17282630446) (w 0x217417290249217 0x40c4485822d10a6 0x7c133826305ca 0x22847f680030032))) (q (q (w 0x111c24583e309aa 0xacc10482609217 0x31941c9837f04f2 0x1544394865f0cfe) (w 0x1d5c3b0875f0e96 0x340c1d283b5016e 0x154601f83e316ca 0x1cda7e4c4dd1f91)) (q (w 0x1cb43cfc79f1ca2 0xb947e483b50612 0x99c13182ad05b6 0x39461f18019003e) (w 0x137401f84470aa2 0x8b44c68d028aa3 0x40b4429498d9efa 0x1004201840b1b62)))) (q (q (q (w 0x154408f898d1e4a 0xf8c4858adf09ba 0x122c01f846708d2 0x2e6c3f788a1088e) (w 0x8a4490455181de 0x37b439d4229876a 0x2e6e7f1873a9217 0x1dbc79287b92031)) (q (w 0x24c48114ded85a6 0x212a7f1c6c518d6 0x1a147f14fed96da 0xb947f1cea11fda) (w 0x37ae6f58682a033 0x3f8a7f5c76f1fd6 0x3fac201840b1b62 0x15927f1c1132032))) (q (q (w 0xd4c19b865304ae 0xd4e632838f0606 0x3fae13283350725 0xd4e7bc85e506a6) (w 0x310c6d881dd1dde 0x1c54201840b016a 0x27ac37387af1cf2 0x13547f1811f0dd6)) (q (w 0x111c245803f07c6 0x139427184d71142 0x3bc804882f0742 0x1c3c0018122816b) (w 0x135c1f18e7916ca 0x1c3e00c8fd28bcb 0x36c47508b6d201d 0xfc2f284030816))))) (q (q (q (q (w 0x203a2f2c4e509c6 0x1a14362902f1262 0x36c47e9c85910ba 0x263479284030816) (w 0xf8c26a85e5023e 0x139427184d7007e 0x3bc05a87ef105e 0x154445084470916)) (q (w 0x2d6223846708d2 0x260a2a8c24d0b31 0x179607284df09de 0x99a093c015024d) (w 0x31924c1c0150036 0x1b1c4ad46e98dd2 0x26363428845100a 0x98c41f82232015))) (q (q (w 0x44c7ed80150036 0x39436f4fe39142 0xfc0578fe32033 0x3f8e45084470916) (w 0x1f3440981e91a9d 0x30a443d501b901a 0x358480d836f120e 0x7c46a750218d1e)) (q (w 0x1f9c3e587fb2047 0x353c3ea50258fea 0x214c816c1ef10b2 0xb8c17290252036) (w 0x406e26a8fdb1306 0x1b9c812c1871ded 0xe3459b503381ca 0x7e41da8774a06b)))) (q (q (q (w 0x98432f85e50e76 0xdf419883350d06 0x61c223839106f6 0x27ac37584f109be) (w 0xfc05780e50dce 0xfc0579032830f 0x406c45084470916 0xcc605a80ef1fc6)) (q (w 0x1f9c3fd86c51261 0x102c31643918d0a 0xfc36f45e58806 0xb5616a873aa067) (w 0x3a81bc1f70645 0x3a47ad40838106 0x40e600e8ece9eb7 0x3d6a81dc301063d))) (q (q (w 0x224029503d807e 0x40660579018a07f 0x2d6e2da861116b5 0x41064238ed310ed) (w 0x410e01f81fb0dbd 0x40cc00c86e904cd 0xfc821832105fe 0x111c24584690dd3)) (q (w 0x3bc05a903b1142 0x410e1f485e6a067 0x411627684dd1445 0x201a16ac2dd05a9) (w 0x98a16ec8530a1e 0x1cec16a82ad1dde 0xcc481842d593d6 0x2d3c193433189aa)))))) (q (q (q (q (q (w 0x400e1e59002a08f 0x2e965d282d504c1 0x122c81980ef2079 0x1b7a824c8a1088e) (w 0x3f8c417504b815e 0x3f8e824903301de 0x40ce13082250e75 0x3ad62338eb508d1)) (q (w 0x3f9a824c22d1bf1 0x244a7f3c3cb2006 0x3ad2826c0e903f6 0x413e82684471cee) (w 0x3f9e375878f1fcd 0xe4c1a8837d0e75 0x77c3bc82e30cbe 0x26640fb8ef72092))) (q (q (w 0x1a6a828c71b05fa 0x4156232905387ca 0x415e4f590451d5a 0x27ac373844720a1) (w 0x41348278fc101ce 0x4166090811f01de 0x416e4418b711101 0x5cc77781d30319)) (q (w 0x340c1e583cd0f0e 0x1c54223818708ca 0x4176090811f13d6 0x1eec767860d1775) (w 0xd4432f505f8dd6 0xf9c82e5061866e 0xe4c232837b1a06 0x48408f8447030e)))) (q (q (q (w 0x22847ed84470916 0x11941e58d02830f 0xb9477783310f0e 0x61c090811f05c6) (w 0x111c2459059016a 0x61e0778fe31142 0x119468183cb20ad 0x2d47ed818709e2)) (q (w 0x3bc08f844720b2 0x61e7f188a10242 0xcd41be837b1735 0x61c198c9eb0726) (w 0x3f8c450811f0242 0xe540c283528f0f 0xb946328eef06f6 0x1bac3d786e705c6))) (q (q (w 0x2d47ed8187073e 0x228408f812120b2 0x6163c380ef1fc6 0x1b9c0c2902508c9) (w 0x111c82c80b51fb6 0x3f8c450811f0242 0x484198418581de 0x300c63288a1023e)) (q (w 0x1b9c0c3818509e2 0x48408f80ef1fb6 0x3f8c4509059016a 0x394077901a830b) (w 0x2d40c2801d08ca 0x111c7f188a120b2 0x122c81d86e8830b 0x61e23188a1088e))))) (q (q (q (q (w 0x61c01f811f209d 0x118c223848b1142 0x340c7be8f50830f 0x1b7c7778fea8663) (w 0x3a44f58c4303ba 0x111c245803f015e 0x3edc36f43539142 0x310c17f838f063a)) (q (w 0x3a437389eb18ca 0x111c245803f015e 0x61c23488a106a6 0xf742984187888e) (w 0x119405780e91a06 0x122c01f818708ce 0x3bc0c288a1088e 0x20f46ea8838830f))) (q (q (w 0xb947e98353906a 0x3f6c00a801b04ce 0x139427184d501de 0x1ba60c380b5030a) (w 0x14cc00e81d51fb5 0x3bc3c3c44708ca 0x122c00e8fd89737 0x3ede22388a108ca)) (q (w 0x61c05a86e91735 0x266436f4187830a 0x2284223848b007e 0x7f44b480e901aa) (w 0x405a374c18701de 0x1c443958239066a 0xfc60d8c5b0f4a 0x153c172828f055a)))) (q (q (q (w 0x305c131865b0ca6 0x5400d81ff1efe 0x135c27084e51fb6 0x2d40c3818501de) (w 0x111c24588a10dd2 0x8e45cd81848473 0x38ca11cc6e9016a 0x119429883a11fde)) (q (w 0xfc11c84e31972 0x111c45080af0916 0x1ba405a8187030a 0x17dc4a38ba6816b) (w 0x1a1467586a71096 0x1b1c362887a830b 0x410411cc185030f 0x3192374c85d09aa))) (q (q (w 0x1ba4233471185fe 0x303c44146e9888e 0x26a46b1472b908e 0x1074714861d07b2) (w 0x70c0e386c102f2 0x212c409838b03c2 0x1cac0c286c50ff6 0x1241284b9b8d0a)) (q (w 0x199430b86110696 0x212a024c6bd0d7e 0x61436287fb0262 0xc820c2c72b1736) (w 0x40fd83310e22 0x148c3b78b650006 0x119c1f184c90dd2 0x20fa198c44708d2)))))))))) (q (q (q (q (q (w 0x107436046e9981a 0xe2c0f083d9038e 0x140c388c5170262 0x304c3fd884b1026) (w 0x1cae0738685030a 0x4c41c58049038d 0x2e6e04883d88093 0x2d4198872b10b9)) (q (w 0x3034422433181de 0x358e01d8df28e57 0x21226f9c1870dd1 0x27ac7c08c0d2002) (w 0x1b143df839f1e22 0x145c04281ac9c67 0x10744d4828707b2 0x5e40bb8e290c3a))) (q (q (w 0x7840e181c70d82 0x212c40981310716 0x1a146f98e330ff6 0x35407480e70192) (w 0x38ce01b82629be7 0x2d44b48df310b9 0xf47194df381de 0xcc26b1cd63091e)) (q (w 0x14ac29243319be6 0x2f1c3a386330f22 0x11a4264903707c6 0x37ce1728fd508ce) (w 0xf74719c3e50c65 0x3e9a7eccb651fa7 0x1caa7d3c74907d2 0x26a448a4fdba022)))) (q (q (q (w 0x180c714861d0c5e 0x4c40f086c1038e 0x211440686850716 0x39c31290110fea) (w 0x2114388880c9fc7 0x3f8c34e86c70fea 0x39c17284c11fb6 0x1e447e987468d3b)) (q (w 0xb947ea869d0a4a 0x3f542618fa68d3b 0x119434e885c8e23 0x39c17284470e22) (w 0x2ed471983d08d3b 0x18cc1f28bc68e8f 0x358c0fb839b0a5e 0xb947ea87471c16))) (q (q (w 0x2f1e29084471be6 0x2f1c232852d0735 0x1a745e3c44705ca 0x2d407784471be6) (w 0xc04375469d8662 0x1e9c19083a11c02 0x1e9e0fe846708d2 0xc046f9c4091e79)) (q (w 0x11a419087a70742 0x2e923d3c1fd088e 0x197c2ec8ba585fe 0xf442a78e710996) (w 0x1b7c24784091d9e 0x382c06a80e9073e 0x111c0fe8d630f4e 0x130c78884f49c67))))) (q (q (w 0x1e3c719846518a6 0x3a406a8e0b13d6 0x7f46b187a701ce 0x3bc22383310d3a) (w 0x47c05d4331816a 0x1e647f385248177 0x41243ba865f0996 0x382c073899903ee)) (w 0xbf4716896501aa 0x27ad04d088e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,792726454290980997),(36,9445818433866076258457),(57,756695457309204614),(65,779209056996925574),(75,113811198836890),(90,50779349004306307181355049),(92,8412530502476195242009),(93,26297162090371741957390355),(98,100067639189659),(99,968371786755506323),(119,6198651001501764984857),(146,212944427136656475319624056836),(147,468396903785209861),(183,698235057715145910116499554322),(184,1270064577169817627),(189,1126020867819806867),(192,65893467769498953049063566),(194,76472675162475864973869080),(195,141304223629408),(223,7010469897823791005838),(230,30528587061574419704127508),(255,3837377657284981858309),(276,2089311044680134223620899460161575),(279,14905252968024146075666),(284,9335083946565496995894),(300,68725651152941),(303,1121523314164293729),(319,220455974060076),(335,125355601207437),(337,66496823744058005826748564),(346,1842033274382549031),(356,118761685573767),(362,17281140446292341691412265411371122692),(366,139103052759068),(367,3020161041),(387,50779349004302458756079641),(388,727940178934492589958258294790),(408,3407751859117066763501077770182697),(425,8117378108542367334452),(431,7674552683927042113669),(432,124258908332187),(442,1135011022027194523),(448,1121517267924459668),(456,76472675473252830457069592),(459,62126567923729),(480,968389382498336903),(488,224306412503116),(539,123709689569425),(544,131956429430928),(545,1031423831812808851),(552,25389360799404313821626372),(558,4612122885185375207436),(568,75264340174670879870623957),(570,70126147164367078200475797),(605,626466576951970530033482834068),(612,52232909922324),(633,29017651170518961356374044),(634,2515266407878389152609444508901417),(659,1576312102623821902),(680,8560329705973257527431),(705,722988418703555085364703068164),(712,104465887019161),(717,71939646596761015184359593),(754,508966138500735047),(800,563003286044188704),(801,1044961022798503973),(833,1819522427433730106),(856,1157556511042060466),(857,1949883),(876,213856219611140),(877,53327991848968),(878,216055242866692),(879,1992356458997280194564),(880,9445746390013047685153),(881,1126020867820241053),(882,213858904293420),(883,222652312633348),(884,17181941814),(885,224851335888900),(886,959366236768223379),(889,3252489),(890,3350793),(893,3318029),(895,9298285049411402465470),(896,3252501),(898,3318037),(899,3350805),(902,91813382119474),(903,468412297619251205),(904,307043285734533586578026397724),(905,3219739),(907,3350811),(910,3318049),(912,3219749),(913,3252517),(914,3285285),(916,3350821),(917,1153060607860932662),(919,3252519),(920,3285287),(922,3350823),(923,216057927548972),(924,19042574141505591390339090),(925,217707194990636),(926,213861052039244),(927,222105241501740),(928,224854020571180),(931,1010193228048634083570570797104),(932,37480242601799905253621788),(933,3187007),(937,3350847),(938,1040435979809554582),(940,3219781),(941,3252549),(942,3837377657284981891077),(943,3318085),(945,3187015),(947,3252551),(948,3285319),(949,3318087),(951,222657145061452),(952,218259904036963),(953,120960977617053),(954,224307217989731),(955,216060880781411),(956,222108194734179),(958,37782953708079925550268453),(959,3318097),(961,1801508028924248122),(963,240188780772717486578908463125),(966,563009334029361220),(970,3318111),(971,9445872508950864920789),(973,1837536825943212090),(974,1769982831532654650),(975,118781573967613882750320684),(976,3285359),(977,54429382639636),(979,141574248069601524969069747582725378965510),(981,3285357),(985,2515256504055548257719871319736324),(986,8449626707037906772060),(987,69218973125751846554730621),(990,3984965149812410720297),(991,468429891147571241),(992,125352446599209),(993,1955562061586669551620),(994,1955562061588078952454),(995,8412530547011919970441),(996,8560329705973257527465),(1048,689132662241525788),(1071,68727664943205),(1090,1117018059497611305),(1097,463924093772251215),(1098,8855473083358559150134),(1099,84122774151305),(1100,84122438606985),(1101,99517413433477),(1102,104465887043734),(1103,846776247090651269),(1104,51682885672982),(1105,563009333223923780),(1106,46732801359897),(1107,46732935602201),(1108,3837386676579804168214),(1109,382835107532316694),(1110,436895897662758937),(1111,131401304367238),(1112,1071984270166614182),(1113,391843406298685460),(1114,594282855571058041966338416809),(1115,17181819091),(1116,76169078959302015932661908),(1117,51682885394454),(1118,959353042293014660),(1119,8117414157133615890579),(1120,1130524467246309524),(1121,77380587570808037050065044),(1122,34088551882774),(1123,140754468831452),(1124,50583374045204),(1125,118761685926041),(1126,815235655194001542),(1127,99516071190662),(1128,84122774159492),(1129,10268893316),(1130,707149264271319181),(1131,29140413816857),(1132,45633289560089),(1133,8744567407048492089396),(1134,1013428673683046536),(1135,495453140528439366),(1136,136903761535060),(1137,119307280253012),(1138,119305065365528),(1139,119307280253024),(1140,119305065463832),(1141,8302025742199402438809),(1142,8892186424225972928654),(1143,427891448395448396),(1144,140754468700348),(1145,1139534415548293293),(1146,12819316908),(1147,139104932921560),(1148,123616465476733266517180420),(1149,119307280056406),(1150,12282282134),(1151,12282380438),(1152,140754468831420),(1153,12282405014),(1154,837769048171552933),(1155,139103322210492),(1156,8412724170455587283040),(1157,30829748465705265861550086),(1158,9335025395928627650708),(1159,3172948079714691497988),(1160,7969961801733610045575),(1161,30240126828564),(1162,1139548159443697773),(1163,5132068656567198261872026636910624),(1164,508962286787174438),(1165,117108257234996),(1166,84122639433780),(1167,9445872508951536042172),(1168,3320765255823988736044),(1169,132507191689388),(1170,103366241001619),(1171,117110606307475),(1172,959366236432547972),(1173,990910129817165977),(1174,855784545856962695),(1175,9445872513899875238061),(1176,9445872513898734067869),(1177,9445872497403912110252),(1178,12818186272),(1179,121510330744989),(1180,105015844151461),(1181,9445872508949925167261),(1182,136903761535062),(1183,8855464059666629992472),(1184,8781695141206178586793),(1185,1139511323186667673),(1186,855784546259771542),(1187,12819292332),(1188,66498779274588898083504276),(1189,16980582632),(1190,47834460618772),(1191,68010047053911997807755400),(1192,116010759012502),(1193,1139534415481462938),(1194,139103053660317),(1195,46733808017428),(1196,1153045214162190489),(1197,9445872513899069612189),(1198,986376289861681294),(1199,8043753310768959438996),(1200,100615582834820),(1201,127007486173270),(1202,3691421716),(1203,68727664812061),(1204,55528894308372),(1205,117110136283270),(1206,117107988676660),(1207,117108257235078),(1208,62126568054816),(1209,1318960),(1210,707149264137011332),(1211,86321931657350),(1212,1135039063399112876),(1213,5570469908),(1214,83023128215684),(1215,7748434238013413949587),(1216,17181941998),(1217,468400752277233669),(1218,2140029502323630850052),(1219,76171182117838041390874820),(1220,76171182140357687318487176),(1221,139100905971886),(1222,9334872255941459755036),(1223,563003286044147789),(1224,8301953676907440742550),(1225,9261116804849248575636),(1226,623994323909329235074650570885),(1227,100615448477828),(1228,3691421732),(1229,27203930359167995506892804),(1230,4612194984565888819236),(1231,100617461989524),(1232,139102919516317),(1233,99517816225964),(1234,4058752127206357917734),(1235,34088551882790),(1236,139100905914525),(1237,3837386693623106936873),(1238,2089311044680208033113542966165508),(1239,100617461874836),(1240,99516339626118),(1241,1126024165750956215),(1242,71335183677961888196108370),(1243,1139511323186667667),(1244,7674638254518985392264),(1245,855784546058444950),(1246,1139511323186667653),(1247,1139534965237235890),(1248,436895898602479645),(1249,53332622934041),(1250,68727664812117),(1251,633898146676441616215547707565),(1252,137997098688597),(1253,9445818464106941382829),(1254,8412562074958963245224),(1255,6510067737),(1256,12818587673),(1257,9298244508218461790415),(1258,16845750444),(1259,11275214897),(1260,11275214880),(1261,68727664943149),(1262,92366560829465),(1263,1450016),(1264,508960090515308561),(1265,810733700538114069),(1266,114905475416096),(1267,1121527164670107874),(1268,130300517498972),(1269,218254266122244),(1270,414377898519330836),(1271,53327991832584),(1272,855786744276295830),(1273,131956697178221),(1274,184665178586136593),(1275,584377824689863841435209760933),(1276,201764276387884),(1277,83015275585556),(1278,563017029335531597),(1279,127005875298344),(1280,77380587633869427754893516),(1281,103366375415972),(1282,98961750958101),(1283,99517815898244),(1284,1044931881580167208),(1285,1040433780048076967),(1286,95669055627419),(1287,1031424932129906845),(1288,130306356584580),(1289,8254824468),(1290,563000536660877337),(1291,684615869347307573),(1292,563003285439946777),(1293,563009333559468052),(1294,68726725247027),(1295,85767611424789),(1296,554002134774620228),(1297,217709342736460),(1298,103915996954781),(1299,8560320698774472663204),(1300,824256598410395680),(1301,8389361747),(1302,68725651447876),(1303,68726725247067),(1304,103366375415941),(1305,99517749108884),(1306,1475820599486753849348),(1307,79172421296209),(1308,9224227824150620070045),(1309,9335097462319832473764),(1310,6509953049),(1311,62128916865049),(1312,83570467807273),(1313,454910295165706265),(1314,139104932995304),(1315,55528894341140),(1316,436895898602283028),(1317,1126024163603177619),(1318,9187523506980572004504),(1319,436900846605959197),(1320,391858252256043033),(1321,16779165879),(1322,391859901523484697),(1323,15973703870),(1324,7583637536),(1325,68725651447828),(1326,68725986992148),(1327,108308070047826),(1328,8117535783463230546077),(1329,113263389155483),(1330,140754468847806),(1331,105007051751446),(1332,238708374114467845),(1333,136903762026582),(1334,136903760986196),(1335,30240126844950),(1336,1126024165952250003),(1337,972894631594008597),(1338,1139532216055480524),(1339,14429905074),(1340,139103053717710),(1341,118761685950614),(1342,62870636653085369849487502),(1343,391851654179504150),(1344,117112149426308),(1345,8560320698775009263749),(1346,16106463264),(1347,391851654179504153),(1348,104465886789683),(1349,108312969494662),(1350,15905824860),(1351,8389361715),(1352,68725651185684),(1353,72845455256526777146785932),(1354,8449599696438547349637),(1355,990910679572062229),(1356,117110270566547),(1357,959367336481177747),(1358,4868332964280174423327107244474504),(1359,436896998315434013),(1360,136904768675993),(1361,972895731307806868),(1362,824246703007891592),(1363,62870046267194771252543621),(1364,136904768659609),(1365,71335183677961894102401192),(1366,16980582638),(1367,8117553784115428565140),(1368,46732801359901),(1369,563017031214735452),(1370,68725987065885),(1371,633901773527669423100053332116),(1372,3221463065),(1373,113260906021007),(1374,9664471073),(1375,539799287967766951874325045390),(1376,633901773527669425848832401556),(1377,136904768168020),(1378,508960090381090833),(1379,67626274054214),(1380,2751725585),(1381,819734304602374193),(1382,7583563793),(1383,68727664713757),(1384,16845348956),(1385,486445941139071012),(1386,138000857268372),(1387,9445818464106941358256),(1388,136904768676053),(1389,4058752127208035762198),(1390,6715317451105014849557),(1391,562997787881611284),(1392,562997787881611289),(1393,140754200305879),(1394,7674638264415596716168),(1395,562996688168656916),(1396,140754200305877),(1397,136905372786913),(1398,1044962122512515238),(1399,1121523316177813670),(1400,66497856833787026402869393),(1401,8523413684433733386406),(1402,120411020517574),(1403,118209782145156),(1404,79167588868105),(1405,495453140528439334),(1406,1026924081684324520),(1407,109413689344135),(1408,5192920848324748566822155634442396),(1409,66497856833789775383339156),(1410,3837386685925653004295),(1411,8781695141208258961583),(1412,7969808689242353901701),(1413,9445818456959042052256),(1414,9445746396066468855965),(1415,972865490711134341),(1416,972894630654935133),(1417,136904701681880),(1418,1153058409979633880),(1419,1121528813870391512),(1420,846776246755106969),(1421,138001327235220),(1422,1040435979809603759),(1423,123709488275606),(1424,8117414171977224265876),(1425,126451958226985),(1426,9445872513900143747260),(1427,1044962122310688903),(1428,7969952822025031950489),(1429,140753462124734),(1430,124807187701924),(1431,124806717800596),(1432,1067447680156934276),(1433,1080989263015518249),(1434,1040432131183132807),(1435,855780147206471825),(1436,1135011021691650204),(1437,68726725189661),(1438,1031423832416747653),(1439,131403921899695),(1440,1153060605110141103),(1441,100617462079638),(1442,16778772591),(1443,131951059410985),(1444,100617462055062),(1445,544992186539229222),(1446,1080961229026295973),(1447,1153060605512835253),(1448,6494006103054195196039),(1449,954848893111279751),(1450,104465887043719),(1451,9335065929974743187604),(1452,562996688168853533),(1453,132506655170758),(1454,7969952822021810364549),(1455,972878135564640404),(1456,140753663148204),(1457,140753461952716),(1458,3689754181594427990020),(1459,37783101318059662709923844),(1460,131949516365865),(1461,12282380441),(1462,12282405017),(1463,140753663115436),(1464,140753663484076),(1465,1130533264211607716),(1466,17181294764),(1467,100617260728470),(1468,2109620692289712716710386317246500),(1469,9445818463007429943472),(1470,9445818463007362384041),(1471,959366238378991749),(1472,8855464076159304409142),(1473,125352446664809),(1474,1080990362527146085),(1475,66498890031610683836121220),(1476,42540427933789595742189732397735125202),(1477,1085494515803168934),(1478,1085494518957400233),(1479,55528894382121),(1480,990909030103941189),(1481,563012082606710825),(1482,8412688192243149996164),(1483,103366241173637),(1484,1747442840008957956),(1485,119860458823823),(1486,4612172464368527310884),(1487,3136320334185749331972),(1488,508960090381459488),(1489,136905372655829),(1490,141574579524650123769869925382507752112132),(1491,17181941950),(1492,1076422440597127216),(1493,1076490610653593648),(1494,77380587534779238151790760),(1495,752158315597078564),(1496,1787959290313760772),(1497,4058752127208773836841),(1498,1837530776884428881),(1499,344405636788797412577180640848649682845841),(1500,144131132672245765),(1501,495452590638030889),(1502,563005484933095461),(1503,283758665985802284),(1504,99517480665245),(1505,118209647976595),(1506,981896878684758151),(1507,20605326104473163564712618480839860265),(1508,15089819488501457166344),(1509,17181941932),(1510,34088551628819),(1511,34088551653395),(1512,53332421550148),(1513,391851654649405465),(1514,4501496501875354673202),(1515,968378384227901575),(1516,508960089911697440),(1517,25389360799403214108672004),(1518,1432176570965278752),(1519,9445872501803636400285),(1520,139103053717532),(1521,3837386691973973729321),(1522,9335025395928627847325),(1523,9445872513899875115196),(1524,8117540287063797440645),(1525,1823973793681547270),(1526,247725470047715335),(1527,121501739794452),(1528,1067415241476603984),(1529,53199119357155448965939336),(1530,53199119357155448965890183),(1531,4169450606599095320655),(1532,563003285440167968),(1533,37783101295547713162223652),(1534,1783460090746355756),(1535,68727060865116),(1536,563012082607071317),(1537,8389361723),(1538,14429642884),(1539,623989487689483388551901184148),(1540,4132476041012858945552),(1541,140754468872399),(1542,17181941943),(1543,16980517047),(1544,37480832969667857997201457),(1545,16980516918),(1546,1153060609002537133),(1547,3984965149810598518789),(1548,30239858483222),(1549,13429788193594314162225),(1550,140754468872373),(1551,3099395315889445421062),(1552,16980517102),(1553,16980517095),(1554,8892262985418631422092),(1555,8154420226473410658320),(1556,139104395952316),(1557,68725181653069),(1558,16980517054),(1559,33853944789827131569438764),(1560,32946549363266367393218604),(1561,68726255484973),(1562,563007134804648013),(1563,3579096240098713477140),(1564,468430992672219143),(1565,468430992873758767),(1566,53332488618009),(1567,486445941273698340),(1568,1382783692669901850141726871754458676257144836),(1569,14610258207224705490976),(1570,3837386691975785865248),(1571,16712081640),(1572,17181917367),(1573,1459212464192790532),(1574,105007051849766),(1575,9445818460808339390640),(1576,486445941273698372),(1577,468429892825489444),(1578,1564704),(1579,2515249074903823188992562502352900),(1580,126455112474729),(1581,307042983687456031321362907180),(1582,990910129817288852),(1583,17181941792),(1584,1157564202925031452),(1585,3837377684775725842509),(1586,222105241526313),(1587,1139527815861141661),(1588,544992186538844167),(1589,139104395632813),(1590,15973769406),(1591,140754267070636),(1592,139104395649205),(1593,118211795796118),(1594,55314923963856646805159944),(1595,50583642480708),(1596,463926292258414633),(1597,16712081639),(1598,77380587633869974691815598),(1599,100615380705300),(1600,139104932954300),(1601,1153052362061701318),(1602,140753663025324),(1603,16980582590),(1604,131947905228825),(1605,4612194982366664065072),(1606,563003284902903825),(1607,138000857333908),(1608,118211593429015),(1609,70126220951332925597876358),(1610,76472122102460217629507724),(1611,1153058959668330702),(1612,1153060608935772366),(1613,139104932700348),(1614,1040450275608019076),(1615,66498484090639526938181777),(1616,1153060609002741965),(1617,140754267521199),(1618,140754267545775),(1619,9335174022960856342696),(1620,127005875388591),(1621,959366238379032733),(1622,6493974569610130817159),(1623,136905372795096),(1624,3837386693622704234528),(1625,132503634845865),(1626,130307430326404),(1627,33853944789819434383802372),(1628,68726255427661),(1629,56628540227631),(1630,463901001544548359),(1631,2089231806845254059076751080964100),(1632,468430992672694351),(1633,98414478770258),(1634,7674638256168252850309),(1635,855784546461147305),(1636,7010325755144568537126),(1637,131407076188294),(1638,131407277514886),(1639,1013431426489106636),(1640,123709890928846),(1641,140754200223897),(1642,33853944789819433645621292),(1643,515044718053547161499015979150),(1644,53332622876701),(1645,100616454529047),(1646,7600779218981177393286),(1647,139104932864215),(1648,16711950552),(1649,9335178533710866424028),(1650,1153060605445644453),(1651,139104932864153),(1652,9335065929974743072916),(1653,9445872513900143747292),(1654,5192923331761425261500518847054021),(1655,86322065752196),(1656,16711950489),(1657,972895731106373785),(1658,8855464068462723014696),(1659,7969808679346279424133),(1660,689131017068421252),(1661,824242854582952073),(1662,118757524643975),(1663,972865490711117959),(1664,8560320682280187363476),(1665,3689691126247949647876),(1666,855782345155928198),(1667,8412530547011919970436),(1668,62870636653085369849487496),(1669,8892375604550803300525),(1670,140754200436967),(1671,9187550532977523703905),(1672,1062977070912282788),(1673,139104932995301),(1674,16712081637),(1675,5903665252851260727429),(1676,1121526065091354820),(1677,1121523316177797229),(1678,100615448576132),(1679,12282159236),(1680,9187519006128649724039),(1681,8486358058452854882472),(1682,1121527164602982497),(1683,140754200355045),(1684,8265136760400524206236),(1685,140749770735788),(1686,1013430876867567764),(1687,9445872506202488479932),(1688,1031423832416821381),(1689,100617260679303),(1690,508967238012370961),(1691,508966138433806372),(1692,563003285842878496),(1693,68725651120160),(1694,1126026915805282482),(1695,990910679573217413),(1696,1135037410910355612),(1697,887312492832915590),(1698,238708374383042582),(1699,53327991848980),(1700,66498779337639292866560134),(1701,140753663148207),(1702,1153025969956847766),(1703,1085491220019675281),(1704,1031427680908943508),(1705,140754267545831),(1706,14430150809),(1707,1013430876934242385),(1708,140753663287486),(1709,1067452079008948356),(1710,9445872502353392214173),(1711,9335178530960543547549),(1712,5608368697541545656344),(1713,3837314625581896466439),(1714,16980517039),(1715,17181941935),(1716,139104932864175),(1717,9335178538108174377117),(1718,136903627808918),(1719,96218006077582),(1720,761192459732680849),(1721,972894631594926228),(1722,1040450275608510671),(1723,8302007727800557535380),(1724,1153045214162190481),(1725,118761685926023),(1726,1080994217999245484),(1727,972895730904801415),(1728,118761685901447),(1729,136903627808903),(1730,127008023134343),(1731,1121528813937500376),(1732,1121528813937500375),(1733,1153045214430691485),(1734,5192923331458787924176897320853652),(1735,855771900399435911),(1736,69218973125751843936706610),(1737,9335025395928627650713),(1738,9335178518314481852525),(1739,138003206561927),(1740,549493036112338997),(1741,4160987161),(1742,990910679572709523),(1743,77380144857966262831538351),(1744,138554573168781),(1745,1044962122512498852),(1746,15944596504596),(1747,120960977617050),(1748,140751515803838),(1749,1135039063399170237),(1750,120411020517511),(1751,136904701575337),(1752,508967238012370985),(1753,72845344589573134576918664),(1754,1139543212245295261),(1755,16980517045),(1756,9999671349),(1757,1062977070777794597),(1758,77380144848956864486310063),(1759,6509953053),(1760,6510067741),(1761,7969961801733610045576),(1762,8486475169637500305542),(1763,77380144857966262764421296),(1764,563003285440184388),(1765,120411020517526),(1766,1067415241073754160),(1767,100617260679318),(1768,7584096273),(1769,9335137994716412084412),(1770,139104396026076),(1771,1648379043718479911),(1772,16980582616),(1773,140754200207513),(1774,126457663250599),(1775,9335065929974743187652),(1776,139104060448981),(1777,1040432131183288470),(1778,1013428673683046548),(1779,12012920852),(1780,76473745654667421699965096),(1781,1819522427433730096),(1782,168800160675842414601829821991250282487814),(1783,8254873632),(1784,1031424932129874068),(1785,1927044338699638477313940735967236),(1786,1085467027878158481),(1787,707149264137109638),(1788,255032272667680624427061526532),(1789,1031427681311695017),(1790,1085494515534733448),(1791,47834460635158),(1792,1837528577726980174),(1793,1153058409375604949),(1794,1035953266741813289),(1795,727940178971584252433408524294),(1796,1040457421293019305),(1797,1842018980395655174),(1798,68725986992196),(1799,8744693534779314937998),(1800,65893504545895159423975566),(1801,1153060608801169580),(1802,2292169807269803029477903456124964),(1803,9445872513898734149806),(1804,6973648475517619445893),(1805,614085967227608350223638904980),(1806,28110661563310171893194758),(1807,1013428126947401881),(1808,8449626711987856973988),(1809,16617114660564635238629881849370001412),(1810,17115575225833647617442535253821538310),(1811,68725651120165),(1812,131957436235919),(1813,563000534513369133),(1814,391858251249369095),(1815,37936708091909),(1816,689133216091668501),(1818,1067410293070250020),(1819,184665178586120209),(1820,116010624778388),(1821,9335097462319832539309),(1822,17181941823),(1823,139104396042430),(1824,17181425775),(1825,16712081577),(1826,138003139313814),(1827,1071974922103275670),(1828,138003206561942),(1829,16711950551),(1830,16712007905),(1831,563003285574426644),(1832,93545605664988381443473181798442994119625301590851589),(1833,623994323909329235071697453192),(1834,131406002446470),(1835,70126220951341722831732870),(1836,6752269527285920596103),(1837,574474002033391384641664237702),(1838,136905372786914),(1839,594282856124500891624589729940),(1840,2292152472784079615701248995540996),(1841,1130524467044843668),(1842,7674633757517434462344),(1843,7674633757517434527889),(1844,105181121517887267174752284),(1845,855784545252917383),(1846,9445818456958974501009),(1847,544996034964398118),(1848,544994935452770340),(1849,7583670304),(1850,8486529173794392449040),(1851,454893802491289620),(1852,1837521980522930254),(1853,83572547723273),(1854,4464575992129231691817),(1855,5192923328738667914020240177209492),(1856,454892702778163205),(1857,16980492513),(1858,77380587633867219133939732),(1859,139104932995241),(1860,2990417),(1861,1153060606586691772),(1862,47833453633555),(1863,140754200436905),(1864,633900261816956550506475683992),(1865,3837386668333064380454),(1866,128106796458149),(1867,391843405828882440),(1868,139103389237426),(1869,9445872508950931742893),(1870,1139534415615705294),(1871,139103322218702),(1872,1134975279442591768),(1873,8560113501852780404871),(1874,255042852133805447216663412740),(1875,1139511323119058996),(1876,4501469469831491633191),(1877,432397797070323788),(1878,2535548814157015163209898149330948),(1879,47832447107091),(1880,1648378493358686247),(1881,15717068780756244143063044),(1882,30226281806164425760096260),(1883,14315123789751604518916),(1884,131956697145449),(1885,137454457176239),(1886,84122774061188),(1887,131947905556497),(1888,901257829432703996034072281156),(1889,26296165952668867930267652),(1890,9445818456958303469725),(1891,508963937866604583),(1892,2515298598550983041090666382344268),(1893,103366375415956),(1894,3020103697),(1895,3763487110841554223108),(1896,46733204037657),(1897,16980385975),(1898,1022438075987951764),(1899,53332622811168),(1900,1139547611097530584),(1901,136904567357609),(1902,30829305680793252013326340),(1903,8486529194685113376822),(1904,191870819483724),(1905,307037240588872628475169177628),(1906,16322195845417701916852228),(1907,8781695141205171814550),(1908,1071983720276615337),(1909,6494015113553259995281),(1910,27203967239144242988359686),(1911,885524789128048197636),(1912,30224768984008543076139012),(1913,7969754634501483577489),(1914,17531416839961858464342022),(1915,222105040134176),(1916,4058752127205888016406),(1917,118761685704851),(1918,454892702778335252),(1919,1044931881915957381),(1920,7822122094977765023765),(1921,8744747577974843482260),(1922,972895731307700377),(1923,7969961827022176043140),(1924,30225101070441715888963590),(1925,103915929854108),(1926,26296092152191670418612244),(1927,15717068780757343856017412),(1928,1783478785128718412),(1929,68725181423645),(1930,1031423832416788613),(1931,137454926880940),(1932,8117526774614708363397),(1933,391847256133115929),(1934,117661570228361),(1935,81917307691044),(1936,8892402627248280846502),(1937,1071984270166999175),(1938,3763541157889266212870),(1939,968374537145335961),(1940,972865490711109768),(1941,463904850171043881),(1942,3837386668332997222408),(1943,7969952794534355206277),(1944,116561924366485),(1945,391843405828792327),(1946,423386199232012307),(1947,8043676736929299374215),(1948,8043636202332354715783),(1949,7969961814378463568008),(1951,28715308994614063085436932),(1952,9335065929974877429893),(1953,972895729294295190),(1954,104465886920857),(1955,27203708975712865310138412),(1956,104465887043750),(1957,299612623073587295913683378214),(1958,968361891083747464),(1959,31131795439656287464644612),(1960,3837161484502867968005),(1961,824256599484260375),(1962,53330475089945),(1963,161082346160172),(1964,68726725238869),(1965,25691666153874806527926278),(1966,279808000370424894123485380652),(1967,11073396756),(1968,50583374045252),(1969,34156176249234388490338350),(1970,1040450275608101017),(1971,1040455223477985433),(1972,126457663250575),(1973,17114986961677228093904426061900455940),(1974,2089231806845364757556692634509333),(1975,810742502202318997),(1976,3959857188),(1977,8302003224201131196573),(1978,122408203811973330150506500),(1979,68725584339012),(1980,468429889603969032),(1981,382819713698390024),(1982,3689691126247949672454),(1983,3837377684775725506565),(1984,4464575992130506661895),(1985,46733808017433),(1986,143617668984422448746939432964),(1987,508966138500743209),(1988,7583809577),(1989,68726725271643),(1990,3468402264857574121497),(1991,15053106176229332729888),(1992,1842020078028251140),(1993,8389492795),(1994,17181818943),(1995,490947889351532594),(1996,13429788191944442781740),(1997,7583809581),(1998,508967238012370989),(1999,108307734503444),(2000,423386199433338905),(2001,5132063715691100230139965900783764),(2002,30829748429675369062522886),(2004,4612194985665400447056),(2005,123709488275639),(2006,4464575992130507022343),(2007,563017029469773901),(2008,5030592243528567699611490844876950),(2009,554003234286264358),(2010,240189082819664412155060797484),(2011,232760535889618931535023636501),(2012,279253417023840293),(2013,614085967227608350223638904968),(2014,468430991934283783),(2015,468430992672546863),(2016,55529028624425),(2017,53332018634781),(2018,14647097629632178044934),(2019,810716109090504756),(2020,170159794680888893517279396277448190820380),(2021,391835709247488007),(2022,633900261816956550506475659416),(2023,98531291680769657035685929),(2024,6612323053149434420283905973493782),(2026,508963938873499696),(2027,756683361539653648),(2028,279805884639560104079702491140),(2030,20771175325707727691258799827561127942),(2031,15089828495700107870212),(2032,16980385982),(2034,52232909922372),(2036,123314123377395616809844740),(2038,1080963426639806518),(2039,8389353557),(2040,906205962517234262817561231398),(2041,441403896880578610),(2042,132506655137975),(2043,432397797070307399),(2044,29017724957496905730457622),(2045,4612118416224122683468),(2046,1139534410983850008),(2047,1139534415548293277),(2048,140754468872423),(2049,12839492374438441771036),(2050,140754468790447),(2051,139104396042423),(2052,6198790622437203173461),(2053,100617462005910),(2054,1080987617908981872),(2055,76471273520681237493497884),(2056,16980385846),(2057,310765968152494085),(2058,3689740674640413638676),(2060,25691666045788415471034374),(2062,614091105568206140507033960600),(2063,1008905832601747510),(2064,5131994378049184025188244694171664),(2065,1085491220019650705),(2067,76472860116310862739587152),(2068,72542190500197424905486377),(2069,12147957814),(2070,8302025711409251090448),(2071,1153060609002873052),(2072,66497561465179073204191284),(2073,980479945325401194999694303268),(2074,96218006077585),(2075,29140078370836),(2076,30830486412042050748956678),(2077,3556933651),(2078,25692293347692855265779733),(2079,7305658333200229924999),(2080,1139536056761974838),(2081,13429788191944442880044),(2082,1783494178157273166),(2083,9445872477062477267092),(2084,255032272667680626076328968196),(2085,1992356458997481521156),(2086,382836208453361669),(2088,36907332026283506915643647397667054895100501999620),(2089,68725651382341),(2090,563000536661114957),(2093,9445759881019847917668),(2095,18611240657498897630532636300525223940),(2096,3615931166055800913958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753221,get4 s2753221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd432f83510f35 0xd4617e89a70b16 0x13d619884f50169 0xd4419a82570725) (w 0x41241de860b091e 0x1db45e3899903ee 0x382c29185210f76 0xbf4716904d12ca)) (q (w 0x184435d4351888e 0x2d41a884f48c17 0xcc61988fc10662 0xd461e88fd50bc5) (w 0x1b6437582d30f4a 0xc8c0fd90370f8a 0x1b9227ac31f0602 0x178c13287a505a6))) (q (q (w 0x123c6d88037007a 0x2d942048405081e 0xbfc34a84f50d3b 0xc8c18f81fb0cae) (w 0x11a426484ed206e 0x340a27ac44708ce 0x195c231869907ca 0x3a4223831b1ac6)) (q (w 0x37cc822469981aa 0x3a42238d6313d6 0x1a64232876d81aa 0xc6e27a84470636) (w 0x38ac34d83e506a1 0x1ebc6018c651fde 0x1a66265865e86a3 0x2f1e2a986111e41)))) (q (q (q (w 0x3a470586e706a1 0x13d4231831b01aa 0x1a6c1f2869c9be7 0x7dc2238c031fde) (w 0x111c2318df31ac6 0x2d419884f501d2 0x48c247469d81de 0x1c1e8870b0812)) (q (w 0x35407484471c16 0x130c2718eaa800f 0x77c5ee4df389da 0x1cfc13f871d0e9e) (w 0x178c3b887a88e9f 0x19fc7c9865f0ee3 0x162c17182d30e9e 0x36c401b803d04ca))) (q (q (w 0x1024202840f091e 0x13b427184471be6 0x197c3b8869497bb 0x7dc5ee80068ee3) (w 0x119426184ed0eda 0x3bc27a831b0d3a 0x111c1988b59016a 0x197c2f08ba48637)) (q (w 0x123c767854f1ce2 0x1c36f83cf0996 0x358c3d380e901aa 0x111c18d81fd186a) (w 0xc6e19880b501de 0x414227ac22d0b15 0x27ac3738b5909c6 0xbf4716896501aa))))) (q (q (q (q (w 0x119234ed04d088e 0x382c373869d06a2 0x2d4077896501aa 0xbf4716904d0662) (w 0xbf45c7831b088e 0x3a443fa431b8636 0xd4639883088663 0x3aaa34ec135001d)) (q (w 0x36c411c473187c6 0x10142078ea12082 0xe6a11cc4d50e62 0x1db6171873183a6) (w 0x132418d80ef0471 0x111c2338469016a 0xe943af87268473 0xdc01e85830f4f))) (q (q (w 0x2e960008409091e 0x2d125eec00116ca 0x29640c24e338716 0x3a4626a84e50a5a) (w 0x8e4750844708ce 0x8e618d80b501de 0x2d22790c4ef0e21 0xc2c59e8a3312c2)) (q (w 0x20f43ff8887109a 0x61c18590469e7b 0x32479e8fc7107e 0x3f4e80f87f49f4f) (w 0x1b1c1c983790d79 0x3e9c17286851fa6 0x3cf60648f3d1f8e 0x2d927d3c9831fb1)))) (q (q (q (w 0x19842b94fd9803a 0xc6c0778f3c9fb7 0x3e9c2324f3d8472 0x20e46d882e50a56) (w 0x303436086c50c06 0x111c41686850716 0x1fea7f1c5210a46 0x3e9a7f3cc711fda)) (q (w 0x148c7f38fa785ca 0x3e9c8074fe78a42 0x3f641ee853703aa 0x148429184631fce) (w 0x3e9c74884649f4f 0x3cf47508fe3088e 0xc6c05a80ef0472 0x1a9c2108dcc8473))) (q (q (w 0x1a1436382e50a8e 0x13540f488332062 0x1fac22384671066 0x3a4630e8e829b9b) (w 0x416c67588891316 0x1a1435586a7054a 0x21dc675887a9e7b 0x3cf634281871e7a)) (q (w 0x13d479e82e51fa9 0x3aac2048fa7881e 0x2f3608f8bcc9fc7 0x1bac00f801904c5) (w 0x3f8c6e64fe79d5e 0x11a41f184d50992 0x373642e844708ce 0x8ac7f1c03b0b05)))))) (q (q (q (q (q (w 0x8ac7f1848e9fd7 0x3f8e39086dd0242 0xef27f6c31b105d 0x3f9c3b19017845a) (w 0xe9439487571fd6 0x1d8e00e83cd1fd2 0x180c32d8c4d0d7d 0x3fa611684f50b12)) (q (w 0x123c05781211a05 0x2d422383cd0ec6 0x123a3b1c01d0636 0x1408f8eaf202e) (w 0x1e443c98fe30ed2 0x2d422387630a4a 0x340a3b1c01d0636 0x10245d2848f015e))) (q (q (w 0x111c00e87630796 0x2d418d82391b9a 0x3c84755476381de 0x3fc23b4c4c305ca) (w 0xcec19e865b06fa 0x1e843b48f3d045a 0x102424485250f26 0x4082790c4c309aa)) (q (w 0x3f8c072898305c6 0x135429287690f22 0x3c8424780af0986 0x3e9c6e6844708ca) (w 0x1d8c23284d51e42 0x2d418d8239088e 0x1d8e42e8fed01de 0x1da6741861b07b1)))) (q (q (q (w 0x1d8a3c8c3030cbd 0x41823b1c2550d1e 0x49c0754dcd8606 0xf7429b4f219d5e) (w 0x3acc37581d507a2 0xe3c7e74f3d803a 0x123c19e83dd0a6e 0x3cf4090822b17ba)) (q (w 0xc6c2238fe30eca 0x148c3478239060e 0x1d8c12a80b50a42 0x197a7d3c01d08c6) (w 0xef23bbc7770f3a 0x123c1bd87770eca 0x1408f80b1179a 0x1a3c11c84471f4e))) (q (q (w 0x2d43b185210a46 0x1dbc77b477784aa 0x3e9e29684e10f3b 0x148c223877708ca) (w 0x1a3c11c87630a42 0x119a3bbc255016a 0x8e422387771f4e 0x2d429085230d1e)) (q (w 0x340a3bbc76304aa 0x754232853707ba 0x3e9e0938eb309ca 0x11a42708fe707a1) (w 0x3abc5828fa708ce 0x148c2908777045a 0x111c34782390ec6 0x954183831b016a))))) (q (q (q (q (w 0x1d8e14982088473 0x123c01e80370b05 0x1dde1de848e8b07 0x1cf439284090b05) (w 0x407586fd0e06 0x10247924583800a 0x1e4633f8790960b 0x10245d2904b091d)) (q (w 0x3f4c4194ba58796 0x3f4e0a083489f4f 0x3f627f1cb6d1009 0x2d4290852320a6) (w 0x111c6e4825509c6 0xf945ee8d029fcf 0x13c42328fef0d36 0x2d422380d301ca))) (q (q (w 0x3aaa7f5c2550636 0x3f9c05a8feda0a6 0x3fc6223825508ca 0x3fc480dc4cb0d2d) (w 0x745d28255016a 0x2d4183844708ca 0x3fe25d2c2550636 0xc1c18d84471e1e)) (q (w 0x95405a84c31fce 0x1e7c3844ff189da 0x102424787098246 0xb4c16d82e51f92) (w 0x160c7f880031306 0x111c5d284c309da 0x954183831b016a 0x3fb22c1cfeb1fce)))) (q (q (q (w 0x123c2048fe71fde 0xc6c232801d1d86 0x2d422385831fd6 0x3b0c7fc479f84aa) (w 0x160c7f3831b088e 0x95405a84c31fd6 0x31925d2c79f09da 0xe5433f81df0e3a)) (q (w 0xcce19983350ee2 0x8b47e48409091e 0xb4c16d82e305ca 0x13b45d28983024e) (w 0x2d42238feb0f3e 0x160c7f38255060e 0xb4c171874e8b07 0x9843d382088e3b))) (q (q (w 0x824159890a8413 0x1dc433f871d0726 0x1d3e0ef839a8413 0x16143298cb70d29) (w 0x1d641d242098412 0xb6c1c9837f0e9a 0x2dc104827b04f2 0x103c2478db10dbe)) (q (w 0x2f747558409080a 0x132423483070636 0x13b456f8e4f016a 0x954223858308ce) (w 0xb6c17287088413 0x3944133848f05a6 0x393c001801f0032 0x13b42348bdd15be))))))) (q (q (q (q (q (q (w 0xc6c2c184c908ce 0x111c12a8307016a 0xdf439f42098412 0xc6c5ee8eb484f3) (w 0x3aac204848f023e 0x13b472784c908d2 0x95405a858308ce 0xcca384c209088e)) (q (w 0x99c13182db05c6 0x36c4384801f0032 0x1014207848f09ea 0x13242348eab0812) (w 0x119c2768adf1c9e 0x2d42c18209088e 0x2172104c255060e 0x123a104c2090472))) (q (q (w 0x98211cc265006e 0x3c9449082291876 0x358c787848f0812 0x1a6c33f85610bc2) (w 0xc6c05a8fef0d2e 0xe8461a8255060e 0x8a6104844708ca 0xf4131c03704c9)) (q (w 0x3dfc2a783088667 0x3ac00080150036 0x160e3488bd48613 0x1c2627182291c9d) (w 0x8e23a6c0af1ff1 0x1b946328409044e 0x3acc37e87050e7a 0x8a4464422781d6)))) (q (q (q (w 0x8e659f8f168453 0x1a523acc4c31d55 0xcc23b8c5650ca6 0x122198c7fb0d9a) (w 0xcc444e88390d9a 0xe6c1bc81cb107e 0x197c33f871d0726 0x160c3b881f90aba)) (q (w 0x3ea47d38113016e 0x1024202840f091e 0x111c24184610eb2 0x2d418d83070cde) (w 0x13543848255186a 0x1c72024c2090452 0x3de413285611f26 0x1b7c01e80371ac6))) (q (q (w 0x1247558409091e 0x30d418384470742 0x8a426187090412 0x1d32024c255016a) (w 0x1cbc18440b78986 0xd4438543098e02 0x358c7598123002a 0x77c39c83948247)) (q (w 0x9943c682e30efa 0x89c01e803704fa 0x48c00d81f91d66 0x1024207848f11be) (w 0x2dc184871b208a 0xc6c223804908d2 0x1c241048c35060e 0x95405a82290986))))) (q (q (q (q (w 0x984159873a8093 0x358c16a89eb0726 0x34c07285610bc2 0x300c56f84650d36) (w 0xc1c223804909e2 0x2c12024c2550412 0x47c757848f045a 0x12461a8447000a)) (q (w 0x95405a84c30412 0x95475580b4816f 0x40ca091c209186a 0x17843c882d585aa) (w 0xb52184c9eb0ab2 0xc245ce42d593d6 0x34c0728bbd1ac6 0x111c23384650452))) (q (q (w 0x8240248255060e 0x15846b183088453 0x8941be82b88613 0x1cec6328411081e) (w 0xae64f586e7208a 0x1e4415c81211ff1 0xc243b881f90aba 0x30d418384470742)) (q (w 0x130c27182090092 0x8a405b8255016a 0x1c4c0b787368573 0xcd41ca81df0e32) (w 0xb8c0918409091e 0x3acc0ff812705a6 0xc6c2b38d630cb6 0x2d426184e3060e)))) (q (q (q (w 0x11a405b84f104aa 0x1a4402484470572 0x48e11482090bc2 0x6c3be8303044d) (w 0xc6c18385e10246 0x95405a84c3186a 0x11a411480b709e2 0x82402484470572)) (q (w 0x12610482b90f1a 0x1408f89ad0eed 0x3f3c157873e816f 0x123c181833d03f2) (w 0x38b41158d631f02 0x1d9c05b89eb0242 0x148c2908f110ede 0x318c7bf89ac816f))) (q (q (w 0x111c2a78c791f02 0x14bc1cd41238412 0x1b0417286031b62 0x31c4342838b0ff6) (w 0x3c0c2fe416f8fda 0x6b461486ad07fa 0x3f8c0efc68506de 0x153c6f5865e844f)) (q (w 0x123c0588ded1e4a 0x8a63b7904b1e7a 0xe5215ccdef0d05 0x75415c865f045e) (w 0x146b180eb0aba 0x3c443b787010452 0x119c23283a1073e 0x824183831b088e)))))) (q (q (q (q (q (w 0x2d429085230092 0x784113422984aa 0x5be0b78fe301fe 0x1b0436286032051) (w 0x20b4342838b181a 0x1354272852b02de 0xc6c1838ea10452 0x2d402482090aae)) (q (w 0xe7c05b416f84aa 0x2d422384650742 0x89e0b782550412 0x2d422383a1016d) (w 0x13840b7820904aa 0x306c60b4229844e 0x3ac46d880b703fe 0x1ee411484691e42))) (q (q (w 0x39e43b787070f5a 0x89c272852b09c2 0x148c290816f0246 0xc1c18d80b5088e) (w 0x2de12a80490412 0x124183831b1d41 0x40447d3416f84aa 0x95405b83070636)) (q (w 0x23cc637416f82de 0x1fb40ffc6c70d0a 0x89e3f587f50ffe 0x2a92024c04910b9) (w 0xcb2114c30b0f8e 0x8be4c5828719ca 0x1b1c5d3838d070a 0xc6c18387eb0fea)))) (q (q (q (w 0x119c0648049016e 0x2dc215cc255088e 0x36c443d818718d6 0xc267558405081e) (w 0x5bc05a812310f2 0x111c232839f0092 0x95418d88330412 0x3abc7594335816e)) (q (w 0x61a1a8c22d1f02 0x260436083791f12 0xf641a888790c36 0x20340f081df0a2e) (w 0x1a1441980c90aae 0x3e047778f2c86a3 0x18bc4c589148acf 0x21e436086030c3a))) (q (q (w 0xde41cd81d30ace 0x159e34282e50726 0xaac7c0905f1fd1 0x160e5b8898b10f2) (w 0x21ec0c38c6b1852 0x358c16a45678ace 0x180c31785610bb2 0xe4c1bc837b0d82)) (q (w 0x160c48042d585ca 0xb5443d818718d6 0x34c2b3851b07f6 0xf3c26083510306) (w 0x11844198685066a 0x5bc05b83070636 0x11941d084670092 0xae4104844704aa))))) (q (q (q (q (w 0xcd64ad880685ab 0x103c0b78123204d 0x11941cf8eab080a 0x2d405b8209088e) (w 0x3a7c16a804904aa 0x3aac20082d50092 0x8242238465073e 0xd4612a80b5016e)) (q (w 0x8b43018f951e95 0x1da442b43cf9776 0x1a9c2a383f10a37 0x146a2b3c6850d8e) (w 0xf3c0f485670a16 0x2d41a884c10d8e 0xae4104804902de 0x77a15cc25505aa))) (q (q (w 0xc2216ac0ff03c2 0x135416a880d09de 0x1fd441988790986 0x1b1c4798bca85ab) (w 0xe344c543098fd6 0xfc450086390d7e 0x1a9c48381e90a8e 0xb5418486850d8e)) (q (w 0x48c183831b016e 0x12415c84d50986 0x2d4104855702de 0x1844814435184aa) (w 0x151c74184210c06 0xd4441b86c703d2 0x130c09182d50612 0xc1c02482b909aa)))) (q (q (q (w 0x8242ab80b50636 0x1260b780b704aa 0xbf41cf8e2d1dd9 0x1ffc3f58dc91c9e) (w 0x38423340b5888e 0x48e17e8e2c816f 0x3e2c755840517ed 0x48c705416f8baa)) (q (w 0xae65ec8b648413 0xb5610985c31a01 0x1d1a183ce2b1e11 0xc747058f090516) (w 0x12422382fd0246 0x17b42bd430981aa 0x1ed218dc5c3041e 0x26ea1a8c213165e))) (q (q (w 0x130609883cf8716 0xe2c47f86650d79 0x34140e3451b8262 0x4c41c588ff1ae2) (w 0xf3429245679cb2 0xe346a545838796 0x2dd2348c98b0c73 0x82c1fd85fd1aca)) (q (w 0x354419689010d56 0x38440e347098d0a 0x1b0204ac12f012a 0x1c2e332830d1246) (w 0x20b4389c0e10fd9 0x1c767d687f88e37 0x1ce60708e0b0fee 0x1d1e33786ff105e)))))))) (q (q (q (q (q (q (q (w 0x1fac41b80cf11f1 0x111c104474d888e 0x55c79989ea8413 0x8243f580cf1762) (w 0x48460c47598e36 0xdf45e6839913d6 0x1dde69d873e8ed3 0x1c2c193479190ba)) (q (w 0x14bc62a866f0dae 0x30f43f7470b8a52 0x215c57d8b648f3f 0x1e7a3d6c6c10c06) (w 0x324196820b0e16 0xf42385d0091192 0xf742978f110eb2 0x1d6600e85210a46))) (q (q (w 0x48c06a82fd060d 0x30f43ff80b50fd6 0x148c024871b0eb2 0x111c23288c90a42) (w 0x199466389d4816b 0x745b285570e8e 0x1d323acc3dd07a2 0x1d1c3308b8d0e72)) (q (w 0xf741e887590636 0x19bc36b801d073a 0x148c05a838b0f3e 0x232422384650a42) (w 0x1e4239cc5292012 0x1d1e3b4839506f6 0x1dbc464874d803a 0x1d66223846507ba)))) (q (q (q (w 0x8ec12189930f59 0xc2c1ee83430446 0x3c443ac883f18aa 0x1c2c3cf83dd0a5e) (w 0x32429085230e72 0x23242238465003a 0x300c3bb470ba012 0x206c3acc7690e73)) (q (w 0x1d1c41f47779056 0x30e47034747803a 0x1dbc5b687468f23 0x148c1ee852f1e22) (w 0x111c23288c90a42 0x12dc67b479f8e16 0x386c094812f001e 0x30cc34147ad8f9e))) (q (q (w 0x160439f8fd90cbe 0x3abc1be837b046e 0x3ac0028305179a 0x3c443b787010e5e) (w 0x75400e85210a46 0x242e1cf88548f6b 0x84448ac07b0065 0x242c3da902a935b)) (q (w 0xb5470d8113091e 0x14dc0e581dd0f5a 0x120c23083190f3e 0x11941ce80c90092) (w 0x19bc36b88c9088e 0x1e7e38581490a52 0x38ac39185610409 0xf9432b8f11063a))))) (q (q (q (q (w 0x20ac40c869b0d2e 0xe6c15783948f5b 0x2a9642689bb8e72 0x8243b487391079) (w 0x111c232801d154a 0x332441b47399192 0xe2c47e82230486 0x159a552c83d0262)) (q (w 0x26ec40b8b8d83c2 0x1dbc39c8aa51f86 0xf742978f1107a2 0x1eb406485210a46) (w 0x111c23288c9003a 0x12dc0b647398092 0x32423087d300e2 0x3b0c3da848e973b))) (q (q (w 0xf445ce8209174b 0x148c294866f0906 0x111c232801d0a42 0x7740ea81cb0292) (w 0x2ef634d884c973b 0x11941f2869b1079 0x1a6c42e4bcb888e 0x743d68b9d07ca)) (q (w 0x72c2b3844708ca 0x1e7c3d687390a6e 0x119400e80c90092 0x1c2e38588c9088e) (w 0x1ddc3cfc1d51749 0x14842918f110ede 0x146c40d9053003a 0x124077882b2012)))) (q (q (q (w 0x1c2c464844708ca 0x1bac01d848e81df 0x76c0678f9102ae 0x1e7c3ac4777888e) (w 0x1dbc3bb87ff0fda 0x14842918f1107a2 0x1d662238465003a 0x30f43ff83510fed)) (q (w 0xd461ce839f07ba 0x1d641858a331a55 0x1194064804906a2 0x3bc38588c9088e) (w 0x1d1c23243518632 0x3a3a3c8c9088e 0x4a40978071135a 0x77470d8fe30fa6))) (q (q (w 0x11843a381cb03aa 0x324294866f0906 0x111c232839d1192 0x111c3a684648e8f) (w 0x1dbc3a3879f1192 0x148429180491e22 0x23242238465003a 0xd440a4831901de)) (q (w 0x1d1e223905481df 0x2db4077874d90ba 0x195c18e40ef86a2 0x745ce87ac86a3) (w 0x38923acc44708ca 0xcec81c837d06f6 0x44c3cfc48f118a 0xbf434d87e51ae2)))))) (q (q (q (q (q (w 0x2ef45e580d50246 0x14dc0ee875907ca 0x32429180b50e72 0x232400e80ef0f5a) (w 0x2d6024844708ca 0x1ddc077c6970ffd 0x3ebc61e87fe8e73 0x19ec39c83d107ba)) (q (w 0x119400e838b0d7a 0x2d428d88c9088e 0x2d638585210a46 0xbf406a84470f3d) (w 0x1ddc1ee83d08e17 0x111c232801d187a 0x29443f747399192 0x3aac204883f0eb3))) (q (q (w 0x217480d8447016a 0x1eb6024881c8f3f 0x72c0b180710fa9 0x1b9c4dd81d30f5a) (w 0x44c0578ec30242 0x32418c8409091e 0x23242238465003a 0x1b941be833c83a7)) (q (w 0x3ac75986fd0082 0x20fc0e98ffa935b 0x1d343cf885d016a 0x1d362dc8da283a7) (w 0x15ec2c285b91091 0x3aac4238409081e 0x194c18e81f50ac2 0x174c34b8fef0cae)))) (q (q (q (w 0x12440d882d177a 0x74c232839d016a 0x1584784479f888e 0xbf434d8e2b063a) (w 0x119423380d50246 0x1e7c417882d888e 0x74e3a381d30092 0xcec1be8581046d)) (q (w 0x21723a3c4890672 0x44c47f41d383a6 0x3aac204848f0f3f 0x74c1858447016a) (w 0x406c223846520a6 0x1fd407088329377 0x2e967cb869a973b 0x2ef607787eb0cae))) (q (q (w 0xe2c1218b8b0695 0x237c0898839106e 0x1014207848f1f52 0x2ef40708eab0812) (w 0x232423280b5073e 0x74c22389bb2012 0x15ec2dc87f89717 0x102420781f50b0a)) (q (w 0x1a6c75585d3063a 0x1fac3fb86570ca6 0x11941ce80b501de 0x2e2c80489bb088e) (w 0x123c08d8d029797 0x2f2c0678eab0812 0x111c232801d016a 0x11948298b8b1192))))) (q (q (q (q (w 0x281407740b5888e 0x26ec46480b50996 0x3be1a88696816b 0x20bc34d8a058ac2) (w 0x1eb44dd8aa49717 0x81205ac1d3016a 0x195c715831d0f4e 0x2d434d83e50d2e)) (q (w 0x119400e89bb1716 0x2d602484471192 0x8ec0078a25113d 0x23fc1a181410276) (w 0x205c0e9c30b0716 0x2d605a885c8f4f 0x1ce629185210e71 0x3b3c0208a670d79))) (q (q (w 0x214c36383349377 0x119c06d80b50d0a 0xcd63f78739088e 0x15ea533c1d70f99) (w 0xf62552c5c30bd2 0x23e44dd4b8b8bea 0xdec341865e9797 0x2c45e6848f0e8e)) (q (w 0x2c60758ec3000a 0xca40fa8b790735 0x38b417d865b0606 0x75406987691e7a) (w 0xc6434780490162 0x232400e80c9016a 0x1c0429085230ede 0x11941cf8f110e5e)))) (q (q (q (w 0x40ac19a8149088e 0x10479e4769866a 0x18cc1c78bcd067a 0xae429787b507ca) (w 0x3b0c6da848f1052 0x52418c80b51002 0x742908523066a 0x2094464844708ca)) (q (w 0xf745b247b58092 0x1ed4412c1d50a6e 0x148429180491036 0x23242238465003a) (w 0x75415c47b58ed2 0xb541b7884b100a 0xae61ce88471aa2 0x204c5bcc36f1aa1))) (q (q (w 0xb544854bd59106 0x14dc1c7863317aa 0x2f345b283dd07ca 0x119400e839d0192) (w 0xa5216ac4471192 0x81c4d68537071e 0xcf41ee83e507ce 0x1045b287250606)) (q (w 0x3ac79e87031c5a 0x124761848f05aa 0x119400e81490632 0xae441288c9088e) (w 0x119400e87690f6a 0x148c29088c90192 0x81e19a80b5088e 0x35c47ea82e70fb5))))))) (q (q (q (q (q (q (w 0x307443d42b990f6 0x262c3638d6685ab 0x32442986c70e12 0x23243d68207016a) (w 0xf9e6b3898a840f 0x38a40e347039aa2 0x1da61c68d4c8e4b 0x15e23dac5f70d51)) (q (w 0x35443818b2f0d42 0x1a1411c47038426 0xcd45b682068473 0xcd639c87ee840f) (w 0x26b63fd80e11071 0x278c3f380e70fd5 0x143c3638fcc97ab 0x2f54337848308c2))) (q (q (w 0x81c2338335173a 0x17f219ac0b5088e 0x6b4356807f0102 0x2fde1c68eba97bb) (w 0x5dc0ba8083050d 0x26a2041c1ad034e 0x1a143608c1b871a 0x1cbc10480b0986b)) (q (w 0x3c443b783d10e02 0x30ee2908523088e 0x1a3c02481831216 0x111c2338465003a) (w 0x2d419a883f0292 0xf44104882e9217 0x81c2338465073e 0x30f62908523088e)))) (q (q (q (w 0x30f441a8fc3101d 0x242e103883f1216 0x386c09181130e15 0x111c24184611032) (w 0x72c29480c90cde 0x1da41b48286987b 0x21643628b250636 0xc2438581130d0a)) (q (w 0x72c61e882f0246 0x60c61d83dd0a6e 0x741ce868f0092 0x524223846708ca) (w 0xcd441f85210a46 0x242c2ab80b5040e 0x20647e188008613 0x744128802866b))) (q (q (w 0x20967e188068e17 0x242c2ab83090e16 0x119c23285230a42 0x8da184c447040e) (w 0x3734204840f11be 0x132c3418eab04fa 0xc7213ec7330cbe 0x1a3c024827d0aba)) (q (w 0x8243cc8583016a 0x119400e81230dce 0xbf4223846701aa 0x160c1d28309107e) (w 0x20bc10487610f32 0x81c2338465003a 0x9f641f8309088e 0x20bc184c0e7100d))))) (q (q (q (q (w 0x18b416c860e8997 0x160e3b48b748abb 0x1c2e0f081e91019 0x5e4143808507b1) (w 0x25540d681a702ee 0x1a145fb861b1352 0x30ee362851a9217 0x7846304c3d9072)) (q (w 0x23240738c61981a 0x1b142b3882898c7 0x30f46318c6b981a 0x1fbc46480c90092) (w 0x2b143e84c3d8e72 0x20642b381e70396 0x7840f387cc8fa3 0x72c29b842b18c7))) (q (q (w 0xf6403d8c9498df 0xb34457800f1352 0xf6c00342cd883a 0x5e4166803507b2) (w 0x1074064832f02ea 0x1c2b38334800f 0xe2c0e181c70d82 0x32429086850262)) (q (w 0x1f440738c6f000f 0x232406487ef187a 0x23c219ac0490e72 0x1b1c28787399352) (w 0x1b1c5d383890fa3 0x30f64648bd5173a 0x81c13e83351d4d 0x1c2c2b34c6f816a)))) (q (q (q (w 0x39c06480491046 0x30f44648c6f1da6 0x9f410380b5066a 0x81e06f8776816b) (w 0x2d42918e790fde 0x3c00880b084fb 0xcd670d8129025e 0x120c40b884d03c2)) (q (w 0x1dde0a480c90cde 0x204a61ec1e11001 0x7846318dd11b6e 0x3c1c68d8e98df) (w 0x1f3c0088287011e 0x3744058817702ea 0x35442fb88291036 0x77c61486ad034e))) (q (q (w 0x31bc342814906de 0xcd440240118192 0x5243bb8c6f0022 0x120c23080c904fa) (w 0x1354024866f088e 0x1dbc27284e30a52 0x1c1c39a84e10986 0x4629180b51cf2)) (q (w 0xe52058cc370ffd 0xb843a0827d86f6 0xe441b7891705b2 0x1a1461b87ed0fce) (w 0x139427184d50162 0x148c73c852d0a56 0x2aec01040b1816a 0xe3404b81c5057e)))))) (q (q (q (q (q (w 0xcc512819900f6 0x3c0378211113e 0x78470d8129025e 0x86415881701fe) (w 0xc0c1bd870d059d 0x1d04301838d011e 0xa1c16882d90f9e 0x245c6e882e10c5a)) (q (w 0x354440d882902ee 0x69c0ef85d31e06 0x3fc0f08c290d5a 0x310204bc68506de) (w 0xe54716874706f6 0x3c108832905f6 0x4a409783a1091e 0x1c0c70d880f0226))) (q (q (w 0x201439a84e118de 0xe7401080971002 0x14a4271844708d2 0x39e423084830cde) (w 0x1354295852d0a46 0x2c402480b509ca 0x1b143488c288333 0xa9c5a8826c866b)) (q (w 0xa1c16886ad0416 0xe341c283991316 0x1f3404481c706f2 0xcd44098dd118c6) (w 0x40c007812f00d2 0x25c400819901e6 0xe7405880210d0a 0x118473c801108d2)))) (q (q (q (w 0x12433784470906 0x138c291852909aa 0x2d4296852b09ca 0x28cc11c898a8023) (w 0xd0a010c30b1d96 0x251c04bc00f0482 0x26dc4de8a030416 0x1f9a058c30b06de)) (q (w 0x8406480b1186e 0x139427190090f4e 0x250c7504199816a 0xcbc0cc81491fc6) (w 0x2d427184e50022 0x2740b782e88023 0x9ec7ee80790ef2 0xabc11a837f0b16))) (q (q (w 0x1ccc3a883950736 0x1b6437386f70e86 0x37c0a5814d0236 0x104420280490fda) (w 0x10246ff80af081e 0x2d427684c31d56 0x3aac20484470eb2 0x1e605a84ed0986)) (q (w 0x2764028a510fcd 0x212c3e982e71fa9 0x1da40e386cd011e 0x2cb42bc414d871a) (w 0x18b442385d30426 0x289480e884b02de 0x19bc42281e5029a 0xe743ac840f080a))))) (q (q (q (q (w 0x44c04e807908d2 0x118475584091bfe 0x130c26a84470906 0x1e605a84ed2012) (w 0x23e4448855d0e21 0x1e4c3cc901d0f42 0x19bc241852503ca 0x205c43f87ff09aa)) (q (w 0x130c3a483df07d2 0xf8c23480df019e 0x1ffc52a84090e92 0x111c2308079109a) (w 0x295203cc0b50986 0x13bc42687ff1fee 0x2d4261807909e2 0x10142078bf080f3))) (q (q (w 0xcd475586a71096 0x263442284ef0d8e 0x135403c86850986 0x23e4307409d816a) (w 0x1e8415880df019e 0x1e64316871108d2 0x14941ef83e30f26 0x29542e984090e92)) (q (w 0x24c46b086ad030e 0x1354223818306de 0x1a3c00880b50986 0x33c5e5414d8d0a) (w 0xf8c3cc846901be 0x1b1c20487490a4a 0x35844068a55023a 0x1a3c05a84c3088e)))) (q (q (q (w 0x2fc435341998d0a 0x1fd419a86c70ff6 0x1024202840f14aa 0x5340cc84ef1d56) (w 0x2d426184d5013a 0x1e600880790d0a 0x20744038b7903bd 0xf8c23480c910ba)) (q (w 0x1242238eab09da 0x1c2c05a84c309aa 0x337204ec0790022 0x1c4034800f02ea) (w 0x3fc3d6816300de 0x37fc08984010e16 0x4404e88070812 0x35bc4c5409d80f2))) (q (q (w 0x1ab400781e70112 0x174c07981030fb6 0x3f5431682b905ce 0x1a1443d8dff0226) (w 0x124411887f066a 0x53620784050812 0x217436388f30b05 0x111c204848f0226)) (q (w 0x13bc755814d03d2 0x130c26a809d09e2 0x1e603c8011016a 0x21e204ec2130e99) (w 0xd0c11182430b16 0x3aac1c58409081e 0x2d426184ed029b 0x12441180790616))))))))) (q (q (q (q (q (q (q (q (w 0x13bc0a641998022 0x66443f80b1101a 0x1e418580b50986 0x53600880491046) (w 0x44c75584091bfd 0x2d427684c311fe 0x251c66341998616 0x1e40088198846b)) (q (w 0x1240ff882a8333 0xac60ff88168473 0x73c15cc79f02a5 0x89c0e982b101b6) (w 0x89e11c830b065e 0x89c0a481ff1d41 0x1354008814d0332 0x4603c832f016a))) (q (q (w 0x29542048df30169 0x46008882e80f3 0x6e44d482eb0141 0x53603d81a5035a) (w 0x1ce20ccc08f0141 0x90c71441ff8d8e 0x15e02b8156844f 0x214a11cc1351259)) (q (w 0x1fb2158c0b509c6 0xe4618c871b186e 0x27ac5e681710175 0x8241908469003e) (w 0x1c5c223812305fa 0x1fec3018d348177 0x1a1436287cb0d82 0x1ffc606838b03c6)))) (q (q (q (w 0x5c22aec0e102e3 0xe44295855d186e 0x3c442918e790176 0x2d426184e509c2) (w 0x1c7476441718022 0x1b043fd86031216 0x30341c586850d8a 0x3240708e0b0ffe)) (q (w 0x39e405d83910a56 0x13942708f110a46 0x5c400880b50986 0xc8417f8e1482e3) (w 0x18c42b0855905b2 0x180c3fd8ec90c5a 0x30341c586c10d8a 0x11a461b87ff0d0a))) (q (q (w 0x2f522acc523088e 0x2ec1c8855902e2 0x14ac2708f111cf2 0x2d4261852309ca) (w 0x40520b8c0110632 0x1eca0e6c1cd023a 0x111c1c8c4691c5e 0xe6c16c8f0c8ab3)) (q (w 0x21fc3958187039e 0x1fd45ce81cd0ab2 0x4418c804902e2 0x354c42441718562) (w 0x6144258fad0d8a 0x26a404145598d0a 0x374481a87d28107 0x21241dc848f0226))))) (q (q (q (q (w 0x1a142ac808317ee 0x111c426880503c2 0x20aa041c0350292 0x78400385598ace) (w 0x382c04183190092 0x138451180bb0192 0x130c0a485231cf2 0x44158817109ca)) (q (w 0x318a003c0b509aa 0x205c2b38c611ba2 0x382c04180071002 0xac426a80490192) (w 0x39e42708a230176 0x4427281710a46 0x27aa003c0b50986 0x6141d0c3a12076))) (q (q (w 0x11a20c2c84d08d2 0xbfc1bf43a18742 0x3b243038395063e 0x130c51184470742) (w 0x1fc506455d816a 0x162e4d481ad034e 0x7842ae884917ee 0x2b343e98685100a)) (q (w 0x111c26a8007030a 0x14b43a982b1109a 0x138451180bb0a56 0x5c40a485231cf2) (w 0x2d4261801109ca 0xa1c17880a08abb 0x71c0bb8195071a 0x3c09780890382)))) (q (q (q (w 0x1c42ae80f101fa 0x111c0c28acd0fa6 0x784003852d09aa 0xac4024881b100a) (w 0x39e42708a230176 0x13940b881490a46 0x1e00880b50986 0x1c01a89770105)) (q (w 0x2ec15884d5100a 0x148c73c84e11446 0x130c00884e502e2 0xc4c6fb4007816a) (w 0xe2c47f85590472 0x20e415813103c2 0x5d40bc8fd70599 0xa8c0e386c1159a))) (q (q (w 0x30f4098838b18d6 0x14b426a8b8d0d0a 0x2d427280070106 0x61602482b102e2) (w 0x20a40448acd0f9d 0x30341c586c5038e 0x65661e800f12c2 0x23f40e382270d81)) (q (w 0x4c40f0838b0d8a 0x3f40ca8685181a 0x14b4041818501e2 0x2d42728049000e) (w 0x3b220c2c2b102e2 0x90c301881115f6 0x23f436088130446 0x3034098838b0d8a)))))) (q (q (q (q (q (w 0x61440088170d0a 0x139429584e1000e 0x2d426180490a46 0x602003c1710562) (w 0x38a40c2c62307ae 0xa0c1218313032b 0x23f447f86c10502 0x4c41c584c10d8a)) (q (w 0x5c442286850e56 0x1c43f80491046 0x382c23441718562 0x3aac29283e30f32) (w 0x2ec3c442278986 0x130c11390030f1e 0x2ac405dc4470246 0xac4003817105fa))) (q (q (w 0x2aa003c011016a 0xf64042806d086e 0x2240478287001e 0x1f2c0bb817502f2) (w 0xb9c0e381c305a2 0x14a4198838b1faa 0x1c7c10241718802 0x1b642b08293044f)) (q (w 0xc8c32b801f0d2a 0x46c08b8f83063e 0x5c2158c04901c2 0xac43f387ed03ca) (w 0x3aac2048dff0226 0x1354337848308c2 0x1c29480110986 0x5c605a84ed2012)))) (q (q (q (w 0xe42166cffd0ffd 0x111c0b882cd01c2 0x5c600385290022 0x1dc1c8c2d70735) (w 0x5cc0c482910f86 0x7c4f586f90e2a 0x45c0e78ed10646 0x3aac204848f0236)) (q (w 0x130c22382cd08d2 0x4407380070a52 0x2d40b884ef09e2 0x5ce294870a82e3) (w 0x207463f80c91719 0x3aac204848f0226 0x14a42618049088e 0x13b441f800702e2))) (q (q (w 0x20a277c011016a 0x12441f84ef1da6 0x379a277c00702e2 0x4c42b388ff0192) (w 0x200440281730a4b 0x1c00884ef0092 0x7a4003417382e2 0x3b4c40d44ef82e2)) (q (w 0x20fa295c0491056 0x13c4277852b0a4a 0x4405a817102e6 0x3547844171800e) (w 0x3f541708f0882e7 0x794198416f82de 0x19bc24184610fce 0x47c0b7807909aa))))) (q (q (q (q (w 0x130c7558409091e 0x48c17e80b509da 0x1c2948171088e 0x1e32277c0490022) (w 0xa2c04f45258efa 0x40b42928f090522 0x18c0b784ef100e 0x47c07486d90dde)) (q (w 0x123c4b2831d1c3a 0x3aac20484050822 0x135402484ed00f2 0x1c29480b50986) (w 0x5c417e84470246 0x14a405a80bb0022 0x2ac40088171000e 0x1e008817105fa))) (q (q (w 0x1b7a008c2131405 0x14cc00e803f1f1a 0x232405784650916 0x1f9a03cc4471142) (w 0x11a2058c7ed0162 0x111c1038f912026 0x1fac05887fe816b 0x100c73c40b1a012)) (q (w 0x76c05ac0b50a6a 0x1394450848b0162 0x1c223807909c6 0xfc7ad88c880f3) (w 0x2c645084470916 0x1fbc0ed80b5016d 0x111c03c88a10916 0x1e1c2334079800e)))) (q (q (q (w 0x3e843f740b5888e 0x1e60038079016f 0x176410082e10529 0x1d432f86810e76) (w 0x1be42168cbb0a9e 0x1e0476783d105fa 0x100c05889eb1a06 0x2bc00e8e0b07ba)) (q (w 0x119405a81d503ba 0xfc29988c90a62 0x1d645084470916 0x20f4058c1e11f61) (w 0x2d60898483102e 0xe343e7808f0301 0x5d40bc82871ba2 0x69c781882902ee))) (q (q (w 0xdbc07f86ad0d8a 0x200440c8c3d1262 0x19bc05840bb8d0a 0x2284089882f0a52) (w 0x11842418079000e 0x8f404980528163 0x1f340388fba82df 0xcd44098dd118c6)) (q (w 0x2d405d80b11006 0x124337848308c2 0x135445081130a52 0x52403a84e509c6) (w 0x2172058c00700f2 0x524003807509c6 0x7744f040b580f2 0x111c81e848a8177))))))) (q (q (q (q (q (q (w 0x7741d08c4282e3 0x1b1481787d510aa 0x5c425b88591de6 0x14a4337848308c2) (w 0x122c01f81130292 0x1c40b24171888e 0x72c0ee84b70faa 0x32407489eb1886)) (q (w 0x11840b8811f12ca 0x44c294866f0906 0x122c450803f09aa 0x1c03a80b1088e) (w 0x1eb405a80790292 0x12dc77987d48163 0x14a4337848308c2 0x1eb403c88a10226))) (q (q (w 0x201c00380b10176 0x1e40a4807509ca 0x2b743f64075800e 0x2c60ba82a280f3) (w 0x20fa05ac98b0d55 0x2ee45081131206 0x2ea0b8c9b10fcd 0x1c05b882f000e)) (q (w 0x119c0a49018816f 0xab419b40bb888e 0x1cec05d837d0726 0xf9432b8d030bc2) (w 0x3944f5869b0d2e 0x119460180af1f6e 0x122c01f814908ce 0x3a05dc8a1088e)))) (q (q (q (w 0x1a403781130162 0x1354403811302c6 0x3fc403417789e2 0x13c438587ad02ee) (w 0x606168893482ef 0x2ee05d81771141 0x20ba0bbc313001d 0x61c16a40bb8176)) (q (w 0x35c40e587db159a 0x44c23380c91c36 0x1184411887f1142 0x12433784470906) (w 0x1c241b68582830f 0x21740d3c6c703d2 0x44c23380c9103a 0x12422381871142))) (q (q (w 0x1c03a80b70176 0x7a42c14187905e 0x81e41586c711e6 0x3c4c5806902dd) (w 0x135419a416f8226 0x3cc081816e852b 0x81c42e8907034e 0x2284089848b0766)) (q (w 0x2ec024844710a6 0x13540038075016e 0x214a05bc82f030e 0x5247ad40bb80ea) (w 0x1a542b08eb482df 0x11a432b8301003e 0x61e223831f0646 0xa44145809f0e9d))))) (q (q (q (q (w 0x100c2068f0900c6 0xc7470e90450a4a 0x1c640b782fd105a 0x3a436e89eb0de2) (w 0x111c5ac8187015e 0x18e01f81490092 0xe9204fc2010639 0x11945de869b07ca)) (q (w 0x5be3478319088e 0xfc1588f5b030d 0xfc0708f5a830f 0x1c45084470916) (w 0xb3405d41a7816e 0x1c450848b030e 0x2012103c0b7088e 0x1b1c33784831f9a))) (q (q (w 0x1cfc1c880608523 0x1b743738a470de2 0xc8c0ac801f1efa 0xa4455881cf05fe) (w 0xfc0248461109a 0xf8c26a848b030e 0x45c223846908ce 0x3b4c42e42919142)) (q (w 0x2284223848b030e 0x2ec0d382070522 0x17920c3c007016e 0x149419882050bba) (w 0xc7426a8463208a 0x19bc241846102de 0x1f9c0f280750092 0x3e8405d82fd1562)))) (q (q (q (w 0x1c7c705876113d6 0x122c01f80e90db2 0x22840c3811f088e 0x7fa0b7c007016e) (w 0x69e363850f0ed2 0x794089816f0ffe 0x2ec17e8ab10fce 0x61c7d080b71142)) (q (w 0x61c17e831f000e 0xdf44d3416f816e 0x21720c3c60f1d62 0x1c2c0898063034e) (w 0x228405d84470916 0x1d405b80e7000e 0x2dc073880702de 0x122c031852a83ff))) (q (q (w 0x5bc00388a1088e 0x81e03a80b70176 0x201c80880831099 0xed46f188568107) (w 0x7c4f58a23107e 0x137c17d83010646 0x12410380831562 0x122c031803f0226)) (q (w 0x2ec0b780071142 0x11a423383e300ea 0x259405b844703fe 0x378a003c0b703fe) (w 0xb641cc40498616 0x2c84143406386fa 0x19a43e440759352 0xacc11b40839bc6)))))) (q (q (q (q (q (w 0x2ee7578bcd016f 0x71a0b7c2411fa5 0x4bc0b141ff86f2 0x4a4058420780d2) (w 0x236c2e186488163 0x1baa11bc839106a 0xcaa148c0cf01be 0x2b7c40342a3944a)) (q (w 0x280c10589468563 0x37c441f42cd9316 0x39c385816285ab 0x10bc2a343318192) (w 0xa1a1d0c6d30723 0x20a206c94713e2 0x17a47ed40838b7a 0x3ad2208cceb0b86))) (q (q (w 0x1a400744df9c5e 0x14960988de489df 0x2892295c30b1171 0xc2c1938a33046a) (w 0x157672b85988ab3 0x36c3fe45678b7e 0xe241a145e1902a 0x18c62e28e4c8bcb)) (q (w 0x1b0422f83d70c45 0x368401946818cda 0x156441746918af6 0x17865b685e08ab3) (w 0x90c2aa8a4b0d01 0x3c5c29586c9167e 0x845a489471a56 0x37c42f08a3315aa)))) (q (q (q (w 0x1c24184610616 0x22bc0c240218192 0x90c33283130d82 0x25141418d710d92) (w 0x4c428d8f45068a 0x2f541c584c102de 0x3242ac80211076 0x1c42d4021800e)) (q (w 0x19b4061800e830b 0x8ec12189930aaa 0xd0470c89468a57 0x178636a8e8e8ab3) (w 0xc2c51989470685 0xc2c1938df10a56 0x2d52295c99f0422 0xc2c519852b128e))) (q (q (w 0x1a0605e88cc8a57 0x2f434085590221 0x1a06518800e8ab3 0x2f418583430ab2) (w 0x262c158885c8ab3 0x8429585590476 0x2f4340846103a6 0x4d408840218a56)) (q (w 0x14ac01080bd0012 0x20bc48181d308c2 0x74e14489208043 0x28ea158c5bf0ce5) (w 0x184c2cb452b841e 0x3aac2048a508ab3 0x1a9c1f885468d03 0x1b7e34286c71402))))) (q (q (q (q (w 0x1a9417686190c99 0x19c5fa46199316 0x1bde3698cea8d4b 0x1be62f485c30ae9) (w 0xa1a381c36f1631 0x262c6fd8b2d1476 0x1c3613982770576 0x23721f3c3e70659)) (q (w 0x1c460078069025e 0x1c560b38cff1d79 0x2aca38bccf10309 0x27cc34d47199442) (w 0x390c38ec4e30e37 0x1c5c0c2855710a6 0x1cae03784ee8e3f 0x15d238fc71f10b9))) (q (q (w 0x2cbc1b5857712f2 0x17141098d511a2a 0x1c7c0c280ff10aa 0x15d41868d408e73) (w 0x17146a88b2f0652 0x15d23a3c8550426 0x138c23347499422 0x32467888530e9f)) (q (w 0x1c7c39c84470e8e 0x2894196471f830a 0x1c7c42e473981fe 0xf9e36183e68e3f) (w 0x214a388c4b50e21 0x32422388071492 0x3cc08187110e06 0x17f464043e787ce)))) (q (q (q (w 0xe3464347119936 0x82c388898b0e8f 0x61438f8e8707ce 0x1c36109870c87cf) (w 0x1714395c4430e56 0xf9e38f818507ce 0xce238fceeb0fa9 0xbec33286bd06f2)) (q (w 0x1a023a8c11d0652 0x14a422388a11f16 0x324234839f023a 0x21744f984470ea2) (w 0x20fc2f086cb0fde 0xf9c0c2802110aa 0x1d46271869a8d03 0x171c42e871d10a5))) (q (q (w 0x118434084b90cee 0x1a061f381850906 0x3b3a148c29107a1 0x34dc42b47598082) (w 0x21644f98e4d0b7e 0x1a040fa818510ba 0x1dde0c285e110aa 0x214c7218bfb10b1)) (q (w 0x1a040fa818510ba 0x2c6a340c8550eee 0x36c4038d6b06de 0x73c45947778192) (w 0x35ac3bec8070ef3 0x1e1e0fa8d368f03 0x199435783250ba6 0x201c16e8d6b06de)))))))) (q (q (q (q (q (w 0x215c3bc86d10a52 0x21643bb86d10562 0x3762158c83f1d0e 0x11843f782b10972) (w 0xf9c0c280210906 0x2842010c8550d02 0xac62bb8575005e 0x171433b86310971)) (q (w 0x61424184610042 0xc34482402187ce 0x55a1f3c327065a 0xed424846319e66) (w 0x14341ec46818a46 0x84417477789fa 0x18cc203862e8043 0x1e3e31086c08f13))) (q (q (w 0x261a3c9c6cb0ce1 0x35a45ba4799875e 0x32145ba479f8bee 0x186621786188f43) (w 0x3a0a3d3c5c50ce5 0xb0c35f47ad8c36 0x262c659861704ea 0x21ea384c70906ce)) (q (w 0x35944d447b399e2 0x32cc30b82369057 0x189434783691352 0x194c2ea8562846f) (w 0x118c18f436990be 0x17541b4882d8d36 0x284c34a436985fa 0x22be01080e11077)))) (q (q (q (w 0x1b0245cc8a71095 0x159a466c1c71c52 0x7c4ab45678486 0x23764b2883e91b7) (w 0x3832479c6cb0309 0x240e17e84e3174a 0x228419d84090eb1 0x215a3acc447091e)) (q (w 0xda443d48a18b7e 0x1d621b4c84510ee 0x2ffc42c490585fa 0x1c741b4490b89c6) (w 0x61447986c90262 0x1ad445843698042 0x245e1218de30692 0x14da496c1dd1589))) (q (q (w 0x1f744a1cebf03ba 0x242c54880c91ae2 0x1b2442984e30042 0xda60c288f306d2) (w 0x82485c8f310a5 0xda61b4890b142e 0x21724bccaff001d 0x16fc48b436986d2)) (q (w 0x264e1bd8f46931b 0x120c23081310971 0xcc24dbc5c50cee 0xe42c4433180aa) (w 0xfdc0378988937b 0xc4c2bb8575001e 0x83c47f8ea30cd2 0x26dc2e28d15079e))))) (q (q (q (w 0x12e4479818506d2 0x171433b848308c2 0xf3e479818506d2 0x9cc479c2bb04a5) (w 0x85446949b784ee 0x26de09789b713c3 0x26dc2a989e11ca5 0x1714364867702be)) (q (w 0x26de1e7818506d2 0x138c12a83b9060d 0xc1e01080d505fa 0x2a4407480d51209) (w 0x2a44247830709c6 0x155c22389b70fda 0x286427183cf06d2 0xc1e08980211216))) (w 0x35c41b4c9430fa9 0x138c0108a910192 0x79f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(8,1031427681043259561),(16,761165517469425716),(36,1040432131384615062),(43,144128933447737351),(49,62126098341920),(57,756695457309204614),(58,76472675441738631404036244),(60,6715317487940734992405),(65,8892371083905859920022),(74,65894094841705518330953863),(75,7010587004609315881092),(78,1040457421158785193),(79,55528894382125),(88,8117288054694513639571),(90,9445872513898734067886),(91,10847144917140509089798),(92,8412530502476195242009),(93,88859811269309687924940806),(98,100067639189659),(99,968371786755506323),(119,68725651185700),(145,391858251249393671),(146,212944427136656475319624056836),(147,468396903785209861),(166,42041297915282863952277048821665562757),(183,104465886945415),(184,6678405983748827086872),(185,247613699486322941836308684806),(187,100617327526020),(189,1126020867819806867),(192,12819243040),(194,136346421878869),(195,13503516617594357866549),(202,4868370109735424541873127736656018),(204,6494042131851214160008),(211,1139534411521564822),(223,7010469897823791005838),(230,3210116305033042796564),(233,6382978816356022435886),(239,76472970796814341418229908),(255,87970997715007),(259,761196308224704647),(260,15089828512194930057237),(275,14315123785353289572356),(276,68915524041608742923608212),(279,9445872478711744675988),(282,824256600089133225),(283,5192923329039460342731717468782644),(284,855784545856987271),(300,68725651152941),(303,1121523314164293729),(305,3837138962656239214599),(316,1819488887966720044),(318,3959873568),(319,220455974060076),(328,27203967239144241109311494),(330,139104395632733),(335,125355601207437),(337,6678523091085048389780),(344,8560320698774942154901),(346,1842033274382549031),(348,824256590491361300),(356,118761685573767),(358,9334912789443322953897),(362,1031423831812767798),(366,139103052759068),(367,3020161041),(387,636377348755000792120174501973),(388,85767611654165),(397,1085493417432424617),(408,46246947055873975826685961),(409,468400752277250055),(410,139104395952309),(424,8254824484),(425,8117378108542367334452),(431,7674552683927042113669),(432,124258908332187),(436,131951059804252),(442,1135011022027194523),(448,1121517267924459668),(456,9445818456959310487712),(459,62126567923729),(464,9335137992517053178016),(480,968389382498336903),(487,4868196774856626546769069546856533),(488,224306412503116),(499,846776247426293908),(518,6752292051881597051030),(520,77380587593330983257538729),(539,123709689569425),(544,131956429430928),(545,1031423831812808851),(552,25389360799404313821626372),(558,4612122885185375207436),(568,75264340174670879870623957),(570,70126147164367078200475797),(605,626466576951970530033482834068),(608,100616858050713),(612,52232909922324),(613,98966516178965),(623,247613700556319671450842841094),(631,761192459464155268),(633,29017651170518961356374044),(634,4058752127206894788649),(653,17181368473),(658,1013428675696337044),(659,1576312102623821902),(661,9335097462319832473769),(680,8560329705973257527431),(684,8892375605650314879142),(686,8560329705974331129990),(691,75264155684703895750516870),(705,140749032390806),(709,76472675441732034132869265),(712,104465887019161),(717,71939646596761015184359593),(752,136905372737705),(754,100617260753062),(773,1153058959735447742),(780,5192923329040788692973502147764393),(792,3209981184398831304711),(796,17181843631),(800,563003286044188704),(801,1044961022798503973),(832,463924093772226582),(833,1819522427433730106),(840,5111761501465224958596606862622853),(844,441404996392206386),(846,824242854582960260),(850,53199119397689495685046407),(856,1157556511042060466),(857,1949883),(876,213856219611140),(877,53327991848968),(878,216055242866692),(879,9335133490567028900000),(880,9445746390013047685153),(881,1126020867820241053),(882,213858904293420),(883,222652312633348),(884,17181941814),(885,224851335888900),(886,959366236768223379),(889,3252489),(890,3350793),(891,9335178533710396661980),(892,9335137994716478775460),(893,3318029),(895,9298285049411402465470),(896,3252501),(897,1139510222534189209),(898,3318037),(899,3350805),(900,633901773564580904202350526600),(901,88520954478620),(902,9335097462316812542088),(903,468412297619251205),(904,9335174029560946065580),(905,6715299436706505596949),(906,972865490711117956),(907,1013394035777921109),(908,37783101313563761207640132),(909,131956697178204),(910,1080989263283888213),(911,6494015113553259995152),(912,3219749),(913,3252517),(914,8855513642148115513494),(916,3350821),(917,9335097462316812542105),(919,3252519),(920,3221463057),(922,3350823),(923,216057927548972),(924,815247201072816281),(925,217707194990636),(926,213861052039244),(927,222105241501740),(928,224854020571180),(931,16980582575),(932,70126147164364328347664516),(933,3187007),(934,1040457421158686884),(935,563003285440184340),(936,68726725288021),(937,3350847),(938,1040435979809554582),(940,252566065286988412263367589892),(941,3252549),(942,3837377657284981891077),(943,3318085),(945,10773389486384832880644),(947,3252551),(948,140749233717398),(949,3318087),(950,2751701009),(951,222657145061452),(952,563009334029361188),(953,120960977617053),(954,224307217989731),(955,123709890871453),(956,391843406097358868),(958,702609374316797972),(959,3318097),(960,5132068675007449428439304562221076),(961,1801508028924248122),(963,743156068171702373),(964,508966138500735024),(966,563009334029361220),(967,137452846563503),(968,727940178971584252433408524311),(969,136904768757976),(970,3318111),(971,9445872508950864920789),(972,623994323909329235074583462020),(973,1837536825943212090),(974,3320765255823787368480),(975,9445872513350119497953),(976,17181843628),(977,54429382639636),(979,140754200338601),(981,3285357),(982,139103724904655),(985,1121528258879160416),(986,9445872513899338105005),(987,69218973125751846554730621),(990,3984965149812410720297),(991,468429891147571241),(992,125352446599209),(993,1955562061586669551620),(994,1955562061588078952454),(995,8412530547011919970441),(996,8560329705973257527465),(1000,139103321833629),(1042,85768417222709),(1045,139104395698333),(1046,4612172453921019043890),(1048,689132662241525788),(1053,68726724927508),(1071,68727664943205),(1090,1117018059497611305),(1097,463924093772251215),(1098,8855473083358559150134),(1099,84122774151305),(1100,84122438606985),(1101,99517413433477),(1102,104465887043734),(1103,846776247090651269),(1104,136904835407974),(1105,563009333223923780),(1106,46732801359897),(1107,46732935602201),(1108,3837386676579804168214),(1109,382835107532316694),(1110,436895897662758937),(1111,51081728051182450219065369),(1112,1071984270166614182),(1113,391843406298685460),(1114,594282855571058041966338416809),(1115,17181819091),(1116,8855256872091122049049),(1117,51682885394454),(1118,959353042293014660),(1119,8117414157133615890579),(1120,1130524467246309524),(1121,77380587570808037050065044),(1122,34088551882774),(1123,140754468831452),(1124,50583374045204),(1125,118761685926041),(1126,9224453027221933916310),(1127,99516071190662),(1128,84122774159492),(1129,10268893316),(1130,707149264271319181),(1131,29140413816857),(1132,45633289560089),(1133,382835107867820037),(1134,12214247444),(1135,495453140528439366),(1136,136903761535060),(1137,119307280253012),(1138,119305065365528),(1139,119307280253024),(1140,119305065463832),(1141,8302025742199402438809),(1142,8892186424225972928654),(1143,427891448395448396),(1144,140754468700348),(1145,1035927981732978822),(1146,12819316908),(1147,139104932921560),(1148,123616465476733266517180420),(1149,119307280056406),(1150,12282282134),(1151,12282380438),(1152,140754468831420),(1153,4612140935321770975285),(1155,139103322210492),(1156,8412724170455587283040),(1157,1157482285282025557),(1158,9335025395928627650708),(1159,3172948079714691497988),(1160,7969961801733610045575),(1161,30240126828564),(1162,59243416400319521383055493),(1163,9482671416006134800534),(1164,508962286787174438),(1165,117108257234996),(1166,84122639433780),(1167,9445872508951536042172),(1168,3320765255823988736044),(1169,132507191689388),(1170,103366241001619),(1171,117110606307475),(1172,959366236432547972),(1173,990910129817165977),(1174,62128917282833),(1175,9445872513899875238061),(1176,9445872513898734067869),(1177,9445872497403912110252),(1178,12818186272),(1179,121510330744989),(1180,105015844151461),(1181,9445872508949925167261),(1182,136903761535062),(1183,8855464059666629992472),(1184,8781695141206178586793),(1186,855784546259771542),(1187,12819292332),(1188,66498779274588898083504276),(1189,16980582632),(1190,47834460618772),(1191,68010047053911997807755400),(1192,116010759012502),(1193,1139534415481462938),(1194,139103053660317),(1195,46733808017428),(1196,1153045214162190489),(1197,9445872513899069612189),(1198,986376289861681294),(1199,8043753310768959438996),(1200,100615582834820),(1201,127007486173270),(1202,3691421716),(1203,68727664812061),(1204,55528894308372),(1205,117110136283270),(1206,117107988676660),(1207,117108257235078),(1208,62126568054816),(1209,1318960),(1210,707149264137011332),(1211,86321931657350),(1212,896316943107244164),(1213,5570469908),(1214,83023128215684),(1215,7748434238013413949587),(1216,17181941998),(1217,468400752277233669),(1218,2140029502323630850052),(1219,76171182117838041390874820),(1220,76171182140357687318487176),(1221,139100905971886),(1222,9482747977199800098966),(1223,563003286044147789),(1224,8301953676907440742550),(1225,3320765255824324354092),(1226,623994323909329235074650570885),(1227,100615448477828),(1228,3691421732),(1229,27203930359167995506892804),(1230,4612194984565888819236),(1231,100617461989524),(1232,139102919516317),(1233,99517816225964),(1234,4058752127206357917734),(1235,34088551882790),(1236,139100905914525),(1237,3837386693623106936873),(1238,8855247886883912065045),(1239,100617461874836),(1240,99516339626118),(1241,1126024165750956215),(1242,71335183677961888196108370),(1244,7674638254518985392264),(1245,5192915859384956730702300126003204),(1246,3837386691973973352455),(1247,1139534965237235890),(1248,436895898602479645),(1249,53332622934041),(1250,68727664812117),(1251,633898146676441616215547707565),(1252,137997098688597),(1253,9445818464106941382829),(1254,8412562074958963245224),(1255,6510067737),(1256,12818587673),(1257,9298244508218461790415),(1258,16845750444),(1259,11275214897),(1260,11275214880),(1261,68727664943149),(1262,92366560829465),(1263,1450016),(1265,810733700538114069),(1266,114905475416096),(1267,1121527164670107874),(1268,130300517498972),(1269,218254266122244),(1270,414377898519330836),(1271,53327991832584),(1272,855786744276295830),(1273,131956697178221),(1274,184665178586136593),(1275,584377824689863841435209760933),(1276,201764276387884),(1277,83015275585556),(1278,563017029335531597),(1279,127005875298344),(1280,77380587633869427754893516),(1281,103366375415972),(1282,4612176966318283071541),(1283,99517815898244),(1284,1044931881580167208),(1285,1040433780048076967),(1286,95669055627419),(1287,1031424932129906845),(1290,563000536660877337),(1292,563003285439946777),(1293,563009333559468052),(1294,68726725247027),(1295,85767611424789),(1297,217709342736460),(1298,103915996954781),(1299,8560320698774472663204),(1300,824256598410395680),(1301,8389361747),(1302,68725651447876),(1303,68726725247067),(1304,103366375415941),(1305,99517749108884),(1306,1475820599486753849348),(1307,79172421296209),(1308,9224227824150620070045),(1310,6509953049),(1311,62128916865049),(1312,83570467807273),(1313,454910295165706265),(1314,139104932995304),(1315,55528894341140),(1316,436895898602283028),(1318,9187523506980572004504),(1319,436900846605959197),(1320,391858252256043033),(1321,16779165879),(1323,15973703870),(1324,7583637536),(1325,68725651447828),(1326,68725986992148),(1327,108308070047826),(1328,8117535783463230546077),(1329,113263389155483),(1330,140754468847806),(1331,702640708921819161),(1332,238708374114467845),(1333,136903762026582),(1334,136903760986196),(1335,30240126844950),(1336,1126024165952250003),(1337,972894631594008597),(1338,1139532216055480524),(1339,14429905074),(1340,139103053717710),(1341,118761685950614),(1342,62870636653085369849487502),(1343,391851654179504150),(1344,117112149426308),(1345,8560320698775009263749),(1346,16106463264),(1347,391851654179504153),(1348,104465886789683),(1349,108312969494662),(1350,15905824860),(1351,8389361715),(1352,68725651185684),(1353,72845455256526777146785932),(1354,8449599696438547349637),(1355,990910679572062229),(1356,117110270566547),(1357,959367336481177747),(1358,4868332964280174423327107244474504),(1359,436896998315434013),(1360,136904768675993),(1361,972895731307806868),(1362,9335137994714465509540),(1363,62870046267194771252543621),(1364,136904768659609),(1365,71335183677961894102401192),(1366,16980582638),(1367,8117553784115428565140),(1368,46732801359901),(1370,68725987065885),(1371,633901773527669423100053332116),(1372,3221463065),(1373,113260906021007),(1374,9664471073),(1375,539799287967766951874325045390),(1376,633901773527669425848832401556),(1377,136904768168020),(1378,508960090381090833),(1379,67626274054214),(1380,2751725585),(1381,819734304602374193),(1383,68727664713757),(1384,16845348956),(1385,486445941139071012),(1386,138000857268372),(1387,9445818464106941358256),(1388,136904768676053),(1389,4058752127208035762198),(1392,562997787881611289),(1393,140754200305879),(1394,7674638264415596716168),(1395,562996688168656916),(1396,140754200305877),(1397,136905372786913),(1398,1044962122512515238),(1399,1121523316177813670),(1400,66497856833787026402869393),(1401,8523413684433733386406),(1402,120411020517574),(1403,118209782145156),(1404,79167588868105),(1405,495453140528439334),(1406,1026924081684324520),(1407,109413689344135),(1408,5192920848324748566822155634442396),(1409,66497856833789775383339156),(1410,3763563682484472832006),(1411,8781695141208258961583),(1412,7969808689242353901701),(1413,9445818456959042052256),(1414,9445746396066468855965),(1415,972865490711134341),(1416,972894630654935133),(1417,136904701681880),(1418,1153058409979633880),(1419,1121528813870391512),(1422,1040435979809603759),(1423,123709488275606),(1425,126451958226985),(1426,9445872513900143747260),(1427,1044962122310688903),(1428,7969952822025031950489),(1429,140753462124734),(1430,124807187701924),(1431,124806717800596),(1432,1067447680156934276),(1433,1080989263015518249),(1434,1040432131183132807),(1435,855780147206471825),(1436,1135011021691650204),(1437,68726725189661),(1438,1031423832416747653),(1439,131403921899695),(1440,1153060605110141103),(1441,100617462079638),(1442,16778772591),(1443,131951059410985),(1444,100617462055062),(1445,544992186539229222),(1446,1080961229026295973),(1447,1153060605512835253),(1449,954848893111279751),(1450,104465887043719),(1451,9335065929974743187604),(1452,562996688168853533),(1453,132506655170758),(1454,7969952822021810364549),(1455,972878135564640404),(1456,140753663148204),(1457,140753461952716),(1458,3689754181594427990020),(1459,37783101318059662709923844),(1460,131949516365865),(1461,12282380441),(1462,12282405017),(1463,140753663115436),(1464,140753663484076),(1465,1130533264211607716),(1466,17181294764),(1467,100617260728470),(1469,9445818463007429943472),(1470,9445818463007362384041),(1471,959366238378991749),(1472,8855464076159304409142),(1473,125352446664809),(1474,1080990362527146085),(1475,66498890031610683836121220),(1476,42540427933789595742189732397735125202),(1477,1139541013222342862),(1479,55528894382121),(1480,990909030103941189),(1481,563012082606710825),(1482,8412688192243149996164),(1483,103366241173637),(1484,1747442840008957956),(1485,119860458823823),(1486,8264952076524132671509),(1487,3136320334185749331972),(1488,508960090381459488),(1489,136905372655829),(1491,17181941950),(1492,1076422440597127216),(1493,1076490610653593648),(1494,77380587534779238151790760),(1495,752158315597078564),(1496,1787959290313760772),(1497,4058752127208773836841),(1498,1837530776884428881),(1499,344405636788797412577180640848649682845841),(1500,144131132672245765),(1501,495452590638030889),(1503,283758665985802284),(1504,99517480665245),(1505,118209647976595),(1506,981896878684758151),(1507,132506655170726),(1508,15089819488501457166344),(1510,47832917008403),(1511,34088551653395),(1512,53332421550148),(1513,391851654649405465),(1514,810733705034899477),(1515,968378384227901575),(1516,508960089911697440),(1517,25389360799403214108672004),(1518,42041906563379013144303608042341171345),(1519,9445872501803636400285),(1520,139103053717532),(1521,3837386691973973729321),(1522,9335025395928627847325),(1523,9445872513899875115196),(1524,8117540287063797440645),(1525,1823973793681547270),(1526,247725470047715335),(1527,121501739794452),(1528,1067415241476603984),(1529,53199119357155448965939336),(1531,16779108527),(1532,563003285440167968),(1534,1783460090746355756),(1535,68727060865116),(1536,563012082607071317),(1537,8389361723),(1538,14429642884),(1539,623989487689483388551901184148),(1540,4132476041012858945552),(1541,140754468872399),(1542,17181941943),(1543,16980517047),(1544,37480832969667857997201457),(1545,16980516918),(1546,1153060609002537133),(1547,3984965149810598518789),(1548,30239858483222),(1549,139101040255133),(1550,140754468872373),(1551,3099395315889445421062),(1552,16980517102),(1553,16980517095),(1554,8892262985418631422092),(1555,8154420226473410658320),(1556,139104395952316),(1557,68725181653069),(1558,16980517054),(1559,33853944789827131569438764),(1560,32946549363266367393218604),(1561,68726255484973),(1562,139104194371741),(1564,468430992672219143),(1565,139104395649177),(1567,486445941273698340),(1570,3837386691975785865248),(1571,16712081640),(1572,17181917367),(1573,1459212464192790532),(1574,105007051849766),(1575,9445818460808339390640),(1576,486445941273698372),(1577,468429892825489444),(1578,1564704),(1579,2515249074903823188992562502352900),(1580,126455112474729),(1581,307042983687456031321362907180),(1582,990910129817288852),(1583,17181941792),(1585,88520953921552),(1586,222105241526313),(1587,1139527815861141661),(1588,544992186538844167),(1590,15973769406),(1592,139104395649205),(1593,118211795796118),(1594,55314923963856646805159944),(1595,50583642480708),(1596,463926292258414633),(1597,16712081639),(1598,77380587633869974691815598),(1600,139104932954300),(1601,1153052362061701318),(1603,16980582590),(1604,131947905228825),(1605,4612194982366664065072),(1606,563003284902903825),(1607,138000857333908),(1608,118211593429015),(1609,70126220951332925597876358),(1611,1153058959668330702),(1612,1153060608935772366),(1613,139104932700348),(1614,1040450275608019076),(1615,66498484090639526938181777),(1616,1153060609002741965),(1617,140754267521199),(1618,140754267545775),(1619,9335174022960856342696),(1620,127005875388591),(1621,959366238379032733),(1622,6493974569610130817159),(1623,136905372795096),(1624,3837386693622704234528),(1625,132503634845865),(1626,130307430326404),(1627,33853944789819434383802372),(1628,68726255427661),(1629,56628540227631),(1630,463901001544548359),(1631,2089231806845254059076751080964100),(1632,468430992672694351),(1633,98414478770258),(1634,7674638256168252850309),(1637,131407076188294),(1638,131407277514886),(1639,1013431426489106636),(1640,123709890928846),(1641,140754200223897),(1642,33853944789819433645621292),(1643,515044718053547161499015979150),(1644,53332622876701),(1645,100616454529047),(1647,139104932864215),(1648,16711950552),(1649,9335178533710866424028),(1651,139104932864153),(1652,9335065929974743072916),(1653,9445872513900143747292),(1654,5192923331761425261500518847054021),(1655,86322065752196),(1656,16711950489),(1657,972895731106373785),(1658,8855464068462723014696),(1659,7969808679346279424133),(1660,689131017068421252),(1661,824242854582952073),(1662,118757524643975),(1663,972865490711117959),(1665,3689691126247949647876),(1667,8412530547011919970436),(1668,62870636653085369849487496),(1669,8892375604550803300525),(1670,140754200436967),(1671,9187550532977523703905),(1672,1062977070912282788),(1673,139104932995301),(1674,16712081637),(1675,5903665252851260727429),(1676,1121526065091354820),(1677,1121523316177797229),(1678,100615448576132),(1679,12282159236),(1680,9187519006128649724039),(1681,8486358058452854882472),(1682,1121527164602982497),(1683,140754200355045),(1684,8265136760400524206236),(1686,1013430876867567764),(1687,9445872506202488479932),(1688,1031423832416821381),(1689,100617260679303),(1691,508966138433806372),(1692,563003285842878496),(1693,68725651120160),(1694,1126026915805282482),(1695,990910679573217413),(1697,887312492832915590),(1698,238708374383042582),(1699,53327991848980),(1700,66498779337639292866560134),(1701,140753663148207),(1703,1085491220019675281),(1705,140754267545831),(1706,14430150809),(1707,1013430876934242385),(1708,140753663287486),(1709,1067452079008948356),(1710,9445872502353392214173),(1711,9335178530960543547549),(1713,3837314625581896466439),(1714,16980517039),(1718,136903627808918),(1720,761192459732680849),(1721,972894631594926228),(1722,1040450275608510671),(1723,8302007727800557535380),(1724,1153045214162190481),(1725,118761685926023),(1726,1080994217999245484),(1727,972895730904801415),(1728,118761685901447),(1729,136903627808903),(1730,127008023134343),(1731,1121528813937500376),(1732,1121528813937500375),(1733,1153045214430691485),(1734,5192923331458787924176897320853652),(1736,69218973125751843936706610),(1737,9335025395928627650713),(1738,9335178518314481852525),(1739,138003206561927),(1740,549493036112338997),(1741,4160987161),(1742,990910679572709523),(1743,77380144857966262831538351),(1744,138554573168781),(1746,15944596504596),(1747,120960977617050),(1748,140751515803838),(1749,1135039063399170237),(1750,120411020517511),(1751,136904701575337),(1752,508967238012370985),(1753,72845344589573134576918664),(1754,1139543212245295261),(1755,16980517045),(1756,9999671349),(1757,1062977070777794597),(1758,77380144848956864486310063),(1759,6509953053),(1760,6510067741),(1761,7969961801733610045576),(1762,8486475169637500305542),(1763,77380144857966262764421296),(1765,120411020517526),(1766,441397847418920998),(1767,100617260679318),(1768,7584096273),(1769,9335137994716412084412),(1770,139104396026076),(1771,1648379043718479911),(1772,16980582616),(1773,140754200207513),(1774,126457663250599),(1775,9335065929974743187652),(1776,139104060448981),(1777,1040432131183288470),(1779,12012920852),(1780,76473745654667421699965096),(1786,1085467027878158481),(1788,255032272667680624427061526532),(1790,1085494515534733448),(1791,47834460635158),(1792,1837528577726980174),(1793,1153058409375604949),(1794,1035953266741813289),(1796,1040457421293019305),(1798,68725986992196),(1799,8744693534779314937998),(1801,1153060608801169580),(1803,9445872513898734149806),(1805,614085967227608350223638904980),(1807,1013428126947401881),(1808,8449626711987856973988),(1809,16617114660564635238629881849370001412),(1811,68725651120165),(1812,131957436235919),(1813,563000534513369133),(1814,391858251249369095),(1816,689133216091668501),(1817,16778715247),(1818,1067410293070250020),(1819,184665178586120209),(1820,116010624778388),(1821,9335097462319832539309),(1822,17181941823),(1823,139104396042430),(1824,17181425775),(1825,16712081577),(1826,138003139313814),(1827,1071974922103275670),(1828,138003206561942),(1829,16711950551),(1830,16712007905),(1831,563003285574426644),(1834,131406002446470),(1837,574474002033391384641664237702),(1838,136905372786914),(1839,594282856124500891624589729940),(1840,2292152472784079615701248995540996),(1841,1130524467044843668),(1842,7674633757517434462344),(1843,7674633757517434527889),(1844,105181121517887267174752284),(1845,855784545252917383),(1846,9445818456958974501009),(1847,544996034964398118),(1848,544994935452770340),(1849,7583670304),(1850,8486529173794392449040),(1851,454893802491289620),(1852,1837521980522930254),(1853,83572547723273),(1854,4464575992129231691817),(1855,5192923328738667914020240177209492),(1856,454892702778163205),(1857,16980492513),(1858,77380587633867219133939732),(1860,2990417),(1861,1153060606586691772),(1862,47833453633555),(1863,140754200436905),(1864,139103724904623),(1865,3837386668333064380454),(1866,128106796458149),(1867,391843405828882440),(1868,139103389237426),(1869,9445872508950931742893),(1870,1139534415615705294),(1871,139103322218702),(1874,255042852133805447216663412740),(1876,4501469469831491633191),(1877,432397797070323788),(1878,2535548814157015163209898149330948),(1879,47832447107091),(1880,1648378493358686247),(1882,30226281806164425760096260),(1883,14315123789751604518916),(1884,131956697145449),(1887,131947905556497),(1888,901257829432703996034072281156),(1890,9445818456958303469725),(1891,508963937866604583),(1893,103366375415956),(1894,3020103697),(1895,3763487110841554223108),(1896,46733204037657),(1897,16980385975),(1898,1022438075987951764),(1899,53332622811168),(1900,1139547611097530584),(1901,136904567357609),(1902,30829305680793252013326340),(1903,8486529194685113376822),(1904,191870819483724),(1905,307037240588872628475169177628),(1906,16322195845417701916852228),(1907,8781695141205171814550),(1908,1071983720276615337),(1911,885524789128048197636),(1912,30224768984008543076139012),(1914,17531416839961858464342022),(1915,222105040134176),(1916,4058752127205888016406),(1917,118761685704851),(1918,454892702778335252),(1919,1044931881915957381),(1920,7822122094977765023765),(1921,8744747577974843482260),(1922,972895731307700377),(1923,7969961827022176043140),(1924,30225101070441715888963590),(1925,103915929854108),(1927,15717068780757343856017412),(1928,1783478785128718412),(1929,68725181423645),(1930,1031423832416788613),(1931,137454926880940),(1932,8117526774614708363397),(1933,391847256133115929),(1934,117661570228361),(1935,81917307691044),(1937,1071984270166999175),(1939,968374537145335961),(1940,972865490711109768),(1941,463904850171043881),(1942,3837386668332997222408),(1943,7969952794534355206277),(1944,116561924366485),(1945,391843405828792327),(1946,423386199232012307),(1947,8043676736929299374215),(1948,8043636202332354715783),(1949,7969961814378463568008),(1951,28715308994614063085436932),(1952,9335065929974877429893),(1953,972895729294295190),(1956,104465887043750),(1958,968361891083747464),(1959,31131795439656287464644612),(1960,3837161484502867968005),(1961,824256599484260375),(1962,53330475089945),(1963,161082346160172),(1964,68726725238869),(1966,279808000370424894123485380652),(1967,11073396756),(1968,50583374045252),(1969,34156176249234388490338350),(1970,1040450275608101017),(1971,1040455223477985433),(1972,126457663250575),(1973,17114986961677228093904426061900455940),(1974,2089231806845364757556692634509333),(1975,810742502202318997),(1976,3959857188),(1977,8302003224201131196573),(1978,122408203811973330150506500),(1979,68725584339012),(1980,468429889603969032),(1981,382819713698390024),(1983,3837377684775725506565),(1984,4464575992130506661895),(1985,46733808017433),(1986,143617668984422448746939432964),(1987,508966138500743209),(1988,7583809577),(1991,15053106176229332729888),(1992,1842020078028251140),(1993,8389492795),(1996,13429788191944442781740),(1997,7583809581),(1998,508967238012370989),(1999,108307734503444),(2000,423386199433338905),(2001,5132063715691100230139965900783764),(2002,30829748429675369062522886),(2003,1008859096713429016),(2005,123709488275639),(2009,554003234286264358),(2010,240189082819664412155060797484),(2012,279253417023840293),(2014,468430991934283783),(2015,468430992672546863),(2016,55529028624425),(2017,53332018634781),(2018,14647097629632178044934),(2019,810716109090504756),(2021,391835709247488007),(2024,6612323053149434420283905973493782),(2026,508963938873499696),(2031,15089828495700107870212),(2032,16980385982),(2033,815237304729124892),(2034,52232909922372),(2036,9445201396730083860521),(2039,8389353557),(2041,441403896880578610),(2042,132506655137975),(2047,1139534415548293277),(2048,140754468872423),(2050,140754468790447),(2051,139104396042423),(2053,100617462005910),(2054,1080987617908981872),(2055,76471273520681237493497884),(2056,16980385846),(2059,98530332310453589293457414),(2065,1085491220019650705),(2069,12147957814),(2075,29140078370836),(2079,7305658333200229924999),(2080,1139536056761974838),(2081,13429788191944442880044),(2085,1992356458997481521156),(2086,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3a482c2230675 0x286418387ef0d92 0x21740c280211216 0x13b426e8920860f) (w 0x242e1ce8d1a879f 0x27c24a1c1d91589 0xe1c1a549b7870a 0x27c62178f1c93c3)) (q (w 0x159a508c4350a95 0xc1c74745678282 0x229c41f4a13830a 0x28860958346942f) (w 0x22ba38bc7170fdd 0x6143d38a1313e6 0x69238bc717060e 0x1c5c42e48af82f2))) (q (q (w 0xc1c28d87ee8e2f 0x28ee50c88529427 0x284e38b8a130042 0x844298903107d) (w 0x240c3d388549207 0x284c38b8307030a 0xee4752430790ba 0x240e11989848e2f)) (q (w 0x2612509cf570409 0x69a525c37b06fa 0xdec13c4a558226 0x1bdc33086f884f3) (w 0x2b162fb89009567 0x10bc566c43507b1 0x137e26f895695bb 0x2ac24abc0170645)))) (q (q (q (w 0x3f40a64adf85fa 0xc1a58cc07111a6 0x152258dc1850d86 0x23a433a4b21896a) (w 0x19ca5bcc00716a3 0x146c25c48a19142 0x20fc5a886750a52 0x614003848308c2)) (q (w 0x404425c451b9636 0x52424184610cea 0x2e364d486aa96a3 0xc1c0c28b1b16a1) (w 0x1f445ea451b8a36 0x186c5564b51973a 0x26a43558955174b 0x2c6c4504bbda00a))) (q (q (w 0x24b438f48a1830a 0x1c4426a829b0542 0x26a412986ab0d52 0x390c42c87a70d0a) (w 0x81e0f082070e8e 0xa6c352892d0fa9 0x1aac354871109aa 0x6fa352c8590d0a)) (q (w 0x26a40cb838d0126 0x3f4078800f0d4a 0x201c0f0820702ba 0x1fbc7218dd90f4e) (w 0x2de44e088a10afa 0x2c6c0c28307088e 0x616010851b065e 0x81e5d383791e35))))) (q (q (q (q (w 0xc1c010851b030a 0x12c1e341859636 0x153c0fe8564860f 0x1a9672a8c928a37) (w 0x38da38fc1d913e9 0x2f41a3474783b2 0x27d616383489143 0x2dd258dc11d14dd)) (q (w 0x2e9c1c6898b158a 0x2de6090848c958b 0x21da5e5c04d0b31 0x33d25fac8230b62) (w 0x2da440e4bfb9666 0x30f630e8596986f 0x26d2620c5b10fed 0x247c59284d50cc2))) (q (q (w 0xbec654491f8bd2 0x2c6e1168b1a936b 0x310e44185a71101 0x282e1438a0b1879) (w 0x216a61ec385050d 0x3841914c618b76 0x31be1778ae498d7 0x3186630867310b5)) (q (w 0x318663086cf10b5 0xa1a63fc2bb0c91 0x169428d4a399472 0x32042e9885510ae) (w 0x32165f786aa8a37 0x32564178c610a35 0x26a41b886171c25 0x201c0738968998f)))) (q (q (q (w 0x1b3c42a8cc71993 0x30fe2d28c3e99bb 0x31fa66eccdd1929 0x20ac4034c7f858e) (w 0x69a415c4471382 0x39c08988070e16 0x8b44b487ef0676 0x20fc4298b1b05fa)) (q (w 0x3374415885510ae 0x69e4178c9518c2 0x17a31ac6351c25 0x69c42d405f83ba) (w 0x20ae0e7880c834f 0x26a20d3cd13034d 0x17a43428901194a 0x2aac14b857498c3))) (q (q (w 0x20740d3885a9557 0x18d62f88634834f 0x23d20dfc175037d 0x318440248f5870a) (w 0x33760988164992b 0xf62672c5b51a21 0x174c61f4ba5974a 0x146c60d8ba699eb)) (q (w 0x140e2818517174a 0x215228dc61d1351 0x146c5564ba592d2 0x1a9a28dc6850d56) (w 0x7f442b868519ea 0x140e42a85030a36 0x201a28dc61d1c25 0x140c22388531382)))))) (q (q (q (q (q (w 0x270667387ee8a07 0x270260dc11709bd 0x20742818ba501c2 0x28c15f82f88a07) (w 0x251c3aa42bf8156 0x140e36185028eab 0x19cc709859f1751 0x201c1b885d311ba)) (q (w 0x135427286ab0d4e 0x216417286851192 0x13543cf86a691bb 0x237442986851192) (w 0x28e20d3c503034e 0x1e7e35685f7128e 0x2dd20d3c6c3034d 0xb2c40389a90f6a))) (q (q (w 0x39c3428aad190e 0x207436181a70a06 0x140e0ed88b2834f 0x20ba3dac05902ad) (w 0x2435241a7834e 0x27061bc8f2a91bb 0x280251cc2ff1241 0xd541b94ba987e2)) (q (w 0x2ea65d486a699eb 0x26a414385fb0d5d 0x278612489e08d5f 0x58a680c29d0af1) (w 0x18745834d0583da 0x344e3028f5c9a23 0xe2c098872514a5 0x346e04083fe8e4b)))) (q (q (q (w 0x216a695c1f70639 0xc2c5bf4d35834e 0x35062538f0496ff 0x3d026a6c30b1e29) (w 0x1b1c6054d518946 0x26ae2d289aa9ac3 0x353a6b3c6cd1cd9 0x7947b94d4f83d6)) (q (w 0x316e1478c5a9ad3 0x331a6b5c5ab1e59 0x18f431a4cc78d8a 0x25600680948c6b) (w 0x3a4a31ec6c518c1 0x1405d4c618462 0x8de36282368177 0x2c6230cc6d30c31))) (q (q (w 0x2e7c7564b1983c6 0x363e1b789249adf 0x15c46a480091969 0x1994356866b08fe) (w 0x4341968515064e 0x1b445744d4986de 0x2f7e6ae8bde9b47 0x2526aec4ab1ecd)) (q (w 0x3c4058409587ae 0x3c61b782368163 0x53211bc9a90f3d 0x934699414d83c6) (w 0x34ce654898a8f3f 0x1b0c34284471909 0x3214802898a990b 0x3a4470b4c858d86))))) (q (q (q (q (w 0x32140d34dc9974e 0x2d041c58d22990b 0x32140d3830b0d86 0x24c43bc880c9683) (w 0x140c34288c909aa 0x20fc34287810d86 0x140e0d38b410fde 0x201a3bcc38518f9)) (q (w 0x232426a84e51262 0x1a142818dd911ce 0x1de20d3c1a70d86 0x1de63428503871a) (w 0x1e061b7850f1759 0x612464c5a10309 0x69c5a0c94b0b3e 0x3216332834a834f))) (q (q (w 0x30520d3c1a710b5 0x26dc3b482871352 0x2cdc2064c158d8a 0x2f9c4804b37928e) (w 0x5fe0bf836297cf 0x183a1b1c5a904c1 0x5e40e149f993f2 0x7540ed87e69bcb)) (q (w 0x2ede1b78bb69bd7 0x2b1250fca1f0fdd 0xd9c57e4ded8d86 0x1a146b28c7c95fb) (w 0x8ba6f7cafd0d86 0x2bf46f785cb200a 0x37b406486c30ce6 0x69e42d8d35034e)))) (q (q (q (w 0x592117c38d0f1d 0x186c4f3478f80d6 0x201257ec5530b6e 0xaf435f4d3581ce) (w 0x37be3678b149bdb 0x1d020d3cb41034d 0xf9a5a0c2e105b2 0x69c42d43e79316)) (q (w 0x37c61428a0a834f 0x1fa26f9c7c11039 0x37cc0034c419882 0x13542324df7834e) (w 0xc8a6fdc5e90d5a 0x167c073894d0c86 0x2aac5bd4643800e 0x17a40d380070b3e))) (q (q (w 0x2aae3628df70aa6 0x262c5bdcc7f0ab1 0x1b142f48553123e 0x1c2cf84471556) (w 0x1c62c8df7034e 0x27dc672491f834e 0x247c61b49f78aa6 0x2df248fc1a7000e)) (q (w 0xe1465982870be2 0x247c3628e3f1aca 0x2aae2d188568be3 0x17c442a81a7000e) (w 0x2426484887896fb 0x31fe23284d51ba9 0x167c2238573073a 0x33960d385e9000e))))))) (q (q (q (q (q (q (w 0x5640a980371835 0x155c22380e103b6 0x2dac31e87e69837 0x2a7c67286691836) (w 0x31fa60dcb7d10a6 0x325263fcb7d088e 0x2a940fa86c51332 0x247c54f8c7f073a)) (q (w 0x2ac44064a9f96fa 0x2a7c42282fd0c7a 0x194254fcb7d1836 0x27961cd82d113ca) (w 0x3c426a880303aa 0xd4c41986c51202 0x1c2cf868f153e 0x2df42f48557034e))) (q (q (w 0x2042078c91f0c4a 0x35841ec4353998e 0x3a1254fc4fb0a16 0x132c36985e90d0a) (w 0x2df42238dd50a1e 0x3ccc76740f181e2 0x47452881570a46 0x33c06f81db1f42)) (q (w 0x168c6814ab1888e 0x14dc01d8ab107ba 0x76c08e8a5102ae 0x119400e8007019e) (w 0x1fe2558c44708ce 0x1c2260dc7f70b46 0x14dc0ee8e7500e2 0xbb430b864f0842)))) (q (q (q (w 0x3245588c1b07ce 0x242476f829508ce 0x111c63885f10d8a 0x247c0d380070b3e) (w 0x35944c5429581e2 0x1984552839d1bf6 0x3c422382130df2 0x24ca14ac91f052a)) (q (w 0x2aac42a45f19316 0x166c4f8864e8e13 0xa1417686131bfa 0x18641ec459b8be2) (w 0x13ec2858661164a 0x2df41098ab30df2 0x247c07882950da6 0xa565c28c4281e3))) (q (q (w 0xd0c33483111415 0x1a285c243128e 0x17c607881a71d72 0x184e41c85a7106d) (w 0x14ac003859f0a15 0x69c003859f0aa6 0x2162285c91f0be2 0x169c42b461981e2)) (q (w 0x142c30cc6190df3 0x21ea285c1a7000e 0x20fa484c8790b4e 0x247c3a681f51226) (w 0x20bc2f8894d073a 0x9ec78449338a16 0x135c1d28c7693e3 0x27c4552c79b079a))))) (q (q (q (q (w 0x8243b087751b32 0x3a441f82fd0246 0x954223868f01aa 0x142c2f88557123e) (w 0x20bc42989330afa 0x1e6c2a68d989267 0x340c0fa83cd0aee 0x39e4232831d073a)) (q (w 0x1c2cf84471126 0x3a42ab82fd13e2 0x36621e6c96501aa 0x1d841e68775154a) (w 0x354074820913e2 0xbf4091855712ca 0x184c44a8909088e 0x1c347850b1266))) (q (q (w 0x3c448f8255034e 0x3d7c3a642098be2 0x17c448f894d073a 0x184e37c8858879b) (w 0x1f4237ccdf116a1 0x1d364028a0b050a 0x1d643858a550995 0x3a437c874d05fa)) (q (w 0x14a432183cd01aa 0x14ac2be850b0412 0x167c2f8891f0aa6 0x184c41781a7000e) (w 0x3c60d380f1000e 0x17c40788f9f0139 0x32416a4209923e 0x1a8434f89ba85ab)))) (q (q (q (w 0x1d6420482fb0656 0x33c08e80df14a2 0x15d42be84471f42 0xb54109859f0aa6) (w 0x247c2f880f10192 0x1fbc0d380070412 0x69c003859f0e56 0x186407885f1123e)) (q (w 0x2072078c1a7000e 0x82641781a7974a 0x216c4278e0310a5 0xf3622b897e85ab) (w 0x291c19182030f85 0x142e3688e028997 0xb5642986d105a9 0x12e22f8c5070a89))) (q (q (w 0x37bc2f48de908e2 0x120c29481db150a 0x8242db80f105aa 0xb5621885428413) (w 0x1fbc40e820910b5 0x3e422b890c8413 0xb6016848088e3 0x5641cd825b0645)) (q (w 0x24bc463425b905e 0x303440d46198d0a 0x96e0ed825b0c87 0x1b1418f8a591071) (w 0x96c62a834505f6 0x2a2212dc1530226 0xe5434fc31f06f2 0x96c40c81530226)))))) (q (q (q (q (q (w 0x1fea12dc1db107e 0x1fa480086f994b2 0x1cac36286f88e57 0x8dc65a46f98fd2) (w 0x12f433284791abe 0x3c126834712a2 0xdc454d81ad0216 0x1f2c140807f0a2a)) (q (w 0x7540ee87550fce 0x19bc24186f90396 0x1cae07887f10a52 0x6b44d489b5063d) (w 0x3c28a807b0216 0x50409d87e70f96 0x1be40e581d503ba 0x3c43f587f10e56))) (q (q (w 0x1cae12482868df3 0x82412d86f90fd9 0x96e1bc83928413 0x214a37cc0f1109d) (w 0x6b2104c2091da6 0x28a3a6c07b0216 0x1d560bc81b9086e 0x20fa3bac1fb0dcd)) (q (w 0x2440e342098412 0xa4c14586328f37 0xaf615e82869033 0x532449c2431cb5) (w 0x379c6e749098216 0x36947a98394923f 0x316c2b2492f839e 0x25466f3892e9267)))) (q (q (q (w 0x25fe2a982151505 0x26d6283850f1011 0x146a4ddc03b1d9d 0x141c36387d10c32) (w 0x1f6c28a89088a37 0x75c02a880d001e 0x4ec0a9815503b6 0x90c48f81130282)) (q (w 0x3c4427882f12a2 0x7943aa49098486 0x379c6f1475580f6 0x42c0a687d4923f) (w 0x75c09d8141001e 0x54c0aa880700aa 0x26d4427891f0226 0x3c4104824312a2))) (q (q (w 0x5361048909105e 0x82634286c71b91 0x5363f7814d107d 0xc7a484c067207d) (w 0x26d4104491f85fe 0x351c6d28833136b 0x5344b280f1023a 0x22fe07c88be829b)) (q (w 0x27c6191828b0735 0x10541678a0d0389 0x291e6d1884e941b 0x12420a6c14d0fdd) (w 0x2956090833b0082 0x201a544c5151719 0xe9c1ec4aa581b2 0x2ace1d88e629563))))) (q (q (q (q (w 0x2fac3dac11b0f69 0x1a1c22a86e296a3 0x7dc71146e38a2a 0x26343394b7d83fa) (w 0x12bc429498d8b7e 0x2e362d78854970b 0x2aca5d2ced31019 0x6b43a68bdd0102)) (q (w 0x2e944024ab38a2a 0x2df617e8b7c974b 0x2a2228dc51b107d 0xf625eec685200a) (w 0x146c429417b82f6 0x146e0a680d9100e 0xb3a104c5150411 0x1874047882305d6))) (q (q (w 0x1f6c18e858b16fa 0xdec1bc81cb03ae 0xcec1118f1b06fa 0x3b72411c2fd023a) (w 0x55c79986e71dee 0x3c6c19d837d1046 0x146c08e82fd0412 0x145406680dd0afa)) (q (w 0x53406480d9100e 0x8244da88608413 0x8260a680d901e2 0x3b7228dccc71275) (w 0xdf476e48239e66 0x4747168f1b0676 0xe3416749b585fa 0x187411f82eb011e)))) (q (q (q (w 0x1f5260dc1e30b16 0x145460d8c439ba2 0x162a62dc8590192 0x2be433581e31952) (w 0x145425e881d121a 0x123c29189ba98ef 0x31dc0ab49bb891a 0x316c29480c90906)) (q (w 0x19ac7d14c5b83b6 0x316a63bc38b068a 0x3242418c770226 0x5341048aa50a52) (w 0x243422289b498b7 0x15f424184bd107e 0x37406482550a52 0x3ccc51a490d819a))) (q (q (w 0x11147d149b59036 0x14a424181571376 0x296440d49bb83b6 0x76c4dd811d1096) (w 0x243406680dd0192 0x5341048aa50afa 0x82661186f918b6 0x5343618bdd1549)) (q (w 0x1a145de490d8412 0x3c448688090d86 0x536104814d01b2 0xd5c1b94209905e) (w 0xac01380a286e7 0x12324ddc3b1121b 0x8243f74aa5889a 0x1b6437e80ec977b)))))))) (q (q (q (q (q (q (q (w 0x2f7400d831c97bb 0x31de2278f3498b7 0x123263fc1e30b15 0x32565ee904b089e) (w 0x36fa60dc5151835 0x10847c34cb585ca 0x3396353854b0ba6 0x1f3a66ec02719b9)) (q (w 0x1b9a681c2e505ce 0x275c1c94d9981a2 0x378e04480a29b93 0x17c25f6c12117d9) (w 0x379e0f486d30962 0x2e426f4cad3171d 0x2e464b487bf0192 0x7f43df8a970645))) (q (q (w 0xec61d88dde952f 0x39fa6f7cda310a5 0x307a6f8c1010a2a 0x23f260fc3230602) (w 0x18543244df78262 0x37542f485c314f2 0x23b604788ec8c93 0x37ee17e822d0675)) (q (w 0x27de2f485b513ed 0x19b26fec3851ab1 0x385c6434e0788aa 0x2ab26b2cd650d0a) (w 0x2ab66b28a790c2a 0x1a146b2c38d1c2d 0x384606c81589c17 0x33ac20886871561)))) (q (q (q (w 0x196c71a8ce28823 0x141c5c88b8f0cc6 0x198c23c4b9183fa 0x15e47b7847e99c7) (w 0x384e7058e3e99d7 0xa1a70ac5070669 0x1a242958cb31b7a 0x1a262e185e90cc2)) (q (w 0x11546d3835716dd 0x3284483861907b2 0x382c35f4b6f8a0e 0x141c69f83b09967) (w 0x104634484108763 0x141c2588107156d 0x36f61168a868d13 0x369c4758d9306e5))) (q (q (w 0x12c4283890708aa 0x22dc4758cf486e7 0x15040f784151b52 0x16726c9c4b10a8a) (w 0x187e30f824b0786 0x3c2c67a86230d7d 0x382e0e78e109b4f 0x377a1d8c6630761)) (q (w 0x2e4440e4ddf8cc6 0x2d1c73d82669c23 0x12bc2838d8c9c2f 0x1aac2b58dde9b1b) (w 0x12bc28585071a5e 0x21642d488568ad7 0x67467a8ba69a5f 0x33d628389070c32))))) (q (q (q (q (w 0x30f26efc9cb128d 0x207261ecd590c72 0x2e3a70cc8551f82 0x39f473883e5183e) (w 0x207407881fd1f02 0x387460688469c3b 0x2e3c4134e199c32 0x38763428d53104f)) (q (w 0xbf470e8d531101 0x302c1ec4e1d8d0a 0xbec74c84551817 0x209e6508555104e) (w 0x746328d630dcd 0xc8c32e82ff0602 0x16c40fe8b8f0f7e 0x388c803881a9c47))) (q (q (w 0x209c71f83790726 0x2202413ce191c3a 0x209e70c88272002 0x180c70cc5030d7d) (w 0x1a1440e8bbb105e 0x31f46fe83d89c3b 0x20dc19a863909fe 0x38746118ca10d0a)) (q (w 0xf6427f83349847 0x308c41a87791ab2 0x1a1470c47799942 0xc441c1817e9847) (w 0x31f44c583d9107e 0x1a1461186170c2a 0x209c3bc8ca1105e 0x1de6274853682ff)))) (q (q (q (w 0x8a608381e70451 0x7f446385d31bd1 0x14546068804904f 0x1a142818d589847) (w 0x2eec63c860c8a07 0x140c53c4c7d8f62 0x30fc12b8e6e8a07 0x37f64c18c949bd3)) (q (w 0x20040ea8c551ab1 0xf6270cc51514f2 0xb44210864d0c2a 0x356270ec39b0a6e) (w 0x29e44088c231382 0x75470e49c18a2a 0x17a44fb8e191382 0x135418c851109fe))) (q (q (w 0x27062f489011baa 0xe5416883791b8d 0x17a41ec86150736 0x27de6ea851109fe) (w 0x14540ea85031005 0x27046ea89f70a07 0xbbc143417f82fe 0x5fe0bf885285df)) (q (w 0x22ca4e0c6210d7d 0x388c41c49f783a2 0x20746e3c2e51106 0x9e43214e198736) (w 0xb8421184db0ede 0x2a145ef88291002 0xe5429985351dae 0x190e0bf8e190736)))))) (q (q (q (q (q (w 0x280440d83db1325 0x20a41708685181a 0x180c6f488889327 0x231c35f90050ba6) (w 0x264c17288831316 0x386432185230a42 0x5fc1cd839506f2 0x220c41388388c87)) (q (w 0x264e0808806904f 0x174c317860314c9 0xe4c1bc88c7104e 0x201a413cbfb1b8e) (w 0x75440e882717be 0x206a321c17f0c86 0x109c606892106f6 0x209e157882905c2))) (q (q (w 0x371c1ec89c11315 0xde42918521104e 0xe6c1ca85330a6e 0xb9471e8392904f) (w 0x209c0ea88011026 0x135428a84ff0a22 0xe5227fc17f0c86 0x109c40d876f04f2)) (q (w 0x14cc29b8c0d0a42 0x2004200828903aa 0x135428a8a790bfa 0x1a1448086ab07f6) (w 0x37c440946439052 0x108470748278ff6 0x29e47c385fd0122 0x1aac2e983fb184e)))) (q (q (q (w 0x77441386851202 0x317c0e581db03aa 0x13fc3218bfb0d1e 0x31dc5ee44ff82fe) (w 0x209e14c82f88c87 0xc724e0cce30d55 0x31dc17e8a550eea 0x5fc42c477584f2)) (q (w 0x2fee1168ef894cb 0x34aa4ecc9d914c9 0x1dd63ba8ce385fa 0x371e2e98e410c5d) (w 0x308c17288c7918e 0x16cc1c983790eea 0x14544634de985ca 0xe4c1bc8de91006))) (q (q (w 0x36c2463c2e50b66 0x754463852f1c82 0xb942d9839306f2 0x3abc00b8eee918f) (w 0x35ac7de82611bd3 0x3f8c8028811045a 0xdb41b387e7050e 0x7740ea88c717be)) (q (w 0x20742d982e503b6 0x37b2463ca6513b2 0x26d2160c2f90582 0x27dc0ab80d70196) (w 0x335c0f387e9023a 0x3034210881b0582 0x20040ea80910a6e 0x135428a8a790f9e))))) (q (q (q (q (w 0x1aac6e885f70bea 0x240217cc6851202 0x1f3e17283791b8e 0xe6215bc2b7177d) (w 0x335a3e7c2e50f9e 0x17dc1608f870842 0x309c04889010ba6 0x1a3c28a851114f2)) (q (w 0x72c0ea81dd11e2 0x13fc0bf82f90f9e 0x5fc61b8a65118e 0xb06083847e82ff) (w 0x9e20bfc17f10a5 0xbe61cd839505c2 0x35c0ac80130311 0x626213877881af))) (q (q (w 0x13fe28a810d03bd 0x314c288cee109ed 0x2e3c60f87be8f9f 0xbfc5c7481b83fa) (w 0x23c60328162918f 0x3f7a4dac05b1f21 0x16462b49d998ee 0x27de7c8815302ae)) (q (w 0x29a2532c05b1771 0xed446f4bb980b6 0x4345db4c1f8c0a 0x14c40ec8c08976f) (w 0x2eda0ecc5110a66 0x13fc5de4bb78a2a 0x335e0448e6a9813 0x371e29486c502fd)))) (q (q (q (w 0x75452c8ded90b2 0x8a44024df1903a 0x10cc1ec42298f9a 0x20bc0ef88069c1f) (w 0xfc40d81df9062 0x1444226848b091a 0x72c2d880f10d1e 0x386629884d50a6a)) (q (w 0x204c70ec4ff1071 0xfa41f18f870f7a 0x14d42988e190396 0xe440d4e198b62) (w 0x3c448c81fd04ce 0x77e07881df05ca 0x21642158c6317c2 0x37c46e38e190b62))) (q (q (w 0x1ef470e4e23903a 0xf841ee88130396 0x386471184271dae 0x371c6f8881d0b62) (w 0x13540ef88588f7b 0x16c429a85310396 0x108c42c41df8796 0x37c46e387bd03be)) (q (w 0x231c7b141df903a 0xf2e7c389191d8e 0x1ef63b782790725 0x20ba114c2291005) (w 0xf2c3de822909fe 0x21641728f870bb2 0x144429b81cb03ba 0x148429180f10d1e))))))) (q (q (q (q (q (q (w 0x16c40ef8df10d8a 0x8a640e852902fe 0x21642ebc5d71f0d 0x20742d886c50452) (w 0x18ba114c52902fe 0x1b1454245d9968a 0x231e294817f103a 0x77e0ef82290a5e)) (q (w 0x3b02114c9f707a1 0x3e443b087af1896 0x27de201848b0922 0x3e4429b871f0859) (w 0x1cf41e882290ef6 0x1fec53289f70453 0x136c52c8ed70b62 0x3c434785330a6a))) (q (q (w 0x2994114477b83aa 0x7543478cb50ff6 0x1dee3bd85210a46 0x371c3bd818910b1) (w 0x1dee0ef881d03aa 0x305a4fbc0f11035 0x16c3ae81591822 0x15a2114c5b10452)) (q (w 0x1d7629b83e107ba 0x2eba4fbc5b113ed 0x78c1a581f5168e 0xdbc27f830b065a) (w 0xe2c4fb8839021a 0x44c01f811d1096 0x764226848b091a 0x3c434788130ff6)))) (q (q (q (w 0x20743bd81df0b62 0xbec1a1403f9b8e 0x1fb46fe838b1dfa 0x24647e08f810446) (w 0x13fc5de87eb0ff2 0x29640e581db0fce 0x16c4078803f05ca 0xfe40e877b03be)) (q (w 0x22240f18bb71779 0x101c21288df0fc2 0x1fec0ed85350806 0x30243fc41d99026) (w 0x14d40e581db0fce 0x7660ec8423183e 0x1fec203c4270bad 0x76401f8ed703b6))) (q (q (w 0x1dec0ef881d0b62 0x76c114403f9b8e 0x77c52c81d98ff6 0x148440e8dc70a46) (w 0x1faa114c68f007e 0x14bc3f383cb09fe 0x76411481cb03b6 0x1dec0ef85b10d1e)) (q (w 0x14842918dc7103a 0x319c41c403f807e 0x1d720ecc1f503fa 0x1fec0ed81d918a6) (w 0x371c01f84071026 0x20742d881df0ef6 0xb6c1cd403f90aa 0x148426d853283b3))))) (q (q (q (q (w 0x8a646881c683bf 0x1dd4821827b06fd 0x1e2c417874b0f56 0x1ab427b836f0f0a) (w 0x3e1c2e983e90726 0x754078868f0a62 0x22fc11443cb85ca 0xd46fe42298d42)) (q (w 0x2a6c1a6831f001e 0x1dd441f88d306fe 0x1ab41b78393105e 0x2ed41af87530452) (w 0x23c1c683cb0842 0x3c43ea8c7f0556 0x76c0ee81d50396 0x4042ab868505ca))) (q (q (w 0x123408981c68453 0x31fc226808f071a 0x201c08087d50452 0x5fc0ee81d50396) (w 0x231c40e8ded0a52 0x231c0ea8be1007e 0x8a60ed87ee807f 0x231c0ed803f0fdd)) (q (w 0x174c61a8d5e807f 0x21646d88f870c06 0x1b143428807103a 0x14bc0ea852902fe) (w 0x30da01fc8c7007e 0x204201fc03f1b8e 0xdec4c2417f9c26 0xe5400d82af0516)))) (q (q (q (w 0xbf44b2831d0736 0xd3663b82fd14aa 0xd341afc335105d 0x2f721bfc53309aa) (w 0x259418e801b03aa 0xf2e0a482fd01e2 0xbf452a837f18ee 0x101c281835e880f)) (q (w 0x162a1afc37f0d8a 0x30521bfc1011cce 0x13043e988051632 0x1b146118619080f) (w 0x140e71f884889ef 0x39c42b182031335 0x18942a78c451822 0x130436286188a5f))) (q (q (w 0x140a2ebc8470983 0xde42eb852f0982 0x1a3c0ef839b072a 0x14d41af803f01e2) (w 0x130629984d51dae 0x1e142a78c450e79 0x31541a245039cd2 0x197c08982fb107e)) (q (w 0x140c22684c7091a 0x14cc078868f0a9e 0x30a2281c5351dae 0x1442041c08306a6) (w 0x5fc0f08407084a 0x3c434786c50c32 0x3b5c299853509aa 0xecc041883e82ff)))))) (q (q (q (q (q (w 0x1134246848b0226 0x13042eb850302fe 0xd7c01f853309aa 0x7540ee84f68107) (w 0xd7c01f80830396 0x5fe815882e8107 0x35c2041c35f0106 0x4c43ea88070202)) (q (w 0xd4e0ea81dd107e 0xd7e3ea837f100d 0x20bc0388e6507cd 0x1dbc17c437f8faa) (w 0x77c42c8423080f 0xdfa212ced70a6a 0x20c442c842b18c6 0xfc078834d084a))) (q (q (w 0xd3629a84210106 0x1f5440380711a09 0x1444226848d0226 0x2164211842b1326) (w 0xdfe2998ed70a6a 0x20fc3ea81311ae1 0x32451c831e8983 0xe5415782e10982)) (q (w 0x247426044f78736 0x2164211842b09ee 0x3b5c1a6837f03be 0xfc078868f0a6a) (w 0x295462d434d8106 0xdbc41782fd12ca 0x3c43ea88071566 0x20c21bfc14918ee)))) (q (q (q (w 0x7741bf80c912ca 0x72c04180f103aa 0xfc1a68353069a 0xd3607189648107) (w 0x14cc26a8dd50849 0xd7a1bfc1d50106 0x375475f87d503da 0x14cc21084d5100e)) (q (w 0x1922212c03f0a6a 0x1b146ea8c2705ee 0x109401f868f03ba 0x242227bc08306fe) (w 0x2c4007812f047a 0x2a74050841300f6 0x1c463f808f05d6 0x201c080835f0faa))) (q (q (w 0x72c27b8be103ba 0xfc294837f084a 0x315411c40b18106 0x3d608280f5001e) (w 0x3d42608dd51d7d 0x14cc26a80b1107e 0xd4c01f80830a6a 0x317a041c03f0162)) (q (w 0x13544f240b18d8a 0xdfe2f48dd50d8a 0xdfa27bc37b0e6d 0x2a2440845038b86) (w 0x1b146a9863903aa 0x44c482452f8d0a 0x1672324c2cf0baf 0xa2c3a046a18cc2))))) (q (q (q (q (w 0xc741e8837d06f6 0xbf41cd84e9072a 0x1b7439a80ba89d3 0x48c0c387b10f76) (w 0x158c10186590a9e 0x14441f183e90f9e 0x14441f4862d10aa 0x1a3c05884e910b2)) (q (w 0x148c01f825501e2 0x61e29b80830a42 0x2441c68649038d 0xb443ea83d90b16) (w 0x18cc08086e30c06 0xfa463188070c5a 0x21642888dd107b6 0x13540c3850309d2))) (q (q (w 0xfc078868f0a6e 0xbf404185210a46 0xf8e6ac83d8830f 0x2c442c8427080d) (w 0x20c2908523030e 0x9fc04f8854830f 0xdec2c0865f0f06 0x47c7578bcd091e)) (q (w 0x148434783cb089e 0x61c2978cbb1f7a 0x375208fc2fd0106 0x75408f827f97c2) (w 0x175c506411f830e 0x23c1758a9d038e 0x162c0388281071a 0x145408087d506be)))) (q (q (q (w 0x7540ee811f100e 0x14a417e81870396 0x36dc417411f807e 0xd7e0c48406830f) (w 0x21644178d49100e 0x20c2908523030e 0x35244034083823e 0x47c04181d5105e)) (q (w 0x3d46e884c08107 0x20fc60686c510b2 0xfc1a9803f0106 0x4746a240838106) (w 0x18b41f4851081eb 0x37406686ea823f 0x100c26d8c5686a7 0x14d42998ed70922))) (q (q (w 0x3c4421487788797 0x1b7437880610796 0xf2e00a80cb13d6 0x14545f288b50901) (w 0x2612214c4bd021a 0xdf41bd828b1f7a 0xe5418e87f901a2 0xe6c1a680f512ca)) (q (w 0x1fba1a6c2fd03aa 0x113473444c18106 0x13a629a8533091a 0x183456d84851d51) (w 0x14843418a351ba2 0x1ec43c284e90a46 0x3b7436e86d90dce 0x3341be837b1e66))))))))) (q (q (q (q (q (q (q (q (w 0x3c6c0ab833b01ba 0x1a3c260811d1a8e 0xbf401f825501e2 0x20c18c8bbd069a) (w 0xd7a1a6c0830452 0x10a46af41df83be 0xe6a214c36f06bf 0x31dc29a8a350136)) (q (w 0x1a3c1e5409b802a 0x13a60ab803f04aa 0xcd2281ca891005 0x18e46ac850314f2) (w 0x204a19ac6850d8a 0xde419a88390852 0x120c2748bdb179e 0x5434285290cde))) (q (q (w 0x4746a381571e66 0xfc041834d0982 0x47c29b433581e2 0xde45a28e61023f) (w 0x37441e58bdb179e 0x26c2918521066a 0x351c0ab8f33002a 0x3c434784c1023a)) (q (w 0xd34342803f04aa 0xdbc6ea835e8137 0x1fac3f384ff0a2a 0x26c0e581db03aa) (w 0x19bc2418685069a 0x26e041803f0a52 0xd2a19ac76b0e65 0xd3611185811986)))) (q (q (q (w 0xd2c73782fb1e11 0xe6c11d862905c2 0x262a1afc2551352 0x8d6185836d046a) (w 0x2514120892907cd 0x265a1e5cb7f0692 0x5be5bf83cb02de 0xf2e32c84850b09)) (q (w 0x55c22780dd1469 0x12441dc848d02a6 0x5644ab8a3487cf 0x26c41f442981b2) (w 0x1b1471e89ce890b 0x3b8a248c8590982 0x13a6245844d11b2 0x1d3400782411211))) (q (q (w 0x1f5423881e306be 0x14a433784bd100e 0x3b8c263834d0716 0xecc243838b0852) (w 0x95407884830d1e 0x374426a8083007e 0x45c08d81130846 0x108c76b84e90982)) (q (w 0x14cc6e883e7090a 0xfc12a84c10a6a 0x20bc248868f01e2 0x45e0418bbd10ae) (w 0x3e4400b87a30f21 0xd360a981590912 0xf44288872f01b2 0x62429085231e22))))) (q (q (q (q (w 0x14842918537023e 0xd3639a834c823f 0xd3406e80cd11f1 0x14845da811e869b) (w 0x20fa08fc3cb069a 0x47c301868514a6 0x26c26081170922 0x1a3c078803f04aa)) (q (w 0x20c5de8857105e 0x7d41ce89488107 0x1ab42e98e710ac6 0x27ec5bb409b8a9e) (w 0x3b2c50180c90416 0x20c242830b046a 0x15a2041c4c1007e 0x20a08bc0170032))) (q (q (w 0x1fe2041c4c103b6 0x15f4384411f977a 0x184c041859f06fe 0x1c221a6c0830afa) (w 0x354c041859f06fe 0x20a1afc6850d8a 0x77c21243cb8c26 0x20fc29a88590846)) (q (w 0x20a1f3c0831d72 0xfb42b944259d72 0x1d2214c43d07e2 0x201c08081e10a2a) (w 0x20fc34281df17ee 0x10942a9852b10b2 0x167c01f83e70a46 0x47c1af83cb0106)))) (q (q (q (w 0x2a244074075869a 0xdfc42380f50c72 0x20c2d180750b3e 0x47e41786c50d0a) (w 0xdf419d882302ad 0x259446280dd019a 0x212441b811d05fa 0x169c08f885883bf)) (q (w 0x1d40a4820903be 0x1d6041803f04aa 0x13bc386411f9b6e 0x77e2cf87ef0886) (w 0xd9c18688b50cd9 0x8262ba86851416 0xf2c04e85531c76 0x167c01f84250426))) (q (q (w 0x1d603a811f0106 0x1d438481d504fd 0x15f4297411f8106 0x1f5208fc11f00ea) (w 0x75440381011836 0x47c03a861303ba 0x77a13fc03f0106 0x9fc5de893f12fe)) (q (w 0x1d408f81db0c26 0x1d6041859f007e 0x1d208fc0d912a1 0x1e5c60541df9876) (w 0x77c25e86c51942 0x77e294866f0906 0xc8c180811b1de1 0x36418f815313e2)))))) (q (q (q (q (q (w 0xd364ab815884ff 0xf2a13fc0d904fe 0x77c212435f83be 0x2ef44a3823883bf) (w 0x14ac1e3804f0092 0x3ba470485530832 0x167c03a835f03be 0xfe241803f0106)) (q (w 0x20bc40e8b9110a9 0x1d601f88528093 0x72c1ca40839c2a 0x1d462c804883bf) (w 0x8e617187d48093 0xe840e581eb0736 0x141c37b86871562 0xd7c6808cea86bf))) (q (q (w 0x1bdc3308663103a 0x141c02485e91ba6 0x12603a8e1500ea 0xd7e40382e51571) (w 0x25cc672437f90b2 0x1fbc25882e50d0a 0x141c61b881d10b2 0x20bc58d90108743)) (q (w 0x1d402483a1103a 0x12c40f485448743 0x2ae43f743cb8a0e 0x216440382e50796) (w 0x1241d08bdf103a 0x215c03a86c700ea 0x2ea467a854a8093 0x1a143638ab70d12)))) (q (q (q (w 0x196c7df43a18a0e 0xf9e22a87728797 0xe82212c1410695 0xe8603a84b11bce) (w 0x110e3698d6116dd 0x28040f283d31b4d 0x1b1c48386190dbe 0x1fba242c5070d0a)) (q (w 0xe1c16644878742 0x110c03a416f82de 0x33406e86e6859b 0xbf404f831f04f2) (w 0xee477243879f7a 0x38cc221cafb11be 0x124606e84ca8913 0x130618080cd063d))) (q (q (w 0xee426084910885 0x2d142a78fbf11be 0xe1e1bc8685070e 0x73c6d28beb05f1) (w 0xdbc086809a8887 0x3ef4221409b8a2a 0x29c404b44c7823a 0x131c422830b16fe)) (q (w 0xe1c419809b101a 0xfc342825506f2 0x20cc04d880c812f 0xe1e01f8f1b098e) (w 0x95426084891089 0x1222248c4910d0a 0x95424880050002 0x18ba000c8450d0a))))) (q (q (q (q (w 0xb6430389a91b2a 0x366c40680010556 0xfc43d8685070e 0x40b788328003) (w 0x1a1404b8387108a 0x3aaa000c03f10f6 0x113c63b83050d32 0x7c1d187570db2)) (q (w 0x280469b8c5107b6 0x3c46f086c70ba6 0x3ef4283854f007e 0x43428859183e) (w 0xa5424380490aaa 0xb34242401f859a 0xb3414a80010632 0x25e24380490aaa))) (q (q (w 0x5be42582351071 0x1b7c1cd81eb1595 0x26c11a8ba5039e 0x5bc342868f1f8e) (w 0x25c01f8507120e 0x1242aa8001003e 0x624382cd052a 0x21dc36382072081)) (q (w 0x131c423401f807e 0x20d45ef8b4f101e 0x141c3638907003e 0xfc00088771106) (w 0x624382cd052a 0x1bda00fc1cf04fd 0x33a201fc5070822 0x12c46c983731562)))) (q (q (q (w 0x17dc28389070d8e 0x259406487ef1bc2 0x364c1b983d8812f 0x17d428389070d8e) (w 0x1fb204dcde10bee 0x17dc04b8fe1128e 0x403a8de10136 0xfe369803e812f)) (q (w 0x24741098e3911d5 0x141c04b80f1105e 0x1fbc024800100ea 0x32cc1708baa812f) (w 0x216439d8de10d8e 0xdec06680dd13d6 0x3c6c4b28fbd1976 0xfc808850705fa))) (q (q (w 0x4024809700ea 0x20bc7ff880682df 0x141c01f8859098e 0x5bc03a901100ea) (w 0x184c04b80490002 0x1240008075007e 0x18c4221400190ae 0x41d08bbc8093)) (q (w 0x5be0e78806812f 0xdfa041c083012d 0x7c425d420786de 0xcb40fa8e1706fe) (w 0x25c243881d040e 0x20e04180750742 0x3c185824d125d 0x1fbc3be883f100e))))))) (q (q (q (q (q (q (w 0x32407d810f021a 0xe8404b80010106 0x81e12684248107 0x141c74d85bd0b35) (w 0x1d400084830da6 0x20e0418097812e 0x3f82024c1cf0091 0x72c36f423586f2)) (q (w 0x1d42838235072a 0x90c7a440838106 0x37cc04b8eb8846b 0x2bc5ee40838106) (w 0x1ab42b8832a812f 0xa561d6857884ff 0x20c000809b1779 0x3c30f898a8137))) (q (q (w 0x11541d68ab104fe 0x33a4331866b08ae 0x154c258810711d6 0x17a45bd427f8a0e) (w 0xb3636985530b6a 0xdfa14ac21d0529 0x241c40e898b059a 0x9fc3f785071a92)) (q (w 0x1d404180010136 0x26e04d807484ff 0x1d401f82130411 0x26c04e85b90a56) (w 0x4041855304fe 0x2aa401fc85b0003 0x20e3678dda80eb 0x1d603a85cd0b96)))) (q (q (q (w 0x3a04dc6e50e85 0x9fe0a0820980f6 0x32240008aad10b5 0x214c03a87ef103a) (w 0x1d6000885b0d86 0x16942858e110b95 0x216c42b8855103a 0x1d641780750002)) (q (w 0x1d460e85cb0ce5 0x216c361800110b6 0xfc3678d0d0002 0x2e9c1bc8f5480eb) (w 0x20743f7885905ca 0x1f3203ac85300ea 0xfa166c1d503ba 0xfc36180751bb6))) (q (q (w 0x188a01fc03f1b46 0x128416385930832 0x1af435f8663190a 0xdce0f8854680eb) (w 0x22c41a486b50ce5 0xe1e254879286ff 0x17f21d0c10f1679 0x326c2b682a10c6a)) (q (w 0x19cc5a78a031902 0x114c25184988823 0x12162568dd88887 0x119a243c3c90941) (w 0x8947c2448992f6 0x12ee2e986948923 0x178a260c2e504b5 0x196424544c787ca))))) (q (q (q (q (w 0x18ba245ccc1080a 0xcea265c5d50b5e 0x33406e84911762 0x1b1c64c44e985fa) (w 0x10fc31f8ed889df 0x13ec35383d507ae 0x7ac2a0885b0d0e 0x213a27fc4fb0a8a)) (q (w 0x144607885038002 0x14440d78dcb10a1 0x6be27d854509fe 0x14440d7895310a1) (w 0xc0426f41af89fe 0x1441a544df8cba 0x154c395859c89f7 0x144620983d889ff))) (q (q (w 0x16521f3c50107cd 0x54a295c61b077e 0x2a1a00ac157002a 0x1cea297c2330772) (w 0x1ab22a5cd3b1806 0x1445e345638d0a 0x190c64a405196b6 0x8745978a828ad3)) (q (w 0x15c626c83d08adb 0x119c01b8019173d 0x162e0a9815908d6 0x55c01c803b0b11) (w 0x434696459b98d2 0x175e60c83988b9b 0x17a642180f11081 0x179e3a087af0bcd)))) (q (q (q (w 0x2b222fec5b70aed 0x9c4c4461983ae 0x195c25d857a8c53 0x18c6191831f03ea) (w 0x18d6078800110c1 0x1cda31fc0b91041 0x2e7c3b286439b9a 0xa3c13046498776)) (q (w 0x1cda32fc1f9187e 0x30e43d8833b0606 0x192600386490c1a 0x158424084d50d35) (w 0x17d42bc4683873a 0x1a143628b248d0f 0x1ab42fa8e5e8d13 0x4922fac5171852))) (q (q (w 0x49617e80d501d2 0x71c20d841d1c8d 0x1a6606a8fc4883b 0x121a369c44b08cd) (w 0x1af435f86630c2a 0x1b6620983c8890f 0x3a0236fc4d9145d 0x1202101c20315a6)) (q (w 0xfbc2a246e38a12 0x1bde27c85448de3 0x1c362788a2b15cd 0xe6a395c1451b9d) (w 0x1732399c2e703ae 0x51459b45cd8a12 0x1d0e25484988e6b 0x1d2e2558133093d)))))) (q (q (q (q (q (w 0x1d4e06780df0dcd 0x68a23cc4a308f1 0x324588475d80fe 0x276c10083508ee7) (w 0x1de63658d8a8eeb 0x2c0a3bdc4af19c1 0xa767818579053a 0xc723bec0d91521)) (q (w 0x12c4371478383ea 0x1e160f480948dc7 0xefc33684d107b1 0x16d46d544d18aa6) (w 0x87414a832d0aee 0xd823c5c553075a 0x381a1b0c6ed08ae 0x41c19347918d16))) (q (q (w 0x153c7df8cb08f2f 0x2f3478d8bda8f47 0x35cc74a847c8f57 0x2e3a3e7c32d0f9b) (w 0x77456447eb951e 0x12bc6c68ac09007 0xfdc67686709047 0x11ec24088c30cc6)) (q (w 0x20ce31b8d189063 0xb241ac4e70a6d 0x105c050402d8062 0x17ac2b944178156) (w 0xb941b148378b82 0x20e632b885e86c7 0x324a424c419093d 0x141450848b59796)))) (q (q (q (w 0x231e147839a9187 0x26a468c5dd0d35 0xba204dc2e906f6 0x1b9c3a2811b00ae) (w 0xe54157873f0e6e 0x101421640578736 0x6b208dc5370a66 0x19e21bac1a506ea)) (q (w 0x150233cc6d50b82 0x17f246cc42f0daa 0x140423d45fd8aa6 0x241e1d68914920b) (w 0x59a371c1010dc5 0x3ec23d49098966 0xbf446b445788ae 0x11ec0138a809233))) (q (q (w 0x14243718cff02da 0x1b34627491d83de 0x138c61585369253 0xf4c1eb851c925f) (w 0x25161d38d768a3b 0x36ba4a4c2cb050d 0x301464e4951895a 0x365c666874292a7)) (q (w 0xa944a447438cc6 0x193e1aa86510c9e 0x15d42bb83f70c51 0x16846284629842a) (w 0xc0c24849498baa 0x25ce21c83d892af 0x19b24bdc0bd0935 0x11ec2678c9d0182))))) (q (q (q (q (w 0x3062a9845312f6 0x3024bdc4d50a6d 0x36b41e440c18016 0x514250497f95ea) (w 0x2d6c02883c69313 0x266e45b84989327 0x12624f2c4150826 0x32f24fbc4a508a6)) (q (w 0xcfc25049fb9872 0xecc2c2433f8cd6 0x280622286590932 0x378a506c6151841) (w 0x78c39a4a1180ca 0x28be1e2849c8e6b 0x28e6189813f068d 0x253a532c10516b9))) (q (q (w 0x42c45e494f8202 0x360c4be8d6c917b 0x28be0a18a2e92fb 0x5f40634a8988a6) (w 0x5f628088ae818f 0x325a457c089014d 0xeb462e4a9b8d16 0x2ac42f583fe953b)) (q (w 0x2ace3628ca087ff 0x2ade3428d650d79 0x129469f897d0701 0x7c42a1438188a6) (w 0x2b263628ab69583 0xf02491c9231e2d 0xfe41d743c18286 0x3fc3f74acb8056)))) (q (q (q (w 0x122a569c82f100e 0xa6415e448b8806 0x195c69542bd86aa 0x5c4894adb93b6) (w 0xd2a489ca6901ba 0x9245838a698596 0xc2c1aa832695eb 0x2bec061889c95f7)) (q (w 0x2f444e40bf817e 0x19b41ac835d1d96 0x2fe1858553017e 0xa9419580fb0561) (w 0x92414382190aea 0x30e05f830b0aa6 0x30e061830b1141 0x8642ba82a50655))) (q (q (w 0xa1c09d8af486b3 0x154c05f80c306b2 0xac459e40bf8616 0x2bfc2cc40c3843a) (w 0x3c1858553049a 0xc2c2a980c3017e 0xd76541800e8187 0xd761ae821d001d)) (q (w 0x2fc2a98597049a 0x11bc2bb48a18186 0x251c336821906b2 0x1664027834b0d6e) (w 0xc2c2a9835d049a 0x2fe45080c3017e 0x251a061c3c50aa1 0x16d442c43598bf2)))))))) (q (q (q (q (q (q (q (w 0x11644df435d817e 0xf641d5868688df 0x28e40074551843a 0x154c23785510d0f) (w 0xf1405f858f0616 0x163c7a4446f877e 0x22861ac8551817e 0x1a1c10e83ab0af1)) (q (w 0x2fc2c785531142 0x36ac2bc4687878a 0x87459e8b97005e 0xc2c2a98a3912f2) (w 0x1a1c05f858f0b6a 0x28844bc446f88de 0x2142343c30b1a9a 0x167c42d88a1800e))) (q (q (w 0x213c23780bf0b6e 0xd2c027899688df 0xc2c10e8219128e 0x163c18585e4937f) (w 0x366c40045e5817e 0xde41c982e50fd2 0x16e42f28a250aa2 0xd7405f858f0d0e)) (q (w 0x2fc2dc89d68aa3 0x21c15f45e586ba 0x385c23f85090a76 0x15bc10c8073097a) (w 0xcac3e6878b03ea 0x25ac22283d30826 0x44c027848f078e 0x41d985b70616)))) (q (q (q (w 0x1544343859f103a 0x16e42da858f08de 0x96c1a54087817e 0x2fc2c7830b010e) (w 0x2fc2db885b0bca 0xfec1ec408790a2 0xafe54e8295099e 0xe9c1ac89bf0af1)) (q (w 0x4fc376834b09a2 0x25ac33682bf001e 0x21c1e283bf08a6 0xc2c2a9858f08de) (w 0xdb41954087817e 0x92453442bf8432 0x21c185828709fe 0xc2c1b08a3306b3))) (q (q (w 0x13fa1b0c55301f6 0xd82237c287167e 0x1a3457943618276 0x21c185846e88ff) (w 0x133e10c8e2088df 0x13461858947040d 0x13fe2a983a7099e 0xc2c27f8b3d001d)) (q (w 0x134400744ff86c2 0x133c1b084ff021e 0xf62268c553074e 0x442844ff8f22) (w 0xc2c30d84fe8aa3 0x154c126859d09a2 0x4d459a4087810e 0x17dc1b3846e89ff))))) (q (q (q (q (w 0x87414a878b0656 0x1344043800f021e 0x21e1b0830b0aa6 0xc2c6a684ff001d) (w 0x88c4a3834a852b 0xc2c0fa821904c2 0xd621b0c0bf0b3e 0xd84195836506d6)) (q (w 0x2ae440381450616 0x214417282950fde 0xd6605f859f000e 0x21441ac813f135d) (w 0x2fc2cf800706ba 0x213c05f85b9103a 0x2cd40074359810e 0x2ae440380f70212))) (q (q (w 0xd86172830b0fde 0x207214ac0f30529 0x2fc2dc835d06c2 0x214214ac359052a) (w 0xa544278007028a 0x21e04380bf0b3e 0xa5618581f518e9 0x2fc2db808710b5)) (q (w 0x2fe0788850810f 0x3c44104359909e 0x1adc1a5435d903e 0x2ac42b943618cda) (w 0x93402788fc86cf 0x13462238b5888df 0x2ac42fe8d5b1a31 0x16dc1bf8afe89ff)))) (q (q (q (w 0x216a126c04f049a 0x2d1c1cd437f986e 0xff41fc8d188adf 0x15ce188893887f3) (w 0xe5434d82af1861 0x163e69d8c030736 0xe601d803914fd 0xee1de8335016d)) (q (w 0xc9a19ac12f11e1 0x1796196821d140e 0x1a1e5a58dd711bd 0x1eaa1b9c43b06e5) (w 0x22cc19e80150082 0xcea376c11d17a6 0x2c5205bc339016e 0xc54063478b8d92))) (q (q (w 0xc560f5879a818f 0x15b22b5c6d10ad5 0x1b44411456d821e 0x1eae258894e8f23) (w 0x104228bc5170d5d 0x42c48344118d86 0x193e15e864e8d5f 0xea23fc66108fd)) (q (w 0x78c59b403b8082 0x17d634285f49003 0x175a32fc5a50cbd 0xbc66e45d786fa) (w 0x166e2d1859a903f 0x20863ff80e11079 0x1c2cf8f9f0c61 0x3bc2e98dba8c63)))))) (q (q (q (q (q (w 0x208e1ce84630d36 0x20f66d08f0306e9 0x23c6366868b1aa5 0x165a483c94716c1) (w 0x24e633089d50576 0x18444788add1395 0x9da4a7c6cd0b3e 0x194421a83af004e)) (q (w 0xbcc2f6831b041e 0x167c4a78c590e12 0x118447a82778d9a 0x9dc3668b61000e) (w 0x27b213bc00708c2 0x201c2bd80e703ea 0x167c26a850d07f6 0x3ae4309809d105e))) (q (q (w 0x224a073c66f06fe 0xc6e2a98e0908de 0x11be4038b5910b9 0x18c23c1c7830af5) (w 0x7bc073883d0192 0x11bc42e88a70fde 0x20bc2cf831b107e 0xdfc75c8613013a)) (q (w 0x3c422382770cde 0xbf43c18483000e 0xc6c41f809d105e 0x19bc1bf8eb90c26) (w 0x1c13b84830b3e 0xbf4091817281cf 0x282c144836b105e 0x7940d281ad06ae)))) (q (q (q (w 0x32423284f1100e 0xdfc2cf8447129a 0x154c2ab8b690cde 0x3c442e86131d72) (w 0xfd40038277107e 0x1184073839d1596 0xdfc75c86130636 0x1c2cf82770cde)) (q (w 0x297c04e40e78906 0x19bc1bf8f13105e 0x5ce27886131d72 0x154c44980090f31) (w 0xf64025895c8637 0x424151404b878e 0xcdc007882f05f6 0x7041118175134e))) (q (q (w 0x186c20d83c30b2e 0x23d41c6820f0096 0x44c0f2899106f2 0x20fc2a983b31bfe) (w 0x21740b988070636 0x3ae430980e7088e 0x1184078859f06fe 0x1c13b866f0906)) (q (w 0xa8e4d882a28097 0x269c19b882f05f6 0x83c53181c306f2 0xdfc2cf89b71416) (w 0x184c75c85530cde 0x20bc10982a286af 0x19bc1bf82fb05fa 0x44c1ab42a39d72))))) (q (q (q (q (w 0x186c151833b03ca 0x16541118245047e 0xc6c41f804b0b32 0x21740738173100e) (w 0xdfc75c86130aa6 0x3c4230848304ee 0x1c2cf84470cde 0x27410987488097)) (q (w 0x3c442e409d8aa6 0x5ce043882e81cf 0x21e213bc2811671 0x1a5a151c8771356) (w 0x2ada18dc67d0986 0x3c443143578d8e 0xa2c2b243c390de 0x11be09b800e87eb))) (q (q (w 0x159628484af0ef1 0x18c644e8d4d11a5 0x362207cc0f91b39 0x2c1424647498b82) (w 0x13b426e811d14a2 0x3c442e844709bb 0x9e43a984668f07 0x1af430e89d50512)) (q (w 0xde422386cb0d7e 0x215c19c8bed0f06 0x216c08e833b045a 0x216473984908f07) (w 0x1d3c3c580df019e 0x214c25c837b03b6 0x120c230885b0f06 0x524078885d088e)))) (q (q (q (w 0xce419d822d10ae 0x2f1c6f94783823a 0x1e0c337800706fe 0x88c12a822d10ae) (w 0x1d621bfc11d0676 0x37fc06f80cf0afe 0x47419d8007039a 0x148c01d41cd86fe)) (q (w 0x111c08e8a51091a 0x15fc0c2475990a6 0x1d6440e844714a2 0x47419c833b06fe) (w 0x1d662cf8e4c8aff 0x73442d857f030a 0x820e6c37f103a 0xbf4025885b0eb2))) (q (q (w 0x1d4c77b4021839a 0x5520e6c7b51166 0xcf21bfc05b01be 0x1a2c1f1457f845a) (w 0x794624838b1d8a 0x201c50f8ae68eb3 0x5ac0238f068f07 0x1d2c25581e9161e)) (q (w 0x143c6c5474b8266 0xf4c6cb8dc49127 0x3b542bb494d8cc6 0x25764d48d5e929f) (w 0x379202fc1db00bd 0x27942a4496b83c2 0x15141f785489323 0x17602e8264937f))))))) (q (q (q (q (q (w 0x275e0bc84fd09a5 0x234a2c8c3130b21 0x16224f6c16719ee 0x1a2c35e43b98772) (w 0xe601b8038940f 0x282e22a84f911d5 0xc2c08180f312f1 0xcd60f3833492f3)) (q (w 0x12ac096845b0935 0x297e28a8a609443 0x1e1e2ea87870651 0x26d60a989b502b1) (w 0x14841e88bb51069 0x180241acf8f0a46 0x1eea1fec2a707fa 0xb9c39842b5856a))) (q (q (w 0x1cf639e8b988e63 0x2ed23ddc1db17f1 0x3d52531c5d50dbe 0xea42404a6985b2) (w 0x2a7659f8d2294ff 0x1cfa177c2f505dd 0xf5c28c42f58ea6 0x17046574acb87a6)) (q (w 0x2b9e0f0816c95bb 0x3d6257ac4e31ec1 0x2bee3d783d10bc6 0x1b02549c07f1525) (w 0x27544d94b03990a 0x164c36049b3850e 0x1a1436b45938942 0x1e3e07e878e960b)))) (q (q (q (w 0x2c0a2c7c58f0a6d 0x16142c486030446 0xcec64885889607 0x111632e84450cb2) (w 0xe92372c37d0dc9 0xa9c5984b07803a 0x94e0228252854f 0x2a6a560c5091581)) (q (w 0x34c4c24a9b87ae 0x261620d8f6881a7 0x2841f980950879 0x25604480650152) (w 0x17a1f9ce3f10e1 0x45465f4117822e 0x2bce1e28af29623 0x342a58ac01d0e79))) (q (q (w 0x1bda58cc5530b6a 0x11d419646f78946 0x13944354475965a 0x2f341be8bfc90d7) (w 0x1c9c391870501da 0x15a2382c01b040a 0xf9c21b456994aa 0x140455747279ad2)) (q (w 0x2a065408b9494ab 0x1dda557cfb91331 0x2b544174b258862 0x255e182895695ab) (w 0x3c7a1ddc76b0775 0x3c44334b3183ea 0xf9465b4b358002 0x3bc34d8561166f))))) (q (q (q (q (w 0x195407484651c56 0xbf427189c51522 0x1a8635086c09673 0x231419d82b31205) (w 0x46479f42b385fa 0x112c224801907ba 0x293c0a9853702b2 0x139406d8a49115a)) (q (w 0x101429b401983a2 0x22b66a18aa287bb 0x235e46b84eb151d 0x1802481cb351121) (w 0x278c78043fb87f6 0x12c4044601905e 0x10c1a449e39016 0x12c4324a49808a))) (q (q (w 0xa4c1914a4f90e2 0x10b474485e2951f 0x13ac404442d87c2 0x18d44364b3589c6) (w 0x2762db809c8c6b 0x397259ec39d1c19 0x11844724b478aa6 0x9361268d20969f)) (q (w 0x4ac69386b50689 0xc4c2db85531a1e 0x1a2c57e84fe96b3 0x3c5ac84b914e2) (w 0x154c2948087049a 0x159c4c640879626 0x21e2a98087049b 0x116c1b0825f0941)))) (q (w 0x30c57b800f0626 0x16dc2a98d0f010e 0x19ac2498344810f 0x154c68889b3128e) (w 0x34642fc8b130b6e 0x61c0870756 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(3,66527433515093),(8,1031427681043259561),(10,17593863946245),(12,436895896790343705),(15,3689740657049234284569),(16,8301795989340784353305),(22,990910679572848773),(28,47832446869511),(29,3763487110844574400551),(31,1139536064345866327),(36,4169356004064456024086),(37,123703179010133),(40,132506655170695),(43,2271845294706870621702113024163844),(46,3837138962656239230993),(47,9740317738225044078596),(49,62126098341920),(57,756695457309204614),(58,9445813947860111515798),(60,6715317487940734992405),(65,1139547611097374873),(67,9187519006127642673249),(74,594278925196855526843680432263),(75,25388475337674377253666820),(77,277317611410946661768417837072),(78,75264155698213594986782852),(79,55528894382125),(88,16980516896),(90,9445872513898734067886),(91,88859811125191751070040070),(92,8412530502476195242009),(93,10847144930335655264275),(95,16980295765),(96,69823915677937673894011027),(97,75264155698215245864951905),(98,100067639189659),(99,118210050556051),(105,210467337800197687965095346180),(107,144131132739493893),(115,8322211925),(119,68725651185700),(120,16979255381),(122,3209981195944173215769),(124,990910679572783251),(139,653664985577188064356934426630),(141,101553901355201108105232400),(143,824249994830913561),(145,391858251249393671),(146,212951378718396210410770571270),(147,468396903785209861),(166,76473081297118850762317849),(183,10469253145),(184,6678405983748827086872),(185,127008962437172),(187,100617327526020),(189,9224362942036186472595),(190,8080633258976881049740),(191,10268098612),(192,12819243040),(194,92915712581717),(195,16980516916),(196,508960089374457885),(202,4868370109735424541873127736656018),(204,6494042131851214160008),(211,125355600289812),(215,1153060607929049304),(223,7010469897273833840782),(230,3210116305033109962777),(233,6382978816356022435886),(236,3020234784),(239,1318974),(255,87970997715007),(257,3984965149811403816965),(259,1040435979809603719),(260,707145415577936006),(275,14315123785353289572356),(276,10201341985),(279,16778911919),(282,1040435979809628329),(283,76473782494107423305220253),(284,9664077865),(294,9187519004480456024233),(297,1035927981531652233),(300,68725651152941),(301,1564720),(303,1121523314164293729),(305,3837138962656239214599),(315,138551150108828),(316,222105577119788),(318,3959873568),(319,6752215479142120038541),(328,27203967239144241109311494),(330,55315034711900376468365320),(334,567044850418962585529831628948),(335,125355601207437),(337,69521647351997886754103337),(339,130302598029444),(344,8560320698774942154901),(345,255033179546553311831286497284),(346,1652882090032988199),(347,499934197147156524),(348,824256590491361300),(350,12819341489),(351,9335083925129450070164),(352,8117526774614708363417),(356,118761685573767),(358,85771571437601),(362,8302025743848468381841),(366,139103052759068),(367,3020161041),(375,132503634845841),(378,25691813696313194063241222),(380,222108932562976),(387,117661570228367),(388,85767611654165),(394,1013423728363749521),(397,8389386331),(408,46246947055873975826685961),(409,468400752277250055),(410,84122572824711),(415,968382783818195111),(422,238708374114566149),(424,8254824484),(425,1842001386330562566),(427,16980386012),(428,16980295892),(430,1139528367697362984),(431,85769490604057),(433,508963385493471268),(435,71335183677961896652873934),(436,131951059804252),(441,9445818456959310078097),(442,623988277361513036796581281932),(447,382828509992763397),(448,136903963369685),(451,136904768757975),(456,9445818456959310487712),(459,62126567923729),(464,1031441424804364421),(472,76473819383094722090934476),(476,3837386691975114440711),(477,1824005133320118278),(480,118211594543239),(481,1139536064413335652),(485,468430990323638319),(486,7859114702455671259283),(487,37782363340203724858834988),(488,224306412503116),(494,436901396831920160),(497,1153054010389397694),(499,14698586269),(505,9335137986467725099094),(506,3984965149814423953453),(508,1121523316177870989),(509,1135037413527888044),(510,138554371768461),(511,4888627757517009094939016997478540),(515,4169369527510876217376),(518,6752292051881597051030),(520,139104932520117),(523,7637744768020833730696),(526,968387732090126486),(530,855784546461073543),(532,72544109497576526230200526),(534,33853944789822183766851600),(539,123709689569425),(544,131956429430928),(545,123709488275654),(546,7932568382686773043238),(552,25389360799404313821626372),(555,990910679572979859),(558,4612122885185375207436),(567,968358042658816132),(568,1139529467276009619),(570,70126147123832480853303460),(572,8302025743299115630788),(575,1130530513351966886),(578,139104932782233),(579,77380144821925919732187270),(580,50583239565332),(581,468430991934496847),(584,17531453724441157293981700),(605,15905824890),(608,12818718761),(611,13429734148748914237484),(612,52232909922324),(613,4612194985665198686249),(615,8449626711987857039533),(616,562997787881807901),(622,2535553768335208442929491600416774),(623,3689731649850717667334),(628,982941922646356913473246666773),(631,1139542662556950734),(633,29017651170518961356374044),(634,4058752127206894788649),(635,1769949291864244268),(637,7342659925882862485639),(641,139096341798996),(645,1139547610493493461),(648,119860794851527),(651,9445872489157440684189),(653,9445872508949925126301),(654,1135030266232430748),(658,1013428675696337044),(659,1576312102623821902),(661,1044962122311327951),(663,463918594066161671),(677,1783494178089844768),(680,139102583955577),(684,8892375605650314879142),(686,8560329705974331129990),(689,139104060407996),(690,136904298897565),(692,1906761929699564254969570930106372),(693,9335174023513430991036),(694,1044961021927006341),(695,131951059345440),(696,15053106167432971141196),(697,860288146155643045),(703,463904850170945558),(705,140749032390806),(709,27808430148951556166459412),(711,4612122918174818156576),(712,104465886814355),(713,75566387090065758589608086),(717,36573806527539157284364295),(742,1013428127954018461),(747,30239724142614),(748,9224227782913631780912),(752,136905372737705),(754,1031427680908771462),(755,37480722248663321169739820),(756,1139528367697477686),(760,9445872500154570547360),(762,9334975842585475784852),(766,1121523316177797284),(768,954862087518232597),(773,1153058959735447742),(777,131956831363177),(780,2751668241),(783,1040455772629491847),(788,76171182117838041390588037),(792,1031428780554887321),(794,1139533865389334624),(796,17181843631),(798,139104396026013),(799,68916667739741308687400985),(800,563003286044188704),(801,118780577708301172588511270),(804,741811660269308698688463959258190406808513365063812562948),(807,9445818460806795747517),(815,463926289976598566),(828,1121528813736173784),(832,463924093772226582),(833,65289853238766846809251877),(835,906208682895480807262507352134),(836,139104396026044),(840,5111761501465224958596606862622853),(844,1787975784867209222),(846,824242854582960260),(847,824241199409176596),(848,1071983718196297894),(850,591805464999363113123472277638),(855,69218862224589580804358277),(856,1157556511042060466),(857,1949883),(873,50583239294995),(876,126457864577158),(877,53327991848968),(878,216055242866692),(879,68726725288027),(880,9445746390013047685153),(881,1013427027301343385),(882,1751934893556162604),(883,222652312633348),(884,17181941814),(885,224851335888900),(886,26297235908875983368978457),(888,9445746394416732020896),(889,3252489),(890,3350793),(891,9445746396066402181280),(892,16980279383),(893,3318029),(895,9298285049411402465470),(896,3252501),(897,1139510222534189209),(898,16617114724937517060081701812950990869),(899,3350805),(900,126459139006569),(901,88520954478620),(902,68725181227028),(903,468412297619251205),(904,9335174029560946065580),(905,6715299436706505596949),(906,972865490711117956),(907,31133160660864922755940356),(908,37783101313563761207640132),(909,131956697178204),(910,1080989263283888213),(911,436871705521209361),(912,3219749),(913,3252517),(914,9224453027221464154265),(915,1013428127953821841),(916,3350821),(917,118209782366374),(919,3252519),(920,7583539217),(921,7583506449),(922,968374536742609041),(923,216057927548972),(924,815247201072816281),(925,217707194990636),(926,3320792278522472734724),(927,222105241501740),(928,224854020571180),(929,75869282735855107216965847),(931,436871705521192977),(932,1121528813736173783),(933,123709488218265),(934,66498779238544706290983045),(935,563003285440184340),(936,68726725288021),(937,1824004580007124998),(938,68007870329103000978653317),(940,1153054010858987677),(941,3252549),(942,56825896815999337094086801),(943,3318085),(945,10773389486384832880644),(947,3252551),(948,140749233717398),(949,3318087),(950,2751701009),(951,222657145061452),(952,563009334029361188),(953,972894630654484501),(954,563012082606710829),(955,123709890871453),(956,1121520017039098013),(957,16711950549),(958,563000534513197081),(959,3318097),(960,77380587534781986460991645),(961,702645113142812754),(962,1013423726082072711),(963,54710461045053682667544677),(964,508966138500735024),(965,136905372786904),(966,563009334029361220),(967,65287897924442826694860933),(968,9335174029560744943764),(969,136904768757976),(970,3318111),(971,959370086871089305),(972,623994323909329235074583462020),(973,932349587208978577),(974,3320765255823787368480),(975,127005875388551),(976,17181843628),(977,468430992873742368),(979,140754200338601),(981,8301994186211859808392),(982,139103724904655),(985,1121528258879160416),(986,391835709717291015),(987,69218973125751846554730621),(989,563003285440167961),(990,3320765255823787425836),(991,468429891147571241),(992,125352446599209),(993,1955562061586669551620),(994,1955562061588078952454),(995,8412530547011919970441),(996,8560329705973257527465),(998,8597155632980245651604),(999,70427898945374173921714324),(1000,139103321833629),(1013,563005484932964393),(1024,824253300346110097),(1025,6509895697),(1036,508963937866588197),(1037,31435797930627401569869830),(1039,7969880749585170899077),(1040,9297969744653746610197),(1041,70126146709430938404036629),(1042,85768417222709),(1043,1080967826297438376),(1045,1008892084880678937),(1046,4612172453921019043890),(1048,633901773859764859622353707156),(1049,77682671474287549171409092),(1050,15053106176229332672544),(1051,9187564042126802657476),(1052,68727060865075),(1053,68726724927508),(1054,623994324093756118122775158932),(1060,1076479072627450006),(1071,68727664943205),(1077,9298113844446847803421),(1090,1117018059497611305),(1097,1153060607929024669),(1098,8855473083358559150134),(1099,84122774151305),(1100,84122438606985),(1101,99517413433477),(1102,104465887043734),(1103,846776247090651269),(1104,117655865196629),(1105,563009333223923780),(1106,46732801359897),(1107,46732935602201),(1108,3837386676579804168214),(1109,382835107532316694),(1110,65289927318511757412171910),(1111,7674638256168252833927),(1112,1071984270166614182),(1113,391843406298685460),(1114,70126220951332925597876375),(1115,17181819091),(1116,8855256872091122049049),(1117,51682885394454),(1118,117108525670534),(1119,8117526762517664342163),(1120,1130524467246309524),(1121,77380144799408472895103136),(1122,34088551882774),(1123,7315234848),(1124,6235508460303348850773),(1125,118761685926041),(1126,9224453027221933916310),(1127,99516071190662),(1128,68727060791341),(1129,10268893316),(1130,707149264271319181),(1131,563003283292266521),(1132,9187564039927376838863),(1133,382835107867820037),(1134,591805464999363113123472277637),(1135,495453140528439366),(1136,136903761535060),(1137,119307280253012),(1138,119305065365528),(1139,119307280253024),(1140,119305065463832),(1141,8302025742199402438809),(1142,8892186424225972928657),(1143,427891448395448396),(1144,132506655138011),(1145,1035927981732978822),(1146,1564844),(1147,139104932921560),(1148,123616465476733266517180420),(1149,119307280056406),(1150,12282282134),(1151,12282380438),(1152,140754468831420),(1153,1080932088410931287),(1154,8080646798916378140820),(1155,140753663090860),(1156,9187437903399185727636),(1157,1121523316177084485),(1158,7674732831760427630725),(1159,3172948079714691497988),(1160,7969961801733610045575),(1161,247727118711201797),(1162,59243416400319521383055493),(1163,9482671416006134800534),(1164,30240126771225),(1165,117108257234996),(1166,8302007727797335957652),(1167,3959857172),(1168,3320765255823988736044),(1169,1126032410477519020),(1170,103366241001619),(1171,117110606307475),(1172,8892375605650248040624),(1173,990910129817165977),(1174,62128917282833),(1175,563003285440143392),(1176,9445872513898734067869),(1177,20605305822063862181305002000046735396),(1178,12818186272),(1179,121510330744989),(1180,9261337509272361509036),(1181,9445872508949925167261),(1182,136903761535062),(1183,8855464059666629992472),(1184,8781695141206178586793),(1185,508960090381033489),(1186,8449622214436684669076),(1187,12819292332),(1188,563012082741321796),(1189,16980582632),(1190,1130529964804464845),(1191,70126147137343280272146580),(1192,1121523315238051993),(1193,127008090284164),(1194,139103053660317),(1195,2029371555881054167044),(1196,1153045214162190489),(1197,9445872513899069612189),(1198,9335178530960543432861),(1199,8043753310768959438996),(1200,100615582834820),(1201,127007486173270),(1202,3691421716),(1203,68727664812061),(1204,55528894308372),(1205,986392782536122518),(1206,117107988676660),(1207,117108257235078),(1208,62126568054816),(1209,1085487370991157393),(1210,707149264137011332),(1211,86321931657350),(1212,896316943308628117),(1213,121502545084448),(1214,1121514519010648196),(1215,1035948325315731662),(1216,17181941998),(1217,468400752277233669),(1218,15436669071),(1219,76171182117838041390874820),(1220,118211594469559),(1221,139100905971886),(1223,563003286044147789),(1224,9445746394417134690464),(1225,1085494519158980814),(1226,623994323909329235074650570885),(1227,100615448477828),(1228,3691421732),(1229,1153052360987828422),(1230,4612194984565888819236),(1231,100617461989524),(1232,139102919516317),(1233,99517816225964),(1234,4058752127206357917734),(1235,34088551882790),(1236,139100905914525),(1237,463926291520200745),(1238,8855247886883912065045),(1239,100617461874836),(1240,99516339626118),(1241,1017928976788996268),(1242,15089828488004130512916),(1243,102815075901590),(1244,7674638254518985392264),(1245,68916446482411162749247630),(1246,3837386691973973352455),(1247,1153045214162165920),(1248,77380587498748243787415740),(1249,53332622934041),(1250,68727664812117),(1251,633898146676441616215547707565),(1252,137997098688597),(1253,9445818464106941382829),(1254,8412562074958963245224),(1255,6510067737),(1256,12818587673),(1257,9298244508218461790415),(1258,16845750444),(1259,1126023616599310493),(1260,15089860038491833032708),(1261,68727664943149),(1262,92366560829465),(1263,1450016),(1264,1040432131183337622),(1265,8301998720048258031644),(1266,1153040266292764879),(1267,1121527164670107874),(1268,130300517498972),(1269,218254266122244),(1270,7969808679346279448721),(1271,53327991832584),(1272,29140078297108),(1273,131956697178221),(1274,1076464776828543126),(1275,136903627808966),(1276,4095636594410358423596),(1277,3837386691972967055367),(1278,563017029335531597),(1279,127005875298344),(1280,7969961774242530648147),(1281,103366375415972),(1282,4612176966318283071541),(1283,17181663422),(1284,1044931881580167208),(1285,1013430326977274009),(1286,16980517071),(1287,1031424932129906845),(1288,7674566194725924208775),(1289,30225285519868054475153412),(1290,563000536660877337),(1291,100061262815257),(1292,563003285439946777),(1293,563009333559468052),(1294,68726725247027),(1295,85772108210197),(1296,123709487784083),(1297,217709342736460),(1298,103915996954781),(1299,8560320698774472663204),(1300,824256598410395680),(1301,8389361747),(1302,68725651447876),(1303,1040450275608510599),(1304,103366375415941),(1305,99517749108884),(1306,1475820599486753849348),(1307,79172421296209),(1308,118209782268051),(1309,1008875041712414745),(1310,6509953049),(1311,62128916865049),(1312,83570467807273),(1313,454910295165706265),(1314,139104932995304),(1315,139104932864084),(1316,104465886683271),(1317,2324537475457372700676),(1318,9187523506980572004504),(1319,8486515701484524347494),(1320,391858252256043033),(1321,16779165879),(1322,8080633274370245238932),(1323,15973703870),(1324,7583637536),(1325,68725651447828),(1326,68725986992148),(1327,9335020892328060952733),(1328,8117535783463230546077),(1329,15053106176229601189969),(1330,7969952822022145908869),(1331,702640708921819161),(1332,508960088367947801),(1333,136903762026582),(1334,136903760986196),(1335,30240126844950),(1336,1126024165952250003),(1337,972894631594008597),(1338,1139532216055480524),(1339,14429905074),(1340,139103053717710),(1341,118761685950614),(1342,62870636653085369849487502),(1343,8117540287063461625989),(1344,8412688192238989131908),(1345,8560320698775009263749),(1346,16106463264),(1347,391851654179504153),(1348,1040450275608535175),(1349,108312969494662),(1350,15905824860),(1351,59926940852244),(1352,68725651185684),(1353,72845455256526777952116878),(1354,8449599696438547349637),(1355,66498890031568349148127273),(1356,117110270566547),(1357,140753596367067),(1358,8818579599613347905704),(1359,139104395993309),(1360,136904768675993),(1361,972895731307806868),(1362,51683154124822),(1363,62870046267194771252543621),(1364,136904768659609),(1365,126451958227045),(1366,1153060609539842261),(1367,34088551882793),(1368,1031444175731146949),(1369,139104395894989),(1370,68725987065885),(1371,17181941980),(1372,3221463065),(1373,113260906021007),(1374,9664471073),(1375,539799287967766951874325045390),(1376,8302007727800758542481),(1377,136904768168020),(1378,140754468774069),(1379,67626274054214),(1380,16980517084),(1381,1135030266232471759),(1382,1085491219885859022),(1383,68727664713757),(1384,16845348956),(1385,81917106159640),(1386,137999179481140),(1387,9445818464106941358256),(1388,136904768676053),(1389,563012079385419817),(1390,136905372770520),(1391,46732935602205),(1392,562997787881611289),(1393,140754200305879),(1394,7674638264415596716168),(1395,972863841443676296),(1396,140754200305877),(1397,136905372786913),(1398,1044962122512515238),(1399,1121523316177813670),(1400,66497856833787026402869393),(1401,69823804979442337566736519),(1402,563003285574426692),(1403,118209782145156),(1404,79167588868105),(1405,1010196855121254340687550840876),(1406,136904701681871),(1407,109413689344135),(1408,5192920848324748566822155634442396),(1409,57430728615622989117669446),(1410,1157563109588467936),(1411,1459221259950268437),(1412,7969808689242353901701),(1413,9445818456959042052256),(1414,9445746396066468855965),(1415,972865490711134341),(1416,2089231806845254059076751081005060),(1417,136904701681880),(1418,3320792278522472734741),(1419,1121528813870391512),(1420,1085494519158710445),(1421,3800421122591875735577),(1422,1040435979809603759),(1423,123709488275606),(1424,9445854485755523760281),(1425,126451958226985),(1426,1013431426220269713),(1427,1044962122310688903),(1428,7969952822025031950489),(1429,140753462124734),(1430,124807187701924),(1431,124806717800596),(1432,90719708962869),(1433,1080989263015518249),(1434,954848891298914397),(1435,4132561619850535206916),(1436,4612190474917672050741),(1437,68726725189661),(1438,108310284738645),(1439,131403921899695),(1440,224857711657009),(1441,100617462079638),(1442,16778772591),(1443,136905372786917),(1444,100617462055062),(1445,544992186539229222),(1446,1080961229026295973),(1447,119311306784792),(1448,122406949154115208255578133),(1449,954848893111279751),(1450,104465887043719),(1451,9335065929974743187604),(1453,132506655170758),(1455,972878135564640404),(1456,140753663148204),(1457,140753461952716),(1458,3689754181594427990020),(1459,37783101318059662709923844),(1460,131949516365865),(1461,12282380441),(1462,12282405017),(1464,140753663484076),(1465,1130533264211607716),(1466,17181294764),(1467,100617260728470),(1468,423386199232012295),(1470,1764713253186938012756388855562244),(1472,8855464076159304409142),(1473,125352446664809),(1474,136903762026592),(1475,66498890031610683836121220),(1476,42540427933789595742189732397735125202),(1477,1139541013222342862),(1478,125351909728297),(1479,55528894382121),(1481,563012082606710825),(1482,8412688192243149996164),(1483,103366241173637),(1485,119860458823823),(1486,8264952076524132671509),(1488,508960090381459488),(1489,136905372655829),(1491,17181941950),(1494,77380587534779238151790760),(1496,1787959290313760772),(1497,4058752127208773836841),(1498,1837530776884428881),(1500,238713322386694149),(1501,495452590638030889),(1502,1139537711398584407),(1503,283758665985802284),(1504,99517480665245),(1505,118209647976595),(1506,981896878684758151),(1507,132506655170726),(1508,15089819488501457166344),(1512,53332421550148),(1514,810733705034899477),(1515,968378384227901575),(1516,508960089911697440),(1517,25389360799403214108672004),(1518,25388475337673277540712452),(1519,1153060607123431581),(1521,3837386691973973729321),(1523,1153060609606656188),(1524,8117540287063797440645),(1525,1823973793681547270),(1526,391843407506776071),(1527,121501739794452),(1528,1067415241476603984),(1529,53199119357155448965939336),(1530,8412724196295184293984),(1531,16779108527),(1533,4058752127205888040982),(1535,68727060865116),(1536,563012082607071317),(1537,8389361723),(1539,623989487689483388551901184148),(1543,16980517047),(1545,16980516918),(1552,16980517102),(1554,8892262985418631422092),(1557,68725181653069),(1558,16980517054),(1559,33853944789827131569438764),(1561,68726255484973),(1566,140753663287468),(1567,486445391383175204),(1568,8412471985919958523928),(1569,9664602209),(1570,3837386691975785865248),(1571,16712081640),(1572,17181917367),(1574,105007051849766),(1576,486445941273698372),(1578,1564704),(1582,990910129817288852),(1584,468430989786751023),(1586,222105241526313),(1589,46732801245209),(1590,15973769406),(1591,8892267488468502978696),(1592,139104395649205),(1593,118211795796118),(1595,51682885427219),(1596,463926292258414633),(1597,16712081639),(1598,118478862856832460708495401),(1599,9335043388883103547537),(1601,1153052362061701318),(1602,1130507972356915350),(1603,16980582590),(1604,131947905228825),(1605,4612194982366664065072),(1606,563003284902903825),(1607,138000857333908),(1611,1153058959668330702),(1612,1153060608935772366),(1613,139104932700348),(1614,1040450275608019076),(1615,66498484090639526938181777),(1617,140754267521199),(1618,140754267545775),(1619,9335174022960856342696),(1620,127005875388591),(1621,959366238379032733),(1622,6493974569610130817159),(1626,62128916865053),(1628,68726255427661),(1629,56628540227631),(1634,7674638256168252850309),(1635,1139543209560957085),(1636,702617072911687721),(1637,131407076188294),(1638,131407277514886),(1639,1013431426489106636),(1640,123709890928846),(1641,140754200223897),(1642,33853944789819433645621292),(1643,855784545252941959),(1644,53332622876701),(1645,100616454529047),(1647,139104932864215),(1648,16711950552),(1649,30240126902313),(1651,139104932864153),(1655,86322065752196),(1656,16711950489),(1657,972895731106373785),(1659,7969808679346279424133),(1660,689131017068421252),(1661,824242854582952073),(1662,118757524643975),(1663,972865490711117959),(1665,92368641335345),(1667,8412530547011919970436),(1668,62870636653085369849487496),(1669,8892375604550803300525),(1670,140754200436967),(1673,34156250045217882449068076),(1674,16712081637),(1675,5903665252851260727429),(1676,1121526065091354820),(1677,71334740861516989099909265),(1678,100615448576132),(1679,12282159236),(1681,8486358058452854882472),(1682,1121527164602982497),(1683,140754200355045),(1684,8265136760400524206236),(1685,29140413947945),(1687,131956831232041),(1688,1031423832416821381),(1689,9335092936727086932146),(1690,6715317451105015078933),(1692,563003285842878496),(1693,68725651120160),(1694,1126026915805282482),(1695,990910679573217413),(1696,118211795673241),(1699,53327991848980),(1701,140753663148207),(1702,1031424932129742981),(1703,132506252443793),(1704,1139534415213011077),(1705,140754267545831),(1706,14430150809),(1707,1013430876934242385),(1708,140753663287486),(1710,127008694263961),(1711,9335178530960543547549),(1712,139104395993295),(1713,3837314625581896466439),(1715,1085491219684073617),(1716,1013428127954239645),(1717,4464575966839121977352),(1719,309515236103133249538357248004),(1721,972894631594926228),(1722,1040450275608510671),(1724,1153045214162190481),(1725,118761685926023),(1726,1080994217999245484),(1727,972895730904801415),(1728,118761685901447),(1729,136903627808903),(1730,127008023134343),(1731,1121528813937500376),(1735,139100368904339),(1736,69218973125751843936706610),(1739,138003206561927),(1740,14942101406429315383300),(1741,4160987161),(1743,77380144857966262831538351),(1744,138554573168781),(1745,139104932864213),(1746,15944596504596),(1748,140751515803838),(1749,1135039063399170237),(1751,136904701575337),(1752,508967238012370985),(1753,72845344589573134576918664),(1754,1139543212245295261),(1756,9999671349),(1758,3800421130838347161625),(1759,6509953053),(1760,6510067741),(1761,7969961801733610045576),(1762,8486475169637500305542),(1764,11275214910),(1765,120411020517526),(1768,7584096273),(1770,139104396026076),(1772,16980582616),(1773,140754200207513),(1774,126457663250599),(1775,77380144857964063808282807),(1777,7674566190327542120583),(1778,986392782737481878),(1780,215418190967795064966951804934),(1781,85772108308513),(1783,139104932765792),(1786,1085467027878158481),(1787,12282282137),(1788,255032272667680624427061526532),(1789,463901001746030614),(1792,1837528577726980174),(1793,1153058409375604949),(1794,1035953266741813289),(1797,29139004497928),(1798,68725986992196),(1799,1085487370991141009),(1805,614085967227608350223638904980),(1807,1013428126947401881),(1811,68725651120165),(1812,131957436235919),(1813,563000534513369133),(1814,391858251249369095),(1816,689133216091668501),(1820,116010624778388),(1822,17181941823),(1823,139104396042430),(1826,138003139313814),(1828,138003206561942),(1829,16711950551),(1830,16712007905),(1831,563003285574426644),(1838,136905372786914),(1841,1130524467044843668),(1849,7583670304),(1851,454893802491289620),(1853,83572547723273),(1857,16980492513),(1861,1153060606586691772),(1862,47833453633555),(1864,139103724904623),(1867,391843405828882440),(1868,139103389237426),(1870,1139534415615705294),(1871,139103322218702),(1877,432397797070323788),(1879,47832447107091),(1880,1648378493358686247),(1882,30226281806164425760096260),(1883,14315123789751604518916),(1884,131956697145449),(1887,131947905556497),(1890,9445818456958303469725),(1894,3020103697),(1896,46733204037657),(1897,16980385975),(1898,1022438075987951764),(1901,136904567357609),(1902,30829305680793252013326340),(1907,8781695141205171814550),(1914,17531416839961858464342022),(1915,222105040134176),(1916,4058752127205888016406),(1917,118761685704851),(1918,454892702778335252),(1919,1044931881915957381),(1924,30225101070441715888963590),(1927,15717068780757343856017412),(1928,1783478785128718412),(1929,68725181423645),(1931,137454926880940),(1932,8117526774614708363397),(1933,391847256133115929),(1937,1071984270166999175),(1939,968374537145335961),(1940,972865490711109768),(1941,463904850171043881),(1943,7969952794534355206277),(1944,116561924366485),(1945,391843405828792327),(1947,8043676736929299374215),(1948,8043636202332354715783),(1949,7969961814378463568008),(1953,972895729294295190),(1958,968361891083747464),(1959,31131795439656287464644612),(1960,3837161484502867968005),(1962,53330475089945),(1963,161082346160172),(1964,68726725238869),(1970,1040450275608101017),(1973,17114986961677228093904426061900455940),(1974,2089231806845364757556692634509333),(1976,3959857188),(1978,122408203811973330150506500),(1979,68725584339012),(1980,468429889603969032),(1981,382819713698390024),(1983,3837377684775725506565),(1985,46733808017433),(1987,508966138500743209),(1988,7583809577),(1992,1842020078028251140),(1993,8389492795),(1996,13429788191944442781740),(1997,7583809581),(1998,508967238012370989),(2002,30829748429675369062522886),(2003,1008859096713429016),(2005,123709488275639),(2009,554003234286264358),(2010,240189082819664412155060797484),(2014,468430991934283783),(2015,468430992672546863),(2016,55529028624425),(2017,53332018634781),(2021,391835709247488007),(2024,6612323053149434420283905973493782),(2026,508963938873499696),(2032,16980385982),(2034,52232909922372),(2036,9445201396730083860521),(2039,8389353557),(2041,441403896880578610),(2042,132506655137975),(2050,140754468790447),(2053,100617462005910),(2054,1080987617908981872),(2055,76471273520681237493497884),(2059,98530332310453589293457414),(2065,1085491220019650705),(2075,29140078370836),(2079,7305658333200229924999),(2086,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753221 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8546818a3d0fdd 0x26cc22f84b30bfa 0x9241d58d190bf2 0x241e983c70b32) (w 0x30c1ea85530b6e 0xd8658980870016 0xd8441488030fc1 0x2d1c1d585fd042a)) (q (w 0x6d41a24361810e 0x19ac1b080ab014a 0x9244d98947169a 0x9406183c70b32) (w 0x34642fe85f9042a 0xf4c1fc83ab0852 0x2d1c29485b70aa6 0x10f2061c0870012))) (q (q (w 0x1d4442741b5882a 0x15d42e9885d06c3 0x30c4c389951516 0x2c5a385b70aa6) (w 0x252a005c0870012 0x2e41f800b0b6e 0x214a043cbbd10a1 0x12a40d740c38952)) (q (w 0xeac1ec41af8da2 0x16dc7268852878f 0x7941ba400b8016 0x1f2424a824c87f3) (w 0x1ad41a1824d8cd2 0x19cc33b8243122e 0x9341a444938b7e 0x16fc33b82430686)))) (q (q (q (w 0x265a126c2d104b6 0x16fc121824d1dfe 0x124c4a08ee7009e 0x3a121c5bf0486) (w 0x20fa126c74d117e 0xefc4cd42438486 0x33ec0b6425b8c36 0x2e4c40e44939212)) (q (w 0x13fe121881c892b 0x21522b3ccf10fdd 0x1d36121800b092a 0x2c723cfc79f1361) (w 0xc2c1938a250982 0x20bc185881d0f3e 0x1d36121883f0e9a 0x27cc4278b3b100d))) (q (q (w 0x1d34005877b0f3f 0x1f265c988548e9b 0x20bc4b480e1109d 0x21bc25488929053) (w 0x2ef43688829101e 0x2c3f7881d19ce 0x1d3442e8ce70486 0x2024078880a9053)) (q (w 0x20a466f87811013 0x217436882430016 0x39ec14a47818e9a 0x44403980bd0156) (w 0xa5c29d853916a6 0x2eb419389cd053e 0xc2c0c18a031462 0x1b44339859f0cea))))) (q (q (q (q (w 0x34cc6738cdf06ba 0x18040d340738616 0x25a2088c82f0306 0x1fa43fb884f17aa) (w 0x1cc41781830222 0x339c121800b0f02 0x368c3a6885d107e 0x1faa039c74d10ba)) (q (w 0x2162088ca9709aa 0x1f2442e407380e6 0x3d0c12f849e834f 0x1fbc41f8139095a) (w 0xa5653d884e84bf 0x20ba14fc0b9105d 0x21541aec0b91486 0x2c12f8483052a))) (q (q (w 0x120c1ae429589fe 0x215427f800b04be 0xa54252884f0016 0x213a12fc83f028a) (w 0x21440d380f1007e 0x12cc0f68492834f 0x97c0d342958202 0x2074005824310b2)) (q (w 0x36fc40741a78486 0x30041728327144a 0x393c064830b1952 0x13ac34d435d90ba) (w 0x13fe2ea8493900e 0x213c655853990aa 0x329c1ae830b1952 0x2144653885d103a)))) (q (q (q (w 0x2c12f81a7105e 0x2e42c883f0486 0x214a0d3c5d51339 0x2caa005c00b00e6) (w 0x6b2039ce5d0c22 0x21c42e4243944a 0x97e686800a810f 0xa7a1aec9371a7d)) (q (w 0x1b2412f453b9432 0x286442e400b8016 0x132e17284ca84bf 0x2172300cc2b1241) (w 0xcaa3a6c0f11c9e 0x33e23c0c30f01f6 0x2a923c7c1650f1e 0xefc4fb47c98a42))) (q (q (w 0x1c662ea87188fd3 0x17f41d38dab08e9 0x2e52414c5530aea 0x24dc53f489386ba) (w 0x6cc0d548bf87b2 0x2162898085035a 0xf620d5c09117e5 0xdf453441b387ce)) (q (w 0x24260ed88350e82 0x39cc48bcc7b10b1 0x9f4484494183b6 0x21644a0800b03b6) (w 0x16fc4a5885d18f6 0x154c314809c9213 0x35cc667409d8b7e 0x48400d86e68c53)))))) (q (q (q (q (q (w 0xc7418f809f04f2 0xbf44d3833b1d5e 0x16fc56187ee9283 0x19bc4748dae92d3) (w 0x28b44118854931b 0x1a6c2ea84e31522 0x25a42df891709c6 0x31ec04e871a932b)) (q (w 0x25a4271868f08c2 0x26564c68995105e 0x36ba092c03d0249 0x265442e80f1127a) (w 0x12e46d7499592d2 0x26344b484610a52 0x2a843f74969932a 0xce40928336931b))) (q (q (w 0x25443f7412585fa 0x242c34d495192d2 0x255c19e490b945a 0x1bc459049578672) (w 0x186c35f46f1896a 0x7a437883d892d3 0xde43658a0712d2 0x3cdc79c8aee8de3)) (q (w 0x1fbc3788852932b 0x11be2378c9c8de3 0x214c25a8b170f65 0x25443788dc90fde) (w 0x1ece456882e8de3 0x11be237812d1939 0x2892456c4551209 0x1a0c0d34905845e)))) (q (q (q (w 0x224a341c5d50f1a 0x19a433589e70c36 0x266e0f38a109127 0x2aa41d788330f31) (w 0x16dc2a9868f1a4e 0x1ac23ccc6f11a4a 0x117c419c61d1346 0x254410f8d271552)) (q (w 0x1bc469285b70aa6 0x1adc4ca421f87aa 0xc5c1b3845f1a7a 0x87c14185f90432) (w 0x16dc2a9800b065e 0xf4c00686f11a4a 0x289c2fe400d87aa 0xcbc3528799001a))) (q (q (w 0x154c3f789510016 0x23743788d250b6e 0xcbc2a985b71a4a 0x215437889510016) (w 0x2abc5f68a4a801b 0x784403421f85fa 0x72c0f3856e8507 0x1f5c0ee8a58862f)) (q (w 0x3c5328cf710ce 0x33fc3e381290cd6 0x20bc18b816d02ce 0x2e4c42c43178aae) (w 0x1bc44a8831706cf 0x27b218bc00d0fde 0x20bc1b483d583ce 0x1bc418b84e306ce))))) (q (q (q (q (w 0x1bc218bc00d0fde 0x1fbc470800d1802 0x254440e831710b2 0x3fc59a869a862f) (w 0x20745c9882f020e 0x254418b88590baa 0x3600687ef0de2 0x32083c4e3109d)) (q (w 0x12b44a9400d98f6 0x12b47b24317801a 0xd9e0e5800d0fde 0x79c3608d031269) (w 0x254433b8b0f0b1a 0x12b424f88cb0cc6 0x216418b800d0266 0x263218bc7ef06ce))) (q (q (w 0x3600683170b76 0x1b0c55b431790ba 0xc5e6ec831686cf 0x12cc42e86f9127a) (w 0x2172006c00d062e 0x343f743178df2 0x23c1c681c4801b 0x2f04512875c86d3)) (q (w 0x3dc0ba836908bf 0x5e45fb845e81ef 0x1fc5e0445f8d16 0x320d1c3690346) (w 0x1ad40e3456f83b6 0x43c0168e388b1b 0x115c007802d97d2 0x217429c885888af)))) (q (q (q (w 0x14e401f863e8a73 0x16dc2dd8daf001a 0x2e543358d068a73 0x43429c88528d4b) (w 0x246d78a890d4a 0x55a22bc5b708ae 0x115c33b453995f2 0x1f3a22bc82f19c2)) (q (w 0x1ae2236c46d08ee 0x135430d885d15a2 0x13e41ec86cb0a0e 0x18fc43644778a0a) (w 0x13fc01f885c89f3 0x215440e88590172 0x2c4c33b85bb10a6 0x115c23b8daf001a))) (q (q (w 0x124c42e4477905e 0x261c57e8ab08927 0xcaa27fc5530b6e 0x2e5423e8031120a) (w 0x186c4f386610cce 0x24122ddc10d1126 0x1a94018846d191e 0x36bc27f83d90b76)) (q (w 0x43428085130f16 0x8bc65540318a2a 0xc423e86630cd6 0x434280851307b2) (w 0xc6417845708ee 0x214c22bc0b91039 0x36bc2db8483105e 0x76c0e6446d801a))))))) (q (q (q (q (q (q (w 0x214c23ec84f08ef 0x2c23684f9103a 0xc44178daf001a 0x3e4c248446d8b6e) (w 0xdfc7bc82651ef6 0x2c946bc437f823a 0xdfc57c86cb0ef2 0x3c442e879f13e6)) (q (w 0x215442c884f05ca 0x167c005800d0062 0x152227cc46d0b6e 0x13fe0f88b0d086e) (w 0x140621f850d0ef1 0x13fc28087770a81 0x96e3cf86cb04b6 0x6bc3d68e9d156d))) (q (q (w 0x214412d885d0da2 0xc427c85b7035f 0x96e6d7881d08da 0x34429847d10a1) (w 0x36bc018881d0016 0x214a236c25b0f26 0x207400680b9035e 0x22d424f40b99b5e)) (q (w 0x9c4dc8492835f 0x3c2e98da10536 0x86418785750bfa 0x279c24b88330d62) (w 0x17f223ec3c50aa6 0x372c64e821d078e 0x11f429c449395fa 0x76c0d784930226)))) (q (q (q (w 0x1b2c57e88530852 0x3440e80b90aa6 0x19c4005832f1b5e 0x20bc12d80310906) (w 0x1e2c12d88f708da 0x52472684b88063 0x30c2db8031001a 0x30c01840b98062)) (q (w 0x6be0a881cc8187 0x1640d784dd08cd 0x17542d782e506fe 0x52425c41af888e) (w 0x7360618031001a 0x21640d780211039 0x2bac2be800b001a 0x2fc42e402190a2))) (q (q (w 0x73442a8021035f 0x1ca010c0c30172 0x84427407386f2 0x2e630d89808043) (w 0x860188b850041 0x272061cebf0fc1 0x20bc01882131052 0x115c006409d8b7e)) (q (w 0x28720e6c021105e 0x96e19c89570bba 0x3401089dd122d 0xdfe010800d1212) (w 0x29ac01089f306c1 0x1a3c04e803106fe 0x73204ec9170c4a 0x138c1bf809d1216))))) (q (q (q (q (w 0x84018837f14da 0x16fc2db81cc813b 0x27442e80f11296 0x2d464d8a74839b) (w 0xfc8028afd1316 0x20bc0a486850972 0x8448484830a52 0x3401881cd14da)) (q (w 0x8604e885d0d86 0x8417e88a50019 0x229c00540318016 0xc4536403f8042) (w 0x5240108319029a 0x28bc0074031801a 0x214401884531a7e 0x5240108319029a))) (q (q (w 0x14540188471001a 0x24644034031909e 0x340108031013b 0x246401040318016) (w 0xc205ac00d0016 0xc642e800d007e 0x114c6ba8cd10701 0x12943f4835c807f)) (q (w 0x2864006414d88a6 0x254a018c0310042 0x213c2528807029a 0x213a018c0b50062) (w 0x2c01082fd114a 0x214c254803f001a 0x1e4a018c8510062 0x22ca01fc5bf095e)))) (q (q (q (w 0x8401f884f01c2 0xfe018800d0016 0x207401f890910a5 0xfe006803114b2) (w 0x73c4278565100d 0x2c2b78853114e 0xfe01f8021001a 0x34ac4b284e90e75)) (q (w 0x1cc78d40b585fa 0xc401f88590d92 0x2e005800d0042 0xe1c42a88c910a1) (w 0x213c00588570f4e 0x178442c86cb1c06 0x21440c2884e801b 0x167c3658e4b15d2))) (q (q (w 0x1d0c35f400d801a 0x8625486cb0d7a 0x1ae41e984151601 0x1e32018ca9b192e) (w 0x7bc28f403f905a 0xf5c1e985410a92 0x3e628480f880e7 0xfe2ea8839007d)) (q (w 0x53622d813d0935 0x61642587330fa5 0xd8a0e6c1cf14cd 0xdec372435d845a) (w 0x209c3bb81ac86c7 0x2434055808f0122 0x1ec0f1802f004e 0xbbe1778cc4805f)))))) (q (q (q (q (q (w 0x26021bfc00b1535 0x288a214c4990832 0x38b44f58f090bbe 0x195433e80d101c6) (w 0x38ac34b89650d36 0x100c56340e385fa 0x27a2201c0e30d2e 0x115e35c864d0cf6)) (q (w 0x1cfa236cb97105d 0x33442a2447d97d6 0xbd2249c549085e 0x1b62118c2310466) (w 0x1fc53e80a1008e 0x5f41ec42f5930a 0x24dc03d8c5d0752 0x1734417417d83c6))) (q (q (w 0x1376086882e892f 0x1aea274c1e90925 0x20ba27cc6171b3e 0x3fc41744ff8f0e) (w 0x140644e882e81ff 0xf6229cc5db0d35 0x25fa2a4cd59140e 0xc3c417456f87ae)) (q (w 0x16be26c8532861f 0x35622dbc5df0d35 0x28c441745bb8d92 0x43608682428b7f) (w 0x27c2121c38b140d 0xd422e6c1cf01b2 0x231c1cd86950516 0x45400986e686a3)))) (q (q (q (w 0x54c0ac818f0232 0x2efa009c1cf05f2 0x2ae41ca82d9069e 0x73c0c58e730026) (w 0x63e1b5882e8027 0x20ba10bc217105d 0xc94417420b8416 0xca6194882e864b)) (q (w 0x20ba1b5c89b105d 0xcac4174327864e 0xcb6196882e8657 0x20ba2efc89f105d) (w 0x3cc41741098212 0x3ee07d882e81e7 0x20ba081c103105d 0x844417410f821e))) (q (q (w 0xc2e185882e8423 0x20ba186c30d105d 0x84c417436586ca 0x86610c882e8427) (w 0x20ba10ec21d105d 0xdb4417436f86de 0x1786498882e86db 0x20ba2feca03105d)) (q (w 0x2894417463f935e 0x1ad64cf882e8d4b 0x20ba062c3190189 0x2ca441746b796da) (w 0x1b96519882e8db3 0x20ba378c98b105d 0x2d0c41746f99692 0x1d76584882e8e87))))) (q (q (q (q (w 0x20ba3bccb2d105d 0x2f0c4174787965e 0x1e365c3882e8f17 0x20ba3c9c7c7105d) (w 0x2984417479998e2 0x1e9e655882e8f3f 0x20ba3e3c95b105d 0x283c41747cf96aa)) (q (w 0x209e475882e8fd3 0x20ba414cd31105d 0x36d4417482d919e 0x20e6495882e9067) (w 0x20ba449cdf5105d 0x3c64417489b97be 0x227e6a6882e913b 0x20ba452d00f105d))) (q (q (w 0xc645ce48b5a016 0x5c60b8882e918f 0x26b2464cbc1105d 0x249441748cb8632) (w 0x46008882e919f 0x20ba39cc739105d 0x2b1441747038e06 0x23866c7882e91bb)) (q (w 0x20ba11ac235105d 0x1044417456d8ada 0x1e5e3cb882e8823 0x20ba1bac31906e9) (w 0x249c41742c18582 0x208618c882091d7 0x20ba267c4cf105d 0xafc41748f79a16)))) (q (q (q (w 0x24164d8882e857f 0x20ba2f2c5e5105d 0xc6441e43a18742 0x2426505882e907b) (w 0x20ba485cc8f105d 0x38e4417490d94be 0x24964bc882e922f 0x20ba318c631105d)) (q (w 0x1e04417447588ea 0xfe618c83f88f03 0x20ba043c319010d 0xf5441743199632) (w 0x3de07b882e87ab 0x20ba22fc45f105d 0xb441741a38346 0x436086882e805b))) (q (q (w 0x20be434800b10c9 0x2d9a432c4ab0add 0x236c191470f8e1e 0x3f448a48db81d2) (w 0x1b0458286be81fb 0x38e27580e2922b 0x38c29184030a61 0xc3433640e389d6)) (q (w 0xe7c38c44038d1a 0x17547ac83cf1242 0x1a9457888c88cdb 0x249e59f86228e33) (w 0xcaa495c5a1007d 0x15da1b2c30d06ca 0x12c448e49318f0e 0x2f46bd800e923b)))))))) (q (q (q (q (q (q (q (w 0x2c7c2298d5116ae 0xda435240bd8946 0x3d5c3b141a38346 0x14e21b4c5d50bba) (w 0x13f4811453989ce 0x1d8e0828a9489fb 0x2f8a49ac1e51d89 0xfd249ec3370cb6)) (q (w 0x1a2c35c428f851e 0x254609c863e87eb 0x112c19d89fb121d 0x8b449e495b8cba) (w 0x20564f18814927b 0x31fa4bcc1330941 0xfa42f1498192aa 0x262e34b86950bc7))) (q (q (w 0x2664113c363044d 0x38324c6c0e9024a 0x208e2718a911046 0x26561b780ff064d) (w 0x1a6c33f85d51425 0xf324cec6971c56 0x7f42f143cd861e 0x9ee13d8f711f26)) (q (w 0xf622f1c22d1151 0x13c27d445588aa 0x17b410c857a89f7 0x267e546857a9153) (w 0x3c4207ac1d101e9 0x268e4f58535191a 0x26b64da87b506a5 0x7943668ec50a91)))) (q (q (q (w 0x1a9410b832c8a93 0x230e46183d8935f 0xcaa4d8c6cd1ab1 0x26e60c789b3842e) (w 0x3a10cc2190655 0x1ec612499b9336 0x144c64f49cd9126 0xc74149862e93bb)) (q (w 0x10477a49e785c2 0x23d433d85d893d3 0xa244ed85dd05c2 0x1a2c22c89d68bb3) (w 0x27b62558cf293af 0x25fa4fbc0e10249 0x25342884a038952 0x144633184990a82))) (q (q (w 0x253600583d71405 0x1282501c21d001d 0x2312505c45b027e 0x263201ec9a7007a) (w 0x263654882fd1c56 0x3832507c6571c55 0x2816271869b140a 0xd9a508cae101cd)) (q (w 0x1b0c54d8c991a52 0x3a7c55b4a138016 0x1cb41be84f69447 0x1405780b7118a) (w 0x3a2c1d840b785fa 0xec628389c10d56 0x25227bc9610c7d 0x19c007409583ce))))) (q (q (q (q (w 0x5f2283c81d00da 0x29cc34b417d8216 0x46008881c8d57 0x3ecc34c80410b09) (w 0x1a5c548873b0ca6 0x135422b40419806 0x2cd443588168e5b 0x1f5c07887d890d7)) (q (w 0x1f3c4cb85009383 0x28963348326932f 0xc9a109c2131039 0xc3c1944a278cd6) (w 0x28dc0614a2d81e6 0x213c27288068187 0x11c513849c945f 0x39a023c13702d2))) (q (q (w 0x3424464413795ea 0x34a24ecc6f1126 0xc9a069c8d11806 0x3b6c40e43278cca) (w 0x289e2d9800691a3 0x1a518c5ab000d 0x1a440e4a338b4e 0x28de1da83ce80d3)) (q (w 0x2592521cb890d4d 0x3424a46ab8d56 0x1256080891c801b 0xf62139c2731039) (w 0x60456b491d9b66 0x7f43b841818d76 0x45408c8a348ee3 0x1f0a08ac15302b2)))) (q (q (q (w 0xdc1ca85cd055e 0x3640ac81530736 0x36e06d870c8233 0xf404bc01b012d) (w 0x28cc42d403d918a 0x1a920acc85110ae 0x173618583430476 0x1fba525c4bd117d)) (q (w 0xe2c2804a5f8d6e 0x6b648281ac94c3 0xe2c2e685df001d 0x1f8451987d68b9b) (w 0x22743ef87d90fc6 0x1e4c545819b0eaa 0x198c4858327038a 0x1afc52982c50d96))) (q (q (w 0xd0c54e8d231052 0x173400781090a92 0xe2c0a281410276 0x76c53088530616) (w 0x201c0e58a5f03ae 0x132a0cdca5f039e 0xe4c0e2cf93056e 0x175417281a703f2)) (q (w 0x1fdc49f885d0ff6 0x5cc197816f0ffa 0x20740058ed31fea 0x5be0cd838b046a) (w 0x1acc15589af050d 0x3e4c3c4860313f2 0x207417285d50996 0x9242ae41a78bb2)))))) (q (q (q (q (q (w 0x14240868ed50ba2 0x117c03d8437005e 0x12c0d387dd10c6 0x8d400581730afa) (w 0xe2c1038ff5120a 0x2fdc38c45498616 0x217c34d867b09aa 0x152442d45cd8baa)) (q (w 0x398c5fb45498016 0xbc4338509021a 0x12c22f807b086e 0xbe005888f0fc2) (w 0xc2c10389050a92 0x22147fa838b046a 0x20740b9800b005e 0xc2c103890510ba))) (q (q (w 0x3b4c7fa838b046a 0x5bc3f781d710a2 0x81c0a2813b001e 0x72c18581310716) (w 0x25cc177402f8336 0x21ec34681b9139a 0xf9c0d386ff0346 0x42443f800710c2)) (q (w 0x21b468f863517ea 0x76c3ed887d10ee 0x15f400581cb03ae 0xe2c11a814502e6) (w 0x292a086c19b005e 0x21740d387fb139a 0x1f2c3f8800107ce 0x3e9c62081dd000e)))) (q (q (q (w 0x1fdc3f9800f02e2 0x4ec11a810d0ffa 0xc2c197838b040e 0x5cc2be800b0396) (w 0x60c01781450336 0xfb4019410d8d6e 0x85c553806b07b2 0x37ac41587f482e3)) (q (w 0xbc08686b7034f 0x4360b781a6805f 0x24140ba89b3001d 0x27840e1840d0d4a) (w 0x5be185838b040e 0x4340cd802f0396 0x76c3ed402f8d6e 0x7743fa410d8f96))) (q (q (w 0x12c428417583ae 0x2f9a103c84f0373 0x42f442178d0a 0xf7c27942359086) (w 0x117e18d85ae85df 0x4321bfc6cb06fd 0x7b468b410d82ea 0xe46366839082eb)) (q (w 0xb52279c10b117d 0x1ac07e42d583d6 0x15260058c9681fb 0x1bfa2d7c6cd120d) (w 0x1b1c46e45d98016 0x17a67f780e68bbf 0x932119c2330771 0x2c48a424d83c6))))) (q (q (q (q (w 0x1a1e2d186868773 0x68a37fc1ed0f1d 0x78c38c41a383c6 0x1e3e0fd8b7c8e33) (w 0x20722cdc54f0b35 0xbc440e45c78b8e 0xbce179881c85e3 0x2072106c20d1039)) (q (w 0x171440e420b8416 0x170e2e1881c8b8b 0x20722dcc5b91039 0xbdc40e45bd8b7a) (w 0xbb6176881c85ef 0x2072175c2eb1039 0x1bc40e407180e2 0x1b6036881c80df))) (q (q (w 0x2072033c0671039 0x8ec40e42118422 0x8f611e881c8477 0x207211fc23f1039) (w 0x83c40e4245848a 0x85610a881c841f 0x2072135c26b1039 0x90440e426984d2)) (q (w 0x9be137881c8483 0x2072136c26d1039 0x9c440e427584ea 0x93e12a824e84e3) (w 0x882128c25504a1 0x9542e8422184aa 0x173e12a85ce8ba3 0x15da12ac2550b95)))) (q (q (q (w 0x13ac5ee45cb8426 0x93a059c0b31456 0x12d46c347938586 0x15847c147cb8b8e) (w 0x19746b147d798d6 0x152a3edc31d1036 0x1b9c4f58c6504f6 0x2ee43d787c5019a)) (q (w 0x163a13dc9ad0f6a 0xc6e29b84050636 0x166c3d189eb0a95 0x55400b83208b1f) (w 0x234029415581ba 0x1284007845907b2 0x2aa029caf71416 0x23603e82f100da))) (q (q (w 0x46606c834d0231 0x462190c241001d 0x93c2de434d839e 0x184433085950b3a) (w 0x4244dc424f9aa6 0x18741dc44598cca 0x8bc4644595871a 0x426084836b1216)) (q (w 0x1ebe17982ed050d 0x1f1617e89f7063d 0x71c331898512f1 0x1f860f08133119a) (w 0x11e228dc6c50a35 0x14141d3885108a6 0x1416044825088f3 0x8e0128023129d))))))) (q (q (q (q (q (q (w 0x1f8e1208d1f0691 0x474528858114dd 0x1a740b545818cb2 0x1a4007469d9e52) (w 0x6c102481d8d3a 0xbfc7b8831f1057 0xd22390c7210e6e 0x442430c241028e)) (q (w 0x27fc79348638b62 0xe241648250910b 0x2a841a383450b8a 0x2a82164c00b0272) (w 0x181433648bf8b8a 0x175461f858703f2 0xdf42d4822d0a9e 0x3e4c33645a986f6))) (q (q (w 0x176c3de48dd8baa 0x245634b869b0cfa 0x24fe28983a70901 0x253e13b82510685) (w 0x1b024b9c3790bb1 0x2f8c301865b189a 0x1a0a27ac22d09ea 0x2a0a4d6c9650192)) (q (w 0x16e42a989af842a 0x26e61d68aa29367 0xcb234ecf2f0d39 0x25ba4f0c1030422) (w 0x17145544a0b80d2 0x5ac03489769497 0x23cc139497782ce 0x15cc13a48f39412)))) (q (q (q (w 0xa1a2b9c349068e 0x251c18883490476 0xbcc504434996ee 0x23f4189832094c3) (w 0xf7c7554a6591fe 0x1ad610986b487bf 0x299e4ff85bd04e9 0x123e24784090919)) (q (w 0x1bc1358a2d001d 0x191435d426b80d2 0x275478b463b8c76 0x1aee0178a588c8b) (w 0x82c00789470f9d 0x171c5224a698422 0x29ae0338cac948b 0x311a536c57304e5))) (q (q (w 0xaf41374a738b8e 0x16c7a84a7b8686 0x1bc41f784f894ff 0x1a142f782170d4e) (w 0x31cc25f849e842f 0xf1423f44f98792 0x3bec007424b8496 0x586034806f02c2)) (q (w 0x11fe2de823f0ab1 0x25422acc22d1349 0x2e451145ef924a 0x17b417986508173) (w 0x10bc03946518b86 0x170c109857a80e7 0x1a9e6bd8dc48af7 0x249655885eb0af5))))) (q (q (q (q (w 0x2d2c46f82b50d0d 0x24a44e58938856b 0xeac5b946878c22 0x1a9a10dc5f90436) (w 0x128c22186bf0832 0x18a423d43ab88a6 0x22dc25045f992da 0xcf41d986030226)) (q (w 0x18a61168fe90ab2 0x1674494c04d0941 0x198430888b7049e 0x17cc326424f9aa6) (w 0x93c1df83d9086a 0x14160478504849f 0x128c58586f71185 0x12841d985888def))) (q (q (w 0x199c2a68f270446 0x15d22c4c1390cd2 0x116c74c420f841e 0x1bc007445b8626) (w 0xa8450448b780d2 0x1a1439242a18536 0x230e41f866f0dae 0x294c4308ccd067d)) (q (w 0x1a141c588fd14ee 0x218609c866f0dae 0x15ce2b9820d0641 0xbc435680c312f5) (w 0x116c2b98a090532 0x16241a482a10d0a 0x4e433786d70c26 0x5840e5886110a6)))) (q (q (q (w 0x58641f88c310ae 0x23fc0b58313116d 0x3744433445b8262 0x79c40489c11f86) (w 0x12dc11a845b03c2 0x19bc36b81610c6a 0x116e10585fc82c3 0x4e43a186f90de2)) (q (w 0x4ac079863e8ae7 0xc2c3ae881c8b13 0x22d408183208c6b 0xca2190c5890c7e) (w 0x56c00786ad8422 0x162431a8321026a 0x20fc1858573096e 0x4d633786d702c2))) (q (q (w 0x13e20b0c38b1199 0x127c335841909f6 0x12de1c5849b14a6 0x51433784bf0d0a) (w 0x4d441f866f0dae 0x4d633786d706b2 0x51e12081471169 0x213a1acc36d08b5)) (q (w 0x210a1b6c6131142 0x1d222dc841000e 0x4d403ac38b028a 0x1c4274135907e) (w 0x4d609a836c8ae7 0x1f121e8cb4107a1 0x201c3f086f986f2 0x4d44278fc30906)))))) (q (q (q (q (q (w 0x1f161bc89f68ebb 0x207650284e31319 0x21860a4884390ba 0xdb61b6875d10a5) (w 0x3cc1788095001d 0x58c47a810301fe 0x1c409981e7119a 0x21643428dd10faa)) (q (w 0x256309800710a2 0x1ce23aec31b0a65 0x1da440387398416 0x1d740e581d50b06) (w 0x1b5c42e84e30266 0x19bc0038851012a 0x214c1b6884f0c26 0xdb645387ee812b))) (q (q (w 0x22d609a8095109e 0x2334461c2f511e9 0x8441954939893e 0xce4482800f05f6) (w 0xce63c581130286 0x17d403d81b50145 0x55c482800f00aa 0x233471481130286)) (q (w 0x1e2c1b786850d82 0x272435e40a383c6 0xbc449c41b586f2 0x78c1bc88f50672) (w 0xdbc6e887d50146 0xce60ed88590d0a 0x237406f83a51eed 0x10143ad858b11de)))) (q (q (q (w 0x19043dd854b1a76 0x18c19c885d09c6 0x640ed880717b2 0x1c42c87ef10a2) (w 0x25445a866f097e 0x237a04ac613026a 0xfa42f389210812 0x1b04301862d1f3a)) (q (w 0x130c1bc837b06fa 0x25604a884e826b 0x198c6cb8ccb0931 0x214a19cc6bd0d7e) (w 0x138c3ae4095812a 0x2c4261c85d0813 0xcfc53b40b1812a 0x1c46d9817500a6))) (q (q (w 0xbcc40b87e505ea 0x1ea2029c1390692 0x131c102c2050e46 0x138c46d80ef1c1a) (w 0xa240298751140a 0x228431281390692 0x754609817f107e 0x25405881cb03ba)) (q (w 0x5740ad863480a7 0x2c635a83210b12 0x2c4609882310b9 0x14c2cf8709107e) (w 0xdc43d04053812a 0x201c4d083d91276 0x214456f86c5141a 0x2472058c187000e))))) (q (q (q (q (w 0x130a0adc2f700e2 0x2c602980950162 0x1f5450689a102b5 0x1c04a8851100e) (w 0x2c40ea81dd0396 0x1c430805282b7 0x2cf4498415b82b6 0x3d320aec5c30426)) (q (w 0xe742bd432180e2 0xc843ea433f8ba6 0x56c428814915a6 0x2c40e581dd03aa) (w 0x38f409240b1800e 0x61c36280f112ca 0xcfc23541258292 0x208c0ae80c91436))) (q (q (w 0x1c24092885d09c6 0x25402980b10b3e 0x20fc28d880680a7 0x28342b780b187b2) (w 0xe2c12183e2824b 0x8d4404815b8a36 0x3f0c1b686c5024a 0x14c33784bf012a)) (q (w 0x57610b83d8824b 0xc863628a0d0ade 0x12fc04a812510a2 0x49602980070cde) (w 0xcfe0a28e49096d 0x244c65d89f11621 0x22344108ed11156 0xd2617e84090ffe)))) (q (q (q (w 0xdc60ed802f0fd9 0x33c06f858f166d 0x23bc2c58f771eb2 0x14cc20288570fde) (w 0x18944978d3b0a6e 0x1b021f1c4e3000e 0x19843d088f50c6e 0x170c2e5857b1152)) (q (w 0x217411483e2896f 0x4960298095024a 0xfbc328864f16c1 0x37543448a0d07b2) (w 0x15bc384859f0d8a 0x208c42e80e710a2 0x33521f1c7090b3e 0xa341f582af069e))) (q (q (w 0x11741ca839b0316 0x3243528a1b100e 0x4453d86b50476 0x2aac2cf802f0616) (w 0x62e27187090426 0xc8442e8b3d096d 0x1c2433784bf07c6 0xcdc2168a1c851b)) (q (w 0xdf41cc82d7055a 0x14dc2028afb0e82 0x300c299892f1a76 0x62c41f822909c6) (w 0xf8c14680bf10ba 0x14c25f81251556 0x14e04a86250cde 0x213a04ac4c51fe5))))))))) (q (q (q (q (q (q (q (q (w 0x3dd4159405380a6 0xe541bd8279044e 0x214a05fc99906a2 0x72c62a405380a6) (w 0x4e4335816b068a 0x22dc255884d13da 0x27944ac41259442 0x12ac09286c709de)) (q (w 0x25940648dc2824b 0x151a0c5c8b70956 0x13bc741850f082a 0xd3440b42298d8e) (w 0x2b7c16e428d8ffe 0x2174294812506ae 0x8a2092c04b10a2 0xe5c40387d503e2))) (q (q (w 0x216409287ef1b36 0x49642e8fe106f2 0x22dc79d818b107d 0x14a447d8a2103de) (w 0x3c4c403804b10a2 0x344c1db85848317 0xa4c5b3865b09be 0x20ec18f832309da)) (q (w 0x3847688a151f06 0xfc46d818b0fde 0x215c3098fef10b2 0x1042ed8d128317) (w 0x14c0c581248083 0x29c66282a6824b 0x72c0e682d10d52 0x10541ca83930de2)))) (q (q (q (w 0x1f1c1bc8e290596 0x1a142778fe11d06 0x50c0e040a78d8e 0x1a9448281970126) (w 0x2a40408bc48127 0x12820c5c437115e 0x23340e38663130a 0x1fc0458286832f)) (q (w 0x25fc29e88af0152 0x19c0c583d71536 0x68c03687548117 0x2a63c58143001e) (w 0x194c65d89fb01a5 0x65a069c0e50cae 0x39648281e50286 0x79407280a9032d))) (q (q (w 0x1ddc218808c8153 0x39603f81ad001e 0xe1407282f10115 0x7943c580a911ea) (w 0x2c3c6bf800e8117 0x28840f481330e96 0x396428852911f6 0x22c054818f11e9)) (q (w 0x1f5442e80db100e 0x3943f78733014e 0x12c4288859024a 0x2ada045c84f00a6) (w 0x1b3442e80a7953e 0xf62054c0530116 0x219403981ef137e 0xf22072c6cd0956))))) (q (q (q (q (w 0x387c039866b15fe 0x262a092c4ab13da 0xc2418f41ad840a 0xbf445387ef01ca) (w 0x20ec3eb8b3681cb 0x1fbc0708f8311b6 0x20fc2d781250512 0x22c366862501ca)) (q (w 0x2144054868f00a6 0x2132054c0530096 0x61c42e40e5830e 0x2a6054808b024b) (w 0x26fa0c3c70d1009 0x1cc1bc83d903be 0x1b3425588650672 0x2a434780530116))) (q (q (w 0x7065cd8a9280e7 0xe420e6c61508ad 0xf6421786150e5a 0x1b340f2893513ae) (w 0x81606d880683bf 0x1fbc3d082f303be 0x2a4029808b0d9a 0x14c025885100e6)) (q (w 0x1ce36680a680a7 0x213a045c7391191 0x198c24c405380a6 0x28144118846814f) (w 0x158c3108b8a8153 0x26840c98191046e 0x56a0c8c68514a6 0x88c136415b8d8a)))) (q (q (q (w 0x8de36b80748327 0x25941bd82e11ed5 0x18c17e89cf147a 0x20ea153c1db1226) (w 0x3dc2156c91f19aa 0x3745df867f035a 0x1d141748c8d055a 0x28f41ca82af0e42)) (q (w 0xf62159c1db06a2 0xb5e0f3896b0f36 0xb761a8852d1c55 0x247c18f83cb177d) (w 0x1c1416e856885d3 0x25944cc801b05fa 0x11b411d86f085bb 0x2ddc4a38af70686))) (q (q (w 0x1022184c30b06b2 0x36c4064321805e 0xd161058a608673 0xdec13c83bb0569) (w 0x26a15ac9cf1d9a 0xe6c4e782b5051e 0x103c5f885628137 0xad626a84d711de)) (q (w 0x1c321a7c5ef1c3d 0x34e2788acf01a6 0x3d643c486010c65 0x39403c818686af) (w 0x19bc59d881481cb 0x634170807686b3 0x7540c48a3d01ae 0x1de0ea82f90df6)))))) (q (q (q (q (q (w 0x31142cd87a30135 0x9b204dc1db0a9e 0x6361a080d7857a 0x21b2170c89508b5) (w 0x25d21a0c8791466 0x5d403f816314d6 0x14da1dbc1e100e2 0x2af45ec8535056a)) (q (w 0x26a415ac0c30906 0x26dc14383b710b2 0x1a140998bf703c2 0x214c412866f0dae) (w 0xaa41f8843c876f 0xaa603f80ab082e 0xeda1ddc66712f1 0x1be45d343b78b3e))) (q (q (w 0x120c42143c98906 0xf2443f43cb8792 0xf2c43b887b007e 0xede2dc859f076e) (w 0x26dc15a82f1050d 0x1b5c09981e11352 0x1fbc40385950cde 0xedc1e588591f86)) (q (w 0x20fc429859f0fde 0xf642fd8562856b 0xa1c4d489a112aa 0x1fbc09981e1136e) (w 0x258c1dd43b78b2a 0xedc1ddc4830a56 0x3f0c40e880710ba 0x20fc02984830fde)))) (q (q (q (w 0x285c4298053056a 0x16e441181ae856b 0x22821dbc2b500a6 0xad442983b71d72) (w 0x1fbc09c88fc856b 0xede15a805313fe 0x3d0a154c2f10551 0x52425f805313fe)) (q (w 0x76c0a981130cde 0xad41db885301c2 0x2c9c0278a6c876f 0x154c2dc8aed0aba) (w 0x37dc3f9404f93fe 0x27fc0278eb9000e 0x52450c8086809f 0xad41db804f10a6))) (q (q (w 0xf1c2bb404f80a6 0x1b1c05c40879b96 0x85409980868173 0x14a43f788fb08de) (w 0x16e4295804f0096 0xf62043c0530aa6 0x3a444eb83850a2e 0x1ffc3638fe10f5a)) (q (w 0x1fdc56f803f0fce 0x216475c8d5d0fda 0x285c0278053010e 0xfe027804b10a2) (w 0x1fbc25581391e85 0xbec395408793fe 0x27fc04380e1063e 0x2144027803f00a6))))) (q (q (q (q (w 0x3c9a01fc04f0096 0x2172027c9ff1162 0x21e02986111842 0x1fba15ac81d10a5) (w 0x21c15a883f009e 0x14c01f85bd0c22 0x3084426404f8906 0x27fc458872a810f)) (q (w 0x16f43088087056b 0xfc0278a3b114e 0x1ebc533404f80a6 0xd0c0958383116e) (w 0x16f44ff88b11dce 0x286441f87ef0c22 0x214c59c81af00a6 0x13c01f8625035e))) (q (q (w 0x1a1c2958acc809f 0x23c43668d530cc2 0x16f402781b9010f 0x22da01fc053007e) (w 0x3a027c16d0252 0xc34105826915e6 0x238438189e1144a 0x4ae1b780ff132a)) (q (w 0x3c8a134c309107d 0x82c00782870c3a 0x1c0c4f08a25061a 0xdbc07f899511c2) (w 0xfc134885c8707 0xe16185888484d3 0xc8419c43b7907e 0x3c4a387ef06d6)))) (q (q (q (w 0x27fc51c81470686 0x14c1db883f0616 0x228a134c269007e 0x15d42bb85d3073a) (w 0x2d8a190c5530426 0x85e50686c5042e 0xac4143830d0651 0x154c18c821308fe)) (q (w 0x4cc71843198b7a 0x2f6420284070992 0x75466c83398a6e 0x9ac51788070faa) (w 0x9a442e8dd10256 0x214c42c8053007e 0x336403883388257 0x201c51787d503aa))) (q (q (w 0xfc1c188591ba2 0x2174095885300a6 0xaa4464412b84d2 0x254c2ca821100da) (w 0x64403836f03c6 0x21646e887ef0faa 0x4ac33784bf10a6 0x2174029803f04d2)) (q (w 0x33641ee84068033 0x2aa095cbd909ca 0x2ae0f1807f05e2 0x2152134c5b90641) (w 0x9a438e432197fe 0x64271803f00a6 0x85c42e401990a6 0x2fda1c1c6110673))))))) (q (q (q (q (q (q (w 0x1d721dbc47f0cc2 0xa1c1a28071059a 0x16f435983b70116 0x25ca166c61109c6) (w 0xbcc1768f5513aa 0x3d642e9864b05a2 0x24bc210840511de 0x18440ed87bb0a66)) (q (w 0x1fba179c4e30b7a 0x85c24182f3059a 0x6401f83830c22 0x8fc13a401980a6) (w 0x214a13ac5bd05da 0xb360d780198032 0xbce4ff838b0685 0x4dc42a855f0d35))) (q (q (w 0x9a442884e3000e 0x14c00c803f09c6 0x288a00cc853059a 0x50c81f41378d8e) (w 0x9a61e2824500ce 0x2172166cbf71191 0x14c00c83838172 0x1fbc1b582048793)) (q (w 0xe141a1800f128e 0xc2c4ff8a39028e 0xf24029803f107e 0xde40898592870b) (w 0x19ac11183370676 0xcac13882fb0cca 0xa6c15283af004e 0x15dc15883f70bfe)))) (q (q (q (w 0x154c2dc82130aea 0x18c1ab42a580a6 0x3e4c1738ecd03ae 0x9a448285cc85cf) (w 0x201c0f282e70faa 0x1fbc42a89f301b6 0xa9475c8d5d10b2 0x14c05c83c9070a)) (q (w 0x12c4288019007e 0x35840ae42698032 0x6a41ac415d8d9a 0x191c2e981810396) (w 0xd6c1aa86cd086a 0x1ebc1fd860b07fa 0x2b5c4e586870c8e 0xc644e983d9086a))) (q (q (w 0x1b34043815d10ba 0x9a430885bd11e2 0x6600c803f00a6 0x1bf201fc2f10355) (w 0x6c076803d06c6 0x6600c884e81db 0x3dc448f85d51055 0xb6439487411f26)) (q (w 0x76c51e883506a2 0x60605b80ec82bb 0x27aa0d4c2dd0402 0xad205dc72f0176) (w 0x25920d5c5bd0c22 0x6a607189990352 0x3e4c32a81231f49 0x17543ba885f1282))))) (q (q (q (q (w 0x48e17e831d044e 0x2dc464187af138d 0x23c42de86110d66 0xbac16742018d9a) (w 0x187411f838d011e 0x1cec01c80ba847f 0x18c13e8157002a 0x2ee08e81d71d9a)) (q (w 0xa041c489f51e2d 0xa960f0872484d3 0x201a15ac84b1026 0x1a147e1883f054a) (w 0xcfc41f42a590a6 0xa9633782a5097e 0x19bc078815910e5 0x2a44264159854a))) (q (q (w 0x19bc36b85cf00ea 0x21c47df8bbe8153 0xa962d98a271f12 0xa944448a3110e5) (w 0x1a5c0fb86530cfe 0x2a442e84e301de 0xd02054c1590032 0x2a4422887b00ea)) (q (w 0x1d633781590dae 0x44c466828306d9 0x2b7c7958dfb06f2 0x6403a88570d0a) (w 0xecc72286bc8153 0x37ec7f483790226 0x6d47c441599e56 0x1b5c03a8159111a)))) (q (q (q (w 0x642d9866f0152 0x32ec60180408507 0x138c6958fef0ea2 0x289c141885d10e2) (w 0x6403a82fd0b66 0x2ce444840418152 0x10605480750082 0x44c6b58331118d)) (q (w 0x21ec6fd82e512ca 0x6403a804110f2 0x3c4c3f088048083 0x141455d4075909a) (w 0x58420e81c7190a 0xecc27a40a9828a 0x58624d849f0cc6 0x13e2141c0d50da5))) (q (q (w 0x19ac27d86c11092 0xa9624d849f0cc6 0x280470f8d3517dd 0xb2c20c87d1156e) (w 0x3a0c2778fe10c06 0x2a2165c4ab0d8e 0xb1c12842e78716 0x130427d86c10696)) (q (w 0x27b409c86630cd6 0xde403a42c79c3e 0x16ac16582c71f12 0xb9a03ac0190082) (w 0x64769828d03ca 0xa3603a8041107e 0x72c17480a90e25 0x2b6c7c48a5906f2)))))) (q (q (q (q (q (w 0x1d400c85ab051a 0x58429f819680eb 0x37ec0ac83790226 0x16ac02080751e56) (w 0x3c4c15a40758032 0xb2c4f688910cc6 0x44c0b040a99096 0x12ac0548dfb032f)) (q (w 0xab430485868153 0x1f5c617865b1e9e 0x236c7f7831f09da 0x40dc8068a151076) (w 0x22e446587fb0b56 0x16ac03a80a90ff6 0x1d642b80410032 0x71c79c82c504a1))) (q (q (w 0x4c46f2868d190a 0x29640e583790e4a 0x278c02588730032 0x3b4c42e8f131f12) (w 0x1d4020804b10e6 0xba47c440a98032 0x2a43f980e1206e 0x21cc52785ab05c2)) (q (w 0x6403a80410096 0x7dc6fc87c28153 0x35ac1ae8037002e 0xbf41168dfb1976) (w 0x293c43982e50152 0x64020804b00ea 0x1b1c4c884ee8083 0x36c47cc862e80eb)))) (q (q (q (w 0x1f0a054c6030f4a 0x19fc4e2428d8d32 0x23f43358592855b 0xad653b81450cca) (w 0x647c48379107e 0x98c53740418082 0xdec13c84910dce 0x25947c488db01aa)) (q (w 0x10417e8d2b05ca 0x10642c80190b66 0x98e00c8a2710a1 0x208c59942c58082) (w 0x1c073887b0b3e 0x10416288730096 0x4e451440418032 0x2332162c30b005e))) (q (q (w 0x29647c481cb06f2 0x1a1400c8133058f 0xb1441f42cb90ba 0xb16020801905ca) (w 0xefc15f866b12f1 0x201c63f89551192 0x2c1a15fc14915a6 0x6245e884c90ebe)) (q (w 0x75466c812b1dee 0x10400c8557057e 0x2b4c4c088068257 0x4ac2e883bb196a) (w 0x19bc6e885950faa 0xb2c16280190292 0x1b02095c04110ba 0x7641bc83630152))))) (q (q (q (q (w 0x214a054c2e50732 0xde45a2412b8256 0xafe116833d17f6 0x28a165c403050d) (w 0x201c0ed8f5506f2 0x374417287ef0faa 0x32d400c80410256 0x1ffa051c8530032)) (q (w 0xb94051887f147a 0x3ad2051c12b0032 0x53c0a8833b060a 0x8b46b5805b00b2) (w 0xb8652c8018829f 0x23241b584bf12a5 0x19bc17081a70b2a 0x28e051812b0082))) (q (q (w 0x14640b883ef1335 0x1c643f081bb1596 0x3fc3c5807f0346 0xd5a03fc8050fa6) (w 0x35ac303801706d2 0x3e6c172855906ba 0x1fc42b812b8b66 0x77409987690b06)) (q (w 0x300c54d81cb03aa 0x296401781b509c6 0x28c347866f0dae 0x1fe203fc0190082) (w 0x6d403f87ed0256 0xbc0ed84e31806 0x1a3c33786d714b2 0x1fe02080190146)))) (q (q (q (w 0x286c235862b0e1d 0x20fa095c5b309c6 0xdc7874171805e 0x13240938265067a) (w 0x27e42ed88ef044a 0x36c47c38531081e 0x4aa093c2e509c6 0x4ae211874f0892)) (q (w 0x260c12d83331e1d 0x6d47cd81270256 0x120c17281d51806 0x5c4093c4e30b66) (w 0x10433781490dae 0x15f4051868f0032 0xb841b882e100fe 0x1b5c093412b8082))) (q (q (w 0x15f4347866f03b6 0xb8409580190146 0x53a03fc04100fe 0x28e1728f890b52) (w 0x1d203fc07f10a5 0x58442b40758172 0x642d982c50266 0x1a92093c07f0956)) (q (w 0x19ac012832b17ee 0x3c24d81650cc6 0x288425580ff1222 0x1fc02081270266) (w 0x126c33182c6824f 0x7fa095c4ab0266 0xcac13b8f890132 0x19ac1df806b004a)))))))) (q (q (q (q (q (q (q (w 0x12ac24d849f02d6 0x11bc09981030012 0x6403a81270256 0x7a4020807f0956) (w 0x63c10c402580fe 0x2663bc82b080eb 0x40e00c82e7107d 0x40c41f814502dd)) (q (w 0x61c42641278082 0x49c08180b900f2 0x6435d807f004a 0x943f740798082) (w 0x8b422280a28207 0x1e442e8a5910ae 0x1fc11480190b66 0xde431440a38206))) (q (q (w 0x34c42e86c71fc2 0x34e2d987f90fce 0x3f841bc862910ad 0x2172093c5b30d8e) (w 0x34c093812b840a 0x6403f8079004a 0x24142f240798146 0x242c1258a028147)) (q (w 0x63c352809317ee 0xe0c03c40d38f16 0xa5c53e412780fe 0x71c33588f5064a) (w 0x2261e280890942 0x3c193836b0599 0x50c044414f920a 0x2152044c78b029e)))) (q (q (q (w 0x22404980d30b9a 0x75c3ea89d7086e 0x1fc020812714b2 0x226081801900f2) (w 0x2243f780b90255 0x9603f802500f2 0x6401281cb14b1 0x16ac0cb82be804b)) (q (w 0x1e41d980a680f3 0x216203cc5ab1fd2 0x1fe1318025804a 0x148c24789d90ec1) (w 0x741ed8b65074a 0x11941ce874d130e 0x154c0b9884b0bd2 0x16c459984e31112))) (q (q (w 0x3c443d859f0b56 0x12c00380e7088e 0x104012807f10e6 0x12fc15240258032) (w 0x1fe2738ba08083 0x213a044c66500e9 0x37a46b54025804a 0xb941168fbd06ba)) (q (w 0x10ac4d140938b66 0x24c757801703ba 0x8b47de835d1ad6 0x68a049c5b305ca) (w 0xf7c24640a782f2 0x19f47c387890d36 0xb944ed85dd0caa 0x16c4c18e968173))))) (q (q (q (q (w 0x3a347ea83bc80b7 0x8b4115849118ee 0x9e43b5837b05ca 0x1b9a069c11d0172) (w 0x34c75782650072 0x16c08e80b904f2 0x16c4ab85b305ca 0x4742d982e50172)) (q (w 0x2e656d86ba80b7 0x11a477e84e10749 0x35422582830602 0xfcc42e40038006) (w 0x94616885c81a7 0x2cda093c3790207 0x3bc502875103ee 0x2a440748a2b08ca))) (q (q (w 0x64012862509c6 0x86c00740ef824e 0x3be07788528257 0x3bc41f802f0735) (w 0x4e609c850081df 0xd8c48787570005 0x8b401b826103ee 0xe8268d6b1bf6)) (q (w 0x335201bcc2d1119 0x3834695814f87ca 0x5ae17e8a050ea2 0x389c0b7c3631d6d) (w 0x35ac1168261002e 0x3834263869a82f3 0x61e1b187a509c6 0x4cc4498db305ad)))) (q (q (q (w 0x17643fc87df1022 0x19ec149826700aa 0x200c34d81cb03aa 0x5e40c38d3b0d2e) (w 0x5ac34784e306f2 0x3bc1bd837d024e 0x5e600c80250c4a 0x2d2c32f8f7f0c91)) (q (w 0x8b45dd8c790a9e 0x99c002805e832f 0x260c0ea856101d6 0x296c1cd8e0d0d36) (w 0xd8c37e86ef09c6 0x138c0bc8c33000b 0xdec1be812702d6 0x64012862501de))) (q (q (w 0x176442b405f947a 0x17c2d586970cf6 0xde4093868f09c6 0x7dc588405f8032) (w 0xdec17e8dfb0006 0x8b4130801706fa 0x5ba001cd6b0b56 0xdf41bd873718fa)) (q (w 0x754419880a824f 0x49c32f839b10de 0x8b413080170006 0x34c42e85ab1ad6) (w 0xde4012862501ce 0xe02f80ef0032 0x61c2ab829f0009 0x1c1bd837d02d6)))))) (q (q (q (q (q (w 0x232411188ec800b 0xa4c405889304c2 0x200c34d81d50fb2 0x1c00282891a76) (w 0x5ac271805f06f2 0x3bc1bd837d0006 0x1600c80250c4a 0x88c4388bc710dd)) (q (w 0x3ac057833b091e 0x2d941d287610e0e 0x195c32a801d07ca 0x38347f7869b03aa) (w 0x34ec34b8a3d14ba 0x142d585b1030e 0x17c00184e302d6 0x94312837b06fa))) (q (q (w 0x3832001c0ef0032 0x21e2002ca5d003a 0x1b042ec86031766 0x335200bc67b0ca6) (w 0x7634b869509da 0xe6a001c00310a5 0xf6442e84350dc2 0x3f8435e867b0d16)) (q (w 0xde401289b10d9a 0x21c59140038006 0xe001839280bf 0x269c15682830921) (w 0x1443c940d389c6 0x27f466a4051978e 0x53c70640ef943a 0x2134093c2ad0ea2)))) (q (q (q (w 0x21147e188050c7a 0x21720a7c5570c4a 0xb4c16d814f181e 0x53e01280190006) (w 0x155c312812710a5 0x940a782db05a6 0x22920a7c0190006 0x155c312884d1b82)) (q (w 0x214c08183790716 0x102081c14f004a 0x19bc3188041828a 0x49c422819b18aa) (w 0xb4c16d814f0206 0xc01286250032 0x56c40741038aae 0xe7c499414f910e))) (q (q (w 0x2e3c3df865b05fe 0x94312815b83fa 0x53c001801905a6 0x4940128fc3107e) (w 0x53e081802510a6 0x31943bf81710235 0x49c6018a051972 0xb6c16982e309c6)) (q (w 0x1fac231832282df 0x5c643b82a303fa 0xe2c33781390081 0x53c0b7884502e2) (w 0xc01286250032 0x3f0c3cc40418206 0xb4c0ad4103804a 0x331c34483c30f32))))) (q (q (q (q (w 0xc42e81031016 0x6400380250c4a 0x281429d8a5e8207 0xb6c08181270aae) (w 0x10422d886d05a6 0x943128019000e 0x10600c8b230006 0x70c0ba803519dd)) (q (w 0xd2440b828d03ce 0x44c616873b0fca 0x37ec1bc837b071e 0xb4c17180251e56) (w 0x2b7c826800305b6 0x18f440840358032 0x9456f8035111a 0x85c30b86f0806b))) (q (q (w 0xd442e81038d12 0x1f1473b4035804a 0x940ac8881006e 0x221a01bc019000e) (w 0x9401b86c51f82 0x9401a81250032 0x1fcc0cf8e1a806b 0x229c40581130192)) (q (w 0x19bc56f8dfb12ca 0xde46a54037800e 0x20cc378880b1b82 0x643448dd5006e) (w 0xde01286c5000e 0x3dfc3d8895b0c85 0x2eec2a7829f0c1a 0xdc4378c791f82)))) (q (q (q (w 0xd4438885d045a 0x189416982db10a6 0x640208003004a 0xabc0b54035800e) (w 0x96482682ad01a6 0x65c42b403789c6 0x96416981271972 0x94312800309c6)) (q (w 0xc0c07740d38032 0x72077c6570cba 0x1a3c1bc837b002e 0xf3c077401785b6) (w 0x24f419b840b0606 0x318411680170ab2 0x32e40cb401785b6 0x34c43c8c61002e))) (q (q (w 0xc0128625006a 0x40a00bc0190082 0x49a00ec88d1332 0xd6271825905a6) (w 0x9747028853003a 0x10400b85ab0b62 0xc01286250032 0x28341fa80b0802f)) (q (w 0x217401286110d8a 0x184419c80171f86 0x764298025002e 0x38fc10b8379155d) (w 0x5c012885d0c22 0x6200bc019003a 0xc012862502de 0x2bc4ab401d802e))))))) (q (q (q (q (w 0x75452e800501d6 0x1dfc29d811b071e 0x1cfc2ab8cb90e02 0xb4c01a8c030e76) (w 0x138c12c800705c6 0x189400c801d006e 0x214c00b8003004a 0x189401a8016800b)) (q (w 0xc00285b1004a 0x92002c8530032 0x5e42e800500e6 0x1b3430888f1049d) (w 0x77c403401d8502 0x5c012800305a2 0x5c7898035800a 0x13540e683d8806f))) (q (q (w 0x3941b984fd0a1a 0x1b343e98d670876 0xd406d87ee8083 0x1041a78035802e) (w 0x1400b801905c6 0xdc012800305a2 0x12ac03c87de806f 0x6401286cd1ace)) (q (w 0xdc00182e3006a 0x193200cc019000a 0xefc1ec84350976 0x19ec4ea82c30b3a) (w 0x354c00e86bf0cc2 0xb4400c861111e2 0xc00b80250d9a 0x6e401b832f000a)))) (w 0x1c84f000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139102516093015),(1,1736825),(3,66527433515093),(5,2040039),(6,9187491927350575931445),(8,1031427681042202664),(9,508957337374105620),(10,17593863946245),(15,3689740657049234284569),(16,1121524415421145278),(17,70126147137343280271925381),(22,990910679572586548),(23,12281348129),(24,5192920855881346659210373342331036),(28,47832446869511),(29,3763487110844574400551),(30,207992666979528472166406488085),(31,62568294459168825069862952),(35,65289927205902523059724340),(36,4169356004064456024086),(37,123703179010133),(39,7969714099905679753256),(40,8892371100948827127849),(41,126458065264680),(43,2271845294706870621702113024163844),(45,309521583996784965312349282329),(46,3837138962656239230993),(47,72846340934459730787377193),(49,62126098341920),(51,79723788034088),(52,84121834545192),(54,79723788017704),(55,84121834528808),(56,84122371432488),(58,8449410521610939695156),(59,279803768724070220371415212048),(63,563012082338471968),(65,1139547611097374873),(66,64382863919840119001161876),(67,1085495069049102551),(68,9261296944435155861556),(69,783712657093328936),(70,7674624745369370665000),(73,2535600816101920735309386653966360),(74,53882311630898),(75,25388807397082652425232390),(76,70126147101300737210228788),(77,20106845323645123302650937095026442265),(78,85765598388249),(79,55528894382125),(81,1031427679298043956),(83,986374639990218804),(84,619007500512530780952855912480),(85,7674624743720103247912),(89,309514329371897539830092972036),(90,2140070039669958844441),(91,30829637780736124196659219),(92,824227458869207081),(93,34155917931747717769535505),(94,139103322169557),(95,2535600813077835100657513928998916),(96,69823915677937673894011027),(97,131951059804241),(98,100067571884085),(99,118210050556051),(107,7047507507757093814312),(113,37782510923150869070675997),(115,8322211925),(118,1703858596130952297462712003371026),(120,16979255381),(121,84122639949876),(122,3579060193707361017881),(123,720662261908250676),(124,1013428677709635731),(125,117107988783156),(126,7231862353554964619397),(127,86321931657268),(131,116556621946973),(132,932335293356351540),(134,123155504037921),(135,117107988668468),(136,65289853135172510507507753),(138,16624205903355981229850628),(139,653664985577188064356934426630),(140,29139205857305),(143,824249994830913561),(145,170159960874930893850309148895652167876612),(149,9261296962028415631494),(154,41540890166875358585639634860092416055),(155,16980385998),(163,968374534258720808),(166,14497276051),(170,238718269719232517),(174,37783101264014816236077081),(176,65289927034738796164210729),(185,127008962437172),(186,707149264204210309),(187,100617327526020),(189,9224362942036186472595),(190,7933059331675972051077),(191,10268098612),(192,16949360804853808331834518477530660885),(194,1080963975791165465),(196,508960089374457885),(197,557138910629564697202163515527),(198,57733181580107307199561768),(199,103915459944500),(200,76473007667785590279217307),(201,792723703497818151),(202,4868370109735424541873127736656018),(204,6494042131851214160008),(211,123155772538913),(212,2535553769544134258025677606682648),(213,1085494518219202600),(214,309521886191364371580226674692),(215,14362312789),(217,117111814455453),(223,7010469897273833840782),(224,596752993067486653897050923153),(226,309519165960700800120834588713),(233,6382978816356022435886),(236,3020234784),(256,132506655137832),(257,3984965149811403816965),(259,123709421158521),(260,707145415577936006),(261,95118829191208),(262,95118829854760),(263,8707908163813707718696),(264,90718635196456),(265,125905154768936),(266,125905155432488),(270,125905155432500),(271,26296165957181264858595332),(272,1026915284114505769),(275,30225470027841188217004036),(279,16778911919),(280,255041339906525182220868722709),(281,3837386691975114579975),(282,1139528365683712054),(283,9298276037813631377591),(284,9664077865),(285,100617059360808),(286,96218475716648),(287,127005338247208),(288,100616522227752),(289,17181663415),(290,127004801294376),(294,8117526762517462917254),(296,1035923583015108649),(297,1035927981531652233),(298,1080992019110461481),(303,1134960438115999769),(308,137451235827862),(309,1049422835011190824),(310,792724804889280552),(311,1044931881714614312),(312,8560081975006121230376),(313,1044926384022028328),(314,1085494515534463016),(315,138551150108828),(316,222105577119788),(317,20771459279432506411963638076439527449),(318,3959873568),(319,6752215479142120038541),(327,468429893160804397),(328,27203967239144241109311494),(330,9187437916043837907089),(334,567044850418962585529831628948),(335,8412152194057900466201),(336,1067480666646577192),(339,4169428084749983195161),(340,39881383598816441025543210505082044456),(345,309518863434079971937809137689),(346,127008022970551),(347,499934197147156524),(348,824256590491361300),(350,12819341489),(352,8117526774614708133940),(356,75264081852692154394493081),(357,1017928976184999988),(362,1013430876934627473),(363,7527127352324629119121),(366,20771215915286340538405503059441713176),(367,3020161041),(372,31435871623016009605414932),(373,97318524297256),(374,132503030849576),(375,29017651170518961557717020),(376,97318390079528),(377,127005875388456),(378,69520577224711166858862737),(379,132503030603816),(380,222108932562976),(387,117661570228367),(388,1139528915506069544),(389,12282388532),(390,12550823988),(391,12013690932),(394,1013423728363749521),(395,14228095063),(397,563003286111354912),(400,125352715100252),(402,103366039732276),(404,97867541938228),(405,846774597487591476),(406,103365100077108),(410,84122572824711),(416,69521499733023047719583829),(418,8892375573758436868136),(422,3557007385),(424,68723033874464),(425,1842001386330562566),(430,508963386433019940),(431,85769490604057),(432,116556622037089),(434,842263300809064500),(435,16980582620),(439,139100905775156),(442,623988277066311086771828523061),(447,136905305628891),(448,136903963369685),(451,136904768757975),(456,1085491220020060320),(459,62126567923729),(464,1031441424602669108),(469,9445768917363073917118),(472,77380587534781988810170556),(475,132506654728232),(476,1080994767956607166),(480,118211594543239),(483,1031444175261311109),(486,7859020123015071555636),(488,4169369527510876241969),(490,972861642084851764),(499,14698586269),(508,623989789994527079329942306869),(511,4888627757517009094939016997478540),(515,4169369527510876217376),(518,6752292051881597051030),(520,139104932519988),(523,7637744768020833730696),(526,968387732090126486),(530,855784546461073543),(532,9445872495206701088975),(539,123709689569425),(544,131956429430928),(545,123709488275654),(552,25389360799404313821626372),(554,117112150016204),(556,1130498624762978356),(559,68725987041312),(566,103366039478324),(567,1040450275608043652),(568,1139529467276009619),(570,70126147123832480853164084),(571,3579060210200169750553),(572,1031448024021835862),(574,17531121683041232512786438),(578,139104932782233),(579,77380144821925919732187270),(580,50583239565332),(581,468430991934496847),(583,47834259382294),(585,9445818456959042101408),(586,123709353599129),(587,1013428127953821748),(590,72845455197978332723478580),(603,1085493417431433256),(612,52232909922324),(613,563012083211083817),(615,8449626711987856973876),(616,562997787881807901),(622,117108525670452),(628,9445818456959042101401),(633,8043753310768690602117),(635,824242854381518900),(638,1085491219952541841),(639,53802659772108899043024948),(640,104465886789684),(641,139096341798996),(643,80274080735272),(645,1139547610493493461),(648,633901168695811223512527077591),(654,1135030266232430748),(658,1013428675696337044),(659,1576312102623821902),(661,1044962122311327951),(663,463918594066161671),(668,68727060832333),(676,1153058960272392398),(677,1783494178089844768),(680,139102583955577),(689,139104060407996),(690,136904298897565),(691,16711950360),(692,1906761929699564254969570930106372),(693,9335174023513430991036),(694,1044961021926613044),(695,126458535805143),(696,15053106167432971141196),(697,116556353568855),(703,463904850170945558),(704,3800475183379724541977),(710,1157556506612383886),(712,104465886814355),(714,131956899315887),(731,68726255485005),(732,128108608659496),(733,136905372590270),(734,132506789404712),(735,103366375022644),(737,132506789388328),(738,136904835899432),(739,136905372803112),(743,1117024664621465641),(747,30239724142614),(748,1135044560554819774),(751,139103590686772),(752,9445872513898733871156),(753,3837386676579804192790),(760,9445872500154570547360),(764,68010047306144916779876404),(766,103366375276596),(777,131956831363177),(780,2751668241),(783,1040455772629491847),(796,17181843631),(797,1126032413631692977),(799,100615381483572),(800,563003286044188704),(802,130854166053036),(822,2535581006341135234067634657280044),(828,1121528813736173784),(832,463924093772226582),(833,65289853238766847614845029),(840,5111761501465224958596606862622853),(846,7969952807179208827016),(847,824241199409176596),(848,1071983718196297894),(850,103915527053364),(851,1035946675981140174),(853,65289853517990025115394101),(854,801722106458308648),(855,69218862224589580804358277),(856,1157556511042060466),(857,1949883),(858,1031424929914322984),(859,12282175540),(876,7969952822025031721012),(877,53327991848968),(878,216055242866692),(879,68726725288027),(881,1013427027301343385),(882,97868145918004),(883,222652312633348),(884,17181941814),(885,224851335888900),(886,26297235908875983368978457),(888,139100905914420),(889,3252489),(890,3350793),(891,9445818456958974992544),(895,65287787225962336526418065),(898,16617114724937517060081701812950990869),(900,126459139006569),(901,88520954478620),(904,9335174029560946065580),(906,972865490711117956),(907,31133160660864922755940356),(908,8117351105088961257524),(909,131956697178204),(910,1080989263283888213),(911,436871705521209361),(915,1013428127953821841),(920,7583539217),(921,7583506449),(922,968374536742609041),(925,217707194990636),(926,3320792278522472734724),(927,222105241501740),(928,224854020571180),(929,100617059221556),(931,436871705521192977),(932,1121528813736173783),(934,53332153114644),(937,1824004580007124998),(940,1153054010858987677),(945,8449599696438547390597),(947,3252551),(949,3318087),(950,2751701009),(951,222657145061452),(952,4612172464368526991401),(953,972894630654484501),(955,123709890871453),(956,124807187562548),(957,16711950549),(958,563000534513197081),(960,959370085729984564),(961,702645113142812754),(962,1013423726082072711),(963,124805576818740),(964,508966138500735024),(965,118208037281844),(966,66498890031595289398247476),(967,215419098289421144135301373970),(968,9335174029560744943764),(970,3318111),(971,959370086669557812),(972,139104395649076),(973,932349587208978577),(974,3320765255823787368480),(975,8117535783463230349364),(977,468430992873742368),(979,959364588843016244),(981,8301994186211859808392),(983,132503634845736),(985,65289927318511755197464628),(986,391835709717291015),(987,69218973125751846554730621),(989,563003285440167961),(990,3320765255823787425836),(992,125352446599209),(996,53332421566486),(997,1121528813467148328),(998,8597155632980245651604),(999,104465886666804),(1005,257522056758416179544839233572),(1009,855784543575113768),(1012,1031424931592904756),(1013,563005484932964393),(1024,824253300346110097),(1025,6509895697),(1034,9150598488138068492316),(1036,508963937866588197),(1037,31435797930627401569869830),(1039,7969880749585170899077),(1041,8560320643241886785589),(1043,8302025742199402209332),(1044,1031422181739896884),(1046,84122639843380),(1047,116556286443604),(1048,633901773859764859622353707156),(1051,9187564042126802657476),(1052,990910129816936500),(1053,68726724927508),(1054,623994324093756107127457480757),(1071,68727664943205),(1073,65289853135181856356343849),(1077,1135023664799686749),(1097,1085464827512627252),(1099,84122774151305),(1100,84122438606985),(1101,1153060607123234868),(1102,8117526774614707970100),(1103,1031424930250530868),(1107,46732935602201),(1108,8892375604548789968948),(1110,986407079945412756),(1113,391843406298685460),(1115,84122438541352),(1117,51682885394454),(1118,117108525670534),(1119,1121522215726293032),(1120,1130524467246309524),(1121,69520577292266810536861841),(1122,34088551882774),(1124,95669055627316),(1126,9224453027221933916310),(1127,103364630306868),(1128,136904567357480),(1129,10268893316),(1130,707149264271319181),(1131,563003283292266521),(1132,9187564039927376838863),(1135,495453140528439366),(1136,139098758209588),(1137,119307280253012),(1138,119305065365528),(1139,119307280253024),(1140,119305065463832),(1141,117110606028852),(1143,427891448395448396),(1145,70126183859667699789512744),(1146,1564844),(1147,8892375604550803234868),(1148,123616465476733266517180420),(1150,12282282134),(1151,12282380438),(1152,140754468831420),(1153,1080932088410931287),(1154,86321663098932),(1155,140753663090860),(1156,1013430326977044532),(1157,137999716352052),(1158,9335020892328060756020),(1161,247727118711201797),(1162,37783101241491870431182892),(1163,116009483796532),(1164,30240126771225),(1165,117108257234996),(1166,596752992993573569665619337352),(1167,3959857172),(1168,3320765255823988736044),(1169,1126032410477519020),(1170,596756317982466026143079628840),(1171,8855513642149189443762),(1172,968389381894496391),(1173,4612194981816908292149),(1174,62128917282833),(1176,8560320682279046381620),(1178,1153054010859167901),(1179,121510330744989),(1183,8449581680390233628820),(1185,508960090381033489),(1186,8449622214436684669076),(1187,12819292332),(1188,563012082741321796),(1189,16980582632),(1190,136904298946775),(1191,5111736729969242346972507744026665),(1193,127008090284164),(1194,139103053660317),(1196,1153045214162190489),(1198,9335178530960543432861),(1199,8043753310768959438996),(1200,100615582834820),(1202,3691421716),(1203,68727664812061),(1204,140752992198846),(1206,117107988676660),(1207,117108257235078),(1208,62126568054816),(1211,7969714102104837242920),(1214,1121514519010648196),(1217,468400752277233669),(1218,15436669071),(1220,118211594469559),(1223,563003286044147789),(1224,9445746394417134690464),(1225,1085494519158980814),(1227,104465886642228),(1228,3691421732),(1230,2535581002712586730149090664161284),(1231,8560320682279046193244),(1236,139100905914525),(1237,463926291520200745),(1238,534854476883373740126638628917),(1239,8560320698775009009704),(1240,132506252337342),(1241,1040457422299242536),(1242,15089828488004130512916),(1244,8449581681490282053765),(1245,68916446482411162749247630),(1246,3837386691973973352455),(1249,53332622934041),(1254,72845418304490185304350772),(1255,6510067737),(1256,12818587673),(1258,16845750444),(1261,68727664943149),(1262,64382863906313925882445969),(1263,1450016),(1264,846760851511083048),(1266,1153040266292764879),(1267,4169459613795531243565),(1268,21460573363691889757585447),(1269,218254266122244),(1271,53327991832584),(1273,131956697178221),(1279,127005875298344),(1282,563005485268770869),(1283,17181663422),(1284,1044931881580167208),(1285,959350843269783592),(1286,16980517071),(1287,563017579560869933),(1288,47834460299289),(1289,9335174029560677826716),(1290,563000536660877337),(1291,100061262815257),(1292,563003285439946777),(1295,85772108210197),(1302,90170222338100),(1306,1475820599486753849348),(1307,2535556244215287013683994286211116),(1310,6509953049),(1311,62128916865049),(1312,83570467807273),(1313,5192923331761425220960975106777298),(1314,139104932995112),(1315,139104932864084),(1316,104465886683271),(1317,1121522215592075304),(1318,9187523506980572004504),(1320,391858252256043033),(1321,16779165879),(1322,8080633274370245238932),(1323,15973703870),(1324,7583637536),(1326,68725986992148),(1329,15053106176229601189969),(1330,100615381352488),(1332,824249451316412456),(1335,30240126844950),(1336,1126024165952250003),(1337,16712081448),(1338,1139532216055480524),(1340,139103053717710),(1341,70124671231164953828556840),(1342,62870636653085369849487502),(1343,3837161484502868107269),(1344,8412688192238989131908),(1346,16106463264),(1347,391851654179504153),(1351,59926940852244),(1352,68725651185684),(1353,72845455256526777952116878),(1356,117110270566547),(1357,140753596367067),(1360,136904768675993),(1361,972895731307806868),(1364,136904768659609),(1365,126451958227045),(1366,1153060609539842261),(1367,34088551882793),(1368,1031444175731146949),(1369,139104395894989),(1370,68725987065885),(1371,17181941980),(1372,3221463065),(1375,539799287967766951874325045390),(1376,8302007727800758542481),(1380,16980517084),(1382,1085491219885859022),(1385,81917106159640),(1386,137999179481140),(1388,136904768676053),(1389,563012079385419817),(1390,136905372770520),(1393,140754200305879),(1394,7674638264415596716168),(1395,972863841443676296),(1396,140754200305877),(1403,118209782145156),(1404,79167588868105),(1409,57430728615622989117669446),(1413,9445818456959042052256),(1418,3320792278522472734741),(1421,3800421122591875735577),(1423,123709488275606),(1425,126451958226985),(1432,90719708962869),(1437,68726725189661),(1447,119311306784792),(1448,122406949154115208255578133),(1449,954848893111279751),(1453,132506655170758),(1455,972878135564640404),(1456,140753663148204),(1460,131949516365865),(1461,12282380441),(1466,17181294764),(1468,423386199232012295),(1472,8855464076159304409142),(1473,125352446664809),(1478,125351909728297),(1481,563012082606710825),(1482,8412688192243149996164),(1489,136905372655829),(1491,17181941950),(1496,1787959290313760772),(1498,1837530776884428881),(1500,238713322386694149),(1503,283758665985802284),(1507,132506655170726),(1508,15089819488501457166344),(1515,968378384227901575),(1516,508960089911697440),(1517,25389360799403214108672004),(1526,391843407506776071),(1531,16779108527),(1537,8389361723),(1539,623989487689483388551901184148),(1561,68726255484973),(1566,140753663287468),(1567,486445391383175204),(1569,9664602209),(1570,3837386691975785865248),(1572,17181917367),(1576,486445941273698372),(1582,990910129817288852),(1590,15973769406),(1599,9335043388883103547537),(1602,1130507972356915350),(1603,16980582590),(1604,131947905228825),(1605,4612194982366664065072),(1606,563003284902903825),(1611,1153058959668330702),(1617,140754267521199),(1618,140754267545775),(1629,56628540227631),(1636,702617072911687721),(1640,123709890928846),(1641,140754200223897),(1642,33853944789819433645621292),(1643,855784545252941959),(1645,100616454529047),(1649,30240126902313),(1655,86322065752196),(1656,16711950489),(1657,972895731106373785),(1662,118757524643975),(1663,972865490711117959),(1674,16712081637),(1677,71334740861516989099909265),(1678,100615448576132),(1679,12282159236),(1687,131956831232041),(1692,563003285842878496),(1693,68725651120160),(1694,1126026915805282482),(1695,990910679573217413),(1696,118211795673241),(1699,53327991848980),(1701,140753663148207),(1703,132506252443793),(1706,14430150809),(1707,1013430876934242385),(1710,127008694263961),(1711,9335178530960543547549),(1716,1013428127954239645),(1717,4464575966839121977352),(1719,309515236103133249538357248004),(1722,1040450275608510671),(1725,118761685926023),(1726,1080994217999245484),(1728,118761685901447),(1729,136903627808903),(1730,127008023134343),(1736,69218973125751843936706610),(1739,138003206561927),(1740,14942101406429315383300),(1741,4160987161),(1746,15944596504596),(1748,140751515803838),(1749,1135039063399170237),(1752,508967238012370985),(1753,72845344589573134576918664),(1756,9999671349),(1758,3800421130838347161625),(1760,6510067741),(1768,7584096273),(1772,16980582616),(1773,140754200207513),(1774,126457663250599),(1775,77380144857964063808282807),(1777,7674566190327542120583),(1783,139104932765792),(1787,12282282137),(1789,463901001746030614),(1792,1837528577726980174),(1793,1153058409375604949),(1797,29139004497928),(1799,1085487370991141009),(1814,391858251249369095),(1822,17181941823),(1829,16711950551),(1830,16712007905),(1841,1130524467044843668),(1849,7583670304),(1857,16980492513),(1862,47833453633555),(1879,47832447107091),(1880,1648378493358686247),(1884,131956697145449),(1894,3020103697),(1898,1022438075987951764),(1902,30829305680793252013326340),(1915,222105040134176),(1916,4058752127205888016406),(1924,30225101070441715888963590),(1933,391847256133115929),(1937,1071984270166999175),(1941,463904850171043881),(1944,116561924366485),(1945,391843405828792327),(1974,2089231806845364757556692634509333),(1976,3959857188),(1988,7583809577),(1992,1842020078028251140),(1993,8389492795),(2005,123709488275639),(2010,240189082819664412155060797484),(2014,468430991934283783),(2016,55529028624425),(2021,391835709247488007),(2024,6612323053149434420283905973493782),(2034,52232909922372),(2059,98530332310453589293457414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753221 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161be837b0169 0xb5a00bc2d304f5 0x1ac48e40198262 0x7f43ed401d939a) (w 0x28f41a88016804b 0x11c3d9401783b6 0x129c41c891b0d46 0xde01e8998806b)) (q (w 0x31fa01ecd550005 0xa9c3f740418192 0x11e42c885310ae 0xf62039c03d107e) (w 0xf9c6af83f70c42 0x243426e836f0e32 0x14da03cc5150d0a 0x1da057c535026a))) (q (q (w 0x101c26d8533099a 0x201c0c480af0846 0x1a3c1bc86c100f2 0x1a146e887d503b6) (w 0x273c03bc8590006 0x20fc03988570fde 0x184c01e866f0dae 0xdc4b2407390a6)) (q (w 0x23d41788a7c806f 0x1af435c8091082a 0x1dc1ca4079992e 0x184c41f81db10ae) (w 0x1004558879e80ef 0x13ac29389f3100e 0x14dc29a862d09aa 0x2be42c84830006)))) (q (q (q (w 0x1e54057845f1769 0x180c4ed82790e82 0xdec35e86bf0cf6 0x216442e806306f2) (w 0x11c0ed8077139e 0x1cc54d883f0fde 0x11e4298613007a 0x23d4352820b0551)) (q (w 0x3240a94073871a 0x2be6a087ee80ef 0x201a058c0470006 0x377408f87d503c6) (w 0x262452988cd0832 0x114c6e8838b028a 0x2d618480030d0a 0x72446f81911105))) (q (q (w 0x23341d989850c06 0xe2c0a2898914a6 0x2d444481191026 0xc22986850612) (w 0x2c40ed8613008e 0x214c023866f046e 0x283453a8ac8808f 0x33bc0d240b19566)) (q (w 0x144c040806700da 0x1fba05ac2f71b66 0x13ac18d40d3807a 0x2fc42b40db956a) (w 0x20fc4b28913019a 0x2752072c1db10ba 0x24416786c11526 0xde411186150866))))) (q (q (q (q (w 0x2d44628a6f07b2 0x72c086814b05ee 0x33406e83e7017e 0x24644b2880d0192) (w 0x39443c884510fe 0x52402380030162 0x2c400140b581a6 0x3961d684b6817f)) (q (w 0x11c05fc0bf10b9 0x3be6ee892881d7 0x40e10985c304e1 0x26e384809b10a9) (w 0x189424183d9124a 0x26a08dc00307ce 0x46c1e0800f01ca 0x114c24188070f16))) (q (q (w 0x36c41f86250006 0x11c075885703b6 0x26e42980b501a6 0x213448c8d69102d) (w 0x13543be8804816b 0x3960c282d51582 0xde4360867b0d55 0x2c7c08980e5118a)) (q (w 0x104c20c8e83016a 0x128c22986a70886 0x3eac00180d3008e 0x26ea05ac0470006) (w 0x3c1d687dd03d6 0x201c4a48731027a 0xe7424b885710ba 0x25b442c84a31546)))) (q (q (q (w 0x104c20c8e83016a 0x35ec22183d3130a 0x11c58f84a30d4e 0x34fa023c00308a6) (w 0x129c2378d7514f2 0x114c6c240b588a6 0x26a412640d38006 0x1a146e88bf70fa6)) (q (w 0x2fdc02040e58006 0x374448981150faa 0x2164342883f03b6 0x1060018a79008e) (w 0x76c04e81191009 0x212c06980e481d7 0x12841bc8113118a 0x10430d83bf0772))) (q (q (w 0x1fbc22980eb0a2a 0x214c0238003016a 0x2d60ea80da8083 0x2dd414480b701da) (w 0x1fb44cc89650b2a 0xc23087ff0fea 0x2de33786d70afa 0x1764113867b10bd)) (q (w 0xde406e835101a7 0x26644e7896503b6 0x2dc41f885910ba 0x36e020803d008e) (w 0x3961ca814b1189 0xa24072837901a5 0x259406e859516ea 0x21ec422887f1332)))))) (q (q (q (q (q (w 0x11c01e80b701b6 0x10633780410dae 0x2ac462e8b310aed 0x88c35040b78b72) (w 0x44c4628a6f06f2 0x114c30d83bf0942 0x31469e40d38006 0x114c05b868b09a6)) (q (w 0x1fda05bc5530006 0x1fec66880b7135a 0x128c6ba81370ffe 0xc020804708a6) (w 0x13ca05bc03d107e 0xc40b895307ce 0xfb4393843e818b 0x35d428484810a86))) (q (q (w 0xc22980410946 0x26cc40740db808e 0xc4098953135a 0x3ac0f280da81d7) (w 0x246406289650192 0x128c6ba8137016e 0xc020804708a6 0x30400740b7907e)) (q (w 0x3ae423c89b307b2 0x128c6bd8d75016e 0x11c22984830082 0xf140bb40418006) (w 0x27fc57b84a10696 0xc0578040816f 0x114c4e880b6815f 0x6ca060c003008e)))) (q (q (q (w 0x3160858c5d0752 0x29e402080af0182 0x27fc08f88070006 0x3060238041015e) (w 0x257400785fb02f5 0x12841c48947078a 0x1a142298af7016e 0x47c40680c514f2)) (q (w 0x11c4ff8a790182 0x8dc0018041015e 0x2622057c0410cde 0x11c22980af077e) (w 0x1047d580410006 0x82c14340418006 0x2be07d80c70f02 0x29604681b10149))) (q (q (w 0x29442c8c4310a5 0xf6421e829b09a6 0xea401580271afa 0x2bc00789b3113a) (w 0x16546c286f10ac6 0x1a14020804708a6 0xf62015c00314f2 0x24dc3cf800f0752)) (q (w 0x201a052c78b07ce 0x214c42e80af816a 0x11c2298d85014a 0xae01580030082) (w 0x1b403e82f10141 0x4f420f800f0882 0xf040db81bd11ea 0xee41df84a10c36))))) (q (q (q (q (w 0x114c023802b0c36 0x35d42fc402b8006 0xac22984a31af6 0xae00180470082) (w 0x2592020c0b110b9 0x11e4cc80b50302 0x1762036c9d114ad 0xfb406483791cc6)) (q (w 0x192c4b289cf0a26 0x1b41ec85f3013a 0x2fc41f80d3008e 0x16f42be80b108c2) (w 0xa1c14487af0006 0xac1db86110d66 0x2ec453740478136 0xdf41bd82230e76))) (q (q (w 0x7d400d80e504de 0x21143fa899912ca 0x1ebc1438289008e 0x16f46aa83b70d66) (w 0xc015809b0c22 0x14ac04283d8808f 0xcac22c86690bb2 0x1e2c1f386a5001e)) (q (w 0x25b440384531b0a 0x82c2298d85016a 0xedc30886b3050e 0xc01580b10b7a) (w 0x2c4023809b10ba 0x11e42980030056 0x1b640380b510a5 0x31b464289af15ed)))) (q (q (q (w 0xa1430b823b1246 0x15342c240858b86 0x1b0418886030d62 0x241c04289d5050e) (w 0xc0158453128e 0x2142f6820e810b 0x15342a788870b86 0xac058888d1606)) (q (w 0x5144c483b30716 0x215a042c00308a6 0x6c0d6855b1606 0x3dc448f867f1f26) (w 0xe541578351177e 0x72c1c5832f0736 0x71c1d9802b0c4a 0xc2298989130a))) (q (q (w 0x11c04281450716 0x216023802b0356 0x214c55582b30fdd 0xac058862510ba) (w 0x11c19780031a82 0x273c429409b810a 0x165c3f78c6d06f2 0x167c04d861113fe)) (q (w 0x11c6a0802b010a 0x25b431f40858006 0x3c08786ac8137 0xc2c0a3809b027e) (w 0x11e0018047010a 0x21a042c1b70755 0x2c7c37b80850b7a 0xc01580470d9a))))))) (q (q (q (q (q (q (w 0xac01e8a408057 0x216429804790b2 0x212002c005155d 0x2152020c0030082) (w 0x3c08289b910c6 0x129c24d8d7b025a 0xac00184530fde 0x1441f40858082)) (q (w 0x2622042c0850056 0x1f5439a81e305ea 0x114c51e82d105c6 0x21e4038d410fde) (w 0x21c4e783790569 0x2146a087ef11ae 0x214c020802b0006 0x76c2ab80a88083))) (q (q (w 0x21646aa87ef053e 0x217434280b116d2 0xac0018483107e 0xbc54240858082) (w 0xac042885d0f32 0x133c16540858082 0x23c55883d90aa6 0x12840e3841d130a)) (q (w 0x27340be408788a6 0x230c043409b83c6 0x3c6c281430942 0x114c44981e30136) (w 0x1f52043c3e70f16 0x201c043809b9006 0xa7c0238003016a 0x10401e84830fde)))) (q (q (q (w 0x106429802b010a 0xac2cf805f16d1 0x178c42b40478082 0x25b423d8cd11aea) (w 0x20fc01e87ef000a 0x128c2298d7b0056 0x110c1d98b1f0226 0x3eac02380030082)) (q (w 0x36ca015c0410006 0xadc7c4403d83da 0xd9c42d40419b62 0x16e42ba404789aa) (w 0x21626a838080bf 0x41a043c5c50ce5 0x11c42e885b010a 0x2164d58854808f))) (q (q (w 0x321204ec5a50221 0x1af4243866301de 0x2c1c581450b76 0x2c42b40a18d92) (w 0x2aa2054c85b014b 0x33ca05bc00b04aa 0x2fe25682c90cd6 0x1522060c94d1599)) (q (w 0xdfc2a089e50a22 0x316254800b0d96 0x3142a088d90181 0x214c060c4a90d96) (w 0x11e42d804709aa 0x7c420b818b0411 0x1b3449a83d8818b 0x2102063c1e50722))))) (q (q (q (q (w 0x662069c82f1e56 0x36424440db85d6 0x290c2148a7881cb 0x201c0f1807881d7) (w 0x21644a180e50faa 0x11c34286c301df 0x216c252884f0016 0x1fbc427825f0fde)) (q (w 0x12a4429885b094a 0x17dc47a410590b6 0x45664487ee820f 0x216c254810510a6) (w 0x4662e28670820b 0x3ae342845301d5 0x46407580ef109d 0x1fbc00586850d86))) (q (q (w 0x2164468832081d7 0x41402380eb10ba 0x2642075c11510b6 0x214a077c77703ca) (w 0x3ae42d80eb1c96 0x3764082c71b10b9 0x216c2568047117e 0x95433b411581d6)) (q (w 0x46e256800b017e 0x34bc256813302c1 0x46c41f800b10ae 0x3ae42d80eb022a) (w 0x45613782531411 0x213c50c8a4510b9 0x47e12f884e8237 0x34a08dcba30235)))) (q (q (q (w 0x3ac42d86c91c7a 0x34c070848881a7 0x11c075811b1746 0x216c07580a110b6) (w 0x216c0758ba3023e 0x11c5718852808f 0x1fbc42d80eb0d92 0x11c3648cd2808f)) (q (w 0xdd2023c85b01d6 0xeb42bc829d0052 0xa645e800f107a 0x1cf2050c5d518a1) (w 0x17540508b150406 0x17e2a9805e8143 0x31e28483e7018d 0x58a069c6cd0eb1))) (q (q (w 0x78454c80e1916e 0x10f2075c1010262 0x83420b80330752 0xce178808d00fa) (w 0x1f6490867f12cd 0x7a42928a0b0d39 0x115423d408d8962 0x258407c86fe8237)) (q (w 0x1b8c25881ef103e 0x3d437441258202 0x214436187ef100e 0x213a093c85b008e) (w 0x238c6ec412d9bb6 0x11c42880f1024e 0x294a093c85310b6 0xc441898269032a)))))) (q (q (q (q (q (w 0x2dac1c581310cca 0x3d43f741358016 0x13ac38d40f590a2 0x4dc52c88d0826f) (w 0x1344471885903aa 0x216c02380f510a2 0x3d6093885d100e 0x20fc09a88d70fdd)) (q (w 0x216c42e880701ea 0x214207ac853024e 0x39c5234127808e 0x49c09ac85b10ba) (w 0x2154495884e826f 0x215c365808715d2 0x4dc52c885b0016 0x4de07a8859039e))) (q (q (w 0x234421b876d0fa9 0x2154365837f12b2 0x1fbc4748135001a 0x214407a852910b6) (w 0x201c42c8047026e 0x3d645b8ae6801b 0xe5409ac379190d 0x4de42981db10b6)) (q (w 0x42c03d803306e9 0x4de09b885c8067 0x1fbc238810101e9 0x3442880e711ca) (w 0x25da07ac047026e 0x12cc09cc1e1009e 0x4dc07a87ff0202 0x214c51f885b001a)))) (q (q (q (w 0x4040f08b5e81eb 0x20c209bc7ef107e 0x14543f781010d86 0x3d400680e711ca) (w 0x2174023885b10a2 0x11c18b885081eb 0x4e207ac85901ea 0x6742f841398202)) (q (w 0x12bc36881190762 0x6742a241198f22 0x12bc368850f0ad6 0x1e4408c850b04aa) (w 0x3d4427885d0016 0x216c023885101ce 0x8c34840f5801a 0x8e0858215075a))) (q (q (w 0x267a085cd1d14c9 0x8c10a83ad09aa 0x28442a85c50047 0x2152050c4610d1e) (w 0x2842cf85a10046 0xbe441f8a990216 0x1a3c006885b0ede 0x148c29081db01ea)) (q (w 0x3d429c81270152 0x42c28380328047 0x1a3c00681e31532 0x20fc29984d501ea) (w 0x374405487d5054e 0x216442981db0046 0x8e42c8853147e 0x4e43f74033969e))))) (q (q (q (q (w 0x28600680230066 0x2452085c5390f39 0x4dc671810b0a5a 0x1232085c2e50a42) (w 0x263a08ccb79012e 0x46422687bd084e 0x20fc67189651332 0x42c6e887d5052a)) (q (w 0x215449f83d90802 0x22b45c982e50306 0x3d442887ef0202 0x1184011804710a6) (w 0x3442d80a10066 0x159442d402390b2 0x1f52011c00d0046 0x47c42940338e66))) (q (q (w 0x28607a80230d1e 0x42e25c88d10fed 0x213c42a85c51045 0x214c07a802310b6) (w 0x4642ea83608233 0x46642980f50046 0x3a406a8ce3043d 0x164206ac4e31522)) (q (w 0xcd40ba800f0716 0x20fc6e887d50262 0x138c54880c901aa 0x214408c884f0fde) (w 0x3402380a110a6 0x28642c802301ea 0x1afc3328da9124d 0x1b2c624838b0a8e)))) (q (q (q (w 0x8c42740d58016 0x13540f280d48047 0x216c0118a17142a 0x159c07a80a1001a) (w 0x20da006c0a110b6 0x16ec1ec8ab11daa 0x8e36482430716 0x28629181d316c1)) (q (w 0x216c00685c70ce5 0x356006885b0d92 0x20da074c4af0925 0x215207ac3d91562) (w 0x2c6c41f41199a2a 0x2a605480d5024e 0x170442986d51c05 0x4de1ff83d8823f))) (q (q (w 0x377a072c4f101c9 0x206a09cc9b10c2a 0x8c42a85a50f6a 0x24dc1ed80a50192) (w 0x217406a88d7100e 0xe2c2dd83d91566 0x216c05486c90486 0x8e09381db001a)) (q (w 0x2041d181370109 0x26d457c87610872 0x201c49b802313de 0x2acc42e8bb911ae) (w 0x90c2dd83d907b6 0x29406a81270716 0x216c05486c903b6 0x382a011c84f001a)))))))) (q (q (q (q (q (q (q (w 0x15940f5880715f2 0x216c36480d501d2 0x213c0118853001a 0x34c07288068047) (w 0x2864054800d10a6 0x8e011812701ce 0x2aa43f740858fde 0x8c42d800d0b8e)) (q (w 0x1b3c09640a9909e 0x217442d800d010a 0x2aa42e0885481ab 0x35404280a5013a) (w 0x8c472800d10b6 0x1512011c84f0152 0x1ddc0f784b50daa 0x216a04ec1ef1616))) (q (q (w 0x214c502800d0232 0x11c428802301ce 0x12d436a809c808f 0x1f2c6648854813b) (w 0x27425a8add0046 0x216c0068085008e 0x247c3b98c02801b 0x11e6f188bc8047)) (q (w 0x2162c289e90b0d 0x21204ec23b0685 0xba41c982d90c4e 0x7c40840858cb6) (w 0x17c00f880e8153 0x217c34a85d30152 0xc7c191865703ea 0xe2c66b824c803f)))) (q (q (q (w 0x103202fc1f10a12 0x10dc055837504fe 0x2a60f2823f0a0e 0x3db206ac69f1f11) (w 0x8d442640e585fa 0x466547883a81d3 0x10bc4b4813900a1 0x14636689930b6a)) (q (w 0x392093c02b0019 0xe544cc828b06f6 0x32ec0ed89650736 0xbac572412d85fa) (w 0x4f628188508273 0xa09fc00d0056 0x2174006813f08c2 0x52e01588508287))) (q (q (w 0x320a7c02b1015 0x57402b41598296 0x2594489837b019a 0x15e0ed8351139e) (w 0x215c25e88c10bb1 0x300c06484d50d1e 0xabc02b8bbf123e 0x273c51e835106f2)) (q (w 0x564241800303b6 0x340a185290cde 0x56e273857080af 0x586291848b0a69) (w 0x3e4432c89bd02ad 0x56c38b835311f2 0x33406e84e709b2 0x283c34b40dd82c2))))) (q (q (q (q (w 0x3742d182b282c3 0x3409681db02ba 0xabc5df891f1806 0x273c51e8351025a) (w 0x50c02b815903b6 0x2a40d0804680af 0x142402f8507086e 0x1f541f381e51532)) (q (w 0x1a3c42b8807107e 0x11e00680030e66 0x11c0c180d9003d 0x21418f401f90a6) (w 0x169c41d891f0232 0x9fc4004047801a 0x141c21b80ab07f2 0x1f541f38a990a12))) (q (q (w 0x3243478807107e 0xc023885301b2 0x7e0068733003e 0x3b744ed86551c59) (w 0x11e1be82fd0246 0x206404a860505dd 0x169c2c080e513ce 0x5544ce80cd008e)) (q (w 0x25941bd837d14de 0x246478d811d114e 0x3400f82fd1332 0x215c1008858803f) (w 0x201a02fc853008f 0x36442c8085818e 0x20fa04ac00d0006 0x216440380a981a6)))) (q (q (q (w 0x214c04a8965069a 0x52c0a18057003e 0xfa4012401f801a 0x962d887710fd6) (w 0x7c0ac800d0096 0x20409b404b8286 0x13f4284839107b2 0x1f54403843b03e2)) (q (w 0x12c42a8619069a 0x34001801f10b2 0x22ec2478e008097 0x197418081130dd6) (w 0x2a4418f80d514fe 0x342d98fcb1076 0x19a4014405785ca 0x88c47e83430282))) (q (q (w 0x2a6402b815104ca 0x29647c4883f06f2 0x189434782e5000a 0xc2848b9310aa) (w 0x16cc1a6880703ca 0x7c00681590096 0x9400640058286 0x50c00b8852804b)) (q (w 0x5e0ac8005003e 0x5c014ca3f10a5 0x163f7801f000a 0x175434180c91075) (w 0x7e5c1800c802f 0x214442b8d5d0009 0x23441f404b90a6 0x5a02bc853000a)))))) (q (q (q (q (q (w 0x120c07488471702 0xa00bc625001a 0x2360068005011a 0xc25889ad10a9) (w 0x21740028853001a 0x17c0468017003e 0x214c00180010962 0x5e006804b000a)) (q (w 0x16642a283070b19 0x1e141228f2319a2 0x7a4258810112de 0x234c0f484b102ce) (w 0x26cc2a985b90906 0x12c0028853002e 0x5e42b800d0006 0x20fc4ff8df70009))) (q (q (w 0x140a481a8803f 0x442e804b802e 0x7c00684610afa 0xc7a00fc00d0296) (w 0x140a4831d012e 0x2362d689ac80bf 0x17e17e812100bd 0x6c00281490ad1)) (q (w 0x25617e831f063a 0x7e00f80030019 0x1d043b7815b0b6d 0xdec13c85230a42) (w 0xb7404f8037012a 0xbf400281491976 0x2174230804b01c6 0x1c1201bc00d0002)))) (q (q (q (w 0x23440c8f0901a2 0x151421086cd10b2 0x3423081490a86 0x7a44b284b105fa) (w 0x366439f404b800a 0x14240b08c03100e 0x32ec7de804b09aa 0x26644b2801b05fa)) (q (w 0x12e36684928037 0x7c0f4801b0c26 0x3400284b1002e 0x5e006800110ba) (w 0x6e36684b109d1 0x52c01b801710a5 0x3ac4034017801a 0x5c00280b5107e))) (q (q (w 0x442e801700ae 0x7c0298851001a 0x5e006802b001a 0x4f442e401f8eda) (w 0x34093803788c2 0x2264357800e80a7 0x2d40a780ed015a 0x1f6443781f5066a)) (q (w 0x25944018fc11332 0x49c00281491b72 0x5c0068ce308c2 0x2cc12b8fd080af) (w 0x1dac2918dfb14de 0x9e404a809703f6 0x2abc4b2831d016a 0x2fb467180050292))))) (q (q (q (q (w 0x118402b801705fa 0x1c5202bc83f00a6 0x21bc6c881e9075a 0x5c0938db910c6) (w 0xbf400284b1001a 0x1b8c3db880e811b 0x33fc0b6800f004e 0x1e3c05680d10e16)) (q (w 0xdf41bd899903ea 0x2abc4b28db910c6 0x214c258800d002e 0x214c029808d000a) (w 0x225c0b6402780ae 0x7cc67e896f02ce 0x1254402801f0fa6 0x15c42984b1004e))) (q (q (w 0xb5408d4027800a 0x8c06484d5074e 0x14258891f1806 0x3401380028047) (w 0x29544ee83d8804f 0x23676a829c80af 0x10e42f583a71a35 0x214a00cc0190a26)) (q (w 0x6204ac0170136 0x1401388590716 0x106c54986448033 0x2f1c5ad84330492) (w 0x25204bc6111326 0x9442a40198032 0x340ac8007002e 0x201c0298019004b)))) (q (q (q (w 0x20404683748033 0x1e6c16b89371562 0x140808a070262 0x189436b8095004e) (w 0x3e241bc80010cde 0x56400c8a590396 0x944038017001a 0x8e41c9401980a6)) (q (w 0x1eac022834b06f2 0x258400781250cd6 0x142407c83ad08f6 0x5c01381010dc6) (w 0x201c00280190962 0x14258886310aa 0x640298017001a 0x405a885c8033))) (q (q (w 0x214c00681590032 0x2164002801b004b 0x1046688d56808b 0x21543ea8023062a) (w 0x29641bc81cb0262 0x9c197801f1f12 0x1401284b10222 0x64029804515b6)) (q (w 0x15cc0ac4019802e 0x4fa00cc019001a 0x17c537401f88c2 0x1f540f68097107e) (w 0x88c05a8803100e 0x49c5b48b23178e 0x7c42e815908c2 0x1400b800d0032))))))) (q (q (q (q (q (q (w 0x5c00680190f82 0x2da40288b22800b 0x214c00b800d0032 0x643e08127000a) (w 0x340018017001a 0x1401a8cd2800b 0xdc42e802b10b6 0x216c2598dd8801b)) (q (w 0x336a006c85d001a 0x25b41ca81530482 0x5e01786b50192 0x1fba00cc0751191) (w 0x40a5400d801a 0x19c081401f90ba 0x8e00282ed047a 0x2402012c10f1371))) (q (q (w 0x216a013cba7020e 0x9044b64035803e 0xc2c00886b514f6 0xde00285c50426) (w 0x252a020c6c31559 0x4d44b840458b8a 0x1b0c44d880703a2 0x14022804110b2)) (q (w 0xd442e800d1bde 0x9b40268168801b 0xeb414c800f00d2 0x28b436c830d06ee) (w 0xcb448b8329092a 0x34347891b0962 0x15d201ac0050426 0x141e640418ef2)))) (q (q (q (w 0x2ac449b82c0808b 0x201c04583e7045e 0x84c4858917016a 0x3401a88531236) (w 0xf47074035800a 0x1140078065093a 0x246c449801d11a6 0x7600283e703c2)) (q (w 0x3405a88070136 0x398c30e8ca2807b 0x15c55889370d4a 0x23d2026c00507ce) (w 0x186c1dc86b90112 0x24c3ea8857009a 0xf436b88591006 0x1a3c05a880703c2))) (q (q (w 0xd40a585291236 0x1a4201ec005001a 0x7a40b288d3075a 0x35ac2e781f500aa) (w 0x246c347857d06ba 0x3442c82e50962 0x187c00c404d800a 0x209c3b1878d0cd6)) (q (w 0x12c44a283d90a12 0x142a989091236 0x24455f83148033 0x1db47c487d506f2) (w 0x7a43598019100e 0x216402688570c36 0x12c44a283d90036 0x214c00289091236))))) (q (q (q (q (w 0x1fbc42d8035007a 0x1c6428381388033 0x7ac26e850901ee 0x3ec1944035800a) (w 0xd943d7403d861e 0x141098103100e 0x2f6c757822310b2 0x5406480551e66)) (q (w 0x76c05a8d4702ae 0x52c08e800d08c2 0x13642980050032 0x2f6c227848f080d) (w 0x1fc0ab80151e66 0x1f240ed80b51a8e 0x342308005023a 0x214c02680190296))) (q (q (w 0x14633488f6809b 0x28d2012c0050049 0x3ccc373873f1d9a 0x5413e85d70196) (w 0x201c0e78da502ae 0x52c42c811d018e 0xd2029c04d0032 0xcc01ac3e7086e)) (q (w 0xce08e8049100e 0x6402680530296 0x1401e404990b6 0x3a342479016807b) (w 0x1d9c4f5844f1d5e 0x1ed40ec873b023a 0x1362eb827d002a 0x2144294053823a)))) (q (q (q (w 0x15e02981cf03b6 0x3402b805b10b1 0x640a5805303b6 0x13da00cc85b0092) (w 0x20fc3f7891b113e 0x20fa024c019000a 0xaf452440198032 0x14e120826f04e6)) (q (w 0x335200bc005002d 0x300c29b869307c2 0x8bc33d88c109aa 0x22b41ec88c90556) (w 0x155c31284bd127e 0xc2c03a84830292 0x3401781d909ba 0x12400c80170296))) (q (q (w 0x109202bc0050a52 0x17e002830b048e 0x6400b80571911 0x34c42940578092) (w 0x5c0178057150a 0x15e00280490032 0x353a033c0af0019 0xde43ea89b119a2)) (q (w 0x201c4298d9b0eda 0x5c1af885900ce 0x216c024801900ae 0x1426e8074802f) (w 0x360c0a6800e8033 0x9600b84a5004a 0x2142024c8d1002d 0x36ac2ba4025804a)))))) (q (q (q (q (q (w 0x1a3c4988787074e 0x6202bc005001a 0x1400b85c100a2 0x329433080f48033) (w 0xf9c00c88c9187a 0x6600280170d92 0x14600b8a4b0fdd 0x1374352802300ad)) (q (w 0x3c52581a7021a 0x17142b68213007a 0x5a011c005002e 0x1dc02b403d9a2a) (w 0x144012811d007a 0x84c23a84af0046 0x1400b85c50092 0x4742bf4023907e))) (q (q (w 0x246c1ea809a8093 0x14601180050fde 0x5c028856710a5 0x5c337846111ca) (w 0xf6c05089c280a3 0x13ac2dd8a0707b2 0x124403837906fa 0x76c69c827d0032)) (q (w 0x144364800d023e 0x29400b80250046 0x144644800d802e 0x15941af40198046) (w 0x5c00c885910a6 0x20fc0118051001a 0x5e01b8016801b 0x23fc09d87cf001d)))) (q (q (q (w 0x66002830b0716 0xbc1cc8379132d 0xe8442c82e5000a 0x3400b803d0616) (w 0x1bc479400d800a 0xc42d4017801e 0x960a5885a8047 0xa01bc00d109d)) (q (w 0x14642d803d801a 0x1447b866900e9 0xa64150804080af 0x10600282131412) (w 0x19e00281e30939 0x1d642c8d1500a1 0x1400680990659 0x214424287ee80ef))) (q (q (w 0xdc028885d01ce 0xca40648a5c80ff 0x9cc15d8287061a 0x5c0348a090082) (w 0x1714109800b145a 0x29643f7800500a2 0x10601b807500fe 0x1410985c500ed)) (q (w 0x3f408483c680ef 0x1407f80a7043a 0x3c46981be80ff 0x1a9447a808f00fe) (w 0x3fc19a80a3031e 0x7543ea8807000a 0x2822020c04103ba 0x12e4175878b0a0e))))) (q (q (q (q (w 0x171403b86770d4a 0x1fe002800d0426 0x2066c08d970a91 0x2172020c0410fdd) (w 0x216002807706de 0x21403f80c30f75 0x1d40a486250a52 0x1fe01b80510082)) (q (w 0x252c13b89df0229 0x84c2e2807700fe 0x1040ed80510016 0xdbc0134077800a) (w 0x14028885d0d86 0x1d8402c8bc8804f 0x37c06783a51ade 0x108c47784c91fca))) (q (q (w 0x11dc3208bd90a6e 0x217202cc1db09c6 0x213c02c80271426 0x144294855700ee) (w 0x3402080750c4a 0x141924027907e 0x16600283288083 0xcb203ac0050a01)) (q (w 0x1426e4077800a 0x21600280f280ff 0xc3a044c005021d 0x14185408d800a) (w 0x246002830c811f 0x178204ac00506dd 0x142fe4097800a 0x26e002863e8133)))) (q (q (q (w 0x16fa04fc0050d49 0x1435b40a1800a 0x2ae00286e48147 0x1d0a056c0050de1) (w 0x143c540b3800a 0x3360028ad48187 0x1142067c00517b5 0x1414f40d1800a)) (q (w 0x36600287a681ab 0x11b206ec0050f9d 0x143f440df800a 0x396002882881c7) (w 0x227a074c0051125 0x140bf40eb800a 0x3ce00288c881db 0x177a07ac005119d))) (q (q (w 0x1447040f9800a 0x3f6002841081f7 0x23aa080c0050f2d 0x145694103800a) (w 0x436002896c820f 0x13fa087c00502e5 0x144854111800a 0x466002882c822b)) (q (w 0x246a07fc00501fd 0x14016411b800a 0x3de00280f6805b 0x273208fc0051209) (w 0x1438c4121800a 0x49600288a88247 0x842093c0050425 0x14017412d800a))))))))) (q (q (q (q (q (q (q (w 0x4c6002820a805f 0x9aa09ac0051459 0x140084137800a 0x4e600286b48023) (w 0x22a09dc00513c1 0x141a2408b800a 0x50e0028a68827f 0x51a084c0050211)) (q (w 0x140394147800a 0x1600280a680e7 0x214a043c6d5010d 0xac42d40a7804e) (w 0x239c33c885a829f 0x29c0068003004e 0x53a013c8590fde 0x81a0a8c0a70e92))) (q (q (w 0x54e0a880a7001a 0x15a079c63901e5 0x24d407981251e62 0x213c5088807001a) (w 0x170436a8851001a 0x9c0a8815310b6 0x2342013c859014e 0xa1a02bc00d0972)) (q (w 0x33c442d40918122 0x54605381258fde 0x21a20a9c08d001d 0x8c445941558006) (w 0x5760eb8e7282b3 0x1d4c5438a3708cd 0x14bc0ae827902b2 0xdec1be844701ce)))) (q (q (q (w 0x36c04f415983ae 0x3934053407b80f6 0x1ff20aec0510b8a 0x4ac28f41618006) (w 0x2040a688f50062 0x12a4077403181f2 0x3401880c10d96 0xdfc36584a90016)) (q (w 0x8406080270c4a 0x8602880a7070e 0xc6028866f02a1 0xde435f86031df1) (w 0x8b4428811d0092 0xc436586251a5e 0x9c0ae800b0042 0x2c42b8051014e))) (q (q (w 0x14a010c83f00a2 0x1fc408c80278b86 0x44093800d10ce 0xae2018c0210272) (w 0xbc09c80c9011e 0x4d400740498042 0x146010812701d6 0x20601081470fde)) (q (w 0x167c029805102c1 0x49c006866f000e 0x29e42880210022 0x1ff4447802700a1) (w 0x9e0108011024e 0x1443fd80870215 0x29c01385c500a6 0x342ab80310102))))) (q (q (q (q (w 0x1240108011024e 0x21d43a6887c804f 0x12602480808063 0xd02040c037035e) (w 0x4e4064810f14ba 0x20401380490042 0x4e40648031006e 0x9e01b80490042)) (q (w 0x1a412080d70fc5 0x4409380eb00a2 0x251c3f140318042 0x23c07180e5023e) (w 0x2052040c0210272 0xc43fe80811422 0x34013803d10ea 0x15a013c0370092))) (q (q (w 0x171402980510092 0x840138011024e 0x4601385c51c9a 0x345a980e3128d) (w 0x2cc12880bf0042 0x51403a809b11fa 0x840a78011021e 0x9dc128400d90a2)) (q (w 0x284072894e804f 0x3c400c838b0012 0x43c047800d006e 0x2154004c0110042) (w 0x40c06f800e801b 0x22409680588023 0x3c09680768033 0x9040864021823e)))) (q (q (q (w 0x2a82018c09b068e 0x36201bc00b04aa 0x16f413a813f0122 0x1260558220807b) (w 0x217442c80830fdd 0x14e481888e80a3 0x1da02bc66b1729 0x123c1de40758262)) (q (w 0x46c027816680ef 0x162027c1e90962 0x42024c0090092 0x2c06e8343004e) (w 0x2c44474011811e 0x40409d8056804f 0x39c0a540578012 0x7e42d801f02aa))) (q (q (w 0x20626c82df1241 0x2042998d3b1f69 0x9f43d18c45191a 0x2060ee85a30a9e) (w 0x1c406d88d502c5 0x78404580810faa 0x7c3f7849510a6 0x168c003815500fe)) (q (w 0x1fba038c025001a 0x1c40578853009e 0x940038155003e 0x1c641f800d0b46) (w 0x152a041c04f10a5 0x18437a86f302b6 0x1e8c0ab80150102 0x4742a781db188a)))))) (q (q (q (q (q (w 0x2162030c5a30a5e 0x18442980c70066 0x9f4147847c8067 0x73c55c8da50f46) (w 0xcc40385a30a9e 0x1c441f811d0a5e 0x7c2d1800702aa 0x2ad2003c025001a)) (q (w 0x114070401f8a46 0x216a012c1e101fe 0x30cc03e4007800e 0xe5a019c5b709d6) (w 0x334538404582b2 0xc2030c10d001e 0x23c00c8d1f011e 0xe2404e4007800e))) (q (q (w 0x1c0014031811e 0x4c40c68098800f 0xd1c1a18043128e 0x6406c80610482) (w 0x216a030c031011e 0x64c19d4007800e 0x45417d85c90c76 0x1bc0968019002e)) (q (w 0x4bc094838d0226 0x46c045802511a6 0x57c01240178012 0xf403780691502) (w 0x6600480030236 0x5c00c85950115 0x20c40380030a52 0x5e41f87ef0006)))) (q (q (q (w 0x214c3f7804f0005 0x442e8017016a 0xea00bc0030296 0x113c7468eaf091e) (w 0x543768039019e 0x4740ed8d4702ae 0xd405d87d48033 0x214c4038003008e)) (q (w 0xc23080070032 0x294200cc0170296 0x1d9419d865d00ee 0x32c01c86dd1dba) (w 0x36940ab85d7002a 0x1c08e8019039e 0x216c41f80170296 0x15540308002802b))) (q (q (w 0x10c08640178012 0x4c40208059031a 0xd1c1a18003128e 0x54047801713fe) (w 0xc179888a8007 0xe0038015011e 0x1e08d84b302d1 0x188a00ac003109e)) (q (w 0x9dc01686c10a3a 0x78446981b7019a 0x15c6ec816d0236 0x29cc005811b0966) (w 0xc003800319e2 0x41c4f98b3a800f 0x29cc428848510ba 0x12b40b480090006))))) (q (q (q (q (w 0x5e00a800310a2 0x214c004871d01cd 0x33c45398015002e 0x1c42740158006) (w 0x560998014800f 0x240018a730e39 0x1c00a8853035e 0x2162003c00319e2)) (q (w 0x2442a88570222 0x252c046808510ba 0x1bc0348137001e 0xc539800b000e) (w 0x29cc03a8710800f 0x4244af40158012 0x5e3e68b95180e 0x52003c0070fdd))) (q (q (w 0x2adc1c68473015a 0x21746ec86c3190e 0x114c00b40158006 0x2c252856f15b2) (w 0xbac14340178012 0x5600a884e8033 0x1a3c00b808912f9 0xf441cd40178a52)) (q (w 0x34e4340827d0a72 0x76c00b8851023a 0x1c41f800b10ae 0x540018a7310b2) (w 0x543bd8852802b 0xf0200ac84f0006 0x255409880410cd6 0x3ec04b87110042)))) (q (q (q (w 0x1b0c3428a73012a 0x29cc50980090006 0x6bc294846110ba 0x216200bc003002a) (w 0xb6001802594e6 0x2f5c007807b0041 0x30c0f1850700e6 0x138c294892d0faa)) (q (w 0xc5398015002e 0x1a04148400f805a 0x47469c823308ce 0x21442a785a1088e) (w 0x3c0068bd910ae 0x138c0ed80030016 0xb40038017002a 0x201c50f8012801f))) (q (q (w 0x1c016800f0292 0x20fc00b801509c6 0x1a3401f8018801f 0x1e43bb8507018a) (w 0x79421b854701ee 0x284402288070faa 0x392c365837f10a2 0x54005885310ae)) (q (w 0x3c0128625000e 0x50a003c83f0006 0xc404f809901ea 0x184427400f800e) (w 0xc003800b0aaa 0x3243a640138012 0x41200ac08f0222 0x118407e800f10d6))))))) (q (q (q (q (q (q (w 0xc01686250026 0x2142003c009000e 0x4944038e4b1422 0x19bc007801310a6) (w 0x9a001c0070006 0x2c443940078056 0x3c0588052801f 0x1e028885d000e)) (q (w 0xa007c01d0fa9 0x213c00780139006 0x3702007c8590fde 0x3c036401786fa) (w 0x1e429884f000e 0x1fbc003801b10b1 0x76c0264007909e 0x2400180d5023a))) (q (q (w 0xc171805c801f 0xb8c4c180d08033 0x6e00187470e3e 0x7677b8b511b49) (w 0x2a02008c38b0021 0x24dc279812300be 0x2403f88ad0716 0x1e6c0a08a808043)) (q (w 0x1f540f180210242 0x2d403f87b50036 0x20fc1c580af005e 0x1f0425e885d001e) (w 0x19bc015813d0296 0x214c42c80070292 0x383a00dc0030012 0x78c07480671b66)))) (q (q (q (w 0x35408e86da8043 0x82012c0090006 0x5c019402787ce 0x154013880709d6) (w 0x2c442e8d39004a 0x36f400c83b50faa 0x21542d2883f045a 0x214c00380d503b6)) (q (w 0x216400d885b014a 0x352a012c0090006 0x23c36480d90712 0x216c01280fd0022) (w 0x4600188590036 0x31c40381cf0039 0xc41f814b023a 0x7ac00c87d48037))) (q (q (w 0x2942d2822d0096 0x1c00d885b095e 0x20fc008885910aa 0x1f52003c0090006) (w 0x26c43b68cd11a9e 0x1c069838b100e 0x213c001801110b2 0x1940a98048800f)) (q (w 0x1fc2008c00300d6 0x380a00dc15519e2 0x2400586cb04aa 0xe408b401d8006) (w 0x183c758806304ca 0x298c3b786f50f72 0x132c36f8789084e 0x24c42a89f31916))))) (q (q (q (q (w 0x442e82e50c4a 0xc2d988530296 0x6003883f0012 0x243f780b710b5) (w 0x1c31280010006 0x245c680028003 0xbc52c8006804b 0x642780030002)) (q (w 0x46c258868310b9 0x9442a87ef027a 0x24000802b000e 0x400d8001024a) (w 0x401480068003 0x2f42a8401b8006 0x189400e885d10b6 0xe62013c01b000e))) (q (q (w 0x20fc05c802f038a 0x27cc42d814b00b6 0x14a40138855003a 0x1c17286250036) (w 0x213c00480030002 0x1f2003c4610003 0x76400b801f0b6e 0x7540738d3909c6)) (q (w 0x8a00bc0030002 0x7e4336401b800e 0x161c3038605187e 0x942ea854f045a) (w 0x17547c980010006 0x214c06a87ee803b 0x334c00fc0090006 0x8e00d84830d92)))) (q (q (q (w 0xc01180370035 0x392c241801f0012 0x14010401f8036 0x41c00987d50022) (w 0x343f78017100e 0x1600f885110a6 0x16002800f10a5 0x7c33a80ed0971)) (q (w 0x1c002801b0d92 0x240518846800b 0x3400e8858801f 0x216400a883e8023) (w 0x21444298011001e 0x4002801f035e 0x1412a801f149a 0x1c001801b0016))) (q (q (w 0x6c00588570012 0x1e00f8850800b 0x3e0028cf10035 0x13f407989350381) (w 0x201c3ea81f10876 0x1b540928a110032 0x169411680050cde 0x400d8007001a)) (q (w 0x740d740118006 0x2164000800d003e 0x6c00588570022 0x3c3c180050152) (w 0x1c223801f035e 0x95472640018002 0x1400d800b0002 0x90006)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h32 h36 h44 h58 h59 h64 h79 h92 h100 h111 h122 h123 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3943,(R u1 Z3 1),(R u1 Z3 1)⟩,Z901,Z1958,(R Z2804 u117 117)⟩,⟨⟨Z288,Z4141,Z288,Z288⟩,(R u85 Z1060 85),(R Z2169 u122 122),(R u57 Z3124 57)⟩,⟨Z498,(R u57 Z1245 57),Z2362,Z3415⟩,⟨(R Z669 u69 69),(R u79 Z1591 79),Z2610,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z932 u81 81),Z2011,(R u127 Z2852 127)⟩,⟨Z400,(R u85 Z1109 85),(R (R Z2222 u111 111) u123 123),Z3199⟩,⟨Z532,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3489⟩,⟨Z714,Z1732,Z2648,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R Z2062 u100 100),Z2898⟩,⟨(R u65 Z446 65),(R u85 Z1159 85),Z2276,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨(R u79 Z555 79),Z1384,(R Z2482 u111 111),Z3525⟩,⟨(R (R u79 Z772 79) u111 111),Z1809,Z2684,Z3867⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4115,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z1011 u28 28) u148 148),Z2117,(R u121 Z2939 121)⟩,⟨Z475,(R u32 Z1197 32),Z2340,Z3321⟩,⟨Z609,(R u85 Z1493 85),Z2560,Z3641⟩,⟨(R u79 Z804 79),(R u37 Z1908 37),Z2771,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z908 u17 17),(R u37 Z1969 37),Z2825⟩,⟨⟨(R u79 Z331 79),Z4150,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1076,Z2188,(R u121 Z3138 121)⟩,⟨Z502,(R Z1256 u17 17),Z2368,Z3424⟩,⟨(R (R Z692 u30 30) u142 142),(R u127 Z1597 127),(R (R Z2618 u59 59) u179 179),Z3745⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4030,(R u65 Z67 65),(R u65 Z67 65)⟩,Z943,Z2026,Z2869⟩,⟨Z404,Z1128,Z2255,(R Z3206 u122 122)⟩,⟨(R u79 Z539 79),(R (R Z1338 u92 92) u122 122),Z2435,Z3496⟩,⟨Z721,Z1756,Z2654,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,Z980,(R u57 Z2070 57),Z2907⟩,⟨Z459,(R u85 Z1169 85),(R u37 Z2287 37),(R u127 Z3295 127)⟩,⟨Z565,(R (R Z1392 u92 92) u123 123),(R Z2486 u111 111),Z3560⟩,⟨(R (R u79 Z776 79) u111 111),(R (R Z1814 u97 97) u100 100),(R Z2694 u100 100),Z3872⟩⟩,⟨⟨⟨Z175,Z4121,Z175,Z175⟩,Z1019,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨Z479,Z1205,Z2344,Z3326⟩,⟨(R Z615 u92 92),Z1536,(R (R Z2567 u58 58) u178 178),Z3647⟩,⟨(R u79 Z810 79),(R u37 Z1913 37),Z2790,Z3922⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,Z923,(R u37 Z1973 37),(R u127 Z2837 127)⟩,⟨⟨(R u79 Z335 79),Z4163,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1082 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3166⟩,⟨Z507,(R u121 Z1274 121),Z2372,Z3441⟩,⟨Z700,(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),Z2636,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,Z2046,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u1 Z414 1),(R u21 Z1133 21),Z2262,(R u127 Z3239 127)⟩,⟨(R u79 Z544 79),Z1353,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3503⟩,⟨(R u79 Z752 79),(R (R Z1761 u97 97) u100 100),Z2662,Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4104 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z985 u81 81),(R Z2086 u33 33),Z2911⟩,⟨Z465,Z1182,(R u101 Z2322 101),Z3302⟩,⟨Z576,(R u21 Z1462 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3611⟩,⟨Z790,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2699 u100 100),Z3901⟩⟩,⟨⟨⟨Z184,Z4126,Z184,Z184⟩,Z1038,Z2154,(R (R Z3099 u122 122) u123 123)⟩,⟨Z486,Z1220,Z2348,Z3352⟩,⟨(R (R Z642 u5 5) u15 15),Z1546,Z2586,Z3663⟩,⟨Z818,(R u101 Z1934 101),Z2794,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,(R u101 Z1996 101),Z2842⟩,⟨(R Z349 u69 69),(R u85 Z1104 85),(R (R Z2217 u111 111) u123 123),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z520,Z1288,Z2376,Z3470⟩,⟨Z705,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2644 u123 123),Z3757⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z962 u17 17),Z2053,Z2888⟩,⟨(R u1 Z421 1),(R Z1154 u151 151),(R Z2271 u100 100),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨Z548,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2472,Z3519⟩,⟨(R u79 Z761 79),Z1785,Z2677,Z3824⟩⟩,⟨⟨⟨Z149,(R (R Z4110 u36 36) u100 100),Z149,Z149⟩,Z995,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨Z471,(R u32 Z1191 32),Z2332,Z3317⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2547,Z3633⟩,⟨Z795,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2766,Z3908⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4134,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1044 21),(R Z2164 u122 122),(R (R Z3104 u92 92) u122 122)⟩,⟨Z492,(R Z1230 u96 96),Z2356,Z3375⟩,⟨(R u79 Z648 79),Z1553,(R Z2592 u122 122),Z3670⟩,⟨Z896,(R u101 Z1938 101),Z2798,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3944,(R u1 Z5 1),(R u1 Z5 1)⟩,Z903,(R u37 Z1959 37),Z2806⟩,⟨⟨Z290,Z4144,Z290,Z290⟩,(R u85 Z1062 85),Z2170,(R (R Z3129 u53 53) u63 63)⟩,⟨Z499,(R u57 Z1248 57),Z2365,Z3417⟩,⟨Z671,(R u127 Z1592 127),Z2613,Z3697⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,Z2019,(R Z2855 u117 117)⟩,⟨Z401,(R u85 Z1110 85),Z2250,Z3200⟩,⟨(R Z533 u15 15),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2387,Z3491⟩,⟨Z718,(R (R Z1734 u33 33) u36 36),Z2649,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4055,(R u65 Z116 65),(R u65 Z116 65)⟩,Z971,(R Z2063 u100 100),Z2900⟩,⟨(R u65 Z447 65),(R u85 Z1166 85),(R u37 Z2278 37),(R u127 Z3291 127)⟩,⟨(R u79 Z556 79),(R (R Z1389 u92 92) u123 123),(R Z2483 u111 111),Z3545⟩,⟨(R (R u79 Z773 79) u111 111),Z1810,Z2686,Z3868⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4116,(R Z165 u36 36),(R Z165 u36 36)⟩,(R (R Z1013 u28 28) u148 148),Z2135,(R u121 Z2940 121)⟩,⟨Z476,(R u32 Z1199 32),Z2341,Z3322⟩,⟨(R Z612 u92 92),Z1496,(R (R Z2562 u58 58) u178 178),Z3642⟩,⟨(R u79 Z805 79),(R u37 Z1910 37),(R Z2776 u53 53),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,(R u37 Z1970 37),(R (R Z2827 u53 53) u63 63)⟩,⟨⟨Z332,Z4151,Z332,Z332⟩,(R u21 Z1077 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z503,(R u121 Z1265 121),Z2369,Z3427⟩,⟨(R (R Z694 u30 30) u142 142),(R u127 (R u79 Z1598 79) 127),(R (R Z2619 u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,Z2031,Z2875⟩,⟨Z405,Z1129,Z2256,(R Z3207 u122 122)⟩,⟨Z541,(R Z1339 u122 122),Z2437,Z3498⟩,⟨Z722,Z1757,Z2656,Z3814⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,Z981,(R u57 Z2074 57),Z2908⟩,⟨Z460,(R u85 Z1170 85),(R u37 Z2290 37),(R u127 Z3296 127)⟩,⟨Z566,(R Z1393 u123 123),Z2487,Z3606⟩,⟨Z777,(R u37 Z1873 37),(R Z2696 u100 100),Z3895⟩⟩,⟨⟨⟨Z178,Z4122,Z178,Z178⟩,Z1031,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨Z480,Z1214,Z2345,Z3327⟩,⟨(R Z616 u92 92),Z1543,Z2579,Z3649⟩,⟨(R u79 Z812 79),(R u37 Z1915 37),Z2791,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3957,(R u1 Z36 1),(R u1 Z36 1)⟩,Z924,(R u101 Z1985 101),Z2839⟩,⟨(R u79 Z343 79),(R u21 Z1083 21),Z2200,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z512,(R u121 Z1277 121),Z2373,Z3443⟩,⟨Z701,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2639,Z3754⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,Z956,Z2047,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u1 Z415 1),(R u21 Z1140 21),Z2265,(R u127 Z3241 127)⟩,⟨(R u79 Z545 79),Z1355,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u79 Z753 79),Z1765,Z2665,Z3821⟩⟩,⟨⟨⟨Z139,(R (R Z4105 u36 36) u100 100),Z139,Z139⟩,(R Z988 u81 81),(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨Z466,(R u32 Z1187 32),(R Z2325 u111 111),Z3304⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1470 u30 30) u157 157),(R u121 Z2516 121),Z3612⟩,⟨(R u32 Z791 32),(R u101 Z1889 101),Z2753,Z3902⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4129,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1039 u92 92),Z2156,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z488,Z1221,Z2351,Z3353⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1547 u96 96),(R Z2588 u122 122),Z3665⟩,⟨Z821,(R u101 Z1935 101),Z2795,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,Z928,(R u101 Z1997 101),(R u127 Z2849 127)⟩,⟨Z372,(R u85 Z1106 85),(R (R Z2219 u111 111) u123 123),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z521,Z1296,Z2377,Z3471⟩,⟨Z707,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R Z2645 u123 123),Z3765⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4047,(R u1 Z92 1),(R u1 Z92 1)⟩,Z967,Z2057,Z2892⟩,⟨(R Z429 u137 137),(R u85 Z1156 85),(R Z2273 u100 100),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u79 Z550 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2474,Z3521⟩,⟨(R u79 Z764 79),(R (R Z1787 u33 33) u36 36),Z2678,Z3825⟩⟩,⟨⟨⟨Z155,(R (R Z4111 u36 36) u100 100),Z155,Z155⟩,Z1001,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨Z472,(R u32 Z1193 32),Z2333,Z3318⟩,⟨Z592,(R u85 Z1487 85),Z2548,Z3635⟩,⟨(R u32 Z796 32),Z1905,Z2767,Z3909⟩⟩,⟨⟨⟨Z284,Z4137,Z284,Z284⟩,(R u21 Z1046 21),(R Z2166 u122 122),Z3105⟩,⟨Z495,Z1235,Z2358,Z3378⟩,⟨Z651,(R u32 Z1554 32),(R Z2593 u122 122),Z3689⟩,⟨Z897,(R u101 Z1939 101),Z2799,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3945,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z906 u17 17),(R u37 Z1960 37),Z2812⟩,⟨⟨Z293,Z4145,Z293,Z293⟩,(R u85 Z1066 85),Z2181,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z500,(R u57 Z1251 57),Z2366,Z3418⟩,⟨Z672,(R u127 (R u79 Z1595 79) 127),(R (R Z2615 u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,Z2020,Z2859⟩,⟨Z402,(R u85 Z1111 85),Z2252,Z3204⟩,⟨(R Z534 u15 15),(R (R Z1336 u92 92) u122 122),(R (R Z2406 u15 15) u63 63),Z3493⟩,⟨Z719,(R (R Z1735 u33 33) u36 36),Z2651,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,Z972,Z2064,Z2903⟩,⟨(R u65 Z449 65),(R u85 Z1167 85),(R u37 Z2281 37),(R u127 Z3292 127)⟩,⟨(R u79 Z557 79),(R (R Z1390 u92 92) u123 123),(R Z2484 u111 111),Z3546⟩,⟨(R (R u79 Z774 79) u111 111),Z1811,Z2688,Z3870⟩⟩,⟨⟨⟨Z172,Z4117,Z172,Z172⟩,(R (R Z1014 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨Z477,(R u32 Z1200 32),Z2342,Z3323⟩,⟨Z613,Z1532,(R (R Z2563 u58 58) u178 178),Z3644⟩,⟨(R u79 Z807 79),(R u37 Z1911 37),(R Z2777 u53 53),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,(R u37 Z1971 37),(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z333,Z4152,Z333,Z333⟩,(R u21 Z1079 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z504,(R u121 Z1268 121),Z2370,Z3428⟩,⟨(R (R Z695 u30 30) u142 142),(R u127 (R u79 Z1599 79) 127),Z2626,Z3747⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4034,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R Z2034 u36 36),(R (R Z2880 u64 64) u184 184)⟩,⟨Z406,(R u21 Z1130 21),Z2259,(R Z3209 u122 122)⟩,⟨Z542,(R (R Z1340 u92 92) u122 122),Z2439,Z3500⟩,⟨Z723,Z1758,Z2658,Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,Z982,(R u57 Z2076 57),Z2909⟩,⟨Z462,(R u85 Z1171 85),(R u37 Z2291 37),(R u127 Z3298 127)⟩,⟨Z567,(R u21 Z1458 21),Z2488,Z3608⟩,⟨Z788,(R u37 Z1875 37),(R Z2697 u100 100),Z3896⟩⟩,⟨⟨⟨Z179,Z4124,Z179,Z179⟩,(R Z1036 u92 92),Z2148,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z481,Z1215,Z2346,Z3328⟩,⟨(R Z617 u92 92),Z1544,Z2580,Z3651⟩,⟨Z814,(R u101 Z1932 101),Z2792,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3958,(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,(R u101 Z1987 101),(R u127 Z2840 127)⟩,⟨(R u79 Z344 79),(R (R Z1102 u30 30) u150 150),Z2205,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z515,(R u121 Z1280 121),Z2374,Z3445⟩,⟨Z702,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R Z2641 u123 123),Z3755⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R Z957 u17 17),Z2051,Z2886⟩,⟨(R u1 Z417 1),(R u21 Z1142 21),Z2268,(R u127 Z3246 127)⟩,⟨Z546,Z1358,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3506⟩,⟨(R u79 Z755 79),Z1782,Z2674,Z3822⟩⟩,⟨⟨⟨Z141,(R (R Z4106 u36 36) u100 100),Z141,Z141⟩,Z989,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨Z469,Z1188,Z2329,Z3307⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1475 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3613⟩,⟨(R u32 Z793 32),(R u101 Z1891 101),Z2764,(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4130,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1040 u92 92),Z2158,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨Z489,Z1224,Z2353,Z3359⟩,⟨(R u79 Z645 79),(R Z1548 u96 96),(R Z2589 u122 122),Z3666⟩,⟨Z883,(R u101 Z1936 101),Z2796,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4022 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,Z929,(R u101 Z2000 101),(R u127 Z2850 127)⟩,⟨(R Z375 u136 136),(R u85 Z1107 85),(R Z2220 u123 123),Z3187⟩,⟨Z522,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2379,Z3473⟩,⟨Z709,Z1712,(R Z2646 u123 123),Z3767⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,(R Z2058 u100 100),Z2896⟩,⟨(R u65 Z434 65),(R u85 Z1157 85),(R Z2274 u100 100),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨(R u79 Z551 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2478,Z3522⟩,⟨(R u79 Z767 79),(R (R Z1788 u33 33) u36 36),Z2680,Z3854⟩⟩,⟨⟨⟨Z158,(R (R Z4112 u36 36) u100 100),Z158,Z158⟩,Z1002,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨Z473,Z1194,Z2335,Z3319⟩,⟨Z595,(R u85 Z1488 85),Z2551,Z3637⟩,⟨(R u32 Z797 32),(R u37 Z1906 37),Z2768,Z3910⟩⟩,⟨⟨⟨Z285,Z4138,Z285,Z285⟩,(R u21 Z1050 21),(R Z2167 u122 122),(R u57 Z3111 57)⟩,⟨Z496,(R u57 Z1239 57),Z2359,Z3412⟩,⟨(R u79 Z656 79),(R u32 Z1558 32),Z2594,Z3690⟩,⟨Z898,(R u101 Z1941 101),(R Z2802 u117 117),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3949 u36 36) u100 100),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z907 u17 17),(R u37 Z1961 37),Z2813⟩,⟨⟨(R Z298 u69 69),Z4146,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2185,(R u121 Z3137 121)⟩,⟨Z501,(R u57 Z1254 57),Z2367,Z3420⟩,⟨Z684,(R u79 Z1596 79),(R (R Z2616 u59 59) u179 179),Z3743⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,Z942,Z2025,Z2863⟩,⟨Z403,(R u85 Z1112 85),Z2253,(R Z3205 u122 122)⟩,⟨(R Z538 u15 15),(R (R Z1337 u92 92) u122 122),(R (R Z2408 u15 15) u63 63),Z3495⟩,⟨Z720,Z1755,Z2652,Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,Z979,(R u57 Z2067 57),Z2906⟩,⟨Z455,(R u85 Z1168 85),(R u37 Z2284 37),(R u127 Z3293 127)⟩,⟨Z558,(R (R Z1391 u92 92) u123 123),(R Z2485 u111 111),Z3557⟩,⟨(R (R u79 Z775 79) u111 111),(R (R Z1813 u97 97) u100 100),Z2691,Z3871⟩⟩,⟨⟨⟨Z173,Z4120,Z173,Z173⟩,(R (R Z1015 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨Z478,(R u32 Z1202 32),Z2343,Z3325⟩,⟨(R Z614 u92 92),Z1533,(R (R Z2565 u58 58) u178 178),Z3645⟩,⟨(R u79 Z808 79),(R u37 Z1912 37),(R Z2778 u53 53),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3953,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z922,(R u37 Z1972 37),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨(R u79 Z334 79),Z4162,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1080 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3158⟩,⟨Z505,(R u121 Z1271 121),Z2371,Z3430⟩,⟨(R (R Z697 u30 30) u142 142),(R u32 Z1614 32),Z2630,Z3749⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4038 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,Z946,Z2045,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u1 Z408 1),(R u21 Z1131 21),Z2261,(R Z3210 u122 122)⟩,⟨(R u79 Z543 79),Z1341,Z2444,Z3501⟩,⟨(R u79 Z751 79),(R (R Z1760 u97 97) u100 100),Z2660,Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4103 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z983 u81 81),(R u57 Z2080 57),Z2910⟩,⟨Z463,Z1180,(R u101 Z2310 101),Z3301⟩,⟨Z570,(R u21 Z1461 21),(R u57 Z2490 57),Z3610⟩,⟨(R u32 Z789 32),(R u37 Z1879 37),(R Z2698 u100 100),Z3900⟩⟩,⟨⟨⟨Z181,Z4125,Z181,Z181⟩,(R Z1037 u92 92),Z2152,Z3052⟩,⟨Z484,Z1218,Z2347,Z3351⟩,⟨(R (R Z640 u5 5) u15 15),Z1545,Z2583,Z3661⟩,⟨Z816,(R u101 Z1933 101),Z2793,(R (R Z3928 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,(R u101 Z1988 101),(R u127 Z2841 127)⟩,⟨(R u79 Z346 79),(R u85 Z1103 85),Z2211,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z516,(R Z1282 u81 81),Z2375,Z3449⟩,⟨Z703,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z2642 u123 123),Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z959 u17 17),Z2052,Z2887⟩,⟨(R u1 Z420 1),(R u21 Z1144 21),(R Z2270 u100 100),(R u127 Z3252 127)⟩,⟨Z547,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3517⟩,⟨(R u79 Z756 79),Z1784,Z2675,Z3823⟩⟩,⟨⟨⟨Z146,(R (R Z4107 u36 36) u100 100),Z146,Z146⟩,Z990,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨Z470,(R u32 Z1190 32),Z2330,(R Z3316 u96 96)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1481 85),Z2541,Z3632⟩,⟨(R u32 Z794 32),(R u101 Z1895 101),Z2765,Z3907⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4133,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1041 u92 92),Z2161,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z491,Z1227,Z2354,Z3372⟩,⟨(R u79 Z647 79),(R Z1550 u96 96),(R Z2591 u122 122),Z3668⟩,⟨Z894,(R u101 Z1937 101),Z2797,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4023,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z930 u81 81),(R Z2009 u111 111),Z2851⟩,⟨(R Z376 u136 136),(R u85 Z1108 85),(R (R Z2221 u111 111) u123 123),Z3193⟩,⟨Z528,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2380,Z3488⟩,⟨Z713,Z1729,Z2647,Z3769⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4053 u36 36) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R Z2060 u100 100),Z2897⟩,⟨(R u65 Z441 65),(R u85 Z1158 85),(R Z2275 u100 100),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨Z554,Z1381,Z2480,Z3524⟩,⟨(R u79 Z771 79),Z1808,Z2682,Z3866⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4114,(R Z163 u36 36),(R Z163 u36 36)⟩,(R (R Z1010 u28 28) u148 148),(R Z2112 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z474,(R u32 Z1196 32),Z2336,Z3320⟩,⟨Z600,(R u85 Z1490 85),Z2553,Z3639⟩,⟨(R Z799 u15 15),(R u37 Z1907 37),Z2770,Z3911⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2168 u122 122),(R u57 Z3112 57)⟩,⟨Z497,(R u57 Z1242 57),Z2361,Z3413⟩,⟨(R u79 Z660 79),(R (R Z1579 u15 15) u63 63),Z2604,Z3694⟩,⟨Z899,Z1957,(R Z2803 u117 117),Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
