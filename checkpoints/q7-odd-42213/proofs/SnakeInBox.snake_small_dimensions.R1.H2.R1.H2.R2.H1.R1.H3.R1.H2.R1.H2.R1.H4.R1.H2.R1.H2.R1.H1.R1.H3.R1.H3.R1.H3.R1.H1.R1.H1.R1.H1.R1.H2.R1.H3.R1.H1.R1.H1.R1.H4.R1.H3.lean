import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2720985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953475846196) (lf 57349) (lf 57349)) (lf 7315234829) (lf 1540282755446259734) (lf 1153061709118423230)) (node (node (lf 113810124972175) (lf 139654083887216) (lf 113810124972175) (lf 113810124972175)) (lf 12752142502) (lf 140202833862871) (lf 3375413)) (node (lf 10330320810210796666888) (lf 1597507) (lf 909419) (lf 3506535)) (node (lf 88521357631641) (lf 14027432077) (lf 679987) (lf 10469269532))) (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 14967087323) (lf 3252619)) (node (lf 14161191059) (lf 9224227824150620029082) (lf 12986944728738600452128) (lf 3547567)) (node (lf 120407060603027) (lf 55531042021381) (lf 110016824881924623630434348) (lf 3187075)) (node (lf 10773132750418740527108) (lf 14966972615) (lf 2007221) (lf 11275583518))) (node (node (node (lf 4765048839) (lf 123159530176596) (lf 4765048839) (lf 4765048839)) (lf 11215908654132681342992) (lf 68725718556749) (lf 3277079)) (node (lf 86321931657363) (lf 103915996946589) (lf 13134568226422340206660) (lf 3391829)) (node (lf 8117414157133615890572) (lf 113263053914246) (lf 69826572574799) (lf 83572547584016)) (node (lf 11745435815) (lf 62128917192721) (lf 17114833147) (lf 524323))) (node (node (node (lf 92919001325703) (lf 15772418144) (lf 92919001325703) (lf 92919001325703)) (lf 1482805) (lf 69825498701915) (lf 3178789)) (node (lf 47830433718291) (lf 12819325087) (lf 13208364209916231598118) (lf 3375457)) (node (lf 35736342749213) (lf 1925327) (lf 13577312605488510795824) (lf 10200834072)) (node (lf 483375) (lf 1744981) (lf 9445872513900345131196) (lf 15033761888)))) (node (node (node (node (lf 1204357) (lf 1597504) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 1843415) (lf 141304359002353)) (node (lf 97316511015053) (lf 12752142502) (lf 122610245099679) (lf 3227961)) (node (lf 1269787) (lf 811075) (lf 1958123) (lf 3211631)) (node (lf 123705863954585) (lf 1695823) (lf 2007251) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 15301640259) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 9224371956933029675162) (lf 3350935)) (node (lf 29139004465171) (lf 68723570860085) (lf 1585320401323032608) (lf 3424585)) (node (lf 51129237069845) (lf 954875284410613892) (lf 139104396091597) (lf 3416479)) (node (lf 125905692598437) (lf 16040714383) (lf 16443547861) (lf 13087522846))) (node (node (node (lf 11208351879) (lf 131955623329876) (lf 11208351879) (lf 11208351879)) (lf 132503030849681) (lf 139103053766869) (lf 3522841)) (node (lf 117110136283283) (lf 851282596235411612) (lf 130307766132901) (lf 3539285)) (node (lf 86441664369572614550798358) (lf 7047094341) (lf 110621361578709332567638062) (lf 98965710602256)) (node (lf 92919941079177) (lf 5839167571) (lf 17114816699) (lf 15033172003))) (node (node (node (lf 92919001391241) (lf 15301697636) (lf 92919001391241) (lf 92919001391241)) (lf 29140480991253) (lf 53332690001951) (lf 3211559)) (node (lf 47830836371475) (lf 17114325167) (lf 1908841) (lf 3490145)) (node (lf 35736342749201) (lf 1679437) (lf 141303419347177) (lf 10201096216)) (node (lf 1925293) (lf 1531270608053633044) (lf 9445872510601273245884) (lf 16107503728)))) (node (node (node (node (lf 1597587) (lf 15301640256) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 1745049) (lf 17249050865)) (node (lf 7674566190327676371080) (lf 4228358203) (lf 140202699579551) (lf 3211583)) (node (lf 10404224882845128286226) (lf 1859779) (lf 68727060930661) (lf 3441009)) (node (lf 1008894837821505688) (lf 7449731143) (lf 2056371) (lf 123155772080156))) (node (node (node (lf 7231862348606289805445) (lf 1925315) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 53332555816989) (lf 3514795)) (node (lf 46731190542357) (lf 68723839311917) (lf 17248821409) (lf 3195211)) (node (lf 103914386186381) (lf 647239) (lf 130307497500845) (lf 3539325)) (node (lf 99517413499013) (lf 7583965263) (lf 2105577) (lf 125354929586206))) (node (node (node (lf 1122313) (lf 125358687682646) (lf 1122313) (lf 1122313)) (lf 1080961229026328720) (lf 139103053717709) (lf 3293467)) (node (lf 99516071190661) (lf 69823350956091) (lf 8707908163813707907236) (lf 3473751)) (node (lf 122608365592719) (lf 1477237857751433224) (lf 1144045712696787118) (lf 117657408552976)) (node (lf 128104447402121) (lf 5839151123) (lf 68727732019293) (lf 16912449571))) (node (node (node (lf 86321394720901) (lf 139653278580836) (lf 86321394720901) (lf 86321394720901)) (lf 11363464594523139899412) (lf 69825364451415) (lf 3162411)) (node (lf 10256777031044682629126) (lf 4362592317) (lf 7584161893) (lf 3391845)) (node (lf 53328528777241) (lf 6241755205) (lf 8892402629997261095088) (lf 123155503644696)) (node (lf 128655344124076) (lf 14832803989) (lf 1720444884831944766) (lf 12080144436)))) (node (node (node (node (lf 2483101701) (lf 16912449600) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 6376087579) (lf 3162371)) (node (lf 7674638256168252833928) (lf 12685107379) (lf 9371954918371161129118) (lf 3375425)) (node (lf 87421711769747) (lf 6778691653) (lf 68727060930605) (lf 3359091)) (node (lf 811043) (lf 14027448519) (lf 1126034062429536434) (lf 131951865233436))) (node (node (node (lf 4764803079) (lf 16913031292) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 53332555767837) (lf 3293449)) (node (lf 46731190509573) (lf 68723570745373) (lf 128658163130562) (lf 3342667)) (node (lf 6936696433977169445004) (lf 5839118407) (lf 1957999) (lf 3441023)) (node (lf 1026915284316102788) (lf 62128917192781) (lf 8389615707) (lf 138549069316126))) (node (node (node (lf 1677860873) (lf 138552827412566) (lf 1677860873) (lf 1677860873)) (lf 12148170899) (lf 9298167940976811344076) (lf 3522845)) (node (lf 117110136348821) (lf 69823216607263) (lf 7449894983) (lf 3178845)) (node (lf 8191210140627843104910) (lf 1794253) (lf 62129856716849) (lf 138548129792016)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 1711436586065559612) (lf 1376323))) (node (node (node (lf 95118293049477) (lf 16913358972) (lf 95118293049477) (lf 95118293049477)) (lf 1098981675319574676) (lf 69825364418591) (lf 3309867)) (node (lf 1677910037) (lf 4362592289) (lf 16175145129) (lf 3359079)) (node (lf 53328528744465) (lf 100344827939109294114897932) (lf 1007699) (lf 131951596797976)) (node (lf 7315267629) (lf 52232641470487) (lf 141304358756543) (lf 123157382692916))))) (node (node (node (node (node (lf 155653) (lf 138550545711156) (lf 155653) (lf 155653)) (lf 11879686309) (lf 122060220809414) (lf 1153061708313116862)) (node (node (lf 927837190414786694) (lf 139654889193596) (lf 927837190414786694) (lf 927837190414786694)) (lf 1556658) (lf 123710025097375) (lf 3391797)) (node (lf 10268876937) (lf 565315) (lf 876643) (lf 3178861)) (node (lf 88521357631633) (lf 15906480325) (lf 1666398938913718322) (lf 11275567132))) (node (node (node (lf 10000343173) (lf 14362894422) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 14832853147) (lf 3260675)) (node (lf 945853788618653843) (lf 1548349) (lf 1585320401457348640) (lf 3178821)) (node (lf 981886983818403986) (lf 97926681115943859833552900) (lf 110016824868412175078228012) (lf 3219847)) (node (lf 10773348923200854310916) (lf 16040714439) (lf 16980549861) (lf 98966650126366))) (node (node (node (lf 9597689991) (lf 125358553464916) (lf 9597689991) (lf 9597689991)) (lf 11216124826914795126800) (lf 68725718556701) (lf 3326231)) (node (lf 99516071190675) (lf 139100905971885) (lf 13134568226422340206628) (lf 3424597)) (node (lf 1302559) (lf 5436399685) (lf 69826572574767) (lf 85771570872336)) (node (lf 11342766215) (lf 132506252353681) (lf 16980599003) (lf 1597475))) (node (node (node (lf 84122371432581) (lf 131956428636256) (lf 84122371432581) (lf 84122371432581)) (lf 3557187621) (lf 53332690034719) (lf 3227941)) (node (lf 17044108140551) (lf 17114325179) (lf 1612345847780524070) (lf 3408225)) (node (lf 53328528793629) (lf 1794243) (lf 13577312605488242360368) (lf 11275534360)) (node (lf 10994736881380318609442) (lf 51132995510293) (lf 9445872513900345000124) (lf 15302197348)))) (node (node (node (node (lf 1597573) (lf 14227767360) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 15101255833) (lf 141304359002337)) (node (lf 97316510998665) (lf 4362510361) (lf 140202699612319) (lf 3309881)) (node (lf 17044376608787) (lf 1614019) (lf 1925347) (lf 3285391)) (node (lf 88521223381137) (lf 5436465223) (lf 2007219) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 15302418532) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 1810525) (lf 3416479)) (node (lf 46731190509587) (lf 35738221977645) (lf 15101321437) (lf 3457353)) (node (lf 85837127663781805736280084) (lf 1026932878448541828) (lf 139104396091565) (lf 3441021)) (node (lf 99517145063557) (lf 8781650092566125265038) (lf 16443547829) (lf 116558836432926))) (node (node (node (lf 13355835527) (lf 138552693194836) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 121510733455517) (lf 3162395)) (node (lf 86321931657349) (lf 1135011022429913260) (lf 130307497435301) (lf 3359063)) (node (lf 86441664369572614550798350) (lf 1477237857751449668) (lf 140203907735759) (lf 9664200720)) (node (lf 128104447402149) (lf 6107603027) (lf 16846119099) (lf 15301640227))) (node (node (node (lf 684626317392527492) (lf 15772450916) (lf 684626317392527492) (lf 684626317392527492)) (lf 4094074901) (lf 69825498701903) (lf 3227943)) (node (lf 47830836371463) (lf 17114325151) (lf 7584161893) (lf 3514795)) (node (lf 53328528793617) (lf 5436448837) (lf 141303419347121) (lf 13087473688)) (node (lf 1532079) (lf 12544200348022960848916) (lf 2089087) (lf 16912810108)))) (node (node (node (node (lf 106662426886276) (lf 876608) (lf 106662426886276) (lf 106662426886276)) (lf 15906218125) (lf 1843353) (lf 17249050849)) (node (lf 7674638247921714299016) (lf 8254873627) (lf 140202699514015) (lf 3309887)) (node (lf 10404368998033204142098) (lf 1613893) (lf 62129722662989) (lf 3457393)) (node (lf 303139) (lf 5302181903) (lf 1859795) (lf 125354795368476))) (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 68725718605909) (lf 3547567)) (node (lf 46730922074117) (lf 68723839311901) (lf 9445746397716005126304) (lf 3244363)) (node (lf 121506572230797) (lf 712775) (lf 139104127393965) (lf 3359103)) (node (lf 125906229502117) (lf 62128917192783) (lf 17181868264) (lf 10604077086))) (node (node (node (lf 1140924423) (lf 14362173526) (lf 1140924423) (lf 1140924423)) (lf 1466419) (lf 121510330736797) (lf 3326235)) (node (lf 117110136316053) (lf 69823350956079) (lf 9003056068993060733092) (lf 3490135)) (node (lf 855771900802187406) (lf 12175328519692063703106) (lf 1974385) (lf 123154966773776)) (node (lf 128104984289417) (lf 14430150867) (lf 68726792364093) (lf 17046683683))) (node (node (node (lf 95117487743109) (lf 16107044971) (lf 95117487743109) (lf 95117487743109)) (lf 103915996881045) (lf 52232909938719) (lf 3195179)) (node (lf 1253401) (lf 35738356260913) (lf 16175145189) (lf 3424613)) (node (lf 35736342732817) (lf 7315497029) (lf 9445818464106941382832) (lf 125354526933016)) (node (lf 1417261) (lf 14295802005) (lf 1720444884026638398) (lf 13087703092)))) (node (node (node (node (lf 4630585349) (lf 17046683712) (lf 4630585349) (lf 4630585349)) (lf 3288719375) (lf 6107586587) (lf 3187075)) (node (lf 1204243) (lf 12685107355) (lf 1843297) (lf 3408193)) (node (lf 102815008792731) (lf 5704818693) (lf 68726792429645) (lf 3391859)) (node (lf 1351717) (lf 14966989007) (lf 2072821) (lf 138548935098396))) (node (node (node (lf 1543626759) (lf 17046683715) (lf 1543626759) (lf 1543626759)) (lf 62126769446959) (lf 68725987057741) (lf 3178765)) (node (lf 46732801187861) (lf 103916399665309) (lf 1876069) (lf 3391821)) (node (lf 8117288054694580748428) (lf 5839052807) (lf 8523751535) (lf 3473791)) (node (lf 1026919682631049348) (lf 7584096337) (lf 8389615675) (lf 139648580960286))) (node (node (node (lf 9739988966106397196292) (lf 139652339056726) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532083) (lf 8265136760400524181660) (lf 3359007)) (node (lf 117110136283269) (lf 11732417495893935505438) (lf 7449894951) (lf 3277149)) (node (lf 999903581619609742) (lf 1925325) (lf 62129722499121) (lf 139647641436176)) (node (lf 1044928033423917192) (lf 14430134419) (lf 14020088513050138345532) (lf 1597608))) (node (node (node (lf 87420906365063) (lf 17046683755) (lf 87420906365063) (lf 87420906365063)) (lf 1098977826827436180) (lf 105785658228184424664121374) (lf 3326251)) (node (lf 1677910025) (lf 4362575921) (lf 131957033566376) (lf 3408231)) (node (lf 53330676293657) (lf 14027432133) (lf 1007667) (lf 138548666662936)) (node (lf 4094009381) (lf 1540282755446358086) (lf 140204578693311) (lf 125356405981236))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 1761493) (lf 1148555359906676926)) (node (lf 927837191354310790) (lf 1458342) (lf 140202833862815) (lf 3424565)) (node (lf 10805780617) (lf 581699) (lf 1007723) (lf 3309933)) (node (lf 123705863954589) (lf 15906611405) (lf 2056437) (lf 98966515908636))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 14967070931) (lf 3293443)) (node (lf 1220629) (lf 35738222026805) (lf 12986944728738600452128) (lf 3375433)) (node (lf 981886983952621714) (lf 117111747289221) (lf 139104396091621) (lf 3375485)) (node (lf 99517413531813) (lf 13893165199) (lf 16980549845) (lf 10603724830))) (node (node (node (lf 11208302727) (lf 14227955796) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 105181121531399715726917660) (lf 3408153)) (node (lf 99516339626131) (lf 139100905971869) (lf 13134550210374361710628) (lf 3473749)) (node (lf 34636831121431) (lf 7047012421) (lf 8523735119) (lf 86871082516496)) (node (lf 95668787273862) (lf 1080987069898670284) (lf 16980598971) (lf 14227767331))) (node (node (node (lf 92918464454789) (lf 138553498501216) (lf 92918464454789) (lf 92918464454789)) (lf 3557187605) (lf 53332690001999) (lf 3309861)) (node (lf 47830836387863) (lf 140200551866527) (lf 1612349146718060582) (lf 3440993)) (node (lf 35736342749209) (lf 1925339) (lf 13577312604388730732592) (lf 98966247473176)) (node (lf 1433773) (lf 1531274456545771588) (lf 9445872513899808129212) (lf 1376363)))) (node (node (node (node (lf 1204359) (lf 14362001472) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 1761433) (lf 17249067249)) (node (lf 114908697043081) (lf 20938489908) (lf 140202699579599) (lf 3440955)) (node (lf 32437673631771) (lf 1630403) (lf 2056427) (lf 3375473)) (node (lf 123705863938201) (lf 7449747535) (lf 2056419) (lf 116558702215196))) (node (node (node (lf 13221666949) (lf 1925187) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 53332555817045) (lf 3449251)) (node (lf 46732801122323) (lf 35738221977629) (lf 17248821471) (lf 3490121)) (node (lf 85837127663781805736230924) (lf 1630279) (lf 132507057627309) (lf 3473789)) (node (lf 125906229469349) (lf 1712209) (lf 16443416757) (lf 117658348077086))) (node (node (node (lf 13356032135) (lf 139652204838996) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 139103322218709) (lf 3244315)) (node (lf 99516339658901) (lf 1135011022429847708) (lf 9003074085041039229124) (lf 3408215)) (node (lf 86441664369572614550765582) (lf 1477237857080344584) (lf 140203907735727) (lf 13087408144)) (node (lf 97318121824393) (lf 5704933395) (lf 9372081034554964132026) (lf 1925155))) (node (node (node (lf 1155085) (lf 131956697071716) (lf 1155085) (lf 1155085)) (lf 3557072917) (lf 53332689936415) (lf 3309863)) (node (lf 10256524826167014998022) (lf 140200551768223) (lf 860261) (lf 3539297)) (node (lf 53330676293663) (lf 6241787981) (lf 9445818464107210014928) (lf 116558433779736)) (node (lf 1925295) (lf 1531274456545656852) (lf 1720444884832075870) (lf 17047027838)))) (node (node (node (node (lf 1089541) (lf 1925184) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 123159665344664) (lf 17248952545)) (node (lf 7674638256168252850316) (lf 94905178124558541550665754) (lf 9371954918371161194702) (lf 3326271)) (node (lf 10404369013426366930962) (lf 5704884293) (lf 62129722662957) (lf 3482023)) (node (lf 319523) (lf 7449731087) (lf 1859763) (lf 10469859356))) (node (node (node (lf 1543577607) (lf 16107724912) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 53332555767885) (lf 3383707)) (node (lf 46732801155093) (lf 68723570810925) (lf 1859683) (lf 3260747)) (node (lf 103914386137229) (lf 5839052807) (lf 8855504637150434525356) (lf 3383707)) (node (lf 125905692565637) (lf 6510223437) (lf 2056315) (lf 15771877406))) (node (node (node (lf 1677795335) (lf 15772336214) (lf 1677795335) (lf 1677795335)) (lf 3959857203) (lf 139103053717661) (lf 3391773)) (node (lf 99516339626117) (lf 69823350956063) (lf 9003074083391570215076) (lf 3539287)) (node (lf 999887088878043278) (lf 1695949) (lf 62129856946257) (lf 125353990062096)) (node (lf 792726454291169416) (lf 14698586323) (lf 1711436586065690716) (lf 12080971828))) (node (node (node (lf 95118293082253) (lf 16108052592) (lf 95118293082253) (lf 95118293082253)) (lf 846776247694688404) (lf 69825364418639) (lf 3244331)) (node (lf 18143619768341) (lf 35738356260897) (lf 132506789388457) (lf 3457381)) (node (lf 53330676293661) (lf 7315628109) (lf 9445818463007429755056) (lf 10201423896)) (node (lf 3288703013) (lf 9003002017000365523092) (lf 14093884496544365527102) (lf 116560312827956)))) (node (node (node (node (lf 2483134469) (lf 14227767363) (lf 2483134469) (lf 2483134469)) (lf 7449485359) (lf 8255135771) (lf 3195139)) (node (lf 1543675923) (lf 16845873339) (lf 53332690051105) (lf 3506497)) (node (lf 120407194837147) (lf 6778560517) (lf 68726792429613) (lf 3252619)) (node (lf 55528894341157) (lf 16040730831) (lf 2007269) (lf 139648446742556))) (node (node (node (lf 2617434119) (lf 17047249022) (lf 2617434119) (lf 2617434119)) (lf 62126769446957) (lf 53332555702301) (lf 3178773)) (node (lf 46732801122309) (lf 139100906021045) (lf 59930162520101) (lf 3359055)) (node (lf 8117414157133615939732) (lf 118211393151111) (lf 7584211023) (lf 3506559)) (node (lf 1368103) (lf 6510223377) (lf 8523833435) (lf 1376291))) (node (node (node (lf 84122371432583) (lf 125359358771296) (lf 84122371432583) (lf 84122371432583)) (lf 1466515) (lf 1826911) (lf 3522847)) (node (lf 7822122132367603810436) (lf 11732696719620923932702) (lf 1612349146718289990) (lf 3211615)) (node (lf 999903581552459918) (lf 1695939) (lf 13577312605488510992464) (lf 85772107743256)) (node (lf 1044931881915957384) (lf 14698569875) (lf 1711436585126035516) (lf 14228455508))) (node (node (node (lf 113809185431687) (lf 17047576702) (lf 113809185431687) (lf 113809185431687)) (lf 1098981675319459988) (lf 105785658223678075989245982) (lf 3309873)) (node (lf 1677893641) (lf 4362477601) (lf 1925227) (lf 3424615)) (node (lf 53330676293649) (lf 14832771277) (lf 811091) (lf 139648178307096)) (node (lf 7315234853) (lf 1540282755446358038) (lf 1153061709118554334) (lf 12080472116))))) (node (node (node (node (node (lf 1106053) (lf 548928) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 14430150809) (lf 17249067261)) (node (lf 26939175854089) (lf 1556646) (lf 140202699612375) (lf 3506485)) (node (lf 87971199090824) (lf 680003) (lf 1941739) (lf 3342701)) (node (lf 88521357598865) (lf 15906480269) (lf 2007267) (lf 10469507100))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 14967070875) (lf 3326211)) (node (lf 46730922074131) (lf 68723839311931) (lf 1585320401457250336) (lf 3408201)) (node (lf 1286173) (lf 125908377182341) (lf 132507057823917) (lf 3391869)) (node (lf 95119098552453) (lf 16040845519) (lf 16980549813) (lf 10603749406))) (node (node (node (lf 13355786375) (lf 15772319828) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 105181121517887267174711324) (lf 3473689)) (node (lf 117108525670547) (lf 139100905906333) (lf 13134568226422339960868) (lf 3490133)) (node (lf 52228882915351) (lf 7047094343) (lf 8523735087) (lf 11275468816)) (node (lf 97318121824421) (lf 1728595) (lf 17114816731) (lf 14362001443))) (node (node (node (lf 92919001325701) (lf 139653010145376) (lf 92919001325701) (lf 92919001325701)) (lf 33538661834789) (lf 69825498701911) (lf 3326245)) (node (lf 47830433718279) (lf 12819226783) (lf 1612349146315407398) (lf 3473761)) (node (lf 53328528793625) (lf 1053962173398220994) (lf 132507192107241) (lf 10201071640)) (node (lf 1532077) (lf 1531274456545771540) (lf 9335178535360133824700) (lf 1925288)))) (node (node (node (node (lf 1597575) (lf 15033172032) (lf 1597575) (lf 1597575)) (lf 12684992653) (lf 1843413) (lf 17249067233)) (node (lf 6493974569610265067656) (lf 20938391576) (lf 122609976598687) (lf 3522875)) (node (lf 50029859676187) (lf 1728707) (lf 1941613) (lf 3408241)) (node (lf 123705863938193) (lf 6375989319) (lf 2056403) (lf 117658213859356))) (node (node (node (lf 13221798021) (lf 1597547) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 68725987057755) (lf 3482023)) (node (lf 29139004497941) (lf 68723839311925) (lf 17248821469) (lf 3162443)) (node (lf 86322065875085) (lf 5839118407) (lf 139104127590573) (lf 3506557)) (node (lf 125905424130181) (lf 6510223439) (lf 2105589) (lf 123155906297886))) (node (node (node (lf 891803995215036551) (lf 123159664394326) (lf 891803995215036551) (lf 891803995215036551)) (lf 132503030800529) (lf 139103322218653) (lf 3277083)) (node (lf 117108525703317) (lf 1564735) (lf 9003074085041039229092) (lf 3424599)) (node (lf 122606218076303) (lf 1477237857751449608) (lf 1080995317913600174) (lf 116557896908816)) (node (lf 128104984289447) (lf 6107619411) (lf 2072701) (lf 16107044899))) (node (node (node (lf 9887797121270329483268) (lf 138553766936676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661720085) (lf 69825498701855) (lf 3326247)) (node (lf 10256777027746147745798) (lf 1144019321196232862) (lf 925801) (lf 3375461)) (node (lf 35736342732825) (lf 7315529805) (lf 9445818464107210014896) (lf 117657945423896)) (node (lf 1925307) (lf 14295916693) (lf 1720444884832075838) (lf 12080119860)))) (node (node (node (node (lf 1409359877) (lf 16107044928) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 6376104027) (lf 1157564759124345056)) (node (lf 7674638256168252850312) (lf 12819341499) (lf 8265145767599913156766) (lf 3350935)) (node (lf 10404369013426501148690) (lf 6778626117) (lf 68727060930637) (lf 3506545)) (node (lf 417827) (lf 100949364644900102929432590) (lf 1728691) (lf 15771861020))) (node (node (node (lf 2617319431) (lf 16912449603) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 68725987057749) (lf 3178761)) (node (lf 29139004465157) (lf 68723570810909) (lf 827491) (lf 3293515)) (node (lf 121508719730829) (lf 581639) (lf 9298240007368015970476) (lf 3408255)) (node (lf 125906229436549) (lf 7583965261) (lf 8523849851) (lf 131951999451166))) (node (node (node (lf 1677795333) (lf 131955757547606) (lf 1677795333) (lf 1677795333)) (lf 1482931) (lf 139103053652125) (lf 3440925)) (node (lf 117108525670533) (lf 69823216705567) (lf 9003074085041038983332) (lf 3391835)) (node (lf 999903581619609754) (lf 1679555) (lf 62129856913457) (lf 131951059927056)) (node (lf 1044931881915957412) (lf 14295916691) (lf 1711436586065690684) (lf 1376320))) (node (node (node (lf 112710479126669) (lf 16912449643) (lf 112710479126669) (lf 112710479126669)) (lf 1098981675319574692) (lf 52232641437727) (lf 3260715)) (node (lf 13745439023113) (lf 4362592305) (lf 15638241449) (lf 3506533)) (node (lf 35736342700049) (lf 7315496973) (lf 1007715) (lf 15771828248)) (node (lf 3288702989) (lf 1761367) (lf 141304358985919) (lf 117659824472116)))) (node (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 104576584825608357357961242) (lf 3227907)) (node (lf 1812111379) (lf 16845889723) (lf 1585320401457348688) (lf 3522881)) (node (lf 102814874558611) (lf 55531042086981) (lf 110016382146554406048989228) (lf 3449251)) (node (lf 55528894275589) (lf 14027448463) (lf 2007253) (lf 10603487262))) (node (node (node (lf 4764917767) (lf 117661971955796) (lf 4764917767) (lf 4764917767)) (lf 62126769446929) (lf 68725987057693) (lf 3211543)) (node (lf 83417800140907063963435012) (lf 139100906021021) (lf 55531981545509) (lf 3375445)) (node (lf 8117414157133615939724) (lf 117661570228418) (lf 7584210991) (lf 3539327)) (node (lf 1324083581831888902) (lf 7583965201) (lf 8523833403) (lf 12080021539))) (node (node (node (lf 92918464454791) (lf 15033262176) (lf 92918464454791) (lf 92918464454791)) (lf 12550824083) (lf 53332690034775) (lf 3326241)) (node (lf 7822230218758660702340) (lf 11732696719620923834398) (lf 1612349146718289958) (lf 3318163)) (node (lf 1318945) (lf 1794255) (lf 13577312605488510992432) (lf 86871619387416)) (node (lf 1044931881915941000) (lf 8043744303020015894674) (lf 9445872513900345131228) (lf 14362673238))) (node (node (node (lf 96217938927759) (lf 138554572243056) (lf 96217938927759) (lf 96217938927759)) (lf 12819259559) (lf 123710025195679) (lf 3326257)) (node (lf 2214797321) (lf 11806208975238779502624) (lf 893035) (lf 3457383)) (node (lf 87046200935750735069642768) (lf 15906513101) (lf 811059) (lf 86871887822876)) (node (lf 7315365933) (lf 1540278906820018198) (lf 1153061709118554302) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f2442c33307f5 0xb0413ac2750b16 0xa0a0d8c0d50362 0x16dc2f8427d84ae) (w 0x22261e483fc910f 0x222e2ea857907c9 0x18b4317872b0d8a 0x13c426386f30dea)) (q (w 0x17c2317c5110632 0x1ca4378488d8af2 0x1792448c70f111f 0x10022f2c5e90b0a) (w 0x1cd436545e988d2 0x1c9a44ac6a51127 0x226637188978e52 0x2276251889b8baa))) (q (q (w 0xa2244fc51b0876 0xba42ff88a1845e 0x13442c384d69147 0x20e11a808289a3) (w 0x49226bc53b0bdd 0x49609d81410536 0x1694452c5c10bbd 0x22a61e483e6914f)) (q (w 0x1c94455c7350e65 0x11e42ec85f1115b 0x31409c48af8b6e 0x225c38748b18232) (w 0x22d62ae85d51167 0x22de12e825b0245 0x22922f4c0e50bd1 0x22e62cd88a58c0e)))) (q (q (q (w 0x203a45dc803100a 0x137245ec8190c26 0x1ca432a48bf896e 0x230639a86be8cab) (w 0x1c642c148c38d96 0x181c40c47198c6a 0x1ac2463c81b118b 0x17042f148c98e46)) (q (w 0x233639a86e09197 0x234625388cf8e66 0x129a469c8c307d1 0x1ba425348d58dc2) (w 0x236634e88d78c62 0x236e37f87150da1 0x131246ec2eb050d 0xbac14148df8afa))) (q (q (w 0x238e39486c091c3 0x13dc40848e58dc6 0x233436548e78fae 0x12a2474c4a1119b) (w 0x1b0431588eb8dc6 0x23be46683fa91db 0x1b8431a87330be5 0x1ba637586e891e3)) (q (w 0x45a46cc8d905fd 0x206a08bc41d0526 0x16dc2f6429391c2 0x23ce38f86c2883b) (w 0x23d61fd85790bd9 0x17ba47bc8d10be1 0x17042f048f98b6e 0x6b443581f091f7))))) (q (q (q (q (w 0x1cd434c48fd834a 0x240639a872491ff 0x54a481c63f01d9 0x34c3c649058302) (w 0x33408349078f0a 0x242e0c081549213 0x200a486c7350e19 0x1ada487c5a10b36)) (q (w 0x78c1a986790dbe 0x244e0e182849223 0x2456064825904f1 0xe4e1c9839511e9) (w 0xa0a47ac1a504e9 0x18a433d4917859e 0x70c143467b83c6 0x246e06081069233))) (q (q (w 0x1fd248ec25d0505 0x33e48380cd019e 0xa12483c53b0be5 0x95c13c491f8b16) (w 0x190e31486429243 0x1a0a491c20303e1 0x1c5436246838e52 0x13141f489258dea)) (q (w 0x24a61628278924f 0x7c2495c1c1050d 0x23fc39942e385c6 0x24b647683ec91ff) (w 0x16ca497c6eb0d8d 0x6043d749318c0e 0x143c2f24933831a 0x24de39a86f8926b)))) (q (q (q (w 0x16f42f849398dde 0x24f62cb82849277 0x1cca33cc67903c5 0x24fe2f7890d921a) (w 0x4861ee81210851 0x4b21eec7a90025 0x169c49447a9887e 0x1c7c395492984ae)) (q (w 0x250e21f85d89283 0x175a4a2c4cf1085 0x183442648ad915a 0x25261c18536928f) (w 0xe84213c4270929 0x1d7a1d0c15b02a6 0x1c7c367449582da 0xfec4a6c7391297))) (q (q (w 0x254638f86a8929f 0x25561a789538dca 0x17042fe4957894e 0x256e38e861e92b3) (w 0x14da4aec0050cea 0x257e26684d3041a 0x14dc103820d03bd 0xaf416181f092c3)) (q (w 0x144ad86b2857b 0x60c45b495b86a6 0x22de141815b02ba 0x17624b1c50f0bad) (w 0x17624b2c62b0e4e 0x25a625489679132 0xfea4b5c25704f5 0x1ca4353496d88ce)))))) (q (q (q (q (q (w 0x25c61a5896f8d82 0xafe15f82c703e1 0x23da4b9c8cf0be1 0x189a47bc2d508de) (w 0x1c8435746278c52 0x2522314c3530c76 0x77c26982070ad6 0x13022b5c1ad099e)) (q (w 0x1bc41f2863b8afa 0x1a9c378c62b0d82 0xb8410481f09293 0x95c13e827b04f2) (w 0x1cf4374849e92eb 0x25e6449872492ef 0x24a2369c6eb0da5 0x96c0f8497b818a))) (q (q (w 0x176417a888692fb 0x1b8439287390946 0x1b2c36786350c5a 0x10dc2db83c907f6) (w 0x44604f811085eb 0xf9a2e1c5c30b31 0x16ca367c4390176 0x16dc2ec497f8b42)) (q (w 0x260e1dd84a69303 0x16ca4c2c8990951 0x23bc25149878b36 0x262618c881091df) (w 0x128a4c5c3bb0951 0x2334251496792ce 0x263e2e481f0931b 0x1ab24c8c5190bad)))) (q (q (q (w 0x18cc32449938dd6 0x19261e084a68c67 0x1e124cac31907c9 0x23cc39549978162) (w 0xc4c2ea83ed1333 0x266e26784d30a1e 0x26762ec857907cd 0x18b4318872b0d8e)) (q (w 0x12318c6850d0e 0xf9a30fc6210c3e 0x25b2310c62d0d86 0x18b61e483e71186) (w 0x16ca2b6c3ad0ad9 0x46c0ab46858b3a 0x268615185d8933f 0x17524d1c3190ff5))) (q (q (w 0x95c13b49a586e6 0x26a61de8748934f 0x78a4d5c29f0b31 0x1a9c1a5495d92ba) (w 0x26be0d989a6935b 0xd2a4d8c9530951 0x19d40f149b38776 0x26d64cc83e68ceb)) (q (w 0x15dc26049b78baa 0x1ace35983529373 0xaee16082bb03e1 0x17624ddc8150f0e) (w 0x1c9c1f289bd8af2 0x1c4a4dfc62b0d82 0x270637387138e2a 0xd2a4e1c4a90aca))))) (q (q (q (q (w 0x271e25489c592a6 0x27261dd831909e2 0x272e18c84f10695 0x2736437860710e1) (w 0x273e303860d10fd 0x273c44186111101 0x122c08e842893a3 0x10e449644298b8e)) (q (w 0x274e1dd892c8917 0x9e24eac88f0d4d 0x82413c49d78056 0x276e30885b293b3) (w 0x191c355c7150d55 0x265e05a89968c8f 0x133a4eec0750429 0x5c43c349df8a5e))) (q (q (w 0x15ec2f849e182f6 0x2796471864493c7 0x124f3c43507c9 0x128a30cc61b0c32) (w 0x119c17a461b8872 0x263e286898e85eb 0xffa4f2c9e507cd 0xf9c35f86350d96)) (q (w 0x119c4c6896c8c6b 0x27a62e085fe931b 0x134a4f5c3c912d9 0x1c9c2ea49ed864e) (w 0xbac302462b8c56 0x27be2c582828e4f 0x2524f8c1190279 0x1c8432549f380ea)))) (q (q (q (w 0x100446684a68c97 0x1f7c23387ec93eb 0xf5c12e859893ef 0x27ee08c80a293f3) (w 0xf5e1eb825d018e 0x1a924fec3bb13e9 0x1bdc26349ff8e6a 0x18c0484a018dd6)) (q (w 0x46408f82ee9407 0x28163088572823f 0x1b3a503c11d0279 0x28261e4843911da) (w 0x259a505c63104e1 0x1752506c2b702c6 0xad42eb4a0f8a22 0x233424f4a118a32))) (q (q (w 0x28564a583fa9427 0x11a450bc16d11dd 0xd4c46486dc9433 0x1c4501447d88fa) (w 0xa6e14d82ca9193 0x1e1a501c23f05fd 0x1cbc5074a1b856e 0x287e10482cc943b)) (q (w 0xc642ee899907c9 0x288e28784ce9443 0x17c2512c7350ddd 0x1762513c47905aa) (w 0x2ec22188a91332 0x8b40424a29856e 0x24fe49f855e9457 0x17d626e85770be9))))))) (q (q (q (q (q (q (w 0x28b619984790801 0x28be1ff857d09b9 0x2c4518c4431151 0x28d629d85ec9467) (w 0x1cca51bc44307cd 0x24342b14a39944a 0x28f638f87389477 0x28fe0f281e705dd)) (q (w 0x1bca520c96f06a1 0x275c4d349419282 0xfa2521c25713af 0xf9a522c31911be) (w 0x1c02523c8891186 0x121430046eb8dd6 0x27964f281009493 0x1e92525c98907d1))) (q (q (w 0x240437c42938526 0x144426f85d71203 0x26d42ec4a4d896e 0x16dc527c443136b) (w 0x139446d83fe94a3 0x1ab637586ac94a7 0x39414946eb89c6 0x29560588a508527)) (q (w 0x191e1a786470201 0xa1252bc7290df5 0x66c13a4a59809a 0x29764ea834c94b7) (w 0x297e2a285471221 0xd32530c57d09c5 0x1c7c3884a63912a 0x299e0de84de94cb)))) (q (q (q (w 0x29a62db853b1499 0x18d61e483330c69 0x1372535c8910abd 0x26642ed4a6d8aee) (w 0x1c7c3794a6f87d6 0x29c649284c08de7 0x1cca51eca3d0df9 0x1c5437f47339182)) (q (w 0x230652b86c08dff 0x268c1f44a5789c6 0x175a53ac3c914e7 0x230c1f24a778a22) (w 0x144450086c694f3 0x28060de82848d8f 0x287a37ac7150de9 0x1c5613d8279052e))) (q (q (w 0x8da354ca650d51 0x164413c4a1f80fe 0xfa421580a50bc6 0x46c1504a6587ca) (w 0x29ee4a688888543 0x212252dc0a514b5 0xccc42b4a7d8a76 0x1b2e51286ca94ff)) (q (w 0xccc18c83ff098a 0x89c4914a25896e 0x161c2ca82769247 0x2a0e1df83509503) (w 0x137a313c6270009 0xccc2724a858df6 0x2a2603f815a950f 0x712545c29705dd))))) (q (q (q (q (w 0x2a362ff82810a9a 0x195c1fd81470255 0x1b0c394871f0d9a 0xb5445746578d82) (w 0xb8e17482e28d83 0xb32361c4430bb1 0x6dc13d4a8f83d6 0x170445141b78b56)) (q (w 0x9f411582849147 0x23fc2f94a9184ae 0x7c247fc53b05fe 0xd3a549c5c51522) (w 0xefc29d85630d52 0x2a5625b84de8d53 0x2a2e13e8a911515 0xa1a4ecc9d904f5))) (q (q (w 0x2a660de8a97859e 0xbfc34fc6a10d3d 0x8b40ad4a9b8e7e 0x159254ec2e7050e) (w 0xb8c13e4a9f877e 0xccc25b84e29543 0x289c4a683fc9547 0x25d45454aa588f2)) (q (w 0x2a9e12b82791522 0x2aa629d833314a5 0x228e12b88a30579 0x23a52ac3c914a9) (w 0x1662555c0450092 0x27fc1a64aad8142 0x1be655183190df2 0x13944ffca3d0be5)))) (q (q (q (w 0xfa2557c3330a76 0x1c7c37e46c78d8e 0x1c7e05d8a368dfb 0x133a523c3c9148d) (w 0x11e450a4ab1840e 0x1a8432e4a158e72 0x22b645688868cbb 0x263a559c5b7144d)) (q (w 0x153630186010a9a 0x180255ac25711c1 0x2ade4c781f105ca 0x6e255cc31910dd) (w 0x20a014c0290416 0x12451540838752 0x173628685cc8093 0x153a2a8c5090aa1))) (q (q (w 0xc3419f454f8a12 0xd061868340867f 0xf7a25cc3110971 0xc2c19443df861e) (w 0xcae185832a8653 0x14da29ac5070a69 0x16844d345378a0e 0x25ae2d0896a9457)) (q (w 0x1482291c4ff0a45 0x13fc28f452189fe 0x6fe0ca81be8a3f 0x682191c3030645) (w 0x14042a441a18326 0x68e0c981a28a93 0x23224efc5a313bd 0x16a44f648c98316)))))) (q (q (q (q (q (w 0x2a8e2768aa293db 0x2582516c0e51459 0x13ac53449618a0e 0xe4e23a839294d3) (w 0x2aba506c43f1419 0x13bc5544aaf89de 0x297e2808a5e9553 0x15aa4baca9112e9)) (q (w 0x13ac526456b8b42 0x1aa627786a8949b 0x12532c5a714c9 0x187400246258c4a) (w 0x1631180048c3b 0x78a311c67103c5 0x19dc0f146718ce6 0x19ce346829483c7))) (q (q (w 0xd4a14ac68f0529 0x1ac41a946778d5e 0x1a3e35a83528d1b 0xd4a357c6b706a5) (w 0x1aec1bc43538d72 0xe5e35e839686f3 0x160a20fc6d7083d 0x1cd432d45838e36)) (q (w 0xe5e39a83968cb7 0x107a1bcc72906f1 0x1ca42c1441f8e52 0x196635086588b07) (w 0x188a14ac6a10529 0x1c8433b46238e42 0x1876391861c8cef 0x1a32338c7230ce1)))) (q (q (q (w 0x1c74331468d8e46 0x19ae38e866a8cc7 0x12344c71d0d11 0x1c2c0f140058e16) (w 0x1a3e385868e83c7 0x194231cc6df0c71 0x1b7c31246518dbe 0x1a8636f86ae8c4b)) (q (w 0x199a34ac6970d29 0x1a5c32946678d2e 0x19be34b866e8ca7 0x19fa32fc6970cbd) (w 0x20c4009467f8d2e 0xd761ae80128d2f 0x4a187c30f0025 0x1f0c009430b8616))) (q (q (w 0x1ac641780128d5f 0x4a180c3010025 0xc44009430d861a 0xd5e1ab80128623) (w 0x4a1b1c3630025 0x20ac00946b58fb6 0x1ae640f80128d6f 0x4a35dc8090025)) (q (w 0x20f400946bd9072 0x1b7e41a80128daf 0x4a385c8230025 0x209c009471b8ed6) (w 0x1c863f980128e3b 0x4a391c74d0025 0x441b340138f16 0x2e00583668023))))) (q (q (q (q (w 0x290a007c00f06cd 0x5b447b43678b42 0x15ae27b856a8e53 0x6e239ac4ed1449) (w 0x1d3613d89d9004a 0xadc38f86570c69 0x110c19983c90176 0x1dae10885e28caf)) (q (w 0x89c128478b8a6a 0x1f6e10181ba8f87 0x17244ec82cd04f1 0xb8c14147f38b22) (w 0x8fc2888a9e9013 0xf4419a861e903f 0x1a82411c3fd0802 0x2002413c47708e6))) (q (q (w 0xc64438482b8a76 0x20c60d5827a905f 0x1fca41ac5a704ae 0xacc3c247f38b0a) (w 0x70c1874839855e 0x1e2c2ef483d927a 0x23de0bd898a8f17 0x23a512c3ad0131)) (q (w 0x1752521c2270462 0x223c44b84c30aee 0xf341e5895a953f 0x2aee05883ec92b7) (w 0x24b255ec3bb06a1 0xd4255fc4390162 0x66c26249b19362 0xf94052857d04ea)))) (q (q (q (w 0x2b06471888f07da 0x6e2561c5c10c01 0x9dc13c802b041a 0x2b162f285e30b22) (w 0x1ae249dc4611275 0x144c2ae4ac7818a 0x2b2e23184a29593 0x14e4566c45d0bf9)) (q (w 0x1a843828522959f 0x2b4e46784a295a3 0x2b5621684611276 0x10b456bc4610945) (w 0x2b6e2488ac295b3 0x78616e81e105bd 0xf9a16ec42d1595 0x1b8447188ab111a))) (q (q (w 0x178a16fc4a30dc6 0x10c456b4acb8b8a 0x2b5e10181b88863 0x2b763a581830f0d) (w 0x13721c2c3850bc5 0x1aea56fc4b70a76 0x2b86005800f0022 0x1572571c0710131)) (q (w 0x1d40474ae58a1e 0xb5c2f84ae780f6 0x2ba61d4808485af 0x1302575c19b134d) (w 0xc2441488370a22 0x10dc2544aed8606 0x14142eb887695df 0x16dc53b4af189fe)))))))) (q (q (q (q (q (q (q (w 0x2bd628285d495e7 0x17ba57bc5bb0bb1 0xf9257cc219043a 0x148257dc3070606) (w 0x148627f86770e06 0xb9c50f4afd83f2 0x2bfe3048958943f 0x130a580c2eb1585)) (q (w 0x13fc57a4b038a06 0x2c161538af695eb 0x2c1e3d284911035 0x2c2601e803f09c5) (w 0x2c2e44184910f71 0x52a586c4b70981 0x14042f64b0f822a 0xdd42604b118a0a))) (q (q (w 0x2c5625b8b089627 0x177a58bc2eb0f71 0x13fc5814b198a1e 0x174425e87189607) (w 0x26e64dc85d69637 0x1c6258ec02f0615 0x86c5874b1f896e 0x2c3e1de83508437)) (q (w 0x2c008800f0d6d 0xf4c06c83f49643 0x2c8e16785f087a7 0x1302570c81515c1) (w 0x17ba592c4ff0a06 0x14ac47d4b278b7e 0x147a594c5a70586 0x1c2a595c6a10e0a)))) (q (q (q (w 0x2154008800b001e 0x129c4a98350965b 0x2ca4171860092a7 0x12a2304c5c10c12) (w 0xf2c1f2495592aa 0x2cbe2e285e69653 0x1302598c31d0699 0xdac2ea8b339282)) (q (w 0x2b043714b358a36 0x2ce637d84e2966f 0x6e2569cad3110d 0x6e62d089a706ce) (w 0x11bc59dc5b712cd 0x17ee2fd8598967b 0x9f45458a3f0371 0x11ac23086a09517))) (q (q (w 0x11ac23086b2967f 0x213424887aa9683 0x2d164478b249687 0x1bc247dc60711f5) (w 0x23ec2f1850f0856 0x10dc2514b478b82 0x2d2e21f84a29693 0x1bc25a6c32d0805)) (q (w 0x4a5a7c4370a22 0x13025a8c0d901b6 0x3245a84b53911e 0x2d5647283ec96a3) (w 0xf9a25cc50b0971 0x2d662518b5791ca 0x25ac4d382c501b9 0x22ac2f74b5b8b42))))) (q (q (q (q (w 0x2d7e119854e96bb 0x23ea5b0cac312b2 0x233c2f64385870a 0x1fc04a4b638946) (w 0x2d9e45181b896cb 0x2da606c82bb04f1 0x23a5b5ca910579 0x8345154b6d80f6)) (q (w 0x17044518b670bc2 0x2c3a5b3c5a10c0e 0x2c451b4b0f80b2 0xc5c28d84c096df) (w 0x1bdc49783e496e3 0x146c59a84c10af2 0xc7c445436b86d6 0x2cd644b88e30a36))) (q (q (w 0x2dce1c6838b09b9 0xd2a2a4c7090a91 0x129a384c3050606 0x7041404b7588da) (w 0x2de60fe81a096ef 0xc8619080b307d9 0x17325bdc2af0bad 0x127a2fbc5f7053e)) (q (w 0xef42534b7d8776 0x5d430d4b7f82f2 0x2e062bc88848c37 0x2e0e29d85b71169) (w 0x29da5c2c54f0bfd 0x24fa5c3c737112e 0xa1249fc5110b6e 0x1cf42f94b8984ae)))) (q (q (q (w 0x15dc2be8a6e9717 0x1bdc49783ea94df 0x29bc2ed84c10af2 0x176e19986a887d7) (w 0x1342354c8931109 0xccc4ab4a6f8a1e 0x2e3e0228284971b 0x1b845c8c89307f9)) (q (w 0x144459985dc9727 0x2e4c2514b33855e 0x2e5619988ee9727 0x259a5cbc5970505) (w 0x238c38f82b70af2 0x2e6621b84a30dc6 0x1fb25cdc6a90dc1 0x270a5cec2cf05be))) (q (q (w 0x27d25cfc23f0782 0x2e861dd84690666 0x2e8e29e833109b9 0x2e9616a846f120d) (w 0x2e9e2b189c10951 0x13725d4c3191259 0x2eae1998885159e 0x11a45d6cab50f41)) (q (w 0x26142ee4baf93ee 0x2ec60418604930b 0xa0a5d7cbaf0fbd 0x9f43ea4bb384b6) (w 0x2ec62c88bb0976b 0x29e618c8a791109 0x29844424bb78fc6 0x2ee62c8828294c3)))))) (q (q (q (q (q (w 0x22125ddc6e1093d 0x17c45dec7391296 0xf242da85c10fda 0x2f061e48b9a977f) (w 0x1e8429582e703e1 0x128c1dd816d0fd2 0x104c3f087e7093e 0x178c2158bc10fae)) (q (w 0x1f7c3ee8bbf0bc2 0xb3c20684110b36 0x5b417087a0977f 0x1f5c20987e10946) (w 0x1f742f1842b1782 0x1034208859b0fbe 0x2eda5dfcbbf053e 0x127c1dd87e90a4a))) (q (q (w 0x17842f1842b1782 0x1f745dc83c90b36 0x1f8420684110fbe 0x1c3a5dccbbf0826) (w 0x1f8c2ae83190de2 0x7c43f4852f0776 0x10ac27485390ace 0x17f428782e505da)) (q (w 0x18043d085e30b66 0x1f7423485c111f6 0x10442cd87df13ee 0x2ee422e87e7081a) (w 0x28225dcc4130fc2 0x9b42624bbf82ea 0x6f45574bc187d2 0x27dc1418285059e)))) (q (q (q (w 0x1fa420687df0fda 0x1aa25e1c4130fc2 0x14ec2b046a98792 0xbf421585e70a1e) (w 0x1b8438684a7093e 0x1f5c5e185910d52 0x10443ee89f70b36 0x10343ef86070fda)) (q (w 0x2ee430887e90776 0x2e2a2b0c4130fc2 0x1aa6442853b0da6 0x1aa444982f911a9) (w 0x2f0246ac3bb110a 0x129a5c5c8e3111e 0xa0a5dcc16d08d2 0xbb43004bc185ce))) (q (q (w 0x11a42e086070f42 0x2f0e1fb845d13ee 0xaf43708893110a 0x1b3c0ba87d50952) (w 0x1f5a5e2c7e70872 0x2f1e20987e111aa 0x17fc5e4c22f050d 0x1fb42e082e30c0e)) (q (w 0xafc1638bc3178e 0x15843f38bc50f06 0x104c3f083bb0fae 0x1b344424bc591c6) (w 0x2efc3c14bc5978a 0x2f0c15e82bf0faa 0x1f843f383bb178a 0x2f0e20985610fae))))) (q (q (q (q (w 0x17043d082eb0c01 0x1f8422e89f708d2 0x1b325e2c3f70826 0xc6425b8bc79716) (w 0x13a427987e3110a 0x13cc5db4bcb8b66 0xb143c184390b66 0x18445e28bcb0faa)) (q (w 0x1f842cd8bc30fd2 0x1f722b0c5610826 0x15862b08bb78822 0x15862b083c9176d) (w 0x15862b0840d0fbd 0x18345dbc4f30b65 0x2ebc50b87a09787 0x1fb421b83c9156a))) (q (q (w 0x10343ef833305ea 0x1fac3eb84130fc2 0x2ebe20887dd0ac2 0x15dc5e2c34909c5) (w 0x1bfc37085d9093e 0x1b444498897137e 0x10dc1e488850d9a 0x18342a74bcb8666)) (q (w 0x1804302822d0102 0x6f45e5845d02b6 0xbac47082870b22 0x5b40be87a10e8e) (w 0xccc17a87ed02be 0xca44af87e2845b 0x7141aa89c9000e 0x1834117854f0fd2)))) (q (q (q (w 0x165430086050b62 0x238414385910b16 0x117423487a105d6 0x1f54157822d11de) (w 0xccc17a87ed175e 0x1f7421b83c90fce 0x1fac20687df0822 0x104c3f087d70ac2)) (q (w 0x32c0318106845b 0x1e0c5488b68845f 0x10dc21f87dd0ac3 0x95c0bd87e70946) (w 0x1d8c14587d50b42 0x22825d7c6e3045a 0x10fc2b048a18466 0x1f542d082570fce))) (q (q (w 0x158611687630516 0x1d8c1458a910fa9 0x18345464bcd845a 0x17743f685110fd2) (w 0x7c43f1829d1302 0x36c4ec8715036e 0xacc2e7800706ce 0x1f9c12b8b690f06)) (q (w 0x21c3a3429d8b42 0x3940a68aab0202 0x1fb447087a10322 0x22ac17f88870472) (w 0x1b8434f86330cba 0xa1424d84a30dda 0xa7406486b5059e 0x294096806d112e))))))) (q (q (q (q (q (q (w 0x5ec2e7827d0e2a 0x2f345b487830566 0x1f542d087e704ae 0x158411687630516) (w 0x1f7a043cbaf0caa 0x1c52043c087080a 0x536003800d01ba 0x6cc20184b90bf5)) (q (w 0xf1c1e482e30fbe 0x29416f83e70fda 0x53415d82791456 0x1f9c13e8a91059e) (w 0x238c2e785a102f6 0x21c3ee8437175e 0xa2c3ea825714b2 0x1ad20a6c22d0ec6))) (q (q (w 0xacc1b38783018a 0xf9c2bc85d90546 0xaec38a429d814a 0x9f4548829d04f2) (w 0x21c3ee8437029a 0x173c5d788e3112e 0x1f542d082570fce 0x21e11687630516)) (q (w 0x168412b8b6b04f1 0x1f5404387eb0fce 0x53611687630516 0x95c54881c50509) (w 0x8b43b1828b0faa 0x9f45508b9c8ac3 0x25722fdc1b30fce 0xb7c1e682d305a2)))) (q (q (q (w 0xc840f987ed07ce 0x17ec3f181b916ce 0x1f9c25186e311c6 0x5ec3f287d90f7a) (w 0x2d6c13980a50066 0x1c04387eb07c2 0xa2c3ea8561001a 0x137a2fdc22d0ec6)) (q (w 0x14ec27584d7147a 0x16d414281bd096e 0x1fb430885e70fd2 0x6e45b38ac5041a) (w 0x168412b87e70fc6 0x260a0dcc27d059e 0x1fa45d2873d0dd2 0xb842f387a10a4a))) (q (q (w 0x1fb454881f1053e 0x6e43f381b305c6 0x9cc2fd842b0373 0x2d6c13e85a102f6) (w 0x1fac14587d507c2 0x1c1168763010e 0x14960a68561001a 0x178a2b0c611176d)) (q (w 0x16842e086071146 0x1b842bc8b908bf7 0x28aa32ac4a70e52 0x1f9c54882bd0372) (w 0x21c3f585a102f6 0x1d8c14587d504fa 0x1f740a683f1045a 0xc6455d40878a4a))))) (q (q (q (q (w 0x6e61998400829b 0x14821f8c9730945 0x39c31341fd83fa 0x1acc1a9882301c2) (w 0xcbc1c983968a43 0xe4e45588930a82 0xe5e2d9859f0829 0x1004292c8db09b9)) (q (w 0x1d1e2ce85608e53 0x1572411c35508b5 0x21c3eb490d921a 0xa2c55a87d4810f) (w 0x257611687630fae 0xa8c16087a90f05 0x6840cd801d1456 0x196437a8661098a))) (q (q (w 0xdac36486c50cee 0x2764052892d07da 0xb8c21b831903e6 0x1f7c202827d0fba) (w 0x1e84234846308da 0x1f8c27484b712ba 0x18245e1897f0fd6 0x1f943ec87e70c1a)) (q (w 0x16840bd808708ba 0x1f5c14587d504ae 0x256a1b5c22d0ec6 0x225c1f3829d0066) (w 0x1b8c18a831b11c6 0x1ef421b898b125a 0xeec0bd87e50fb2 0x6cc515429d814a)))) (q (q (q (w 0xa743f588a316ce 0x1fa412b87e713b2 0x10143ee846d06d6 0x168404384690fbe) (w 0x1d8c3eb828b0faa 0x22844c74609845a 0x198617186030c02 0x1f9c33086091759)) (q (w 0x1f5412b808708ba 0x8b43b187d70516 0x101414e87dc8c13 0x1f7c13e82e313b2) (w 0x25743d0846908da 0x1fa430486070fd6 0x168404387e706d6 0x1f5c14587d504ae))) (q (q (w 0x249a14ec22d0ec6 0x12dc276836b8632 0x66c0d987e308db 0x1f7406e82c11456) (w 0x29642018405078e 0x95c116800d000e 0xb840f881c5014a 0x2a9c548827d050a)) (q (w 0x1fb44fb846f0f42 0x1f542d08257053a 0x1d8c3f387d70516 0x21e043845d045a) (w 0x6ce3c18b6f0fd5 0x3f64d880fd1259 0x28ba14ec0590bb5 0x17ba304c893126e)))))) (q (q (q (q (q (w 0x29c41f44783947a 0xffa3ecc3190f53 0x224c355834d01f6 0xf241f486bf0d8a) (w 0x25ac0cd873481f7 0xc6407d80a501f2 0x2762493c3330792 0x18d4330895d814a)) (q (w 0x25ce12b842b0956 0x2a844c7c2c1135d 0x1f7449387e30fce 0x168420487df081e) (w 0x25fc27480870fc2 0x1d8c3eb828b0faa 0x17ec0d949af845a 0x238c3f38973135e))) (q (q (w 0xf2419983ff0d9a 0x10243ef840f0fba 0x1f5c14587d50b42 0x21c3f0822d0ec6) (w 0xa0416784d68367 0x2aa426e81bd0aee 0x1cf40d987ed0a76 0xffc36886d30dfe)) (q (w 0x1fa419983c904ae 0x1f7449387e309e6 0x1f8420487df081e 0x1f544bf84e9010e) (w 0x8b43b187d70516 0x7c44c780dc8367 0xb844ba800d000e 0x2a4414287a1038a)))) (q (q (q (w 0x1f8c0d980e504fa 0x13a412b87e7124e 0x1f7420487df12fe 0xa2c3ea85a1081e) (w 0x1d8c3eb80870fc2 0xa8c57541b3845a 0x25ce1e48aa88f43 0x2ed24d7c0d5036d)) (q (w 0x8b43b187d70516 0xccc50084e493ef 0x1ce437e84ef0a76 0xa2c3ea825709ae) (w 0x1fac2db86150fd2 0x1fb44fb82cf0c26 0x1d8c3eb81b30c1e 0x6ce04387e1045a))) (q (q (w 0x1f840d984090fbd 0xc641f64087810e 0x12dc27584c28367 0x262c44c85dc845b) (w 0x12a23b1c43b0a2e 0x10dc57d47d782e2 0x9e412c8b1c8fc3 0xfb23f4c3f504ea)) (q (w 0x186a3f6c0b10872 0x238c1f2461b88ce 0x28be028834c93ef 0x29662a584930c05) (w 0x1302546c6bf07d1 0x1a40834a399472 0x181c5614abb830e 0x2bae0b684a2958b))))) (q (q (q (q (w 0x9e258ec1670945 0x16745e14b5b8b42 0x2dbe29c84dc96d7 0x26ca5c8c6ab0699) (w 0x15724d9c303060a 0x2bb2448c4c11122 0x20a4278834b13aa 0x1802576c303060a)) (q (w 0x14da5afc5fd16be 0xe7430145378426 0xac44c84b9d8736 0x8fc1df85629323) (w 0x1c044c98708974b 0x1c225d6c4ef09ba 0xeec44284ef112a 0x14ec5d64709860e))) (q (q (w 0x17ca5d6c309060a 0x2d4c3664baf91a2 0x11741d684b296a7 0xbd44034bb58856) (w 0x2f0c2b0883b106e 0x167418284ef1066 0x143c452883a976f 0x2654260896d0856)) (q (w 0x238c44788930b36 0xeec35386a515da 0xc1c18284f11366 0x229641483090606) (w 0x11a40de88dd0f4d 0x10ac58c4aed9076 0x170457d8b198982 0x20743f088370b36)))) (q (q (q (w 0xc24181860d0822 0x160a5e6c6ef0d7e 0x1fc42da8bcf84d2 0x66c4b5859b0bbe) (w 0x10ac05288370a1e 0xfa43f084c1098a 0xc1c208881d15f6 0xa0a57dc3090606)) (q (w 0x16dc167858304a6 0x2bec3088837110e 0x25b436686d30e7a 0x1bbc5e6883b08ce) (w 0xc2418383050d7e 0xfec57684e295f7 0x2bec449893712da 0x13b41848307060a))) (q (q (w 0x276e2cd89da95db 0x9ea57dc4131049 0x20a25e6c0d30b5a 0x20cc2cd856115da) (w 0x15863f089b3106e 0x264c4978413104a 0x20ca5e8c411103a 0x207441488a515da)) (q (w 0x17045d548a58822 0x238c3f088370c0e 0x2f0c41989b30d4e 0x25b441d88a50b3a) (w 0x20741848307060a 0x2bec5e887010822 0x10442b0881c8613 0x1b4447186ab15f6))))))))) (q (q (q (q (q (q (q (q (w 0x2082184c3090d9a 0x20a2184c309081a 0x208441284ed176e 0x2074184840d0826) (w 0x16ac13d43098822 0x12042fe456184ae 0x22960d685608fc3 0x26ce1ba841706a5)) (q (w 0x2bb621b85b71139 0x13742718221037d 0x17541b8834a95f7 0x2d8a5dbc517076e) (w 0x2e8a5e1c4370b6e 0x5b43a24ba389de 0x5ec24a4bd182fa 0x7c415f8b2e892b))) (q (q (w 0x2b405e8626965f 0x2f5621b89be97a7 0x2c00780110e35 0xb8c4f44bd78eee) (w 0x2f6e14b81f097b3 0x2f762f185df0422 0x2f7e015802303a9 0x250e2db82b71285)) (q (w 0x129a5f0c2b50bb1 0x153a0b5c3bd02d6 0x1cd211ac2350752 0x103c3e287358792) (w 0x236c2004be38326 0x119c5f2c3331546 0x2f8e0ca8be30f92 0x2f9e21f82b312cd)))) (q (q (q (w 0x1e025f4cb690f01 0x28ac25182c1087e 0x7c439e81a50dd2 0x1e7c16782e1110e) (w 0x1f34072827d1522 0x2fae043817b08ce 0x3644528be30f95 0x2d2421f87c50f02)) (q (w 0x21c0bd84670946 0x7045f44be397d6 0xbc44c08281087e 0x222444387c5059e) (w 0x1b8444b88931156 0x1f345f58be30dc6 0x21c23385a104ae 0x2fa606881b697c7))) (q (q (w 0x12e414fc29f1559 0x6940e181f10d5e 0x2ab62d082570f9a 0x9e41b382850f7a) (w 0x1f3454882bd04ee 0x1ef25f5c2570b42 0xaf413b8beb035a 0x168412b87cd1522)) (q (w 0x18bc3e74beb84fa 0x64c27b84f90f96 0x2fb61dd89548c5f 0x10243e98a550f8d) (w 0x23843cf4bef8c1e 0x2f8c4f287d301ca 0x2943e0816f0792 0x168413e82570e2a))))) (q (q (q (q (w 0x1e045f587d10886 0x27963e68a910576 0xeec277832d12a9 0x18342fc87cf0806) (w 0x12a41968bc497c7 0x23cc37484030fda 0x1cac397845d126e 0x1f4c4c082df0e4a)) (q (w 0x1f244f287c717c6 0x16cc0ef805117de 0x2843e284430c5e 0x1f440cc81950192) (w 0x82410282a3059e 0x1e040b7829703e2 0xaec38a80a50f82 0x168454887cd04fa))) (q (q (w 0x18ba4f2c25717d6 0x8c3e281df0886 0x70c4f286af01b6 0x1c543c082850fa2) (w 0x2fac2d082570576 0xa5c0f88209040a 0x1ef43e68a9104fa 0x1ef40d68aac8c5f)) (q (w 0x18bc1b3827904ee 0x95c13e8a91050a 0x25741f3462f8b42 0x2bac37188e31542) (w 0x1f1c21b83c908d2 0x1f34208840d0f8a 0x2fac3e885a104ae 0x18bc3b08ab50f3e)))) (q (q (q (w 0xccc27147cd8f82 0x27960cc819512bb 0x1d843e684130f91 0x245c2f747cd8c5e) (w 0x18bc2098760955b 0x2f8e20887c4978b 0x1f1c19982f50f81 0x1f44208840d0f8a)) (q (w 0x1f4c317876117d6 0x18be5e287c90f9a 0x13123e2c0a51151 0x36c41847cd8632) (w 0x64c3e648318b5a 0x27fc26f41998332 0x2f1630685b293ff 0xe0c1944beb89f2))) (q (q (w 0x2fc630785b297df 0x2fce2db84670bd9 0x22a25fac43f0951 0x19c3574bf7886e) (w 0x2fe61de84a88d5f 0x1efa5fdc061020d 0x1d843e0862f0516 0x19c0d381de97fb)) (q (w 0x300614587c097ff 0x662601cbe317f9 0x110c50541999272 0x64c0cb82b70176) (w 0x282a602c62f0f7e 0x18bc3df8193032e 0x1e7c2348bca8327 0x30143c081950302)))))) (q (q (q (q (q (w 0x300c15784130f92 0x65e31787bf0f82 0x55c08381190d5d 0x11a43e9879f05d6) (w 0xccc5e582f508ba 0x2943de819717f6 0x1f243c084370326 0xabc0ca8413180a)) (q (w 0x300c3e0862f0f7e 0x6644f2419397fa 0x16cc27484f70f96 0x64c3e8859b0f7a) (w 0x65e23388d4832b 0x1f243e087d30f9e 0x65430986070c22 0x64e0c987d10792))) (q (q (w 0xfd20cac44f0bc5 0x64c5f141998b1e 0x64c60087608327 0x111a0c9c62f0f7e) (w 0x96c15046af86da 0xa2c20687608f03 0x64c3e3862f0f7e 0xbc19441938f82)) (q (w 0xc261848768805f 0x23ea29bc3870a6d 0x16b41e9462f8b36 0x1d862d5898e87a7) (w 0x2b7a3b4c4ff1365 0x13c440f479f89d6 0x1efe2e087f28f7b 0xe123e0c4411669)))) (q (q (q (w 0x13fc56843858b82 0x1f262d68b688f8f 0x2afa3e5c5ad0fd1 0x11d41c947cf82e2) (w 0x195623386548727 0x249a3e8c607168d 0x181c1c247d389da 0x1fa623386a8870b)) (q (w 0x1f421c9c3b10725 0x10d41a947d18b36 0x2f3c1f447f3885a 0x1b342c28baa903f) (w 0x13e44ed48d58df6 0x249e25c859891f7 0x1fca4c7c8c11545 0x64c4ca83e917a6))) (q (q (w 0xf4407083fe9367 0x13e42d949e58666 0x2afe27b81d69417 0x16042ec8999146d) (w 0x14444c24ad18af6 0xccc26e4adf8776 0x2c825a3c4b7166b 0x17042cc4b2190d6)) (q (w 0x14ac16185e496d3 0xffc01e84e48bcb 0xd4c31383350a76 0x24dc449857d0726) (w 0xdc0df43938326 0x1840e181da97c7 0x1a3436e847a97fb 0x1b7619983fe88f7))))) (q (q (q (q (w 0x15f418b85130981 0x5740c081229803 0x26941f2412382b6 0x57644b88e30882) (w 0x64c30c863d017d 0x11bc234885a817f 0x1eb423387ba8c7b 0x2334200463d8c7a)) (q (w 0x300e3038958934b 0x301610b82210ac5 0x15742b181f90f8d 0x301e4688a348f8f) (w 0x2f6a604c2b10bb1 0x4ec09e8231041e 0x17ca0abc1571216 0x164c1fa42319476))) (q (q (w 0xdb425145878b0e 0x64c52f490b894e 0x18660c986189477 0x1872002c1930009) (w 0x64c4ad461d8326 0x189e0c9862692b7 0x189230fc1930c3d 0x64c33c46258326)) (q (w 0x19ee0c9867a8cf3 0x188a33ac1930ce9 0x64c33846238326 0x78e0c981e28ce3) (w 0x1482488c1931221 0x64c5e945218326 0x297e1d789108327 0x1dba502c4f91409)))) (q (q (q (w 0x21625e9c4050822 0x302e3bd8bdb881a 0x28143bc840d10ad 0xeb42ac88851816) (w 0x303611c8539094e 0x150433d87f30949 0x874280823d0ab2 0x1840e181dc894b)) (q (w 0x1a6c60682fe981f 0x1a1c34188930dd2 0x17cc446816d0d02 0x1a0e16a846f110e) (w 0x1a1e48883170981 0x303641f840d0ed9 0xb7a608c885107d 0x10346084c138fe6))) (q (q (w 0x18444244c118822 0x2f4c3b64c159096 0x224c6098c11110a 0x151451d890b0dc2) (w 0xc2449d888d02da 0x140410e867b0516 0x11bc2f885bf0be6 0x1a0c13881f505aa)) (q (w 0x11bc4f1828b010e 0x101c42b41f585aa 0x1a644498779110a 0x223427c8a7d11fe) (w 0x11bc14580870be6 0x5b416a81f505fe 0x23fe1dd88d8880f 0x30463bc84111091))))))) (q (q (q (q (q (q (w 0x10443bd86111415 0x30544c34c138b3e 0x3044609cc131096 0xa2c443840711fe) (w 0xb540b6846f010e 0xd0c4f5440783ea 0x30661f48c0b182f 0x1de42068c1710ad)) (q (w 0x23641f48c1913b6 0x238c34c88930516 0x221c44682ff0d36 0x67451d48ff91fe) (w 0x236448583bb10da 0x13dc17f869d0dd2 0x7d420388ff09f2 0xc242df893b0be6))) (q (q (w 0xa2c043868304e2 0x11bc2f889e302da 0x1a3c36d41f585aa 0x189a341c6af080f) (w 0x2a40a4814b0076 0x52a054c0b70252 0x45401dc1490076 0x2b447fc193016f)) (q (w 0x194c36c80a90d5e 0x242c1c683530cee 0x196c28084a3094e 0x1a7634e86e90d32) (w 0x2c24312866d037d 0x27c0a446af813a 0xe540a5409f813a 0x4a405483530297)))) (q (q (q (w 0x23fa054c501087a 0x52a094c3530ca6 0x1b643258677022a 0x5220a5c501088e) (w 0x193431f811501de 0x3be184861f0c3a 0x129c485838d0251 0x1b54449865d0dc2)) (q (w 0x4a605680bb0a02 0x1de4206888510ad 0x129c1c687f28293 0x3bc32d86e10946) (w 0x2ec18485010326 0x1b8a077c0bd015a 0x242c1da831506f2 0x1a3c3f981f903ee))) (q (q (w 0x7de327865303c6 0x129c1d68a051815 0x45401d865b0dc2 0x2214077854503ee) (w 0x8e42808539111a 0x4a405680bb043a 0xee23785f30612 0x522077c9db0ef5)) (q (w 0x4a4443888d0076 0x24ec2f885bf0612 0xb54237816d0be6 0x194405b86248077) (w 0x8f437686790cba 0x2b405e803b094a 0x24ec280816d0176 0x87418485f10b7e))))) (q (q (q (q (w 0xee23782d50be6 0x303205bc0eb07f9 0x7c4a9411597a6 0x45405b861f002e) (w 0x1b8432e8893013e 0x8f425386750dda 0x22340b685590aae 0xc242f885bf0a02)) (q (w 0x11bc16a85f3043a 0x4a627c8a7e816f 0x25b40948c130291 0x2a40a5412987ee) (w 0x1b8404f84a31216 0x27e36a88930cba 0x2dc04f81290229 0x21c34e82ff0076))) (q (q (w 0x22340b6828b0612 0x16fc49d88870be6 0x7d416a846f0be2 0xc6457e84c08077) (w 0x304404fc2dd086e 0xebc1dd886d096e 0x11bc25184a71216 0x1cf43748737111e)) (q (w 0x13a4145830905fe 0x1a7c04384f709f2 0x5b416a803b0e7e 0x147c10b8aa28153) (w 0x19fc382876f0486 0xd4c35081f9080a 0x10dc21785d70eda 0xeec3bc80ef0b6e)))) (q (q (q (w 0x129c485816b075e 0x225c3ba830908de 0x1ba439c86fd0e6e 0xa2c05482ff0e7a) (w 0xb5401d873f0d3e 0x1cf437484a302da 0x2de237816d0076 0x1e6c3ac818b1235)) (q (w 0x212c35e8439077a 0x21241e488568253 0x10341dd81498292 0x70c208812913b6) (w 0x522094c23903ba 0x12dc04f4149881a 0x212c43783af09da 0x6bc1dd814913b6))) (q (q (w 0x252c44781df0252 0xa2c25183090e72 0x129c48584110e6e 0x2dc237873d0dd2) (w 0xbfc11c80870152 0xb5401d873f0d3e 0xef43ac409f82da 0xef41dd87568253)) (q (w 0x27c034812913b6 0x11bc39e86e9094e 0xec04380a9016e 0xea4024409f82da) (w 0x1a40c581dd012e 0xef4424874f0ae2 0x175c3c6850f0ab6 0x27c2db8a0d086e)))))) (q (q (q (q (q (w 0x21c25184a7075a 0x1cf437482ff0472 0x50c2378737112e 0x1a7c05480b70822) (w 0x5b416a803b0e7e 0x1262a885708077 0x2cbc2c881c10509 0x7040f8409f8bce)) (q (w 0x2a62c885c5050a 0x2de10682030ae1 0x12dc29d84eb13fd 0x52e30c86368293) (w 0x187c33c864d0435 0x19ac0df41f58c4a 0xeec11841f78cea 0x86e1dd85628407))) (q (q (w 0x1bea118c46705bd 0x2d1c18c82df9716 0x12dc1b54379896e 0x2c007871c86d7) (w 0xd4a1c6c8610022 0xcbc1a543958c4e 0x5d45a5443d875e 0x77401281d6894b)) (q (w 0x2d4057878c8aa3 0x84c1088140815f 0x155e52e84c08427 0x240a0dac1b509a1) (w 0x7ac16445598c3a 0x27405f41eb83ca 0x119422f86b2817f 0x192e0e0897c8c7f)))) (q (q (q (w 0x2022326c2870506 0x1812325c2870c96 0xc541ca465b85c6 0x19de21b8aea8ceb) (w 0x19fe23c80e507f9 0xd6c266802f099d 0x21aa017c50b0a0e 0xfbc2cc469d89a2)) (q (w 0x166405086968dab 0x142c28689d704f2 0x23fe2cd85e08db3 0x21f2481ca3b0bdd) (w 0x16dc26b491b959a 0x24fe29d893e92fb 0x23fe283850d11fd 0xfb24ffc0b50ffd))) (q (q (w 0x2442502c4d10626 0x101422d4a0d8a32 0x2b36199834a94bb 0x141c286859b0bbd) (w 0x2cbe065810695fb 0x141c18983190d39 0x181417587b48d3b 0x1424286845d08d2)) (q (w 0x21ac47e84ce9697 0x142c28381ef03da 0x2e2e5c487fe91fb 0x2f4e43585ab11f9) (w 0x7ee0fd81ff0985 0x7fe284850d0fc1 0x1dda3f0c59b1261 0x104c3ff89318516))))) (q (q (q (q (w 0x302e40a860f12fe 0x20545c5c28b1715 0x5b446e87b4981b 0xf241998b4b11de) (w 0x10344238855086e 0x218460687770822 0x1f8443c88151816 0x21d44ed88789697)) (q (w 0xf24199819705ea 0x1044206884710aa 0x2e2c3bb4197902a 0x2d2c43e8815032e) (w 0x1ffc3e98bd29697 0x211c3bb88550516 0x218420784130812 0x22125a5c8151696))) (q (q (w 0x2e2e44988ab111a 0x302e2d0828b0ffd 0x24fa606cafd10f1 0x119c5c6493f89d6) (w 0x29861998a609827 0x303621584371819 0x1a5a5a5cb4b0fcd 0x1e5c08388c90182)) (q (w 0x13c0bd81750eee 0x1ed42068151067e 0x57c0bd816d0eee 0x17f42ff81d3102a) (w 0x7b412885090a1a 0xd6c27c83c503d2 0xd845a587e70936 0x1594288887882a3)))) (q (q (q (w 0x1b9c15187130c5e 0xeec0a884a711b2 0x17f443a82cf08ba 0x13dc27c886b0bfe) (w 0x141c284850d0fce 0x2d2c27488150472 0x2aea0a8cb4b0b62 0x183c43041d38182)) (q (w 0xbac524425182a2 0x272c2aa8b46867f 0x223c35586ff0982 0xf241fd86cd0da2) (w 0x211c25b83330632 0x13e4207886b10ea 0x11743f384e909ee 0x9440ff88550bfa))) (q (q (w 0x1424286815110c2 0xf244ca41519696 0x10ac128c44d108e 0x144443c861315fa) (w 0x1c3410d855f10c2 0x2cd437d893711c6 0x21ac25b84e90472 0x13e443a853b09ee)) (q (w 0x54443e8b4b0fce 0x159649e8402889b 0x117449b879f065a 0x218410d82030e1a) (w 0x113442a8a970812 0x13e443588750a76 0x13a411c87e709ee 0x5460a8887d1696)))))))) (q (q (q (q (q (q (q (w 0x73602281cd0389 0x1136449893714c1 0x141c0e781c7099d 0xd02464c1510a16) (w 0x14fc488404d809a 0x1ddc484879691b3 0x20540af817b02ea 0x7360f68151039a)) (q (w 0x23ec18c89d310e9 0xb3443081cd0872 0xf7c06a84090f2e 0xfbc05088470d2e) (w 0x28ac4b58599014a 0x7bc28681e904ae 0x16840e3850b06ca 0x70c0a881cf17a6))) (q (q (w 0x12dc16f41cd82a2 0x21ac27683191546 0x21541e485af1192 0x6f42088847081a) (w 0x7a60e687ff02a2 0x224c4f5891b1109 0xccc34e83e50d7e 0x211c42a8c0d0792)) (q (w 0x104c208840d10c2 0x73c284850d03d2 0x20544988151038e 0x5463f381cd0ffe) (w 0x142428684850bf9 0x30341e48a20838f 0x104c206886110aa 0xa2c15785110eee)))) (q (q (q (w 0x21e43ff886b108e 0x166c2d0859d0b3e 0x15bc43a88150b66 0x736283850902a2) (w 0x221443588951395 0xf2401783bb0666 0x119c3088875108e 0x21f42cd840d10aa)) (q (w 0x73430988610c0e 0x24dc59a41cf8822 0x129c60386e10aee 0x119c29d83bb09de) (w 0x10ac59b898a83d3 0x141c28682c50bce 0x7a442a41ed8632 0x21d4303887d080a))) (q (q (w 0x184c430817b0c22 0x73c3bb8815039a 0x7b43e7879683df 0x7bc42383bb0632) (w 0x1f9c3ff88fd09d6 0x184443a859b0516 0x20540e7877702f6 0x73e0e6861310c2)) (q (w 0x272c28883191291 0xeec19984ef10d6 0x16842068855005e 0x10dc0e6860d10ea) (w 0x73c43c8411108e 0x12dc18c8b3283db 0x20540e7887909d6 0x21ac2ce802e83df))))) (q (q (q (q (w 0x10dc0f687ff03de 0x18342088875108e 0xbe0e78879039a 0xbe017819710f9) (w 0xbc0cbc41310c1 0x7b644986dc805f 0x166441889f91079 0x7be285850d04ae)) (q (w 0x21d4166c5111441 0x183c43084370c1a 0xf7e0e78879039a 0xf7c15189130db1) (w 0x7bc2cc8847078e 0x1f9c3ff825711fa 0x2054285850d0516 0x19b20f7c02f0eee))) (q (q (w 0xfbe57d83df8c4a 0x15402b893701c2 0x13b460986e113ea 0xeb425384b70666) (w 0x21540bd857108ce 0x103c20288610c2e 0x54441685070a12 0x1ddc0e78815039a)) (q (w 0x240a285c87d005e 0x260460482f115aa 0x225c3e088ab160a 0xeb425486e30dc2) (w 0x5ec21b86170ae2 0x20b428385090936 0x205443e85b702a2 0x1f4c42a415190f2)))) (q (q (q (w 0x211c0a888610812 0x1f9c3ff88fd0a16 0x73c40a81cd0516 0x302c0f7802f0eee) (w 0xbe0178777102a 0x2cd20a8c2cf12f9 0x1bf40e6c8850afa 0x119c5f987391296)) (q (w 0x11bc0b38c06839f 0x16dc5c385ee83df 0xccc4e5450b8a76 0x1044206884710aa) (w 0x13e443a84f710d6 0x297424b456f805e 0xa2c3ff82eb058a 0x1b944a8856f0eee))) (q (q (w 0x12ac43083bb093e 0x14245af85ff08ba 0x20541b2836106b6 0x23fc01784f910ea) (w 0x143428385df0856 0x119c24f44978b36 0x94443044ab8776 0x1c0447186e90956)) (q (w 0x14ec2158b470df6 0x5ec4ff892c84a3 0x1ddc18c82c50776 0x1034423845b10c2) (w 0x94442a84050812 0x177c215849710fa 0xd6c286859b11fe 0x2054274850706ca)))))) (q (q (q (q (q (w 0x13e443a84f710d6 0xf3c2904251805e 0x211c20288551756 0x157418c831d0a7a) (w 0x24dc3898b710982 0x1b84373888f1126 0xeec0bd84a70dc6 0x12dc274882d09fa)) (q (w 0x94443c8511102a 0x117443a84f710d6 0xbc27c850d16be 0x2d4c444435b86c2) (w 0x1ed442380e50632 0x7fc0e3840f10aa 0x12dc274835b10c2 0x21ac12888790a22))) (q (q (w 0x2d7c22e887509ee 0xd8401784f90a1a 0xeec606849e838f 0xd842868b5f08ba) (w 0xc6426086f70dd2 0x71c3bb8411108e 0x13a427c88750a22 0x21ac25b825110f2)) (q (w 0x1ddc0cb802f09ee 0xbcc26b4197838e 0x1c3439d8a770abe 0x1bec49b86ff112e) (w 0x71e2db853b0a22 0x211c4be83191471 0x21540de8405152e 0x14ec0e38b47152a)))) (q (q (q (w 0x21e4288819710fa 0x21d440a84e904a2 0x13dc43584b709f2 0x27541a54197805e) (w 0x1b8c47b41ff8982 0x1f9c2d8819684a3 0x144c488402f805e 0x26644ca41978a2a)) (q (w 0x28d21adc5d505e7 0x1bf459a4361929e 0x28d41b087390afa 0x262a1b2c3330a76) (w 0x12c1a044978dd2 0x13f618c83e88097 0x7e428f4507816a 0x13145bc84c08a13))) (q (q (w 0x11ac2a285ec8a1b 0x15be33281a08a43 0x1a5e18c84331651 0xccc1e7847107f5) (w 0x188e31187028d3b 0x187a36cc2d1164d 0x39c313470387a2 0xaa42eb477781c2)) (q (w 0x16dc51a47978b76 0x158c0fc855c8f6b 0x1ffe21a84a88fcf 0x205616982d10cf1) (w 0x572416ca6d09ad 0x6f427248318792 0x15dc26f4847850e 0x218629d8a3510ab))))) (q (q (q (q (w 0x4f2435c067165d 0x88c26f48758856 0x9c1944879843e 0x2326033810690fb) (w 0x27ea46fc31911bd 0xd0420148fd84ba 0x1b0e15986c291ff 0xffa305c60b1585)) (q (w 0x2c4c1f2433b8676 0x1b6c2224903863e 0x1a5c1a944458d1e 0x14742eb468f8c4e) (w 0x24262dd85d68db7 0x21ca48dc53b0f8d 0x238440249318aba 0x20c41a9493d8f46))) (q (q (w 0x252623884750b6e 0x2a8236dc2b10db5 0xcbc1ca494f805e 0x2a64483432f8636) (w 0xbc54949ff90c2 0x297659182829473 0xe442ae4a618b6a 0x16fc16b43918716)) (q (w 0x2a4e03d804e85af 0xa462df82910be1 0xb8a550c02f17b1 0x10cc35942e3805e) (w 0xcd41974afd8882 0x3ac0c9432f862a 0xc54197835307fe 0x1dfa197c0ad0792)))) (q (q (q (w 0x2c043d241898312 0x11dc07683fe9627 0x141a98641071e 0x2f418483c90326) (w 0xbc0f84005815a 0x7c6017897481db 0xafa2b5c02f0ad5 0xbc15d42bf805e)) (q (w 0x1906017895e8577 0xaf2491c02f1245 0xbc55b42bd805e 0x25d60178aa692bf) (w 0x2022451c02f1145 0xbc0054809805e 0x3e017800e8017 0x1f22008c02f0021))) (q (q (w 0xbc5b347c9805e 0x17ee01785fa954f 0x2f72330c02f0cc1 0xbc0ab4ab7805e) (w 0x1936017864c82af 0x196a04fc02f013d 0xbc325465b805e 0xbe01780a88c97)) (q (w 0x276184809d0ab1 0x1e72054c00b0e41 0x2fa2acc77f156a 0x180205fc30901d6) (w 0x4435e4b2385c6 0x75c29c8a669653 0x230e46186dc94cf 0x2a6008800f0151))))))) (q (q (q (q (q (q (w 0x13d40d48527099d 0x6a429384d0965f 0xbac3254b3389ea 0x23842c88600966f) (w 0xb8c2a64b4b85d6 0x2aec5d8815a8a9b 0x2d4e5fd82eb11c2 0x2d4a5b3c3730ab9)) (q (w 0xbb40764b538302 0x2de60d2894e85db 0xc25c3cb0915f5 0xabc2ee4bab80e2) (w 0x2c0078b289763 0x2f4e25b84c49653 0x1d925ecc2e7050d 0x265e4cb875d0176))) (q (q (w 0x2f763fd80b50ee5 0x62649981890f21 0x302e0c081870e85 0x302c3bf818b0e89) (w 0x131e28884c69817 0x2dda325c2e30c95 0x95c16089bb05c6 0x26ee48986ba8583)) (q (w 0xba417182bb11e9 0x303603f808e91eb 0x304e06080cb0e39 0x305e123824d01d9) (w 0x3b260cc1810f49 0x50409e80750236 0xbac48c4c1b857e 0x56c11a8604983b)))) (q (q (q (w 0x153c1af8122983f 0x1e92610c2350247 0x3ac19d4c23830a 0x2c6e58d89b88677) (w 0x30962d581ad134d 0x309e17382e101d9 0xfa2614c4b715f5 0x2f404e497192e2)) (q (w 0x30b60d289a69857 0x2c008800f0025 0x16442498b84985f 0x2e1617588e11696) (w 0xa4a324c17d0c91 0x55a618c76704ae 0x35438d41578232 0x107a619c75d018a))) (q (q (w 0x95c489441f8b72 0x30de0e186bc986b 0x30e638086d307f5 0xd4a25fc4bf0e31) (w 0x2b6448587770716 0x119c07a80b3094e 0x3544dd40f5860a 0x7045ec4305818a)) (q (w 0x169c49082bd0717 0xaf4613892a9377 0x19d618d867495b3 0x2dde15d8c2716ed) (w 0x169c49089d915b1 0x29c05986269243 0x95c490877a95b3 0x309c14349218ebe))))) (q (q (q (q (w 0x238c25b890297b3 0x6240834903911e 0x3b20c4c0a50176 0x2ccc4cfcc27133e) (w 0x211e16788469877 0x2bf261ec5430abd 0x2b405e8c3f8c3e 0x310e1f483e51883)) (q (w 0xfea5d9cbb301d9 0x1d9a531c33314c6 0x19ac3594c45816a 0xd2a0dfc1bf188f) (w 0x2c0c4344c4986da 0x7c2581c19b035a 0x1fe43d78c4b8b42 0x27645bb4c4d8826))) (q (q (w 0x2dde12b85a104f2 0x9d40d28c2704f9 0x2a8a627ca9d0576 0x20aa628c6dd11b6) (w 0xccc2d98a530c2a 0x1fea629c4f70b3a 0x1a9a629cc5318a2 0x1ddc33a834d1292)) (q (w 0x314c07bc0e701ee 0x11d423883c90666 0x6f405980a70fe2 0x31343b2828518ab) (w 0x614627846708f2 0x17ba62bc0a508ba 0x1b4c2c1873d09b6 0x136e62986dd0d9a)))) (q (q (q (w 0xa1c167833301ee 0x16dc23a84710792 0x315405980a70fe2 0x313c3b28c5704a6) (w 0x119c23c8c4d030a 0x25d207bc0a508ba 0x17ac3d18c558b42 0x3dc625899698af)) (q (w 0x119c23c8c4d18ae 0x2c43c840f7814a 0x1fe43d7877116ee 0x119c0528c4d01ee) (w 0x1ab43cf40f788f2 0xccc3fd89a30696 0x16cc25984f7075a 0x23ec309844f1002))) (q (q (w 0x6146278803121e 0x1e8c49487b88d5b 0x26ee4dd88649253 0x1ab649486ad0ff2) (w 0x265a494c0a51895 0x2c44904c4b8826 0x312c494877f0826 0x26ec3d74921814a)) (q (w 0x3dc35689210ff2 0x1174052846708f2 0x18042c8893c81ef 0x313c402860f05d6) (w 0xaea356c143030a 0x95c2d082791522 0x22fc46d86dc9243 0x26ee29c89298666)))))) (q (q (q (q (q (w 0x313627b859d17e1 0x313e14281bd18a1 0x16444ddc9bb0bf9 0x104c3b280e5189e) (w 0x1e8c3078c4d0ff6 0xf243568921100a 0xba431e88668d5b 0x9e415d81c10502)) (q (w 0x2dde12b85a116ee 0x313e26885370061 0x2e9a62bc9c10ac5 0x22dc3a4823f0782) (w 0x24ac2a7823506be 0x181430685391002 0x10dc49e85910c02 0x1d94562817b1006))) (q (q (w 0x11a43d18b5305d6 0x1ab45bb88050ff2 0x1df211ac45d07ee 0x25d245bc79d0162) (w 0x16844ec894f014a 0x48a5a9c0a504ae 0x164412e86050106 0x24ac0f38abb0c1a)) (q (w 0x2cdc48c8b4b0506 0x1fe423487a305d6 0x2d4c40289971896 0x29422e80f7046a) (w 0x17ac0528c548107 0x314c073862481ef 0xa1c0f981bd0cf2 0xb3c16982d10c9a)))) (q (q (q (w 0x2ef444341238fe2 0x1d9405380b30246 0x3dc04183c90826 0xfec46d879e8247) (w 0x16cc27b83330ff6 0x200c47d86131002 0x20c1e48123121e 0xccc17a412381ee)) (q (w 0x1440be8b8c846b 0x60455d81070e92 0x5c00f8abc91b7 0x195437280bf12a2) (w 0x236c3d1816d1772 0x49c05280f30776 0x222407a83fa96ef 0x3d61e486d30dd2))) (q (q (w 0x3d439e870113fd 0x23ec4008b770eca 0x48c3fc82351006 0x263207ac0f70106) (w 0x1fe421c81750666 0x3dc07a87851896 0xf7c5f140f58792 0x3144531822100aa)) (q (w 0x2cc07287f11252 0x268c2098765014e 0x313424287fb0f46 0x201405283c90d5a) (w 0x1ab60b68b928247 0x6f4494c44d0dc1 0x243c49e82850cee 0x224c0dc498d8b16))))) (q (q (q (w 0x236a0dcc6770dc2 0x27da46dcabb1352 0x19dc05f86e3003e 0x2fe1e484370372) (w 0x10ac19989c90ff5 0x20042d985e309ee 0x23ec30385c1058e 0x1e8c0b680bf1006)) (q (w 0x3cc4c6864b11b6 0x1fe40938805014a 0x39449e40bf8246 0xfdc1f084148373) (w 0x2d4c09180bf11b7 0x2e5205fc08301ea 0x312c3fc843902ea 0x20c5a980bf0f0a))) (q (w 0x17ac4ba40838792 0x3d607b87ee817f 0x3de09382c11035 0x16844ec894f1035) (w 0x3d43f780a504ae 0x838106 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,465523892145839736004465362548103865081862),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(20,125355601207437),(23,139105066647721),(29,4685909879624235917343),(36,628946386445513113324024627374),(37,13826056335),(38,13826056359),(65,51081027056883904763297813),(67,168),(78,1106912743459423043588),(79,626471413061253009553180926109),(84,981897982156111924),(87,954848886466486293),(91,8892402627796626940069),(95,134152566505599),(103,689132662241525788),(118,12483674284),(119,1085495063746674712),(123,6973684504314034241600),(125,31435281426293639801413652),(126,257520848017068511452417228825),(136,10404224882845128286229),(138,5772050456),(139,1270082716897075218),(143,9371806272641328963731),(144,9224371956933029240979),(146,544759509646406076895413289100),(148,1134986279256858705),(164,4685981957011764920358),(165,1193490186344906756),(166,12544240884268098887705),(168,1720480069539831921),(171,549711874266461908909560070291),(174,15385147574503101579341),(181,1585320401456848913),(196,46246430547039911959314453),(201,15089819494550180372486),(202,77380587633871626576560285),(203,2292182188181463838263381710028846),(204,9261364524271848161428),(208,1315079681447600132),(209,1315106069726666756),(216,99517413433477),(217,1531279404817883156),(218,8707908163811694452869),(219,1031423832416747653),(220,54408229491049938756509719),(223,262470492037476332792386478086),(227,108505778346419773464420417),(230,13209409048328719286359),(231,4686036005155767066711),(233,6235715655576511996049),(240,1432213955031851038),(241,1806001728584532012),(244,572019281593294880),(245,103915929854108),(246,227054990278678),(247,38387896287278551003291673),(248,134152566595732),(250,1753254225954763819422961832527388271059811970501207703556),(251,3910970977696532979718),(253,13134550210374361653293),(254,307042983687519092713074475045),(255,32644834507279763107266628),(257,314470926191642827008533577776),(265,8744747577974843482260),(269,13577312605488242499632),(278,1603343596999450660),(279,720662262310903941),(280,314466089824205014045408100372),(282,4686035998007800537153),(296,15348200029416728305689),(314,103366241058964),(318,1556661),(328,1720444882952626235),(329,6567608391626700038167),(330,130870721258093759498174490),(333,1135011022027194523),(334,4685981949312096215057),(335,73752813785104041485967507),(336,75564874335441879278280861),(349,103915996954781),(350,139100905971886),(351,139100905914525),(358,37783101282031965672456252),(363,1720444882952609823),(366,12986944727088862855199),(367,888872384004896720123672952885),(369,17114325164),(374,1148522920823586975),(377,1715926989540073554),(378,38388006895679902000398401),(384,80273342496835),(386,6678523088335799492672),(388,548888),(389,108311694327940),(390,109411205955716),(391,116008275722372),(392,124804368744580),(400,12544240884268098854917),(401,11953940565911115702276),(404,116561924366468),(405,125358017388676),(407,465523892044420259741250102404323073056789),(413,1540278906819698695),(415,1153061709118447775),(416,13826056326),(425,15053020595190753755202),(427,112709740839044),(429,37783433354955438108090450),(430,113809252466820),(432,38387896287276902206029894),(433,120406322233476),(434,4686022496006152372311),(435,12617949317),(437,3837377677628698558484),(444,33249297417081030716309557),(450,1148557009576632508),(453,11745435807),(454,1008926177124515936),(456,13577312604388730724423),(457,4605276765716465148867941405634022596596088836),(458,262470492037476332790507159556),(459,1153049062989807768),(464,628941247698974383220416831630),(489,8117535783463230546077),(491,117108659953811),(494,711649014467035166),(495,1328598175166021636),(501,63140865368410444705342629295335899156),(503,886396503815519383892395081732),(504,38387896215219308503482400),(515,12876304794493026664514),(526,1720444885033402462),(527,126035128804232467466305562),(531,9371954918370892693659),(532,9408830389920510238877),(536,12987079838376621506589),(542,12101532540046865457220),(546,2515281263158786803703400460992540),(550,1860043827017605158),(566,454910297111822356),(573,2555846082366163931527589801771038),(574,2555846082063747991168796903096350),(581,29319587432472643843104788),(586,711652310518341665),(587,1932106369059225632),(594,12987070831177568362525),(597,12987079847173117673559),(604,1868003),(607,124826092335673094391087141),(611,107599010140684363212816420),(616,1062977070777794724),(619,1720444884832100414),(621,2509078866221395758181278379672622509056213014),(638,1531279404348096532),(643,12544240880419607060505),(644,13429734148748914294833),(645,4686036006804832895036),(646,881501563393400308432514744324),(655,13429734148748914294828),(656,1720444884831969359),(657,13429788191944442740780),(658,1544795152307732550),(666,1080994217999302828),(667,138554573168781),(676,14462814868921438027822),(678,1153061708514443436),(679,131957436039342),(680,1044931881915957381),(683,32644834507279762436161544),(684,815237302916988956),(688,125906229428372),(690,122060220711078),(693,77682782100701645718757512),(694,9445818464107210014801),(695,1819482839713095684),(705,1878068121400131634),(707,1022438075987951764),(737,9335151503865624019122),(742,1144052860663316666),(749,4685981949312096149512),(754,9445872508950931742893),(756,12618009843414641926169),(762,945894393560854487196217425982),(763,1157563659545428159),(765,140204712886453),(772,15237506058023544078358),(773,1148557008301703358),(780,1751936540138848260),(781,106390158035979087915786269),(782,1769950938648330244),(783,1787965337157812228),(784,1896066026362781716),(785,1643872141999194156),(786,1823994134176776196),(787,1842008532686258180),(788,9924825742699498405954),(789,1878069772278399068),(790,38386973855493776128655380),(791,140204713017532),(792,11400650838089163833364),(793,3547417),(794,414379000178327572),(796,3318025),(797,13134568226422340083780),(798,1144031963700273247),(799,119687567288493311217205314),(800,623995533130310267332200071364),(801,3350807),(803,257515709270439689015296950280),(804,12987016787982039916561),(805,17114169513),(806,12752093353),(808,3318043),(809,3350811),(810,314466089639706037113791438870),(811,37782141979261094703915037),(812,3547421),(813,1148555359906676908),(814,3547423),(815,3350817),(816,1153061707239014572),(817,3252517),(819,3350821),(821,3252519),(823,3350823),(824,1769972931565568044),(825,126941712344346214680379418),(826,262470492295739758674184388614),(827,106390084249006641368277023),(828,1819512527466643500),(829,1842030525603495980),(831,12618144951404268347417),(833,20605184100368234344513846969725632540),(834,17181769957),(835,3969679664935341329451999059053977205614166060),(836,3252537),(838,14499618272979467206722),(839,462804790350095957188268001042685331816452),(842,3350847),(843,1531292599561445461),(846,188025011920983),(847,3547457),(848,14942340130748496445506),(852,4685981953163004624958),(853,3481929),(854,240188780772717484930513494038),(855,7261360159256587128833464298807300),(856,80273342496875),(857,14610298737421724516418),(858,92368775725188),(859,1026900988382969956),(860,954843394345042004),(861,80273342496832),(862,1134987379439861884),(864,38388006873161902521286687),(865,14020088513048594620445),(867,2535581006341135234069834351542292),(869,2924887),(871,12544222866021097578525),(873,3514711),(874,9224471039422963794069),(875,1143994578694602878),(876,1720444884026400827),(877,14020088513049668362285),(878,188022327492630),(879,1080944183911415920),(884,3514721),(885,1481741458586779686),(888,126034501659974905484714052),(889,3449189),(890,3481957),(892,31435797944143149395132424),(894,3449191),(895,3481959),(897,14647106653327127003140),(900,508960090515759171),(901,963850593599782998),(905,3481969),(906,76171329507116654844412052),(908,1860053722890649650),(909,684627416702812184),(910,1008886589873487968),(911,12544348966810663952413),(912,810728206269186100),(913,657604719426961424),(915,1148555359906676895),(916,33249297403574080259014678),(921,3137877),(922,454911396824776726),(931,16980517093),(934,73752887527039391577047177),(944,125906229502109),(945,4612194978516762591264),(948,15053034108739421585474),(949,77380587633871627382128813),(955,15089828501747556081668),(960,9224227824150619873437),(961,1616862093402554430),(965,633901773896676373164203933900),(971,1711436585125765173),(975,1612358493171130438),(976,134152565792805),(980,267426484283635822124312592404),(986,1720444885033427038),(990,13577366650332836798481),(991,1148555905836744852),(992,1878069770868924493),(993,1080968925809049744),(994,1531305793096966229),(995,500916249433740747871160036878566971506754),(996,959366238379032733),(997,66498779337639292866560134),(998,13134550210374361849892),(999,3579051200253008257049),(1000,1032519071119906817084119228484),(1001,815207063730429977),(1003,12986944727638283100185),(1004,32644834507279763442909204),(1005,1026919682966593668),(1008,17114833128),(1011,13577312605488242360365),(1012,4685981954812272066622),(1014,12544222866020157857817),(1017,123314344747336099095494722),(1023,12986944723789992796192),(1028,17114218668),(1034,14905541226988472623148),(1039,8458606640825314068308624958464037),(1041,8265136760400524206236),(1043,122407650373614628820762655),(1045,1080962875139153972),(1046,945894393560868001294305509438),(1047,1144039658134085701),(1048,15385147574503235821645),(1050,1139510222869659781),(1052,810733703222796349),(1054,116009819324548),(1059,1612349146718060607),(1066,1612356293946572838),(1072,115465624213973144286511142),(1077,761196308493181061),(1082,6936696433977169444957),(1084,1612345847780466735),(1086,116561924366473),(1090,188022797295698),(1091,1720444885033271358),(1092,1540282755446382614),(1093,114860497212369227316109380),(1094,1720444882952806462),(1095,3416421),(1096,279807698323500494243930701892),(1097,3383639),(1098,2810185),(1099,3416445),(1100,3121505),(1101,1589839396126687324),(1102,37783433354953239219109920),(1103,37783433323428041827393568),(1104,16040476847),(1105,1153061709319479477),(1106,125906229469332),(1107,9445881522748330311893),(1108,1531274456680013844),(1109,3383679),(1110,38388007008281438160666684),(1111,38388006873161902319960095),(1112,56826191963905616159858828),(1113,3121521),(1114,309521886228302930912586989648),(1115,9371648634557662142485),(1116,140204713017564),(1117,8707854093673433104436),(1118,141295566454848),(1119,1612349146718314566),(1120,2941269),(1121,187472571678742),(1122,141304357945408),(1123,141295700901952),(1124,761196308224704645),(1125,9445881522748867182780),(1126,2892119),(1127,3137889),(1128,1724931989905735712),(1129,1544781406935744532),(1130,1030043493346834641665011671122),(1131,1932097572764778528),(1132,2292187139941215097370564656316460),(1133,123155503571029),(1134,17114120351),(1135,13134550210373489418276),(1136,17114218655),(1137,3416405),(1138,2892117),(1139,15637184576),(1140,12654903335411828523040),(1141,1873550777474744352),(1142,1535780805421957152),(1143,29319919527919614859722784),(1144,1589840494832894014),(1145,3449173),(1146,9408699764637844086932),(1147,12987016787981905698841),(1148,1720444885033402430),(1149,16980517033),(1150,945843343459516563),(1151,999917328870785158),(1152,3121511),(1153,15385052987366054707277),(1154,7010478906672380321934),(1155,1720444884227964990),(1156,1711436585125773371),(1157,1585320401457225760),(1158,14130714927699797540944),(1159,16442687540),(1160,262470492037476332793191841836),(1161,11946762375),(1162,1098995419684708499),(1163,1458239),(1164,12752068743),(1165,500916748117353100495016462751283735527490),(1166,1556627),(1167,2007206),(1168,12147990676),(1169,105015844151461),(1170,2924885),(1171,1126034062563754162),(1172,1589827849375375398),(1173,12752117929),(1174,29319845709414273399390228),(1175,3514709),(1176,111230030337156604477898832),(1177,725165861937872926),(1178,1153060607593250925),(1179,3383655),(1180,2941285),(1181,1720444883154198590),(1183,4686036006804832895024),(1184,3121509),(1185,14020097521897922011165),(1186,604186074354930017548337184852),(1187,1157557609613475924),(1188,8458775002182810373307018299220034),(1189,3449175),(1190,3137879),(1191,17114243244),(1192,3449161),(1193,31435650401713008196976648),(1194,31435650392705809076453384),(1195,31435650401713008331194376),(1196,1153061709319880926),(1197,262468981064678267941168398340),(1198,1612345847780663334),(1199,9445881505701738938527),(1200,76171182140357687318487176),(1201,1711498158918287420),(1202,1878069772278267964),(1203,37783433305411993916112928),(1204,37783433305410893599178784),(1205,12148048020),(1206,12618144956902162448454),(1207,2793801),(1208,31435207625812043773804564),(1209,4685981949314579349526),(1210,139654352773268),(1211,1724931989905834064),(1212,3121495),(1213,139100368904339),(1214,1720444885033427006),(1215,17181769909),(1216,1711437685778513980),(1217,1585329197751713824),(1218,37782916796576829731733536),(1219,17181941992),(1220,125350030385216),(1221,1585329197751697440),(1223,187473511243814),(1224,14020088513050473668653),(1225,3514697),(1226,1531279404817883218),(1227,810733705034899477),(1228,3121493),(1229,40546159957512829663711936759556907028),(1230,114860497212360430753120276),(1231,8191138089630942093469),(1232,1711471770639220828),(1233,1026919676791791668),(1234,1589822351347335190),(1235,134153036538020),(1237,9003029036947587162290),(1238,1873554624960053316),(1239,1031423832416821381),(1240,31435650392705808942235656),(1241,462801633332184016474644802299873380966406),(1242,37783433282889047305846804),(1243,37783433354950489835978772),(1244,940942028867007175288410374204),(1245,5192928283520917721183637765505046),(1246,1711436584052219964),(1247,15385147558010427047996),(1248,3023201),(1249,279807093712985204193264795680),(1250,1589827848435712068),(1251,31435650392705809076748320),(1252,34155881083315910609518624),(1253,12101573074642400837702),(1254,1157550457016516708),(1255,141304357945456),(1256,141295700902000),(1257,34155733486841473364394004),(1258,2924873),(1259,1098981675319574661),(1260,1098977826827509908),(1261,16980517096),(1262,71333560125763489279221905),(1263,9335097462319832473764),(1264,85768416796697),(1265,1720444882952634419),(1266,188022327025683),(1267,12544222866021097775172),(1268,1153061709319880894),(1269,12618144956902162473030),(1270,8560320698775009263749),(1271,2007230),(1272,66497856775239681491239059),(1273,62870636653085369849487502),(1274,29319919505397767626555414),(1276,1126034062429560979),(1277,7748434239113395339411),(1278,34155733495849772264980502),(1279,14094924830807268589662),(1280,1458215),(1281,96718234826099057001496593),(1282,841870561897736514734740119572),(1283,66499000599473590939918484),(1284,29319661241973535297241117),(1285,140753864892585),(1286,20771479616327491572077834781940203566),(1287,14020088513050473963612),(1288,14020088513050473570349),(1289,1544788004811014224),(1290,14130777965448451899423),(1291,240188780772717484930849316895),(1292,29319845718422572300247071),(1293,702630265642000437),(1294,15790975944126590918748),(1295,8781442908838572581009),(1296,37782916814591228576940092),(1297,9003056068993060470893),(1298,6493974569610130817105),(1299,14093884496542821785631),(1300,4612235505416387600413),(1301,12617949348),(1302,1540300897387798553),(1303,1477256001303920708),(1304,12544348967910376710164),(1305,12544348967910376710169),(1306,1720444884832100446),(1307,12544348966810663755796),(1308,139105066721452),(1309,38387490355314592152240172),(1310,3137895),(1311,139650795937950),(1312,1535784652907249672),(1313,7047444454062500708488),(1314,107606942200102011332231188),(1315,3468402264857574031380),(1316,9445881521098324426911),(1317,12544812837572283203604),(1318,37783433377478384651042854),(1319,37783433251362199170162708),(1320,38388006841633956014825492),(1321,33249297354027886147059734),(1322,38388006850642804537008153),(1323,1535784654115225638),(1324,9445881516149314142367),(1325,103366240018453),(1326,1720472922714226782),(1327,2150175605558518084890695901233196),(1328,1720513058311233630),(1329,3837346153530818854920),(1330,841876607301413200737071677508),(1331,886437310006136227576350048354),(1332,4686036006804832878630),(1333,13171484235866900856880),(1334,1612356293946572870),(1335,1044961020786016365),(1336,12581165904211053658180),(1337,102767107193235759079784468),(1338,102767107193236858792738836),(1339,14020088513050473963580),(1340,3726665691837676298322),(1341,1724930340168572950),(1342,1080980467325198420),(1343,131955757547591),(1344,124807187701924),(1345,12101573076290526912520),(1346,1873557925105778726),(1347,1612349146718199846),(1348,8191210148874247463057),(1349,1144039661825753246),(1350,1855529781224308756),(1351,1135011021691650204),(1352,1482927),(1353,7305658338148032249991),(1354,1612349146718314534),(1355,1359935),(1356,516135),(1357,14130498728526183006240),(1358,122057536045215),(1359,126035128867289459990429732),(1360,1153061709319880876),(1361,196819360079910),(1362,38387896170176713347817494),(1363,1148557008502694056),(1364,4685981949314378022934),(1365,6494006103054195196039),(1366,1720472922714226798),(1367,4685981953163004461094),(1368,73753035317191152250495140),(1369,14093884498192089227295),(1370,17114243231),(1371,77380587633871626241040558),(1372,1135032458745126981),(1373,761195758468890769),(1374,12101573076292473487368),(1375,1031421083033845924),(1376,1032498818955718821412696924228),(1377,1153061709319749822),(1378,140204712902846),(1379,64079746868077093224218708),(1380,111225344864159682825683021),(1381,9445872510600199241915),(1382,1477237858221293636),(1383,1153061709117513823),(1384,37782326446705681365180436),(1385,38388006895683750760792096),(1386,4685909893919564873760),(1387,1026918033095172228),(1388,15089819494548301324294),(1389,9445881522746920779935),(1390,725166955476254736),(1391,37783101282034714921107488),(1392,119860593524800),(1393,62870636594536924620849285),(1394,13577871053491706593360),(1395,435807185773826451725500874887),(1396,1076455979057537158),(1397,12986944728738600329247),(1398,38388006945224996063715360),(1399,12987070831176964505632),(1400,208924121587772),(1401,14020097521898996146236),(1402,208915598762076),(1403,1711436584052031547),(1404,1720444884831576111),(1405,13209192872247667769350),(1406,119688268305299409180672066),(1407,1148557009375576286),(1408,1153061709319749791),(1409,13134897024933561196648),(1410,1711436584052072507),(1411,1004420922859847710),(1412,1612345847780139015),(1413,9298163434072474353694),(1414,1603340847951945796),(1415,12101532540045589946385),(1416,210015244607582),(1417,9445881522747389509662),(1418,1612345847981465607),(1419,1148556456263385118),(1420,59155838735760517916455815964602900548),(1421,4605621171847474876342859935495687360074891301),(1422,12986944728738600050713),(1423,1860053723091976242),(1424,1026940575633997924),(1425,1153061709118423212),(1426,1603340298196131908),(1427,1720444884026376251),(1428,1135026966690889852),(1429,2271899778577775274351287710793772),(1430,981902380337037398),(1431,9003096601389706879145),(1432,12101532542244747280389),(1433,1085493417432424617),(1434,1612349146718290007),(1435,140199276650655),(1436,1873554626168012838),(1437,38388006895683750760775712),(1438,38388006895682649101434911),(1439,122408425186410819356295234),(1440,119688342092277903713206338),(1441,8228216247351033626654),(1442,1878059875465732164),(1443,1612349146718314583),(1444,12987070831177568526368),(1445,140754602934431),(1446,122060220809287),(1447,1032479775865302696979031826500),(1448,959366236432547868),(1450,1589821251701473300),(1451,1589821251701587988),(1452,29319919527918515347783700),(1453,103366241173652),(1454,1860056473280561214),(1455,9445881521099331322062),(1456,9445881522748598763726),(1457,38387896273767753061204000),(1458,62870636662092569238446220),(1459,111225344864159681416372293),(1460,9408979022453182972082),(1461,17114734821),(1462,53198639737299335484866695),(1463,1612420065218281542),(1464,13134644787616005505101),(1465,1612345847780614223),(1466,12986944721041146249247),(1468,140199880630437),(1469,14020088513050138124341),(1470,1585329197751713884),(1471,1585320401456799761),(1472,188024743510103),(1473,38388006967749042185666640),(1474,1153061708446941343),(1475,13209192872247667769367),(1476,1482918),(1477,1860056471401324606),(1479,11946500231),(1480,1914087020935282696),(1481,29319919527919614859411478),(1483,1728702),(1484,37782510954692559136620573),(1485,194070111248466),(1486,1153061706366836926),(1487,279807093712985204192258031633),(1488,4169401057653117149206),(1489,196820165476431),(1490,13577312605488242237457),(1491,279807698175895011507852148768),(1492,30528956027997586645581844),(1493,59243416400319521383055493),(1494,69826572320835),(1495,38387453493361538668937248),(1496,14020088505352482988085),(1497,12752109740),(1498,9445746363622755115089),(1499,940933566386332928226974343238),(1500,12986944724889504325663),(1501,1855536379099578448),(1502,210562785665106),(1503,29319661241973536102719517),(1504,11946811551),(1505,38388006954232195318456352),(1506,140204109078760),(1507,849258302747764551326900977717),(1508,16040575151),(1509,37782510954693660795961382),(1510,959366238378950809),(1511,126035018141776923609833493),(1512,711647912471830561),(1513,1603338648727093284),(1514,15385147560759206117436),(1515,981897982155882520),(1516,11544084639),(1517,138548733771862),(1518,8412526029114077519893),(1519,792726454291046533),(1520,14020088513049064284205),(1521,161631296610313),(1522,454915245249708054),(1523,37783433305411992103944221),(1524,1031423832416788613),(1525,140204109078697),(1526,34155991763780351859884040),(1527,130306356584580),(1528,140204109005025),(1529,14093884498193632993367),(1530,12987070831176628568093),(1531,12544348973408069525524),(1532,1585320401322639377),(1533,761196308224704647),(1534,1044928033289609351),(1535,8560081978854747611269),(1536,13134590744420476936269),(1537,140204713033950),(1538,13577312602188096593959),(1539,38387896287278551943217184),(1540,14020088513049064382509),(1541,725163654659670032),(1542,53199193144132843315757192),(1543,1044931881915850887),(1544,131948912214040),(1545,8264848494286016135264),(1546,1157541660789178452),(1547,132503634845865),(1548,725165861937610782),(1549,626464157218668824716580651153),(1550,140199075242119),(1551,77078245453455433774923935),(1552,4868370107317572902643869789921426),(1553,1013398437381013534),(1554,125906699329705),(1555,12819202207),(1556,13209192872247869095942),(1557,25691629156803867679301638),(1558,1098981675319533737),(1559,981897982155915292),(1560,6678405971101289545751),(1561,6678405983748827086872),(1562,12148088967),(1563,9297920213305659523196),(1564,1616843949111656518),(1565,4888627758120660172345259332984989),(1566,111225861386506744799559727),(1567,2535563671855448907461399987404804),(1568,2535563671855448907461402336337926),(1569,56494725384528362084999568864028565510),(1570,684593876899897365),(1571,10884056434532395089986),(1572,12101532537847171039300),(1574,140203102314665),(1575,5111761501465224958596606862622853),(1576,454911396623466518),(1577,37388188633641536736641807050451763222),(1579,13023910283276955811888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720985,get4 s2720985 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720985 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c61382bb1859 0x186c21c8b5681eb 0xacc52741238792 0x10dc11842c18b6e) (w 0xc444d5461b82f6 0x31406a82ef107a 0xa140e1897501ea 0x95c2f5827d1522)) (q (w 0x2de451540f58b42 0xa140e182bb0dae 0x248406280d51522 0xe3207ac25701ea) (w 0xd5c1ae81230826 0x344061801306c6 0x248630a8a0a85df 0x14ec4be8a3d09c9))) (q (q (w 0xccc4908799127b 0xb043ae861b0f22 0x19d41f4498d8792 0x1bec47180e11353) (w 0x39c238847509ca 0x2aa4557853b13ef 0x2194490887f0666 0x1e6c3bd88370246)) (q (w 0x16624c6c98d0792 0x69425c80a11472 0xd9c5158c2501ba 0x25d4177898d057a) (w 0xa1416781bd0386 0xf842f5827d1522 0x3d42d082570106 0x220c221863481bb)))) (q (q (q (w 0x313420a42ef8f3a 0xfdc6288793131b 0x9e415e8714947b 0x137c10e81e2955f) (w 0x2c1408b85770c9e 0x1cbc17f812b0bb2 0x24bc34f8659126e 0x28dc0a186c90d7e)) (q (w 0x220c51f816f0886 0xb3c1e4877d0f3a 0x39451e411783e6 0xf241f0877f0eba) (w 0x193e1e48a4f03c7 0x21bc3dc80e518a1 0x16d43278a3d8ef6 0xbac4c684b90b32))) (q (q (w 0x26c06180a1022e 0x95c1e483f707c2 0x16d458f409b8b42 0x16645908ad10d7e) (w 0x1af42218a3709aa 0xd8c1ab835d0616 0xf2441e80130622 0xbba26ac2850386)) (q (w 0x45e3be811701c2 0x28dc35f893712b9 0xf2432781e30aee 0x13dc08b82eb147a) (w 0x1354068802303be 0x3b410282110136 0xa8c1398297057a 0xa1455781bd0792))))) (q (q (q (q (w 0x95c2d0827d1522 0x3b414f86d68137 0x30940d284b90c96 0x2abc04d83671456) (w 0x9f454882850386 0x20c2d080f501ba 0x2fc07b409b84ae 0xc142d0825704f2)) (q (w 0x257205fc09b04ae 0x24dc39785d90aee 0x110c51b86bf125e 0xf2415182bd1032) (w 0x2844d580ec81bb 0x309435d81a50972 0x2abc06e83671456 0x2a4413e85a10f0e))) (q (q (w 0x95c14281c3037a 0x26e041809b017e 0x1fe42338437148d 0x2fe62689a28143) (w 0x1b4c39e882b0be5 0x200c47d84791112 0x3d630388ca81bb 0x2fc3fc84371006)) (q (w 0x1b3421588e307d2 0x2fe1e48889148e 0x28207bc18117f5 0x2861e485b709b6) (w 0x241a08bc6130329 0x45c3fc846714f6 0x1e8c40082e7057e 0x28440180dd11f6)))) (q (q (q (w 0x1644129891f0106 0xa1c167809b050a 0x11d447189a88143 0x25f41b2873708e2) (w 0x3843fc89211002 0xcc07b87650c36 0xb3c3f880830792 0x26c48f80a1050e)) (q (w 0x252439b40dd8b6e 0x20043bb897d06ca 0x1fe420989210eca 0x1c8400a833305ea) (w 0xa1412e87f101ba 0x247c0508287059e 0x2ef206ec5b70136 0x3743d18ab308f2))) (q (q (w 0x1fa206ec09b0792 0xb9c3d141178792 0x113c3b28ab701ca 0x45c3fc84130c26) (w 0x45e16788fb1002 0xccc17a84130ff1 0x200449f87fa832b 0x76c11c8c1709ee)) (q (w 0x78e011802b17be 0x37a139ca151565 0x200c06e81e3032a 0x247c1f080a1022e) (w 0xa1412d825d0b22 0x28614382cf0136 0x1b3455f88e314e5 0x2fc4448209040a)))))) (q (q (q (q (q (w 0x26ec3fd40bf8792 0x11a43fc8c4d0c1e 0x1e8c1e480bf08ba 0x200c2978a74817f) (w 0x10ac21b88e31176 0x22140b688ef0d9a 0xccc20987f908d2 0xf2405f80e50eca)) (q (w 0x237405fc7a3100a 0x164405088050c96 0x26c0418285123e 0x1fec4c78a748143) (w 0x1fe206fc59d01bb 0xf241998c5305ea 0x27dc1b24117837a 0x104c400882b0eca))) (q (q (w 0xccc17a87f91242 0x6f43f880830792 0x45e04d81170b6e 0x1b4c30989eb0ff1) (w 0x139427b87010b66 0x20ac0de833301ba 0x37c08b880311f6 0x26c05081bd0106)) (q (w 0x15dc25a899a822f 0xf9c35f893709c6 0x1fe43038803086e 0x13dc62681a90b66) (w 0x3761e4833301ba 0x45c402864b01be 0x26c04180a1037a 0x37e460879e8143)))) (q (q (q (w 0x13dc19987fb14ea 0x184c49085b31002 0xb043fc890f1006 0x235208bc3c90246) (w 0x15dc28888010c1a 0x24bc39785d90bba 0x20e42218a3711c6 0xf242ce890f0ff6)) (q (w 0x6563c28117100a 0x192c46e8591017d 0x37205fc805050a 0x201432580bf037a) (w 0x2840ca8785022e 0x26c3f780830136 0x26e0d489de8107 0x2fe2050c8b314ed))) (q (q (w 0x11a435640bf82fa 0x26541dd88ec81bb 0xf244618994822f 0x78e02f8ae6832b) (w 0x1762104c53b14d9 0x2f544d6429f85e6 0x23bc23487b085df 0x9d2179c15f0302)) (q (w 0x45a182c0cd0576 0xfa208bc43902ea 0x23944ca40df81be 0x136e0de81da89ab) (w 0x186e1dd851103fd 0x193e43184370329 0x2d1c1a585390ad9 0x2be461e456d8666))))) (q (q (q (q (w 0x1b744a684d68d5b 0x133c0168bee8fd3 0x181c4bf402d89a6 0x78e12581e29177) (w 0x11941d9833913e9 0x35406286bc8767 0x232e28b8a0c9183 0x1cd4628819b09b5)) (q (w 0x29c41f244db8792 0x24bc2bb8a1c91cb 0x23b628883e511ca 0xf9248fc6a50879) (w 0x1cbc2ea49499632 0xf94472892f0aee 0x30fa4aec51b063e 0x104c431498d88ee))) (q (q (w 0x25fa4cdca0b131f 0x143c47249a989ee 0x24dc18c84b70ada 0x265436286ab0d7e) (w 0x28bc26d456d8792 0x1aac199886f1572 0x136e1e486dd0da2 0x207a472c31911c9)) (q (w 0x1b7439a86cd11c6 0x1cd625b83190792 0x160c1f482690989 0xdaa134c8e3111e) (w 0x76c1a9819b0326 0x2c240288b73037a 0x1bec1a6834b1546 0x1cd419982690d4e)))) (q (q (q (w 0xc6404183c9096e 0x26ae2208433103f 0xcd434749ad853e 0x24bc38783ff0722) (w 0x1bbc37b888f1126 0x1ea426080ad017a 0x288422087350aee 0x1a3e28883c90632)) (q (w 0x110c497872f1761 0xa2c3bc471f8e3e 0x277e04186151377 0x1cac37985110459) (w 0x27de3be85b714ee 0x9b413184bf07d1 0x1c9439588f313ee 0xa2c3be85b714ee))) (q (q (w 0x20c131c2af0792 0x104c13189de897f 0x522131c0830c1e 0x14ec1bc41499402) (w 0xde604188830792 0xd4a4efc3330f3d 0xa2c3bd49f78eee 0x18541bc887e941b)) (q (w 0x2f72131c60f04c6 0x2dea1bcc2610826 0xb4423a88971196 0x1fa41b286cd05a6) (w 0x1dca3f4c5b70dba 0x285604184130516 0x285250ec28b0105 0xc4c537426384c6))))))) (q (q (q (q (q (q (w 0x310c01b8a52942b 0xd2c1a683b10aaa 0xabc5bd85d907c6 0x1b3444b88e30666) (w 0xf2436e86d10d56 0x28f60b08656945f 0x7660d48ab103b1 0x91e123824d133d)) (q (w 0x1fa219ac3350729 0x2dea3f4c36508e2 0xc4c28783e91332 0x1de2527c4d3099e) (w 0xf2414585b70fd2 0xa2c18447e98106 0x1bea3f4c0830fd2 0x133c27284b50b06))) (q (q (w 0x30ac1328213007a 0xb3c3c14a53814a 0x165425a8283166a 0x267c0d48a53149e) (w 0xd9423c875f153a 0x1de43ae853b0666 0x167427b83c90516 0x19323c1c5b71452)) (q (w 0x1e0c0414a4f984e 0xa2c3be47838fd2 0x12b420987830fd3 0x185430784b1095e) (w 0x2832131c2630106 0x98e04182630826 0x119c4c089791111 0x16dc39a44ad886e)))) (q (q (q (w 0x21c2257c85d10ce 0x12bc21b84ad032a 0xc244d544af855e 0x219c2db829f01e6) (w 0x20c15783c910ba 0x2cd41108aa28963 0x1a9c37d843d1222 0x16e42dd8bd50a3a)) (q (w 0xa7c18c8a210aee 0x1e0e1e4843712ba 0xfc3958c2b0c41 0xf2417a803b1302) (w 0x295a310c437055e 0xc243c149ab837a 0x12c4310887101e6 0x3cc04182af095e))) (q (q (w 0x188425644af89f2 0x98c2578616895b 0xec44978c42895f 0x13040ff80350dee) (w 0xc6425b83330aae 0x3cc18480830792 0x1a3c30688630a22 0x20c157885d10c6)) (q (w 0x12c630680f30612 0xabc041868f0c9d 0x183407983090106 0x19bc53f8b868aaf) (w 0x1a9c37d843d06a6 0x23b45ea85770b72 0x18341fb8319053e 0x18861e4843712ba))))) (q (q (q (q (w 0x155a327c46915d5 0xc2404182af0c42 0x1ada2abc4b101e6 0x238446e825d0386) (w 0x188450c87b08c43 0x1e4c19982f310d6 0x21b41e483bb177e 0x10dc04185570c1a)) (q (w 0x5f45cf42f38962 0x155e44b8bb08963 0xbce13182f3095d 0x98c257c28b0ee1) (w 0x12b2310c2f30106 0xb343bc44ad855e 0xf24256877d0c1a 0x20c1458437055e))) (q (q (w 0xbcc310828b0ee6 0x2f1c44242cd8106 0x21bc25b83c90632 0x2ec09142f388ce) (w 0x1a3e1e48a788c43 0x219404182f31105 0x30aa3c1c2cd04c6 0xfa41ff8b091772)) (q (w 0x238c44989370dce 0x272c35386a50d56 0xf2418c83bb0666 0x1e0c4e7895d896e) (w 0x21bc13188650106 0x22223c1c0f3059a 0x1fcc31f843d112a 0x2b405e81930c3e)))) (q (q (q (w 0x234c4424a53886a 0x25c2469c3c90632 0xf2418c83bb0666 0x1e0c50e877a92e3) (w 0x21ac38e42cd859a 0x1ebc49980f702ae 0x6220abc45d08f2 0x1b4c028873d1566)) (q (w 0xf8c0ab83fb14c6 0x29419983c90856 0xc4c54e8c3a8f07 0x23cc1fd83e508ba) (w 0x1cac3d789331126 0xf244c086c10e4a 0x304c1238c0e8d83 0x11e40ab87af1266))) (q (q (w 0x2ccc326415788ba 0xfa42f88313059e 0x1b3436988e30e7a 0x10ac3c1815707f6) (w 0x28a419987910d82 0x16dc27b82af0792 0xf8430b8867082a 0x97438e415787ee)) (q (w 0x1ebc49988e110d6 0xd3401b84e2848f 0x28bc35586ff0aee 0xf2419d80eb0da2) (w 0x22541a546c18666 0xd4c23b83b107f6 0x10cc1f186c10c4e 0x2b419983c90882)))))) (q (q (q (q (q (w 0xedc0024783817a 0x1b0435386cd0696 0x1e0c19982af137e 0x143c2ab400588e6) (w 0xc4c19784d10d9a 0x1e0c23b8473000a 0x26fc50a8bb0800b 0x141fd86cd112e)) (q (w 0x2ec3c882470f06 0x209404182af0792 0x192c0d48bfd01e6 0x288c38f40058666) (w 0x91c47087910b2a 0x192c0d48bfd0f5e 0x84c0828960848f 0x26ac1f442138a62))) (q (q (w 0x165425a8313050a 0x4e2197c4cf09a2 0x11644b08423020a 0x14dc29882110426) (w 0x28f43c88c13065e 0x2ff41998005048e 0x218c04183c907c2 0x2dac257864b0352)) (q (w 0x167427b808302ae 0x2ce2002c263059a 0x2afc5ea84b5037a 0x149c0d48313099e) (w 0x167427b824d1666 0x1eec31e8a1682af 0x185c1998157149e 0x55e21b83c907ee)))) (q (q (q (w 0x2582109c18110d5 0x133c185838300ce 0x2ff42ca825d09a6 0x138c4808bb0848f) (w 0x134c26884b50a1e 0xeec19982ef0626 0x6a421b82af0f6e 0x7c0fa42ef8c96)) (q (w 0x238c5ea82ff07ce 0x16e42dd869f0cba 0x1bb437180e901d6 0x19dc06e8b9912ce) (w 0xb3c177846902da 0xa1414188e1037a 0x192c0f981a9048e 0x13dc1e4815716d6))) (q (q (w 0xc2421b82af0b3a 0xa2c2568263059a 0xf8420a8083000a 0x298a002c26307ee) (w 0x6a418981df00a2 0x28ea00fc24d1666 0xb5c06ec90b0556 0x24ec2f9816d0076)) (q (w 0x193452782cf0f72 0x1b4c370873d003e 0x220c233896d1126 0x20dc43284f70c2e) (w 0x24a45dc401f8666 0x6f43dc815788d2 0x6a4123828511c2 0x18344e7864b0776))))) (q (q (q (q (w 0x21942ce84f7003e 0x98c16680830792 0x140418a0d000a 0x14209880e800b) (w 0x5460a88286803f 0x2aa436981bd0e7a 0x15c1c941f58dba 0x1cbc26e834d176e)) (q (w 0x1b1449789370d56 0x39c33a83e90d7e 0x7d423a847101c2 0xf2429d83650666) (w 0x2d430a8817100e 0x183c40d85b70106 0x7c40780050ece 0x7e00288bd000a))) (q (q (w 0x147a0fac31911d9 0xaa411182638c46 0x2f845f988870632 0x1cf41f285d90baa) (w 0x1b4c47188971062 0x10dc1e488890d9a 0x2eea166c4670b6e 0x1d2c4f58893077a)) (q (w 0x2946158abb007e 0xbbe0a1876708ce 0x10dc17783330c59 0x2cf40a288ae85df) (w 0x221c0a284a2865f 0x1afc47188ab0dc6 0x19e431280bd07ce 0xaa415a81cf0a8e)))) (q (q (q (w 0x1e9407480eb065e 0x201c04183c905de 0xb3440d8467086e 0x15c20a2c81b0106) (w 0x293c29c83ad049a 0x1b8c3d28bf3093e 0x238c28780e51156 0xf9c4db8a470d7e)) (q (w 0x16dc2338145016a 0x185c40d855309f2 0x10dc24d80830792 0x51600f80051032) (w 0x7d447382471021 0x246412e86bb034e 0x206417588e113de 0x91e325860d102e))) (q (q (w 0xb361dd8a131109 0xf2412387a508d2 0x183440b8819086e 0x140a2801f0ece) (w 0x3cc24d88da800b 0x1492002c005003e 0xd9419988850aee 0x27fa00fc53b08ce)) (q (w 0x1b4436986ff0e7a 0x91e11f85da828b 0x654177c5d10981 0x223c25b83190e6a) (w 0xcbe1e486dd0d9a 0x2e121c9c4851695 0x26b2211c64b03ca 0x1df415784598b6e)))))))) (q (q (q (q (q (q (q (w 0xf2418487670ee6 0x207c40844738106 0x11cc041828b100e 0x14505859d0826) (w 0x10cc22085b709f2 0x13e42b688108a4b 0x14941458a0b0b3a 0x167420984730106)) (q (w 0x149627c80051416 0x1e1a29bc28b1035 0x149429b45578516 0x282c2ce841308e6) (w 0x11ce27c80050106 0x4ea292c5370ef9 0x223c177420f841e 0x110421988d5103e))) (q (q (w 0x1dcc18c856d096e 0x141e48a0b0b3a 0x11cc184841309f2 0xa4c19788108a6f) (w 0x282c2c5859d143a 0x11cc2f580050106 0x283440c44738a6e 0x11ce041841308e6)) (q (w 0x1de229bc4f70d09 0x1dca25fc413097e 0x12fe25f85db8826 0x12fc311c4130ecd) (w 0x12fe002853708e6 0x7d232ec59111c1 0x1de43af86c18f06 0x1c7e04183090792)))) (q (q (q (w 0x1c7a360c3c90d81 0xe4c29b83790826 0x2c6a38fc0050106 0x24bc2bf86f50e5e) (w 0x1b1c3d486bf0d8a 0x7d4288831907d2 0x1c7c20987790ee6 0x20c15785370792)) (q (w 0x11cc25f8623000a 0x7d4209877a83eb 0x12fe041828b03eb 0x262428884b70f51) (w 0x14dc25f88171022 0x2d423980050792 0x2d1a239c08303ea 0xa2c40c44bf8a76))) (q (q (w 0x7d604181f508e6 0xabc18483c908b1 0x10dc2b644598106 0x9a222cc45910ce) (w 0x12dc46a888f05de 0xf2418c84590ada 0x1450584f90106 0x11662c588e085df)) (q (w 0x23843d883331431 0x217421b84ad10e2 0xf24505858b05de 0xbbe00285370106) (w 0x12b443181c7097d 0x219c4ae888088e7 0x1b043d4447388e6 0xf2443187af0a22))))) (q (q (q (q (w 0x1eda2b6c4b70632 0x257434786c188d2 0x20c211856d086e 0x1404184730612) (w 0x2d2c3d8447385de 0x21c4166845d08d2 0x21744368437095a 0x20c1e482ef08e6)) (q (w 0x311a177c0050a6e 0x119422f8b8716e2 0xccc34789370dea 0x1afc362832f096e) (w 0x203c4088437132a 0x20c1e4830905de 0xbbe002853703ea 0x25c41cb84f9102d))) (q (q (w 0x2044079880f07ee 0xbbc05a8a1d0a6e 0xbbe0fa80050106 0x14dc0fa82f310c9) (w 0xbce1778083000a 0x3ac4d9844d123d 0x1ee447181bd08d2 0x162c22c88d5050a)) (q (w 0xf2427c8a0b09b6 0x2ae441b81f510ca 0x14dc4378083096e 0xbbc1798883000a) (w 0xbcc4ae887e85e7 0x2194041853710de 0xbbc002881903ea 0x20c17788190516)))) (q (q (q (w 0x7d6221875c800b 0x135a177c66b0c7d 0x13942bb81bd152e 0xccc49b88ab166a) (w 0x92c0ea42f38a76 0xcbe0348bd90352 0x516199814507f5 0x26a00cc0190699)) (q (w 0x168c2f3809f0b1a 0x92c12280ec813f 0x11ce46183e888b3 0xd2a256c1430311) (w 0xe652983510072 0x217226dc26b0075 0x16c418c81df0352 0x1a412584ad07d2))) (q (q (w 0x1afc3868ba50ea6 0xf2452782f30a76 0x20c25784ad90ce 0x184443185cf117a) (w 0x181c43384790f5e 0x1aa22b6c0050c26 0xf2425687af05aa 0x22f404184af10ce)) (q (w 0x181c30888630b9e 0x12b62b680050c26 0x134404f84570651 0x6a42978213058e) (w 0x2efc4e6879d09ee 0x1df452783bb12ba 0x231c1fb863d07c2 0x119c30385cf13a2)))))) (q (q (q (q (q (w 0x119c46380830516 0x27e25680050b9e 0x14419983bd069d 0x60455d81070eae) (w 0x115e3bc87990f6e 0x115c2b6c3c9003d 0x27c44486d10d56 0x12b405280830176)) (q (w 0x9ac01d80050c22 0xe2354c083095a 0x205c1dd84ab07c6 0x224c35586e10d52) (w 0x1430888890da2 0x20c184809f095a 0xaac51d85f48073 0xb5416e82d71216))) (q (q (w 0x115c1f1c16d0076 0x1aac37f86e10e7a 0xfec36888930da6 0xc241e483f714fe) (w 0x1bfc39e88608957 0xf41fd86d10da6 0x12ac26d8c2b007e 0x12b400286110792)) (q (w 0x20c05d80a5013e 0x51440b40398072 0x18441e48039007f 0x2ff201cc09f000a) (w 0x13dc12d8c0f1246 0x24640e1886d050a 0x32c06086df11a6 0x18843bc87990956)))) (q (q (q (w 0x136e1e481448957 0x315c32445f5813e 0x12aa1e0c3c1047e 0x1430880830bea) (w 0xfc01c809f095a 0x27c00286110792 0xcbc55586d68073 0x293c06080750496)) (q (w 0x1eec083886b0eb6 0x2ee4028815f02fa 0x1aac370834f094e 0x22144e686d11126) (w 0x2efc3ce833312ba 0x231c4e8877d0776 0x173c04183c90072 0x27c25680050c0e))) (q (q (w 0x205a01cc0830516 0x173c46386110ada 0xe601c8005095a 0x166c47d899b0ef1) (w 0x1401c80b5007f 0x12ae0418467013f 0xd2c1f283b70889 0x1d4a222c6bf0d4a)) (q (w 0x104c3d7885d065e 0x1c3437f8ba5097e 0x25cc30486d1037a 0x14ec23c83c90dba) (w 0xcbe23383330956 0x104c03482470ea5 0xcbc04e8189006a 0x119c04180bd016a))))) (q (q (q (q (w 0x111204ec4ab08f2 0xc6425f8333126e 0xf2404e85370ee6 0x2ec01c80050b9e) (w 0x119c04180b50612 0x276255847108ea 0x91e01c803f0009 0x136a04fc09f0105)) (q (w 0x115a04fc09f013a 0x221436886ab11f6 0x1b8439e83e30792 0x1b4444986d30dfe) (w 0xc241e48333110a 0x2d405d80a5000a 0x27604f809d0106 0xf2404e801f013d))) (q (q (w 0x20c1458246813b 0x23ec29b886c813f 0x27401c88d3048f 0x27e04f8467000a) (w 0x217418c82f31519 0xbce1e485370826 0x14dc3b9831901bd 0xa2c1e4833305e6)) (q (w 0x20c01c809d013e 0x2761e4809f003e 0x16d4471888f1291 0xf2436e87350d9a) (w 0x252204fc4b70632 0x238c44782690b6a 0x22fc29f86ae81bf 0x27c06f86fb1546)))) (q (q (q (w 0xccc1e48319096e 0xde442e4269817a 0xbce2cd82690a6e 0x22fa197c03f0612) (w 0x1a9c37d89cb0aaa 0xc6425b87a901be 0x14dc2ed885c86f3 0xccc01f832f06f2)) (q (w 0x2e1a197c59b0792 0x39c31286fb0cda 0x27c0cf80df01c2 0xf241b58319096e) (w 0xcba070c333016a 0x20c00280390516 0x67e079841481cf 0x1b3421186c11109))) (q (q (w 0x12dc13480df1102 0x2ee21b5c3c90632 0x108c3d884691736 0x23ec12388710776) (w 0x2d2c3db42478a6e 0x25c422e84691102 0x23ec123836b11a6 0x91e184859b0792)) (q (w 0xf84073849b033e 0xe4002808307ee 0xafc2f14005813a 0x15744e084a6813b) (w 0x14dc209885c81cf 0xc241e482f306f2 0xbce2cd8333007e 0x14dc62283790ee5))))))) (q (q (q (q (q (q (w 0xf2401f833305e6 0xc6406f403f8b36 0xed417740df896e 0x1bec1a58885170e) (w 0xc6406f86a70d9a 0x20c1e484b7013e 0x13dc40883330072 0xfc2cd83090b66)) (q (w 0x239a01fc0830072 0x166c40385b301c2 0x21c0418039007e 0xfe26a849e8073) (w 0x17042ff83a71585 0x16542c989fa813f 0x386181867481bf 0x21a2177c59114c1))) (q (q (w 0x14dc04342f38fb2 0xe640980388607 0xdae01c84e9130d 0x18441bcc4ef102d) (w 0x244201cc03906d6 0x1b8c24f436b8a86 0x24dc455886087c7 0x115e3c080ec888b)) (q (w 0x1e42255c5671541 0x14ac25544ad82de 0x17b41688a3a8957 0xb9417644bf8be2) (w 0xbb62a789e885cb 0x115a26aca6b0459 0x115e2f3852f184e 0xb22176c09f05d9)))) (q (q (q (w 0x62c08342c9852e 0x14ae6138bb289b7 0x80c38b82f911ad 0x23622a1c3bb0436) (w 0xbac60f45558a7a 0xe162cd83848acf 0x30022b6c25717d1 0xc1c4ad45ed89e2)) (q (w 0x71e27581c68beb 0x12aa310c0b51855 0x5b432a44ab8ad2 0x19262f58c308ad3) (w 0x65a32ac4ff1195 0x14042aa419789fe 0xd9627783648aab 0x13520a2c4ef0289))) (q (q (w 0x168c22b44d589d6 0x1c1c1832a88af 0x165c1fa84cb0f96 0x115413c85910bce) (w 0xb1406c82750b4e 0x132e2768b468657 0x115a0f1c18303c5 0x14bc3174457857e)) (q (w 0xa0c55388a305c6 0x3b233ac2570c0e 0x115c2c685c50136 0x1aa630985b28b8b) (w 0xbca357c38b0b89 0xbce00284ff0a06 0x12360cb250009 0x1b1e43d888109e2))))) (q (q (q (q (w 0x1b1c3f084e90d81 0xc6427e86c50dea 0x12360c0390792 0x21ec44086c789de) (w 0x13a443480048e2f 0x1c5c30387e10a6e 0x21c01c88fb0d82 0x16cc30984148d83)) (q (w 0x3cc2cd83f707c2 0x13a427b82f28e3f 0xe438f82f38792 0x119c0a2886c8e3f) (w 0x1eda39ac85d11f6 0xfa41a48bb90d5e 0x224c21588e30dc2 0xccc442862d0d9a))) (q (q (w 0x218c23381230f32 0xe43a382f30792 0xf24276873509de 0xe4179859b0d52) (w 0x21cc00f885e85e7 0x143ba88fb0826 0x1c7c01c83c905e6 0x1aa6277877885e7)) (q (w 0xbce04382f30d81 0x267a144c5910511 0x2442357cc271512 0x5ec3ae46c18b7a) (w 0x394552471f82ea 0x1e0e12d84588f03 0x20c3d4c4e90b65 0x166c04380b50ffa)))) (q (q (q (w 0x1f2e17988db0c26 0x1f2c3ba87a90009 0x21c01c88db0c26 0x91c19747a98b36) (w 0x3cc2cd85b309d2 0x181c38b42478072 0x1ea401c88fb048e 0x9a44394247810e)) (q (w 0x13dc27c80050e6a 0xbcc1e4898709d2 0x21c01c80f30612 0x9a612387a90b36) (w 0x293c36f80df0135 0x26e0c080f710d6 0xb7416b80dd0be5 0x1edc16a816d0076))) (q (q (w 0x1b4c370873d0136 0x1e64233896d1126 0x13bc276886d10c6 0x21c05283c90666) (w 0xe43d480f30612 0x184412382f30176 0x2434588409b84d2 0x217c43984670776)) (q (w 0x37600284ff0a02 0x21c06e84e90135 0x9a430882470072 0x37627788008137) (w 0x26c3fe808311f6 0x26e3d48413010e 0xbcc052859b12e9 0x7fa07bc09b1176)))))) (q (q (q (q (q (w 0x21a41dd83330632 0x13fc281885f10e6 0x13a427b84f9000a 0x91e01c808701ee) (w 0x132c18c8b450df5 0x13a4002850110d2 0x91c30989a901ee 0xe6043809b0072)) (q (w 0x26e11e823b0cf5 0x3b207bc5950505 0x91e2d382bd1596 0x262a134cc57094d) (w 0x1dac45342f38856 0x502197c5a50b82 0x25a281c07101ae 0x17ce040815b0736))) (q (q (w 0x75c2a8820d0375 0x1cd611380ec8e2f 0x1c823b5c28b101d 0x31c4f847a9818e) (w 0x169422a809c8f97 0xd3c18b8334813b 0x1144054433586a2 0x60c60d45a58892)) (q (w 0x207e03d80908fb3 0x56a226ca010899 0x1fc2f98153084e 0x17ce29b87d4884f) (w 0x2a8a2f4c8cd0bd1 0xe52418c9371402 0x1b744f28ba3079e 0x91e2f28246872b)))) (q (q (q (w 0x1e722f2c24f03b9 0x15e40a248619602 0x14e4265414586ca 0x101e203844686cb) (w 0xccc2be8b870801 0x9242134447910a 0x136e03484da8493 0x24c2444c5010995)) (q (w 0x152244ac4ff0a02 0x132c551868d0442 0x151c2f745499112 0x289c23c8b808d1b) (w 0x10a2453c8ab1126 0x36c38d442987aa 0xf7e1ef8b869177 0xfba461c0571661))) (q (q (w 0x205a1f7c33313ca 0xfba463c467028a 0x1b84465c893126e 0x129c466c05500ae) (w 0x1d0a469c33312ae 0x153a3a1c17502fa 0xc645a743a38746 0xeec44a48d589e2)) (q (w 0xa2c40948d990e6 0x6de06d81b691b7 0x10dc27783bb1169 0x181c306887710e6) (w 0x23b6280850509fe 0x10ac21b85fb10ed 0x2dac0d988688bf7 0x262c4ec8873014a))))) (q (q (q (q (w 0x117447986e90cc2 0x2bd444e872b0e5e 0x168412b850509fe 0x12ac29a45fb8bf6) (w 0x18bc1c284c9041a 0x12ae4bf88a31456 0x23b425585fb10ed 0x1ecc0b38405108a)) (q (w 0x217c46d87fd156a 0x14d643d88530812 0x1dd22fdc2c70c5d 0x14d6429840d0a6a) (w 0x22763fe8b7b1025 0x214a27ac4f5010d 0xc6459248a38812 0x1f94612886891db))) (q (q (w 0x184443b84370366 0x95c2d08279014a 0x240427788729203 0x13a420285b3108a) (w 0x2c0c3f249018b42 0x1cdc471888f1202 0x28ac13e82cf0bde 0x2112480c5010a0a)) (q (w 0x1e544c584050872 0x2bc447d82c510e6 0x1cdc39e88970dd2 0x1f94556817b0546) (w 0x140428289011026 0x1dd442f885304ae 0x140646d87fc858b 0x17161c584f70b89)))) (q (q (q (w 0x1dd445182c50a01 0xb164298535081a 0x140621f82b712cd 0x185443f453582e2) (w 0xddc03747e590ca 0xdce1b9851e80df 0x3cc08a84671715 0x147e21f8ade86ef)) (q (w 0x6742aa48a382ea 0x223c37f822d0996 0x16e41ff86cd0da2 0x14442eb89090af2) (w 0x1c943778b710666 0x15ae2b5853691b7 0x1fda006c00d11fd 0x6ea47fc7f50072))) (q (q (w 0x13260ee81d50992 0x2c32480c88f1619 0x75404349098632 0x10a62258428923f) (w 0x182a494c4ef1599 0x1b2c44244818902 0x4a305c3c91212 0x10dc21f86b907a6)) (q (w 0x1c1c29143d38856 0xee456445238cf6 0x50c33a8a8a8773 0xa452182ba8ceb) (w 0x62c13d8b5b0e9a 0x12943a7878d019e 0xa0c41886e102d6 0x168412b826108d2))))))))) (q (q (q (q (q (q (q (q (w 0x104c420416b9086 0x5ae33a884b02d6 0x113233ac0f30229 0x129c370844d89de) (w 0x202c424816d0776 0x202a365c4690c1a 0xeec22686e11772 0x202a226c46904ae)) (q (w 0x212427c84f302d6 0x1eac36585b3089a 0x21042d0825711c2 0x25d2226c6750826) (w 0x229c37084a5019e 0x5aa365c46704c2 0x1b2c425874711f6 0x19d420988411016))) (q (q (w 0x5ae2d0844d109a 0x91a365c4670289 0x1294215884b182a 0x2e2c0ba86e10946) (w 0x2f040f882cf019e 0x5ac40587ab0506 0x95c13086cb1092 0x104c420884d08ce)) (q (w 0x5ae2d0844d0cea 0x23ba123c2af0075 0x22341d783b50d06 0xb5455985691276) (w 0x1004369873d02da 0x23ec3ee444d88d2 0x2d2c42644a59096 0x119c4a3845d08ce)))) (q (q (q (w 0x9345ff86b88ad3 0x2464141864d04ba 0x154435c467589f2 0x96c13f8c17181e) (w 0x2dac426427f84ba 0x13b4370884306ee 0x19d41678957094e 0x11a42b487aa86ef)) (q (w 0x24c0c38ae88aa3 0x77c05b820b0132 0xeb41de874f00d2 0x77c0d488428127) (w 0xddc37080511062 0x24c2a88333094e 0x9fc14281c30382 0x24e3ee84f90cea))) (q (q (w 0x1e343d581d30e9d 0x2de0ba816d02fa 0x293c426803b0f55 0x82e0b587f50c96) (w 0x2dc3c6886b0d71 0x24a05bc15f02ea 0xabc10580b7049a 0x70c252816b0fea)) (q (w 0x13e433a827f050a 0x104c420880b0fba 0x1952049c0f3022a 0x251205bc5bb0b72) (w 0x77c3c688a3040e 0x19c0d38213055e 0x181c2d886b91096 0x1f742118b370386))))) (q (q (q (q (w 0x23842c5859504ba 0x1fd40de81570f56 0x21341dd84ef02d6 0x212407981150d96) (w 0x5ae20988410126 0x6c30e8669088d 0x254401b80e91252 0x255c4fa8893126e)) (q (w 0x5b40ab86e10dca 0x23743d58bb908d2 0xccc277881d02d6 0x454365884d0776) (w 0x210407980931092 0x27f201bc80b0826 0x12dc46d40938666 0xa2c3b6415789da))) (q (q (w 0x269a105c03702d7 0x6f40e58a4d0546 0x180c14085b50a72 0x95c17584851492) (w 0x209c010856e84ff 0x2dc426184c103e6 0x182422e86ef0cc2 0xccc27684b70e52)) (q (w 0x15c02a83948043 0x24dc379810116e2 0x1c9439586331126 0x269c1518a770e62) (w 0x27640d285b5014a 0x13b425b86610bfa 0x28045f2437784ae 0x8429c837708ba)))) (q (q (q (w 0x144413f87ab02ca 0x25fc25584fb1096 0x82c3fa82570b42 0x1db44218845103a) (w 0x202c2a9860f006e 0x9fe50587dc8043 0x224c3048acf0801 0xe56105880a86ef)) (q (w 0xe543fa85a104fd 0x8630780211092 0x8407283930f55 0x105430780370eda) (w 0x1052010c3f7006e 0x9fe01b83f70936 0x212a1c9c3950fe9 0x6f40e082bd14d2))) (q (q (w 0xa140d289a70546 0xe562d08257149e 0x1eac211c4790289 0x16844908849072a) (w 0x210c3ee827f1082 0x202a010c021109a 0x841c9427f8516 0xd541bd80488043)) (q (w 0x123424380a88093 0xe4e27986848153 0xd2a1b8c3711891 0x187a1cacb730662) (w 0x111e05680bd066e 0xd02252c3bb17e9 0x22ac0a844fb8732 0x15465aa849e82a3)))))) (q (q (q (q (q (w 0x1f1a2b4c35f0b99 0x145c445456f8e26 0x2842af4633862a 0x1444275853b0b6e) (w 0x10ac49a84c08143 0x10345eb46618afa 0xd8c204838d02f6 0x176233ac35706ba)) (q (w 0x12ac39046858866 0x181c206871b0516 0x1034145871a8e0f 0x2c841518c248e53) (w 0x1b8c44b88d50bb2 0x16d435c898b0d6a 0xc4412b8599080a 0xc2c1e98675061e))) (q (q (w 0x1af439487210b42 0xd74204838d0e0e 0x13021e9c35706c6 0x2a6422244c18686) (w 0x1b84455890709de 0x11741c683bb094e 0xc341b184030812 0x19d4187835706ba)) (q (w 0x18ca1e9c3d30dae 0xc3420146338882 0x19d65d18910861b 0x29e05380b30c49) (w 0xd5c1ae83d315c1 0xa2c35d43d386c6 0x2d441fa47078e36 0x1ca62d6842b087e)))) (q (q (q (w 0x144454f87a10bb9 0x13dc3204747912e 0x1d1c2b58b208c83 0x262c4aa86e300a2) (w 0x2b822b5c3bb0b42 0x1ca42b5874782f6 0x1b2c36b8b690d7a 0x1c6c19985a10622)) (q (w 0x1ac404186b90822 0xc2c18784ef04c2 0xd5c1ae83d3165a 0xe322b5c25706c6) (w 0x1ae42b5874d881e 0xf4c59686b10106 0x9841b1835706ba 0x2b822b5c6b509de))) (q (q (w 0xf4c59686b1000a 0x13bc1b1835706ba 0x99c2eb474f8d6a 0x223c44b8583045a) (w 0x14442db89df0df6 0x7b40ab422d896e 0x2a8c22e8c3882af 0x16440de854f0c0a)) (q (w 0xbac47088dd0716 0x7b619980e507ba 0x55c0f6841117ad 0xd741e98b2d0602) (w 0x173c32086b706c6 0xd5c3a786b90b3e 0xabc2a983110616 0x55e2b587210d76))))) (q (q (q (q (w 0x1adc0ab822d0dad 0xc442a985cf0c82 0xd741e98b2d0616 0x15ac390836306ae) (w 0x55e3a786b90b3e 0x11743c5842b0599 0x17043038b5f0a6e 0x103c1c6801f0dae)) (q (w 0x1ae4277859f0aa6 0xd741e98b2d0e9e 0x55c35e836306ae 0x1a9c24e862a803f) (w 0x187c02a83350c8e 0xf442bc84650c7e 0x7fc18e8317079e 0x144427880930afa))) (q (q (w 0x234a0abc3bb0666 0x25520f6c57d07f2 0x189c1fa80550856 0xecc0ab8353014a) (w 0x104438d874703da 0x1ac40ff8317063a 0xf3c1e8857d0602 0x2cb4199851109e2)) (q (w 0x103c1c683bb07a6 0xc442cf86410d6e 0x1ae400f86bd0aa6 0xd74185830f0e9e) (w 0x24a0abc36306ae 0x1c6c22e874703da 0x1704303841116be 0x154c1dd86cb0dae)))) (q (q (q (w 0x55c277801f0602 0xf4c596874f0d72 0x1d341b1835706ba 0x1ae41ab835d06c6) (w 0x2cd200fc6b50e9e 0x25bc49441578a76 0x7520f6c3c907ca 0x15dc472422d8386)) (q (w 0xcd62ea82678af2 0xe3606180d10e15 0xece03080670e15 0x26d21fcc3370be9) (w 0x18c4138857b0b02 0x15ee21b88828ad7 0x238c44788df07c9 0x264c46183ee8b03))) (q (q (w 0x1bbc37b8893126e 0x232a1f7c333096e 0x12a22c1c05700aa 0x23a2ebc3b50876) (w 0x1bda047c099073e 0x14642ee439f91ae 0xa6c0a042b98572 0x89454941418276)) (q (w 0x89603d83a1084e 0x297214dc4671675 0x1bcc48443a18b6e 0x19c04346278e56) (w 0x99e133835a80cf 0x21a0e3c1c70f3d 0x27c2d2832f0c9a 0xb8a04fc8030c0e))))))) (q (q (q (q (q (q (w 0x17a43d1435b865e 0x17a622e84930946 0x132c40084970e01 0x17a460185390a96) (w 0x11542d2878502e2 0x1d94199835b0856 0x181c20784110ff2 0x1fec40184050fee)) (q (w 0x13e4043409f813e 0x181c2f9809e86b7 0x181c2f9409f9006 0x102447f44979006) (w 0x9422d2c803013e 0x2adc15f842b0fa2 0x1e12128c6070b82 0xeec27882510f9e))) (q (q (w 0x1fbc3fd890f1002 0x1fd44d1840d0eca 0x27c40188ff092e 0x23ec17485a50ff2) (w 0x1f32128c7d51006 0xebc25b890903fa 0x4ac47b84a1021e 0x238c32c86f50dc6)) (q (w 0x10e40a686c90d8a 0x2f2415f8785132e 0x10343f0876509d2 0x1fd424b87fb0fe2) (w 0xa8c1b4845d13d2 0x5b456280a9070a 0x181c56d87a30fde 0x23fc12884810ff2)))) (q (q (q (w 0x242204fc803013e 0x2a627583bb073e 0x21c47d86cb1001 0x946401809f100a) (w 0xda612884050fed 0x1e1421c82f7174d 0x1d940bd83bb09de 0x1c4c5728214870b)) (q (w 0x262c5d386e70472 0x143c054439f8776 0x115c2f38b3f0ff6 0x1e41cf842b086a) (w 0x1d940bd8385057e 0x20541e9840d034e 0x13bc0f9859104ba 0x20ac527838b0506))) (q (q (w 0x1e8c47d89191002 0x1ff43f882cf05aa 0x9443fb890f1006 0x27c40283690fea) (w 0xd446028be280f3 0x24dc4c9870f152a 0x13bc37786f7111e 0x163c5a68646870b)) (q (w 0x15c05985e701e2 0x68428780030002 0x12dc1c287cd161a 0x1fec4d181f3058e) (w 0x243c40185c5149e 0x201429d84ef0fee 0x117412887a3013e 0x19bc333842b08de))))) (q (q (q (q (w 0x1fc43fe87f30c86 0x14ec03c8baf08d6 0x1fd404f88050776 0x10343b2400186d2) (w 0x9443fb80010007 0x244418a83e48003 0x22ac26b8b270af2 0x8ec37186e111c6)) (q (w 0x13bc5d384a9047a 0x14ec5d7846b15aa 0x43c240f18776 0x1ff43f880f10872) (w 0xda43fa809f100a 0x5ec001400180f2 0x447d88008007 0x9443fb88030006))) (q (q (w 0x1fe2000c7d50fde 0x23fa001c0010812 0x1fe44018003081e 0x8fc14e40018002) (w 0x1e64cc814c8007 0x24dc37984c1117d 0x27e25b87250e56 0x16dc37088ab1469)) (q (w 0x6f454241a18002 0x14e428787170de2 0x12dc27685730aea 0xd4407f84a084a3) (w 0x2c3207fc6a70dc6 0x2d6214ec51109d6 0x262a1b4c4370792 0xe7e46a83858dc6)))) (q (q (q (w 0x14dc04184ed0ff5 0x1f5222bc7fd07a7 0x125e400848197d6 0x4e2260c6270669) (w 0x2a6c44345738236 0x171612f80a28b4b 0x17a602b80550c3d 0x1754191851706e5)) (q (w 0x12dc38286a31812 0x160c31286190aee 0x25541a5805500ae 0x1b944a886e3112e) (w 0x12a4370889313ca 0x22ac416432382f6 0x16a1b9c53b126e 0x165c201414b8296))) (q (q (w 0x10602081f68be7 0x7de2a5848d15fd 0x1f34484890303f9 0xc544f3461f911e) (w 0x11ac1d7849e8c4f 0x18c60328ae28c57 0x2ce05985f507c9 0x151444287030d65)) (q (w 0x1a4043464188ce 0x1936480870e8c87 0x19be27687bd0a22 0x1ea2231c4631221) (w 0x11bc58e46a381ae 0x244415882da8d63 0x17c420e82230522 0xa4635086930b6e)))))) (q (q (q (q (q (w 0xd022e3c5c716bd 0x8cc4ac434186be 0x17c62e08601156e 0x1402349c3af16e9) (w 0x225c4dc45018b6e 0x19342af46b5911e 0x13f2326c53b09d6 0x238c18c85110c76)) (q (w 0x81439a44fd911e 0x1bde0ea863b852e 0x1902381c17517cd 0x100418e83cf162a) (w 0x1bf45b884c5110a 0x1cdc39c888f1296 0x73c19984b708ce 0xc7400c471789da))) (q (q (w 0x2dc401e83cf0c82 0x2a8c44284cb0802 0x119c199871709da 0x25444a58737111e) (w 0x6625b87390dfa 0x1ce437e83091112 0x179603485e48e2f 0x10041fd857d170d)) (q (w 0x1e321fdc9371126 0x1b7a39ac80b0566 0xf642e146df803e 0x2764404897487b3) (w 0x35436f45c384ae 0xe43b74747818a 0x5a43d7474d8eda 0x10cc20f474f8ea6)))) (q (q (q (w 0x96c491441f8796 0x1ea606488ba8f43 0x128c253842f14bd 0x2cc1f647d19216) (w 0x15dc5b786048167 0x88c20e47dd8b6a 0x46c0ac441d910e 0x1be100806e8fe7)) (q (w 0x1a8a100c5ad1229 0x34c3d446a381b2 0x179627c85e48f53 0x148a255c6070955) (w 0x13bc0ab452389fe 0x1abe0c186ae82af 0x1602024c3830091 0xdb434143838632))) (q (q (w 0x27e276809e86db 0x212148cb110521 0x21604c80910452 0x77a048c4ff1139) (w 0x1b7a013c329004e 0x79454742298016 0x16e420b85d88653 0x1a0e1da87fe8b03)) (q (w 0x134a3ffc5b7141d 0x6bc19385878b0e 0x2cbc07648038b52 0x20ae07b892b1013) (w 0x20262ca825b1011 0x20ae141825b1055 0x87e10f822309c9 0x2062111c3c908e5))))) (q (q (q (q (w 0x13b40024473800a 0x21bc43b84e59032 0x1fac2cf884b0b3a 0x212a416c40910b2) (w 0x22f43f2840f0d8e 0x1fac24d88770b66 0x11ca3f2c859105a 0x212a239c7eb10ee)) (q (w 0x1f942748473081e 0x29123f2c40910b2 0x41a416c8e3111e 0xeec01f486b814a) (w 0x48e091879a807f 0x1f9443280a5019a 0x222e27784729113 0x219405280c10245))) (q (q (w 0x48e3bd81070fca 0x93c0ef802b020d 0x21fc27c877b00d2 0x17940918c370fd6) (w 0x20643bd87eb00d2 0x48e44589d110fe 0xef42f2cb9b094d 0x1792446c4670792)) (q (w 0x1f9443283c90252 0x21944e884670246 0x187a091c88b0fca 0x10b435286cd087a) (w 0x1a3c418888509da 0x21bc55c858b096e 0xf2441b85370b66 0x21fc27c87e510ca)))) (q (q (q (w 0xd1c250443d8fd6 0x238c44986e313d6 0x27aa1a3c4670d7e 0xf941a2834911d2) (w 0xd1623383c9068e 0x1f9443284670879 0x21ba091c88b0246 0x220c1a3cb6b09ca)) (q (w 0x21fc3f588770246 0x21dc1a341239116 0xd1e445887f0fd6 0x1e6c0c5888d0eb1) (w 0x1f9443283450872 0x48c1a3888308e6 0x1b1c40c41238ef6 0xd163f5887710fe))) (q (q (w 0x13b443781a9149d 0x1ee443b87eb000a 0x1f94432812302da 0x1d64034824f03be) (w 0x21943f5877b02fa 0x206409183450fca 0x142748472800b 0x1e6a002c8190516)) (q (w 0x70c11884391182 0x219413e8285059e 0xd145f588830fca 0x412b890f0fd6) (w 0x20640bd80a5000a 0x2fac4ba87e510ca 0x144878001068a 0x22244ba41238fd6)))))))) (q (q (q (q (q (q (w 0x220c40c81230ef6 0x1fac000834517d6 0x892002c005121e 0x145ed41238926) (w 0xf3407042319096 0xd161f683e70796 0x10721a3c63d0945 0x155459a434988ce)) (q (w 0xf960bd8aee879b 0x107621b84050fe9 0x1fd43ea84ef0105 0x1fd221ec7fd081e) (w 0x18543fe840f07a6 0x29421e9c43d1002 0x43c28839132e 0xf4c3ea443d8fde))) (q (q (w 0x11ce2c285fc87a7 0xf4e1e984090fed 0xfc2250c1830c61 0x2272c16d08de) (w 0x10761e987f9083a 0x270a272c2d509c9 0x2d622f2cadf05f6 0x19441e5841f0222)) (q (w 0xa9c15888151476 0x1c0c1f88bc30dc6 0x4462db84a312ce 0x107e0ba82b30a3d) (w 0x147e23489a50c9d 0x187e371857912c9 0x1fe400082350fdd 0x1fdc20887f507a6)))) (q (q (q (w 0x183406e4631881a 0x20143ea84570106 0x10443fb87f50c62 0x260a06ec7fd081a) (w 0x119c3f7817b0342 0x1a0a0d0c3d30ff2 0xe7c3fa44578dc6 0x5ec0008405083a)) (q (w 0x18c63f783d30ff2 0xf6c21e84a11079 0xd042e6443d878e 0x16bc21e85990806) (w 0x79c12682510e92 0x293c27c83ad077a 0x173c04380fd1226 0x268c2f584ed0972))) (q (q (w 0xe7c40083e1082a 0x1fec06e876502f6 0x16dc21b84e50f46 0x1fbc1e987f90002) (w 0x79e3e0845681fb 0x79c088845d01f9 0x1fc43fe843709ca 0x1fe406e876502f6)) (q (w 0x16dc3fd87ef07a6 0x641d040fd8002 0x1fd420287f708ce 0x1fe43f887fd01fa) (w 0x3f63fd800107a6 0xd061d78331138d 0x24dc37388f70a91 0x14321cfc6a50d56))))) (q (q (q (q (w 0xd34461805507de 0xd0425b87f1073e 0x1fe43f7817b09da 0x146c0ff439f87a6) (w 0xf3c47743a1876a 0x199c1cf43ef88be 0x1ff41a083a106a6 0xfbc27684b70fe2)) (q (w 0x1fe43f7800102f6 0x23344aa439f87a6 0x12dc23283af0946 0xf1c628443d89da) (w 0xa0435181bd07ea 0x10ac18982eb1232 0xc8c0ff87850f46 0xeec288841f1742))) (q (q (w 0x6e40438beb1002 0xccc20a83e10b3e 0x1d940bd87f107ee 0x1fbc1e987f901ba) (w 0x201427684b70002 0x15447180b28373 0x5ec1f289b10dc6 0x13e4127825088af)) (q (w 0xeb41de87490faa 0x79c306834108ae 0x18c43fa88011346 0x6e43fb8405083a) (w 0x5ec3fe80fd100a 0xf4c3fc80dd0eca 0x1fec27680010fde 0xd344ea850c81fb)))) (q (q (q (w 0xd4c02a83370cce 0x1ff419086970166 0xd040f384b70fe2 0x1fbc000817b09da) (w 0x15c20dcc3d30ff2 0x1314287819b14ce 0x1b1449b86f5161a 0x13e412781b90d7e)) (q (w 0xeb41de87490faa 0x268c0f3834108ae 0x107431887f51002 0x1d940bd87fd080a) (w 0x1fbc1e987f901ba 0x1fec27684b70002 0x119c00c82908373 0x16dc14d84e504a3))) (q (q (w 0x1ff421e83ef073e 0xe843f7817b0fe2 0xf4c3fc84b709da 0x250458642918002) (w 0x6425f851d0db6 0xd3627685b708ce 0xd34402861b092d 0x1ff41d08291085e)) (q (w 0x3743b280010fe2 0x12dc3f783d30ff2 0x3f42c587fb09da 0xa460dc87f70666) (w 0x162c1a6c4811009 0x25e436d439f81fa 0x640e784bf0c82 0xcc1cf85b708ce)))))) (q (q (q (w 0x10fc1fa87850d46 0x1fc43fe842b085e 0x13b400087ef0ff2 0x1fdc07e85970b16) (w 0x3741e981b9082a 0xa4418e83170626 0x94414d40198ff6 0x2fac043425182f6)) (q (w 0x147c128834c873f 0x10f41f783530eee 0x43f887fd0032 0x1fe406e876502f6) (w 0x3f42c587ef07a6 0xc5c0dc87f70666 0x663fd8291063a 0x13b43f7817b0bc9))) (q (q (w 0x14441e987f90776 0x30743d142518002 0x5ec3f888d308d2 0x1f543f783d30ff2) (w 0x94421583f50d46 0x1b2c20f88050f0a 0xc4c00c88010776 0x6e43fb84150522)) (w 0x13b407e858b0b2e 0x1d9400087fb096e 0x1fbc1e987f901ba 0x33))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12080611380),(1,4685981949313237065745),(2,138546787311701),(5,119860593524869),(6,999917328870785171),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,15302295604),(15,80273342496881),(16,125358553358420),(19,70125519875978382674305188),(20,125355601207437),(22,73753035317191154599231637),(23,139105066647721),(27,14228332628),(28,16979255381),(29,4685909879624235917343),(31,34155881083317010591031378),(32,3911029531088892821543),(36,76775681921120307311411374),(37,13826056335),(38,13826056359),(51,10268778629),(55,1207024624592855044),(60,14056873898312282120217),(65,6235476935654773530676),(66,515045321926098099812703469702),(67,168),(71,7637744768020833730696),(72,1711466822836895851),(73,4169401061505098842134),(77,15089945617330784911409),(78,9445872513898264248477),(79,1715931938416271441),(80,4686036006804832878640),(83,14942245541958624911366),(84,34156139355750090435895328),(87,954848886466486293),(89,6896281736338326593711902633959430),(91,37783470270965980770877486),(95,1585320401322909713),(103,689132662241525788),(110,12080848948),(111,1022404537124814995),(112,32039855016569794759639046),(115,279807698323500492044639010848),(118,12483674284),(119,1085495063746674712),(120,21103786607843360295315867976577040416),(122,1148557009576755388),(123,1859774),(125,31435281426293639801413652),(127,1029997548335838108322143698969),(136,1416267478904393609361475141414883814428377118),(138,5772050456),(139,34155881083312062117453853),(143,9371806272641328963731),(144,9224371956933029240979),(145,304930057332491587581295972823235071901831),(146,544759509646406076895413289100),(148,1134986279256858705),(160,623988277361513036796581281932),(162,69826572435543),(164,6567612909522462163006),(165,19948161548430509430849540),(166,12544240884268098887705),(168,1860077914092970097),(171,1612358493171105879),(174,15385147574503101579341),(181,954846689523933237),(196,46246430547039911959314453),(201,15089819494550180372486),(202,454914145738465302),(203,279807395833728110513388732462),(204,9261364524271848161428),(207,123159665344537),(208,6641399885816360501273),(209,1315106069726666756),(216,99517413433477),(217,1531279404817883156),(218,8707908163811694452869),(219,1031441424804364421),(223,262470492037476332792386478086),(227,4686036006804832960577),(230,13209409048328719286359),(231,4686036005155767066711),(233,6235715655576511996049),(236,604184865318429917036764512392),(240,1432213955031851038),(241,6383334645262242160775),(243,4612140935321771155488),(244,572019281593294880),(245,103915929854108),(246,4169378539658537467972),(247,38387896287278551003291673),(248,134152566595732),(250,5756068766866458976280),(251,1148557009375387855),(253,13134550210374361653293),(254,307042983687519092713074475045),(255,32644834507279763107266628),(256,117110606307475),(257,314470926191642827008533577776),(260,13208440781556264271942),(261,116553870221365),(263,66497893727275173822021780),(265,761195758737367173),(269,13577312605488242499632),(271,1612345845901418543),(273,391859901388996628),(274,42207532655818064186526380050441371783),(276,8855419053362740609158),(278,792726454156722311),(279,720662262310903941),(280,138552693432444),(282,4686035998007800537153),(291,4686035998006323879967),(292,42207877481547381159018757183136473224),(305,277331515939669825596911108140),(307,37782916828106975731163218),(308,279807698175895012607363776544),(313,38388006850641155940950047),(314,103366241058964),(318,1556661),(319,116553870123033),(324,16845881510),(329,6567608391626700038167),(330,130870721258093759498174490),(333,38388006895682650913603616),(334,1603350194404761668),(335,37783433323425292444385340),(336,75564874335441879278280861),(348,14020088508101261893661),(349,103915996954781),(350,139100905971886),(351,139100905914525),(352,38388006841633956350369812),(354,876630),(356,860291444757594268),(358,4169401061505434837074),(363,1720444882952609823),(366,12986944727088862855199),(367,888872384004896720123672952885),(369,17114325164),(370,140200551743647),(374,9445881522748598501550),(375,210023566270558),(377,1585388572453380128),(378,38388006895679902000398401),(384,80273342496835),(385,2097381),(386,815247201072816281),(388,548888),(389,108311694327940),(390,8191322758105445482628),(391,116008275722372),(392,124804368744580),(400,12544240884268098854917),(401,170158465392035974456711584250157844668441),(404,138551150108828),(405,139102516584605),(407,9445881522747256512685),(410,114852565035854140124397653),(413,1540278906819698695),(415,1153061709118447775),(416,3837359667078278709280),(418,102762605791365006471888902),(419,106394844035934000012558368),(420,14093884498192760496175),(425,15053020595190753755202),(427,112709740839044),(429,1974505),(430,113809252466820),(432,38387896287276902206029894),(433,120406322233476),(434,196828621217879),(435,12617949317),(436,37782510954693660795731988),(437,21103786620225480697445307646606786604),(438,2515281262251981731508037960089628),(440,1477237858623922246),(441,15237582624166152552510),(443,1022615853111144878013015441430),(444,16106987584),(449,15385052987366524493860),(450,1873559573903409184),(453,11745435807),(454,7896021699202881994838),(456,13577312604388730724423),(457,17181843685),(458,13209345994634998440004),(459,1153049062989807768),(463,17114759409),(465,131957435981998),(473,7895967656007152246870),(476,111225344864159682825822285),(480,34156213156237184156049425),(486,59485244981181348125948715801910919212),(489,15100969012),(491,117108659953811),(492,9335151503865624060082),(494,711649014467035166),(495,7261360159256734792849250093940740),(497,1873550777609060432),(498,106390084249001693230407705),(501,63140865368410444705342629295335899156),(503,3579082731498989207584),(504,38387896215219308503482400),(508,32039670540121858879578116),(509,15238334720355450150982),(515,2515281262251981731506388558430236),(526,118209580343348),(527,4612194980717128065053),(529,69826572378143),(531,42207532655818064223487422742966444168),(532,1148538315798208669),(536,12987079838376621506589),(546,15237582624166152749094),(547,14647097639530802880533),(550,172881056634390048085783016660446409359382),(556,102266461036689),(561,17614238573113873849913672600012554271),(566,454910297111822356),(569,1153061708783010014),(573,2555846082366163931527589801771038),(574,2555846082063747991168796903096350),(581,29319587432472643843104788),(586,711652310518341665),(594,12987070839973862440989),(597,17114833077),(598,8264843959344669401113),(599,1008889885857685557),(600,34156139369260889183625233),(604,1868003),(608,4612172464368527310933),(611,107599010140684363212816420),(612,586837986777181534616590286980),(613,196819964174423),(616,1062977070777794724),(618,4169459615997775708196),(619,1720444884832100414),(621,761194658957262993),(626,4686022487209253806111),(634,16175145189),(637,14027382918),(638,126035128889807458127224852),(640,38388006895683748143300637),(641,66498779238544706290983045),(643,12544240880419607060505),(644,13429734148748914294833),(645,4686036006804832895036),(646,881501563393400308432514744324),(656,1720444884831969359),(657,37480722248663321169739820),(658,139648178307125),(661,11678351519),(666,37783433305411991298613273),(667,17181745321),(673,314470926191642827008533602352),(676,7261414632850847524486697215164482),(678,1153061708514443436),(679,131957436039342),(680,29319919527918515213860884),(682,34156249986663390040768556),(683,85765463965721),(684,815237302916988956),(688,125906229428372),(690,122060220711078),(691,9408965509455008759967),(692,1144052860663226554),(693,37782326446705681499455508),(694,125906229338245),(695,578500629091714717540809447373010123718722),(697,56826413324834500674486412),(701,9372080965826292457557),(704,1711436584253612092),(705,124825428239378390542655497),(707,604184865318402917431044767892),(722,314474552378630200908149293088),(737,16376045716),(738,945858736420978835),(739,9445881515600565199054),(747,1585335794821341216),(749,125359425880088),(756,1787965337627672585),(758,1603343596529541197),(760,9445881522748867199196),(761,122060220711091),(762,32039670540121858879045636),(763,1157563659545428159),(765,1148557009039499421),(772,15237506058023544078358),(773,3984965149814155829333),(780,1751936540138848260),(781,309519165813126866775497556036),(782,1769950938648330244),(783,1589839394113216572),(784,3136185199805092503558),(785,15100018712),(786,1823994134176776196),(787,1531277205324841037),(788,9924825742699498405954),(789,1585336894333091919),(790,38386973855493776128655380),(791,140204713017532),(793,14021056788619625930829),(794,414379000178327572),(796,3318025),(797,12819341489),(798,1144031963700273247),(799,119687567288493311217205314),(801,10268844169),(803,257515709270439689015296950280),(804,9408654712693148090391),(805,17114169513),(806,4685981960860525428784),(807,12986944727638753157151),(809,3350811),(810,309519165997544756919495245870),(811,37782141979261094703915037),(812,3547421),(813,1148555359906676908),(814,17114816671),(815,3350817),(816,7221171720671603320452872726536260),(817,3252517),(821,3252519),(823,4612194980715181907985),(824,1769972931565568044),(825,126941712344346214680379418),(826,59485244986133108283040691807511232556),(827,106390084249006641368277023),(828,1819512527466643500),(829,1842030525603495980),(831,12618144951404268347417),(833,1585320400853245984),(834,14020088513048997437500),(835,3969679664935341329451999059053977205614166060),(836,3252537),(838,1720444884831682607),(839,454915245585653845),(841,1585320400450224159),(842,3350847),(846,188025011920983),(847,3547457),(848,14942340130748496445506),(849,959353042293014580),(852,131951596740632),(853,3481929),(854,945897415875457571913424764975),(855,999893685947834513),(856,12987079838376688607257),(857,14610298737421724516418),(858,126035128867289459990233148),(859,1026900988382969956),(860,954843394345042004),(861,80273342496832),(862,1134987379439861884),(864,2576170584952838601561957374214188),(865,14020088513048594620445),(869,69826572460119),(871,12544222866021097578525),(873,3514711),(874,9224471039422963794069),(875,1143994578694602878),(876,1720444884026400827),(878,188022327492630),(879,131951194325124),(884,3514721),(885,1481741458586779686),(888,126034501659974905484714052),(889,3449189),(890,3481957),(891,7047507509406495703176),(892,31435797944143149395132424),(894,3449191),(895,3481959),(897,4612235510914549817373),(899,684627416702812213),(900,508960090515759171),(901,963850593599782998),(905,3481969),(906,76171329507116654844412052),(907,115759333264100950973014040),(908,1860053722890649650),(909,684627416702812184),(910,1008886589873487968),(911,702645111263600673),(912,810728206269186100),(913,657604719426961424),(915,1148555359906676895),(916,527425932573040667241065750621),(921,3137877),(922,954848891298807869),(929,702640713217089569),(931,1080963426908545158),(934,1139528367697231896),(935,8264852992934283845665),(944,125906229502109),(945,4612194978516762591264),(948,15053034108739421585474),(949,123151745196057),(955,15089828501747556081668),(960,38387896170176713347817497),(961,98418170339473),(965,633901773896676373164203933900),(971,1711436585125765173),(975,1612358493171130438),(976,105015374389413),(980,959366236432547864),(986,1720444885033427038),(990,13577366650332836798481),(991,1148555905836744852),(993,1080968925809049744),(994,1531305793096966229),(995,500916249433740747871160036878566971506754),(996,959366238379032733),(997,66498779238544706425299091),(998,13134550210374361849892),(999,3579051200253008257049),(1000,58488567378209363114481932416573603872),(1001,815207063730429977),(1003,12986944727638283100185),(1004,76472675441731484377055377),(1005,1026919682966593668),(1006,108208269694890482143658054),(1008,17114833128),(1010,16913277052),(1011,13577312605488242360365),(1012,1143997876692066357),(1014,12544222866020157857817),(1017,67102393593621030745907342),(1023,14020097521898996146268),(1025,70126147137343278460076165),(1028,9003096601386552770729),(1034,14905541226988472623148),(1039,62870046294216368882516103),(1041,8265136760400524206236),(1043,122407650373614628820762655),(1045,1099010815599034537),(1046,15385052987366054330388),(1047,1144039658134085701),(1050,1139510222869659781),(1059,1612349146718060607),(1066,1612356293946572838),(1072,77380587507724103134986268),(1077,87971198992405),(1082,6936696433977169444957),(1084,1612345847780466735),(1086,116561924366473),(1090,188022797295698),(1091,1720444885033271358),(1095,3416421),(1096,279807698323500494243930701892),(1097,3383639),(1098,1657456611449176144),(1099,3416445),(1100,3121505),(1101,1589839396126687324),(1103,37783433323428041827393568),(1104,16040476847),(1106,125906229469332),(1108,1531274456680013844),(1109,3383679),(1110,38388007008281438160666684),(1111,38388006873161902319960095),(1112,56826191963905616159858828),(1113,3121521),(1114,309521886228302930912586989648),(1115,9371648634557662142485),(1116,140204713017564),(1121,12101532542244747419653),(1122,141304357945408),(1123,1080933736067555392),(1124,761196308224704645),(1126,106691540945158952922062857),(1127,3137889),(1128,1724931989905735712),(1129,2109613264347393164022161720213529),(1132,1657456611449176161),(1134,17114120351),(1136,17114218655),(1137,3416405),(1139,15637184576),(1141,1873550777474744352),(1142,1603340298196131925),(1143,29319919527919614859722784),(1144,1589840494832894014),(1145,3449173),(1146,9408699764637844086932),(1147,12987016787981905698841),(1148,1720444885033402430),(1149,16980517033),(1150,945843343459516563),(1154,7010478906672380321934),(1156,1603340847951945813),(1158,14130714927699797540944),(1160,262470492037476332793191841836),(1161,11946762375),(1163,1458239),(1164,12752068743),(1165,500916748117353100495016462751283735527490),(1166,1556627),(1167,96768164659336),(1168,134156593668265),(1169,105015844151461),(1170,2924885),(1171,1126034062563754162),(1172,1477242806023618628),(1173,12752117929),(1174,29319845709414273399390228),(1175,3514709),(1179,3383655),(1180,2941285),(1182,38388006967746840880463910),(1183,4686036006804832895024),(1184,3121509),(1185,14020097521897922011165),(1189,3449175),(1190,3137879),(1191,17114243244),(1192,3449161),(1193,31435650401713008196976648),(1194,31435650392705809076453384),(1195,31435650401713008331194376),(1199,9445881505701738938527),(1200,76171182140357687318487176),(1201,1711498158918287420),(1203,37783433305411993916112928),(1204,37783433305410893599178784),(1205,12148048020),(1207,2793801),(1210,139654352773268),(1211,1724931989905834064),(1213,139100368904339),(1214,1720444885033427006),(1215,17181769909),(1216,1711437685778513980),(1218,37782916796576829731733536),(1220,125350030385216),(1221,1585329197751697440),(1222,170158797658472577358491870530887147896836),(1223,131951663906912),(1224,14020088513050473668653),(1225,3514697),(1226,1531279404817883218),(1227,810733705034899477),(1228,3121493),(1230,114860497212360430753120276),(1232,1711471770639220828),(1235,134153036538020),(1236,140752857768105),(1239,1031423832416821381),(1240,31435650392705808942235656),(1245,1080947480969355317),(1246,1711436584052219964),(1247,15385147558010427047996),(1250,1589827848435712068),(1252,34155881083315910609518624),(1255,141304357945456),(1257,34155733486841473364394004),(1259,1098981675319574661),(1261,16980517096),(1262,71333560125763489279221905),(1263,1612358493171130455),(1264,85768416796697),(1265,1720444882952634419),(1266,188022327025683),(1268,1153061709319880894),(1269,12618144956902162473030),(1270,8560320698775009263749),(1273,62870636653085369849487502),(1274,29319919505397767626555414),(1275,2150158273491163044391430960373764),(1276,1126034062429560979),(1279,14094924830807268589662),(1281,96718234826099057001496593),(1282,841870561897736514734740119572),(1283,66499000599473590939918484),(1284,29319661241973535297241117),(1288,14020088513050473570349),(1292,29319845718422572300247071),(1293,702630265642000437),(1295,8781442908838572581009),(1296,37782916814591228576940092),(1298,6493974569610130817105),(1299,14093884496542821785631),(1300,4612235505416387600413),(1301,12617949348),(1302,1540300897387798553),(1304,12544348967910376710164),(1305,12544348967910376710169),(1306,1720444884832100446),(1307,12544348966810663755796),(1308,139105066721452),(1311,139650795937950),(1312,1535784652907249672),(1317,12544812837572283203604),(1319,11544109215),(1322,38388006850642804537008153),(1324,9445881516149314142367),(1325,103366240018453),(1330,841876607301413200737071677508),(1339,14020088513050473963580),(1342,1080980467325198420),(1343,131955757547591),(1344,124807187701924),(1345,12101573076290526912520),(1346,1873557925105778726),(1347,1612349146718199846),(1349,1144039661825753246),(1352,1482927),(1354,1612349146718314534),(1360,1153061709319880876),(1361,196819360079910),(1365,6494006103054195196039),(1370,17114243231),(1371,77380587633871626241040558),(1372,1135032458745126981),(1373,761195758468890769),(1374,12101573076292473487368),(1375,1031421083033845924),(1376,1032498818955718821412696924228),(1379,64079746868077093224218708),(1385,38388006895683750760792096),(1386,4685909893919564873760),(1387,1026918033095172228),(1388,15089819494548301324294),(1390,725166955476254736),(1391,37783101282034714921107488),(1392,119860593524800),(1398,38388006945224996063715360),(1399,12987070831176964505632),(1401,14020097521898996146236),(1403,1711436584052031547),(1404,1720444884831576111),(1405,13209192872247667769350),(1406,119688268305299409180672066),(1408,1153061709319749791),(1410,1711436584052072507),(1411,1004420922859847710),(1413,9298163434072474353694),(1414,1603340847951945796),(1415,12101532540045589946385),(1417,9445881522747389509662),(1419,1148556456263385118),(1424,1026940575633997924),(1425,1153061709118423212),(1427,1720444884026376251),(1428,1135026966690889852),(1429,2271899778577775274351287710793772),(1433,1085493417432424617),(1434,1612349146718290007),(1436,1873554626168012838),(1438,38388006895682649101434911),(1439,122408425186410819356295234),(1440,119688342092277903713206338),(1441,8228216247351033626654),(1444,12987070831177568526368),(1448,959366236432547868),(1452,29319919527918515347783700),(1454,1860056473280561214),(1455,9445881521099331322062),(1456,9445881522748598763726),(1457,38387896273767753061204000),(1458,62870636662092569238446220),(1459,111225344864159681416372293),(1461,17114734821),(1462,53198639737299335484866695),(1469,14020088513050138124341),(1470,1585329197751713884),(1471,1585320401456799761),(1473,38388006967749042185666640),(1475,13209192872247667769367),(1476,1482918),(1477,1860056471401324606),(1479,11946500231),(1480,1914087020935282696),(1481,29319919527919614859411478),(1483,1728702),(1486,1153061706366836926),(1488,4169401057653117149206),(1489,196820165476431),(1490,13577312605488242237457),(1491,279807698175895011507852148768),(1492,30528956027997586645581844),(1493,59243416400319521383055493),(1494,69826572320835),(1495,38387453493361538668937248),(1496,14020088505352482988085),(1498,9445746363622755115089),(1506,140204109078760),(1508,16040575151),(1509,37782510954693660795961382),(1510,959366238378950809),(1511,126035018141776923609833493),(1512,711647912471830561),(1513,1603338648727093284),(1514,15385147560759206117436),(1516,11544084639),(1520,14020088513049064284205),(1521,161631296610313),(1525,140204109078697),(1526,34155991763780351859884040),(1528,140204109005025),(1529,14093884498193632993367),(1531,12544348973408069525524),(1534,1044928033289609351),(1537,140204713033950),(1538,13577312602188096593959),(1539,38387896287278551943217184),(1540,14020088513049064382509),(1541,725163654659670032),(1542,53199193144132843315757192),(1543,1044931881915850887),(1544,131948912214040),(1545,8264848494286016135264),(1546,1157541660789178452),(1548,725165861937610782),(1552,4868370107317572902643869789921426),(1553,1013398437381013534),(1554,125906699329705),(1555,12819202207),(1556,13209192872247869095942),(1559,981897982155915292),(1561,6678405983748827086872),(1562,12148088967),(1568,2535563671855448907461402336337926),(1575,5111761501465224958596606862622853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720985 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5c35188030e41 0x2464215843f0f0a 0x1fc43ea832309ee 0xeec1f087ef0002) (w 0xbac27783d30ff2 0x1e8c0728ba081fb 0xf4c3fc817b01fa 0x2dac40040fd8fde)) (q (w 0x3f63b280fd0373 0x10fc39083d70f09 0xa1419383f10386 0x20ac4048b33059e) (w 0xf4c3fc838b149e 0x119c00085b70b3a 0x1132128c3d30ff2 0x1e8c07284e5087e))) (q (q (w 0x68440087d504a2 0xf8407e88050b6e 0x1ff41fb8333082a 0x1d940bd80010fe2) (w 0x1fbc1e987f901ba 0x12401340fd8032 0x293c0d48b33049a 0x16742d986170716)) (q (w 0x16dc27287a309ee 0xf4c3fc85cf100a 0x101420e80190fde 0x9e00080fd0fee) (w 0x258426881a90c95 0x6862ce8beb09ee 0x192c0d4853109a1 0x25441a583130342)))) (q (q (q (w 0x262c4aa86e500a2 0x2fac40083bb09de 0x42e784f7004e 0x1fe406e876502f6) (w 0x642ce87ef07a6 0x1f5407e87f7083a 0x17546048b2a804f 0x2cc230892f0e5e)) (q (w 0x5ec1da83430222 0x16dc2728331066e 0x205434686788167 0x238c4558345014e) (w 0x1b8c37082a70562 0x16dc0bd83e512d2 0x4441dd80b28223 0x2012059c331066e))) (q (q (w 0x10143fa80b30372 0xf4c3fc84bb083a 0x1ff43f880010fde 0x44629f8ba68167) (w 0x25a44c882fb0cf2 0x2b6405383530b72 0x225c1a28633160a 0x13bc4c586e311c6)) (q (w 0xcdc19880b30776 0x101420e87f5004e 0x5ec00c80fd0fee 0x1fc43fe80dd0eca) (w 0x1fbc00083d30ff2 0x6621f87d68003 0x21a013cb970805 0x162c2f340a7849e))))) (q (q (q (q (w 0x37655d80868167 0x10ec24f836f0ba9 0x6860fc852281fb 0x171a0dcc05706a1) (w 0xe94025425186be 0x1e6405887788097 0xc7626888508523 0x170a191c4391095)) (q (w 0x1f6c60743438b12 0x48c35b434597fa 0x47408c80ed1642 0x60c482815b0236) (w 0x28a091c07700ea 0x3b435b83d50532 0x20403f807b1642 0x124c59040a382a6))) (q (q (w 0x4d405142998852 0x4c40c1807500e2 0x120c59040a380ee 0x1224590413188fe) (w 0x309c0514135891e 0x2341d540a380ea 0x8ac119804f011b 0x474007815b067a)) (q (w 0x60c3e5813d0d6e 0x4d403f80a300e2 0x4cc0aa433d80ee 0x60c09a833d069b) (w 0x23219ec07f00ee 0xe6404b4047808e 0x8cc1138047009e 0x474007815b0456)))) (q (q (q (w 0xd343e5813d0d6e 0x28c03880770306 0x89c112404780fe 0x112c503404f8306) (w 0x22c0228a1e811b 0x22c02780968117 0x4c414c833d00fe 0x234590839b074e)) (q (w 0x11c03b81830146 0x11c1eb86b6808f 0x309c0a9404780e2 0x1d402380ed0236) (w 0x28c0468b210102 0x54a023c0770306 0x1adc03d812f0306 0x309c0388047018e))) (q (q (w 0x3e45c9404780ea 0x1174408817b06d2 0xe443784370792 0x4c442e813510a2) (w 0x11e023884300ee 0x48c08c805d0d6d 0x4d4098818302a6 0x1c4023877300ee)) (q (w 0x109406085c4809f 0x53c59080ed0d6e 0x1d4040807f00f6 0x1c4023877300ee) (w 0x11c613804e808f 0x4dc150404780ea 0x1adc2e5812104be 0x1fc03d8b2101da)))))) (q (q (q (q (q (w 0x1c403b80750102 0x11c0c1815b008e 0x2042023c075184e 0x406087730516) (w 0x2caa02ec0c5009f 0x1f8a045c9110476 0x236145877303a6 0x4e415d80011022)) (q (w 0x11c0c1807f00ba 0xe6c59040a38232 0x18ec210809506fa 0x55402e81390276) (w 0x46402381830146 0xaec046800080bb 0x60c08c815300fe 0x4e202ec81100ba))) (q (q (w 0x46402e88b1009e 0x28d2027c0470306 0x1efc000405d8412 0x1b3c2bc896880ff) (w 0x12a437188e3056e 0x1c5c443408d886e 0x2164002884a8147 0x47624382508237)) (q (w 0x1b7a090c43707cd 0x22b2063c0d7018e 0x30d400041238b6e 0x4c613e8000825f) (w 0x1e3209ac045050d 0xb6a09bc437087e 0xfb209cc6710d22 0x1044118413b92de)))) (q (q (q (w 0x54e01b876c829f 0x21a0a7c14f0ef5 0xe741e24155835e 0x74e3f2886482b7) (w 0x1dba104c039109d 0x1f2c00f42258516 0x266419a42278a06 0x144427882668457)) (q (w 0x56e1c0815a8463 0x532119c2b10cf5 0x8ae28884430456 0x9463c680390f1d) (w 0x20fa12fc38307c5 0x25fc00040218042 0x2fdc3998bf284cf 0xa2c05a881b101a))) (q (q (w 0x1e3406a8ac684fb 0xe45fb80048533 0x82610488408543 0xac628883190d69) (w 0x13920fdc1fb0d0d 0xa8c5ea42db8b6e 0x17c219ac4371582 0x5d4245433d8c0e)) (q (w 0xda61598a54869b 0xdbe40682b30f1d 0x8a6008800f0451 0x1a9c1d883910695) (w 0x15045d7437d8e1e 0x131c1518a5a8703 0xc6444782b109fa 0x102440642b189e2))))) (q (q (q (q (w 0x8aa1c8c80f0717 0x23c4251422b89e2 0xe6e145880c8733 0x8a21d0c5ed0be9) (w 0x13521d2c44908a2 0xe9e11e8515033a 0xeae01c8a310009 0x6d2117c183045d)) (q (w 0x25dc3da41b5840e 0xf562bc8b6287a7 0x21f1c7290001 0x16140cc43e593ae) (w 0xfc619983fa8333 0xfba06cc0d90001 0x33400043ef885e 0xfee1dd89c4819b))) (q (q (w 0x259a12cc2590001 0x189a20ec5b9085e 0x183452c442191c6 0xd9e1b38000884b) (w 0x30bc59482b315c1 0x1b24398899c887b 0x112432c812c8893 0x694000444d8886)) (q (w 0x9de13b8000834b 0x213dc27b0001 0x9e400041b18362 0x34e069800084f3) (w 0x213ac2750001 0x31400040d581aa 0x30e0618000818b 0x2064c0c90001)))) (q (q (q (w 0x36c00040d181a2 0x11462d0800081b7 0x222bc5a70001 0x16ac000447f8b5a) (w 0x6ae0d580008903 0x212bc2570001 0x9840dd41ad835a 0xb2e13082ca8377)) (q (w 0x2161c2c30001 0x28ac0004483934e 0x7c60f880008913 0x215dc2bb0001) (w 0x2ad4000448b92d6 0x125e5328000891f 0x2250c7150001 0x25d400042bd857a))) (q (q (w 0x13164a78000897f 0x2263ca910001 0x20d400044d59502 0x140e560800089fb) (w 0x228ec7c90001 0x2a2c000451f96a2 0x16263b080008a63 0x22cbc7d30001)) (q (w 0x2f3400045a1935e 0x16ae45280008b4f 0x22b0c5610001 0x9840f5456d8ada) (w 0x16b651c800083d7 0x265a2d7cb890001 0x192400045c584c2 0x172e61980008b8f))))))) (q (q (q (q (q (q (w 0x22e6cc250001 0x156400045e591ea 0xc1618280008ab3 0x22f6c9a90001) (w 0x25ec000432b8656 0xb2613082c88c4f 0x1322255c4ab0001 0x9840a044c984c2)) (q (w 0x80610080008283 0x2048c2610121 0x1ea400045c38b86 0x19063a380008c63) (w 0x20dbc1b70001 0xd0c000438d871a 0xa6614c80008687 0x2130c2610689))) (q (q (w 0xac40004335866a 0xac662083e88003 0xd1622584530451 0x10ac48489250299) (w 0xfa62f085e30a1e 0x112e3d580390f59 0x4c2229c8a10a9d 0xa9c119454f8bca)) (q (w 0x2c344a083ea8467 0xfae2bc8702854f 0x4fa002c0390009 0x166c07a41098212) (w 0x135c59386c081eb 0x8f41d883b71156 0x193444886ef0476 0x13b425b83191212)))) (q (q (q (w 0x144426045e18a76 0x192621b84c189de 0x1f845d1891b10b5 0x1b3c27b841b0afa) (w 0x24dc38988510256 0xc6418a865911c6 0x1b8c37086e710b2 0x12a4046892d0dda)) (q (w 0x10e441083bb09de 0x106e05d82ad02ea 0x21640ef819b0ad5 0x215c47d84f9049e) (w 0x10e415680bb0836 0x66c435856a8c9b 0x21640ef82af086e 0x62c47d84f9049e))) (q (q (w 0x454034864d0f1e 0x104c427880d01e6 0x1c2c0cd8bfc849f 0x29406580c10ad6) (w 0x192442884f709b6 0x19343c782af086e 0x2034079811500d2 0x104c427824f10ae)) (q (w 0xa143c181d489b7 0x41c060870b0386 0x24b20eac18b00d2 0xc4c3d684f982da) (w 0x7540658bab045e 0xc6427c465180d2 0x6bc11788510f5a 0x78c317863c89f3))))) (q (q (q (q (w 0x6ec12f82c7041a 0x116460784f710a2 0x1c2c0e1828504b6 0x66c27c81070182) (w 0x19343c7818b0ca2 0x2034079811500d2 0x13bc209884f0776 0x136c42c824f10ae)) (q (w 0xd0419b83a084bf 0xe8618c89c9132a 0x1e3c0c5886b04bd 0x3cc08a80690c9a) (w 0x97e209884f101a 0xd7c1ac83c50109 0x32c1178071024a 0x1e0c58009000e))) (q (q (w 0x16c40dd81e5156d 0x96c22c8c0f09ee 0x70c48c82850b22 0x41c0ea80c10e16) (w 0x166c12f842b000e 0x62c12784db10b2 0x213c034864d0f1e 0x3cc08a880d0826)) (q (w 0x14cc31d84c8800f 0x16c43c585df0bc6 0x24640e188fb04c2 0x7643e18c0e8013) (w 0x16442ca800909ee 0x260e18919050a 0x23ec08180c10e16 0x2647d8008810b)))) (q (q (q (w 0x216c31e853b175d 0x70416782bf01ea 0x1c2c12e82850506 0x5f408381810012) (w 0x23ec42b8751077a 0x21642cd8085101a 0x213c0798115086e 0x26003842b0826)) (q (w 0xafc3f0811f0279 0xa1414181c103a2 0x241d9810504ba 0x10dc42c859b010a) (w 0x454209884f0856 0xc72004c00701e6 0x238c4df89950626 0x2fc2bc850f0dc6))) (q (q (w 0x5f41578969130a 0x17ec3254085877a 0x2e9c287853b10b6 0x215c277823f0962) (w 0xef4406817d11f6 0x104c42780070ea2 0x6a404240c18012 0x192c4ca885109ee)) (q (w 0x16dc371885b11c6 0xabc4b480bf0af2 0x45400480c110b2 0xef4406817d01e6) (w 0x104c42780070ea2 0x13dc0d780848013 0x1b8c471899510a2 0x10dc4b480bf0af2)))))) (q (q (q (q (q (w 0x2161de817d055e 0x181c31782c71541 0x143c29c853b10b6 0x8fc0be84b1174e) (w 0x214422e80a88183 0x22e427b85f10a1e 0x18f2054c7e10c0e 0x216c29d83c10426)) (q (w 0x13bc060842b0152 0x21642cd88fb10ae 0x3cc08a8009010a 0x1d441de880d02fa) (w 0x26209884f000e 0x215c47d808d10b1 0xef4004878f0836 0x454003875102fa))) (q (q (w 0x2034209884f01e6 0x95c489838c800f 0x1e00384510b86 0x1f7a004c6f517a5) (w 0xaf42414007800e 0x23621c80f0810b 0x21a054c5f50a0d 0x16ac04340c1835a)) (q (w 0x3c62e680868197 0x40608080a50ac1 0xb5a092c2e30bfd 0xeec5d7413d88de) (w 0xec42ae418182f6 0x6be60288548317 0x6ee18a83b50695 0x21520e8cbe3069d)))) (q (q (q (w 0x19d20eacaf9042e 0x208c19e41d990f2 0x181c08e859b16c2 0x10e40ba89d2823b) (w 0x2bc2e2876c8427 0x85e4768868815f 0xc642818661092d 0x21a117c88f11c6)) (q (w 0x7ac2f1424f8c96 0x21a0f5c5c105da 0x24362425f8356 0x260d9831909da) (w 0x135a130c6f70501 0x14ec49b88ab10aa 0x6a60d4808685af 0x1a12176c8fb010d))) (q (q (w 0x1a4c231431d8b72 0xa5c165434b8fa2 0xe36276890886b3 0x1e6a1d9c2af0ecd) (w 0x216a191c1370646 0x205a1e0c84d0072 0xd7c22d441b9376 0xf545ac435586aa)) (q (w 0x896003822486bf 0x2afa1eac4ab101a 0x65c0de8851035a 0x2c9c0ea855d10aa) (w 0x24dc45587130bde 0x118437086e70472 0x13bc5d7898b174e 0x1e3c1c483bb02e2))))) (q (q (q (q (w 0x103c19583a5109e 0x14ec003876f1042 0xbb442b83d510b6 0x10520cbc42b010e) (w 0x6b61678197000e 0xfa41c4c4c70579 0x17b4277878f10a2 0x65c41f81ad089e)) (q (w 0x215c003876f0b36 0x65e167808705da 0x214c2f685e110a1 0xbb442b883f1042) (w 0x6b604383d510b6 0x213c0c08c270c79 0x143c10881ad081e 0x65c2ef85e3101a))) (q (q (w 0x14ec003876f0b36 0xbb442b83d510b6 0x30140df4181859e 0x1e7c54a83b9066e) (w 0x118423586fd0e26 0x17bc5d787390e76 0x213c3c783bb02e2 0x2084429840f0656)) (q (w 0x216c29d80070ede 0xb3c176885707aa 0x14dc42884e90b6a 0x65e043818104ce) (w 0x1cdc11782c3005d 0x21440cb883f09ae 0x16d4133853709d2 0xbb442b82cf0302)))) (q (q (q (w 0xbe04383d510b6 0xa040e081cb0109 0x2162cd85b304ae 0x2120c0c90d0bdd) (w 0x4c2017c087005e 0x18f40a44085859e 0x21440d28131184e 0x215c2e682570912)) (q (w 0x184c427885b010a 0xbc176808707aa 0x1c3b7839b0712 0x2160ef8086805f) (w 0x21a0a4c1a5010d 0x13dc043406180c2 0x9ea0d6c85d032f 0x24b20dfc0c304b2))) (q (q (w 0x16a0e5c319077a 0x164413c4017802e 0x110c260422f8b0a 0x1409b862c84b3) (w 0x76e0ed80868657 0x25a21cdc6d504f5 0x25f21dcc43f02e2 0x22ac3cb8a1103b2)) (q (w 0x1c3c3868897126e 0x2e0c2ae843b085e 0xeec2db8511096e 0x2e0a0ecc4ef0a76) (w 0x9821eac5170876 0xf9401182bd0382 0x6ac12b845709fa 0x98622885c28357)))))))) (q (q (q (q (q (q (q (w 0xfa62f58559019a 0x5b41f4848f0929 0x172c2a743e982ea 0x694116442f8eba) (w 0x17c14082e30496 0x1d04043842f0386 0x123c3af816102d2 0x102c3c7422d84ae)) (q (w 0x1e343ca87910106 0x20c20587ac885f 0x5843d787b30f56 0x169c18284e9085e) (w 0x79412581a503be 0xfa4262806904ae 0x2322034c22d091e 0xf720d2c15f01a2))) (q (q (w 0x9820b4c72302d2 0x123c0d281690186 0x21c1168069025e 0x594247877e80d3) (w 0xf72097c06902de 0x17940e181b1018a 0x4c44708285098a 0x59412b812f010e)) (q (w 0x5943b8406980d2 0x4a097c4950f5e 0x1dfa009c71d02ea 0x1dc20b2c17502da) (w 0x2e3a0b4c71f095a 0xf2416041a584ae 0x77e61381308363 0x1e42116cbd10e9d)))) (q (q (q (w 0xc143a1875302e6 0x41c0318025098e 0x18e209815f01a2 0xd0c0d288fd0e39) (w 0x12fa068c0cd020e 0x3743a941a588a2 0x18c068879102e6 0x21a06ec41302be)) (q (w 0x30c00981739226 0x95c3d780d101ba 0x4e031841302be 0x10343c783330655) (w 0x33406980cf0f3a 0x6940ba8069014a 0x41a009c0690026 0x1e4406680638c86))) (q (q (w 0x50c0b0816d045a 0x4e0af84130026 0x21a061c25702e5 0x11440f40cd9256) (w 0x1d040bd8752808b 0x5dc0be8770819f 0x12244918aaa81a3 0x31415d80750e3a)) (q (w 0x131c61382e101aa 0x95c09881a5050a 0x2aac56b848881a7 0xaec2c4807503c6) (w 0x131c61380d50b96 0x5ec09881a5050a 0x1a40af825701a6 0x344067812f024e))))) (q (q (q (q (w 0x70c04340d38026 0x354062872301bb 0x95c0bb81a5050a 0x3742e5417780d2) (w 0x95c0bb81a5050a 0x5de093801300d2 0x31406a80dd0dbd 0x14c4014804482fb)) (q (w 0x18544908393038a 0xaec244817d0786 0x11440d28285098e 0x34c034815f04ae) (w 0x524241402982ee 0x20c49086a8808b 0x131c31881c502a6 0x114412b81a5050a))) (q (q (w 0x1a4204876f0eea 0x4c01480c302d2 0x20c207878c80d3 0x21c490879909de) (w 0x10243ca84510f1e 0xa40b4806902de 0x189c1ee40138026 0xa612b89130356)) (q (w 0x1014167808d0f55 0x21c014877f0262 0x1ecc00984ab0f76 0x1ee420487af0f4e) (w 0x1eec0f487ae8053 0x1eb422584ab081e 0xa63dc80130052 0x1ee401482ed0f6d)))) (q (q (q (w 0x121c24682288053 0x2362c0841c80d3 0x1af404388fb0dbd 0x5be28f829881a7) (w 0x33a0bbca330009 0xbd400240cf81a2 0x246282809081a3 0x120bec59b0679)) (q (w 0x295400241a59452 0x70e276860a8357 0x12006c3db0019 0x13fc13141c586d2) (w 0x7a632b800483c7 0x89a130c4ff1655 0x8740ea42278306 0x8765e5800483ab))) (q (q (w 0xe6a131c4f10c35 0x7e4045429988fe 0xe342e88bce8117 0x21c04184b7032a) (w 0x2f4c11184bb042e 0xf2436e86cd111e 0x20e18c800509da 0x21a0cac24b010d)) (q (w 0x69c04341f9849a 0x85e1228086834f 0x21a032c065010d 0x704043405f80be) (w 0x7260e480868383 0x21a0ebc1d7010d 0x304269408783ba 0x37435d41dd8902)))))) (q (q (q (q (q (w 0x2a8c49c87cc8447 0x167c2d94245896e 0xa6a125c6df06b6 0x95c28e83e3087a) (w 0xc3c06985cf0616 0xa2c1ae836306ae 0x1aec36b817b0382 0x92c30a860d0e3a)) (q (w 0x92e36f84050e16 0x6ca0eec4f503b9 0x238c1c18bd504de 0x1522126c319086e) (w 0x119422f826f8376 0x93434786a70df6 0x16cc35b845109da 0x34436b860d16d6))) (q (q (w 0x10dc206870b0666 0x104c38e84110d72 0x1b7c00f830106b6 0x1c1c00fc6bb01a6) (w 0xbd61ad826685c3 0xc0617086df0c2a 0xf841fb801f0829 0xb8417a43018602)) (q (w 0x92c14042f58dbe 0xc3c1b185990bee 0xc0435c825705ea 0x1c6c06985cf0622) (w 0x92e1708451003e 0x1b8c5a4845d0619 0x1adc2768319066a 0x1ae4185831103ba)))) (q (q (q (w 0x1aec0bd80d3080a 0x1b7c17084090e3a 0x7c38d824b0e16 0x13c3aa401f861e) (w 0x262027c7930f62 0x34e039819500ca 0x27e40eec0dd003d 0x92e2cf80f7050e)) (q (w 0x17639e870100b9 0xa9a17ac4371761 0x161a153c4430632 0x962d480250046) (w 0x2d920c5c53d0315 0x5cc00f4301842e 0x252182c0db0192 0x27b2021c0990086))) (q (q (w 0x1be4420430b82aa 0x9741428411037a 0x14403080670e3a 0x21d2186c4ed0666) (w 0x28fc08f88af06b2 0x280c4318b6b10ce 0xa0c3c881c1059e 0x8b412e81e9050a)) (q (w 0x184321871d0ea6 0xabc1fb8209020a 0x203c3d7859d0b86 0x1862088841000a) (w 0xbfc38e82cf1239 0x76c0af823901ba 0x65c0308107010a 0x203c2ce85c3055e))))) (q (q (q (q (w 0x1862088841000a 0x11dc07082b1137d 0x1b74442831d01d2 0x224c47188970676) (w 0xabc03086990d36 0x203c42f88250b86 0x104442080050792 0x7a2030c59d0f5e)) (q (w 0x304c078879102c2 0x76c07b80dd0c76 0x184081802d010a 0x1ebc2088841101e) (w 0x21a030c59d032e 0x41614382850f42 0x182083c1c101d9 0x9cc433824f0352))) (q (q (w 0x104442080050792 0x1863d7880f0666 0x2f408fc93707bd 0x5243e6846d0dde) (w 0x58627684b70336 0x7a61ad81f90109 0x209c33689371851 0x8c40e186ef0882)) (q (w 0x7a44318511053a 0xc6407580e902c2 0x2174276830d0106 0x9cc433824f00c2) (w 0x203c42f88250f5e 0x21041e480050666 0x9740ee40618822 0x75a0b0c8e111ba)))) (q (q (q (w 0x19ba116c35b03f2 0x58403042b18632 0x16cc0e381ac861f 0x8b42c588630c2e) (w 0x6b6433880f050a 0x133a116c4ef1279 0x1674293879101be 0xc34245885d034a)) (q (w 0x218c1ad81e90206 0x1c7448e82cf045a 0x16dc0d681bd01ba 0x824199830f10ce) (w 0x1044420800507ee 0x70429540df80c2 0x2f6406f80610207 0x11b206fc06101be))) (q (q (w 0x217401980830c42 0x95c12e81a9003e 0xf241438285184e 0x21720d6c19b0286) (w 0x5240d4818908da 0x66c0d681c90206 0xf24030814301be 0x47a030c4111082)) (q (w 0x91405686ef007a 0x13b4041846d0f9a 0x97c0aa885d096e 0xf2419988250336) (w 0x18400a84111082 0x12d43758928807b 0x1d4c2678313077e 0x6f40ca8207036a))))))) (q (q (q (q (q (q (w 0x65c2ce81db010a 0x7a443184ef0666 0x3a44c681c281bf 0x20c288823101d6) (w 0x7a443180df10ba 0x20941398867049e 0xf24002833310be 0xec423d40e9802a)) (q (w 0x70c0ff84410866 0x20940e385110462 0x141e4833310be 0x3ae18c84ed096e) (w 0x7a408fc10303b5 0x37c08f418986b6 0x218c075885d032e 0x203c07487af0312))) (q (q (w 0x18403384111082 0x211c1b9403d807a 0xff2030c53b126e 0x93a033c3ff071e) (w 0x52426240df8352 0x219c2da829901d3 0x1bd43968af314ee 0x12e425b82570986)) (q (w 0x3ae28884eb0976 0x3ac0cd83050915 0x165c42040eb84ae 0x3ae01e877101d6) (w 0x52409882e310cd 0xbc417d8489127e 0x1dc414580eb0546 0x252c51640eb807a)))) (q (q (q (w 0x219c2db8a270e72 0xa2c228835b178a 0x77a08fc03d0ee2 0x6c442041498292) (w 0xaec00f87910192 0x95c14284c701ba 0x11441ad8bc510ce 0x52424580a50912)) (q (w 0x1dc4145811f0f5e 0x6c43c84189807a 0x62406d80d51082 0x1ebc0a4848b014a) (w 0xd6c5e28867023e 0xf43b8828b08a2 0x13441f98414823f 0x185c09882e30422))) (q (q (w 0x32c06080f104ce 0x218c075885d032e 0xa2c1fb85cf023e 0x1222075c03d0ee2) (w 0x11e43d781490712 0x219c1768863028a 0xa2c07588650956 0x2db2075c03d0ee2)) (q (w 0x65403a811f80be 0xa0431d81d68313 0xb4c2a388f8835b 0x2f4c1ca81fc8363) (w 0x7a0dac4b7071a 0x2e005800f0022 0x43c00e862900dd 0x1e1a007c12b025a))))) (q (q (q (q (w 0x10ac21c85e7057e 0x1d40ca82148023 0x6a4267401d8352 0x212037c5a30a5e) (w 0x772096c207041a 0x112082c105034e 0x23a022c4570586 0xf442741c780ea)) (q (w 0x26e04d83528393 0x8a20eec65d0acd 0x10c04b807700fa 0x1de0de8a868087) (w 0x7203ec5290015 0x145c2ee41df8a5e 0x7a657e831d0d66 0x238c44b89bd0241))) (q (q (w 0xdfc1e24121886e 0x1d404c808f042a 0x2044126881883fb 0x7260e48770840f) (w 0x60c03a81950131 0x71e0ca81c68133 0x157c2ae82391449 0xba45e4865a8413)) (q (w 0xe8c2f9420d83ca 0x164410682830c0a 0x2c1c0b387668423 0x1a0c34986a0842b) (w 0xa8c4ee422985ba 0x9361548af6848b 0xe74172819513e5 0x2d7c30085fd0102)))) (q (q (q (w 0x17c03286de8533 0xb7602684028587 0x247a108c2110505 0x1dca171c23900a2) (w 0x1dc43bc877b15be 0xc361578a1a860b 0x5943c381630f49 0x5961368bd282c7)) (q (w 0x9b612782c701e9 0x10ac136840d0ef9 0x10343bd430f8516 0x10dc145830f0623) (w 0x7cc12d8106861f 0x842083c283050e 0xcae4418b171616 0x244459f854101cd))) (q (q (w 0x179c0f9850f102a 0x96c0e082bf01da 0xb3c14182870b22 0xe0219dc2d305a2) (w 0x6f42b2433d88d6 0x18416b832d0687 0xd5e29d821b0e1a 0xb1c03a81090529)) (q (w 0x1b640c186af0e7e 0x26c3a085bf04aa 0x11741ab823f05f6 0xb14206853b175e) (w 0xcf4145830907ee 0x10343af41098776 0xbf429d820284ab 0x10ac12a8109093a)))))) (q (q (q (q (q (w 0x4261458435085a 0xaac152833d06d5 0x11bc01d816d175e 0xb1421a842d0212) (w 0xeec145830907ee 0x42417c833a8213 0x10d4216842b0b36 0xa2c18483f7058a)) (q (w 0x1de2084c30f0776 0xa2c0848203881a 0x95660280408213 0x11ac1d78545175d) (w 0x2ce2c880b2852b 0x276a084c2ed0211 0x13bc4dd42f989d2 0x42608482f9081a))) (q (q (w 0xeec07385391541 0xb1c0b686071092 0x3d4287845d1686 0xbe642688b902fa) (w 0x11ac19e82f70a85 0x301a17ec3bb080e 0xeec17e84610b7a 0x9e167802685fb)) (q (w 0xcb4013834305ad 0x1c34388895106e2 0xdd4073855d08ba 0xeec40e884505fa) (w 0xfdc0bd811485fb 0x49c2e782fc861f 0x10ac17c8a7d1092 0xbe6084830f05da)))) (q (q (q (w 0xbf61dd83fb094d 0x212217cc40505f1 0xbe4202833b89de 0x1f2084c10905da) (w 0x7dc45c817d090e 0x7ac29982c880fb 0x5f407a860700d2 0x1d72034c59b1172)) (q (w 0x54c21c840d0516 0x1a207ac28b0212 0x101407a406980fa 0x3d621b820a80fb) (w 0x3d2084c2eb0421 0xa2c18840f5880a 0x205203ec07d01ea 0xa2207ac2cf020e))) (q (q (w 0x1094300858f05ba 0x41e248860d05d6 0x7de145840d0ee1 0x7f20efc2c703bd) (w 0x464161801f0056 0x60c3ec813f023e 0x1d40ca82c703ca 0x102403e81f68057)) (q (w 0xa1c037810280fb 0x17c00f410381ee 0x203c21b8818827f 0xbb4105c80b03ef) (w 0x2a2108c07d080a 0xcdc02b86e311c6 0xbf44a984a70662 0x14aa02bc4ef0776))))) (q (q (q (q (w 0x1e94054cc27019a 0x16fc16c81a0819b 0x7bc5d780e704d2 0x420d0c53b02ce) (w 0xb9c297806f0b1a 0x166c0a18103019a 0x11bc0d0406f832e 0x7be10b8c0c8343)) (q (w 0x12ec0d0806f0f49 0xeec1bc84350b9e 0x1a92037c80f102e 0x16454182cf16ba) (w 0x2cc3a585b50506 0x794163802b0022 0x14ec2cd842b019a 0x203c21c8787102e))) (q (q (w 0x2244287814306f2 0xde440783bb096e 0x15a008c8170a76 0x443d2846f02ce) (w 0x10d403789891022 0x202c4098767102e 0x14ec0c04011901e 0x1f420280108057)) (q (w 0x101410540118422 0x2122037c07d00af 0x1720c0c87f086e 0x1ba02ec4450082) (w 0x9b403440118022 0x1a603e842b1036 0x15a037c57b1099 0x46008807d00d2)))) (q (q (q (w 0x16fc28a821900b9 0x9a45d786e10dd2 0x14ec2538c0701ce 0x2344290405789d6) (w 0xc6c0dc405d875e 0x1f60fa876c80d3 0x15a008c4090021 0x1034008405788de)) (q (w 0x39e1dd8ba88023 0x17541e5831504c1 0x238c44b83e707da 0xc6c09d80688343) (w 0x4ee248810880d3 0x6e6129891713c5 0x7d629088cf0c55 0x1b8c2a384211221))) (q (q (w 0xaac15282950af2 0x139456a84a30732 0x5b4237803b05aa 0xafc2b980ec8077) (w 0x69c0fe420b83de 0x7bc10582bf032a 0x18cc48841fd80e2 0x82e4718897049a)) (q (w 0x158c0cd81bd05c5 0x14ec0048a95157a 0x1b1449b86ab0e26 0xeec18c81b30d7e) (w 0x11ac230856e8423 0xd7c18c83150dce 0x278429d87cf0952 0xde440b87870776))))))))) (q (q (q (q (q (q (q (q (w 0xe443b3880b1036 0x10141fb80af100e 0x59c1af42198b9e 0xc4c4d8425388de) (w 0x1d2c268805902f2 0x3340ef852f0352 0x14ec12983bb032e 0x30141204261816a)) (q (w 0x2cfc54a85630cfa 0x5e428989370e26 0x224435f86c5033a 0x6cc004892d0aa2) (w 0x9844088989096e 0x205c1dd80b50a76 0x204c3b3880b06f2 0x203c10c8405100e))) (q (q (w 0x1f1a0cec81b0812 0xf2c277853b1746 0x24dc38983e70afa 0x1b8c37086e711c6) (w 0x2eb449684a9062a 0x26ec07382198776 0x5a425780af02d6 0x9c16b40e78fd2)) (q (w 0x18422e832d0082 0x24dc45586d913fe 0x2e9c370823b047a 0xcec18788f70776) (w 0x1db44228a7d1092 0x862013c4050022 0xeec05a817b1752 0x40e61381028083)))) (q (q (q (w 0x2e9c11f874103be 0x65c3af853b0776 0x77c0cb810282d3 0x10243b98169019e) (w 0x40e3ba803b0ebe 0xcdc05e80ad0295 0x272449689b1047e 0x2b618c83bb174e)) (q (w 0x2a5436c8c050cf5 0x24dc455871306a6 0x1afc362846b08c2 0x14ec1dd81b30aa2) (w 0x7f4170414b8632 0x23f42fa82c30066 0x10242bc83c703ea 0x2d04223806082d3))) (q (q (w 0x5a44ca803f0d7e 0x33c0a580a5017a 0x224428980ad02be 0x40c18c84b7074e) (w 0x13bc29d803b0ebe 0xeec5d680410eea 0x9c4dd85cf0812 0x1fa420484af0022)) (q (w 0x442e7819d01ce 0xee2013c409080a 0x82c3e3403f856e 0x1c4c0ea88950fce) (w 0xc6418a89371156 0x1b84373846b08c2 0xd7c4968ba70dc6 0x13bc29d83bb1316))))) (q (q (q (q (w 0x2812030c9e10083 0x1cac0cb819b11e6 0x250c3b9856b0a1e 0x1dec10882b71706) (w 0x2eb427780610eba 0x2bc40b80110776 0x1d2a030c4051016 0x143c0668811003a)) (q (w 0x19940d1856b0546 0x2e0c27f8519167e 0x206426083d307aa 0x104129806902f2) (w 0xeec05a853b09de 0x202c1dd8bad0ece 0xad40d0401d880a 0x24b44b486e30632))) (q (q (w 0x7440b404195de 0x1dca00ec01100c2 0x1dec0ec80618606 0xeec5d6828b0eea) (w 0x102400e89bb0c2e 0x154323401d804e 0x1dc2013c33701c6 0x1494204801d0ed6)) (q (w 0x15652083ec803b 0x143c08e85fb1645 0x1bd407f838d08ba 0x26240d986c511c6) (w 0x1f8418184e911ce 0x4413f83bb0516 0x205a034c6070b82 0x101403480ad8516)))) (q (q (q (w 0x22d2034c01d0812 0xf2c26885550a1e 0xf9c18983150af2 0x93415a80df07da) (w 0x1b8c47188970242 0x19244c588e71022 0x44403881906f2 0x1e92057c28b0776)) (q (w 0x2bc0b382150212 0x7413f85eb0516 0x1a620d8069080a 0x101403480b504fd) (w 0x24b418c806080d3 0x1de41dd80110c0e 0x1b8c1d98120815f 0x44057877b0952))) (q (q (w 0x1252057c7790776 0x2bc071c7670276 0xe843038060815f 0x12a437188e3111e) (w 0xeec27787750022 0x95426e40618ef2 0x2342aa857710aa 0x2ec4157851912d2)) (q (w 0x1c4c3b38633049a 0x1b9c4718897126e 0x1dec25486e30dc2 0x1dd4184801100c2) (w 0x38c3bc83bb09de 0x1a408a80af017a 0xe4200ec01d07ee 0x249414e40618516)))))) (q (q (q (q (q (w 0x1dc2034c31907da 0x10241fb801d00c2 0x1ffc04f8b82803b 0x1a2030c53b0a22) (w 0x1a64058811016a 0x3a046c1210dc5 0x103400e409f8cb2 0x1344024887c803b)) (q (w 0x7e429381a9010a 0xed40f1404983ca 0x2bb415482b50a8e 0x2cf423782530082) (w 0x7d402480cd02ce 0x206440585b7016a 0xd6c2a982ed080a 0x203c40d88070976))) (q (q (w 0x2062020c4090ece 0x9143c340af85da 0x250c2ec80a70a1e 0x1cbc3a580cd071a) (w 0x66c58786b10dea 0x1a9c37186c5125e 0x262410381b30012 0x13b4202880b016a)) (q (w 0x1d9c40d88110b6e 0x7402080af0b9e 0x1061fb83910022 0x2141d6805100a9) (w 0x1d2c28780a70aea 0x1aac37a8b0f071a 0x6cc00486c50336 0xe4c408898909da)))) (q (q (q (w 0x10143b3880b016a 0x1041c8860d06b6 0x10600e801107ee 0xec3af80490151) (w 0x1df43b884050eda 0x102414583090eea 0x5941f6403b89e6 0x260439588f30de6)) (q (w 0xc64176877b055e 0x1dcc27684050eda 0x4401d828b0efa 0x10201dc041003a) (w 0xd8c00540558516 0x14b4006805f00ca 0x11cc2ba854b025a 0x12a422e83ad0a9a))) (q (q (w 0xe7c3af84950cee 0x2fc3a080a7020e 0x1dec15789bf0dc6 0x2dac3b9831905da) (w 0x10143b6860d06b6 0x2bc2048770815f 0x44020803b00aa 0x542008c40d003a)) (q (w 0x7629d893700ee 0x29dc3cb86ad03f5 0x1c94377870d0e76 0x7420b84750dfe) (w 0x16dc0a289df096e 0x11d41b0403b8a22 0x25343da40418672 0x1561e484790cfe))))) (q (q (q (q (w 0x264c3868b671251 0x1de1db8701126e 0x4e432a83b70055 0x2df2015c5b71222) (w 0x2be21f89431132 0xb3205ec643084d 0x3361dd849f0c3e 0x922071c56708ba)) (q (w 0xc941e240e785ce 0x1cc0d3808f0062 0x23ba018c19501a6 0x1ce0ba843f07d6) (w 0x220a069c32f049d 0x3fe42c887f0d96 0x40e15b843f12d1 0x41e3cc86cb0f39))) (q (q (w 0x1e3a084c6cb0ef1 0x2be42b885b015e 0x1494463828b0211 0x203a084c011005e) (w 0xbc084811d81d6 0x33444041098022 0x41c15b843f0a02 0x40a09cc011015e)) (q (w 0x16dc42b878f0776 0x474427413b88ce 0x216409d80ae8297 0x1b2c43f40af90b6) (w 0x4405784670272 0x3cc3658c108277 0x59620883c082a3 0x2dc28b808b0221)))) (q (q (q (w 0x40c4c284650b76 0x107c09c843f07de 0xccc1dd84ef055a 0x21ec440881b1106) (w 0x2ba045c1070276 0x2be3c7876f02e2 0x2de5f685771199 0xeec27783b91316)) (q (w 0x220415b843f0666 0x4ec07f877d1076 0x4408480af020e 0x1de4365877c81ff) (w 0x2bc08380ff02e2 0x440a581090022 0x1c01c8150815f 0x3fe00881650022))) (q (q (w 0x22a084c8c71035 0x41c084817501fe 0x3cc003803d0612 0x2c4a01ec011015e) (w 0x2042045c45d08d2 0x1b842c18303096e 0x201c04584a712ae 0x22e19986070ece)) (q (w 0x8fc02880970e89 0xe745d38bed0472 0x14e41d4842b0322 0x300c0be8b0116be) (w 0x1704303845d08d2 0x280c02d40978776 0x27a430c82cf0c6e 0xf4414585390036))))))) (q (q (q (q (q (q (w 0x254444281cd1252 0xd434f8893126e 0x255c37686e10dca 0x25c25387090126) (w 0xccc277808b055a 0x44303802f0776 0xe940f5405b807a 0x16c20d408b8926)) (q (w 0x5c40ba876680b7 0x5f202dc05b012f 0xddc22e86e105e6 0xccc2e086070126) (w 0xbac04540af89de 0x2bc072877f10c2 0x944303859b0bd6 0x44017875d0f32))) (q (q (w 0xf402d875d13c2 0x22e208803680b7 0x44017803900b6 0x16e008802f023a) (w 0x5c400c80b7007d 0x10fc27783330776 0x19542aa81ae807f 0x146449b87131746)) (q (w 0x1b9c2bb85b90b76 0x40c4c287630dc2 0x5c415b843f0952 0x1dbc42c83bb09de) (w 0x4442b80071042 0x2064403803e815f 0x301426f403f8516 0x19542aa89370e26)))) (q (q (q (w 0x145c37086e708ca 0x3342bb85bb0a32 0x40c1f789850952 0xc243bd82b7087e) (w 0xeec19984ef007e 0x24dc1b2403f812e 0x2bc01f841a812f 0x2824045403f80b6)) (q (w 0xfc02d80af0776 0x10fc2c880e28117 0x58c40c88e1056e 0xf4045815f02ea) (w 0x3082045c05b015e 0x96c12e8605041a 0x2de47082eb0b22 0x1cc22e84690f6e))) (q (q (w 0x22c43f8a7f102e 0xf400880af007e 0x2dc3bf403f80b6 0xc8a045c45d08d2) (w 0xc3404580cd0822 0x1e643cd85570eba 0xf4008803f0f1e 0x440a5403d80b6)) (q (w 0x44112403d807a 0x16e208877c807f 0x44406408b909a 0x2de207880a815f) (w 0x183c18140e3800a 0x6ac034881b01ff 0xadc207880b0886 0xf440b80af01c6))))) (q (q (q (q (w 0x40e003876e81c7 0x38e01e80e30c45 0x103c01041078516 0x47630983030223) (w 0x40c24d81d3000a 0x88432a41398022 0x2cd42718ba31762 0x16e42dd89370e5e)) (q (w 0x69435f892f0aee 0x54c05d84430756 0xc2419984ef081e 0xf409c80110206) (w 0x1de205dc10701c6 0x41c05d80e38826 0x104c3ae40bb807a 0x2ec01e87870516))) (q (q (w 0x2ee0178858807b 0x41e05d8109101d 0x231440c845501a5 0x202c008803d020e) (w 0x34e00880bb000a 0x7bc301815b0085 0x257c1728227042e 0x41e0c184290596)) (q (w 0x2c063837b07e9 0x2640ca808f023e 0x163c2e4810700ea 0x1d60c184290532) (w 0x7bc021815b046d 0xb943f980ed042e 0x60c0c4807b0306 0x1ee04487f28087)))) (q (q (q (w 0x1c603880310281 0xa2c069408981ae 0x11540be805a811f 0x492083c45d0133) (w 0x143c386855d0a72 0x181c45c8377065e 0x1b2c1dd808b0b82 0x47e22a833309de)) (q (w 0xe1c1808411019d 0x10a4249800b06fe 0x27422a88b902be 0x4ba005c5c10c0e) (w 0x1872005c00b0822 0x19a449483d10036 0x224c1f88951110a 0x129c01a86e10dca))) (q (q (w 0xeec277833312ae 0x264005808a8037 0x1b2c08f81070036 0xf405d80050612) (w 0x34c008808f0392 0x2c208877a8017 0xdc3a6400b811e 0x4405d80051096)) (q (w 0x3042005c00b011e 0x2ec002800b011e 0x4743f2400b8022 0x4405d80050016) (w 0xc9c0128c4e8017 0x203a012c0d702aa 0xb2a045c0af118e 0x31c1138119041e)))))) (q (q (q (q (q (w 0x1d42e4805f0586 0x1ec0a040758532 0x31c113835901da 0x21c0218217032a) (w 0x19cc2aa40438852 0x191c304826b04ca 0xd3c4a886a502f2 0x58203dc33300b2)) (q (w 0x284403d8777002a 0x27943ee81e10226 0x224c49b86950ca6 0x1a9c3528353112e) (w 0x1644aa834f0876 0x2c01e812702f2 0x1c200ac33305d6 0xb0c06e8223018e))) (q (q (w 0x1c42d8804280e3 0xf5c161859f00ea 0x3b409981ee8087 0x2040e381590fe6) (w 0x2b741618043068a 0xbac1eb80150e96 0x204c08483790f4a 0x22c2e78127100e)) (q (w 0x117c22e803d0016 0xeec057846908ca 0x6e00d8092802b 0x93c0b080d70061) (w 0x1e943a583d70586 0x6c0af816702f2 0x2bc00a87090212 0x236200ac80f007a)))) (q (q (q (w 0x222018c0911166 0x60c1eb81610586 0x10e00585cf007a 0x56056828b0029) (w 0x2552038c4110ecd 0x10ac0288065019e 0x5541938025189e 0x1dcc0cb816101ae)) (q (w 0x13bc038800b0b9e 0x119c208877d0ebe 0xf408184690666 0x4400a81c90776) (w 0xd3c29f8be2804b 0x24dc4a884cb1546 0x12745d887250e56 0x14628883bb0666))) (q (q (w 0x66438680970e4d 0x5843a080d70f7a 0x144182842b0086 0xc4c18b863f0cd6) (w 0x9425d84b704c6 0x13bc3af877d0666 0xc242e784110eea 0x11a42338071055e)) (q (w 0x117400881030392 0x96005803d002a 0x146184816d0035 0x1d7c00d8043019d) (w 0xabc066842b00a2 0x1044365877d0ece 0x72400581030612 0x6e0128011002a))))) (q (q (q (q (w 0x5400d83e11821 0x440cf4015881e 0x30640ee401b802a 0x117423487670f4a) (w 0x1b2c1e482cd1036 0x7240818153086e 0x2c01e80110036 0x96145801b802a)) (q (w 0x68c397851905e9 0xabc150856b125e 0x15dc1e64043886e 0xbd42ec824d0a32) (w 0x1b3436888970dfe 0x7b418a84ef055e 0xf24166845f0776 0x15dc5c34051886e))) (q (q (w 0x1a9444b89370bb2 0x1b7401a834f0d4e 0x19ac021819300a2 0x119431f83530cc6) (w 0xb3418a831b08be 0x54c1e4843703da 0x13bc19983bb0062 0x6c00a8309055e)) (q (w 0x9408181c90016 0x1924010401b8022 0x2c25d80150022 0x4401281c90036) (w 0x9600a81528037 0x159a018c01b102d 0x11743db8c0b0b6a 0x221432780bf0bb2)))) (q (q (q (w 0x24bc36686e30e5e 0xabc1e482a10242 0x1d5c6058062806b 0x10e371864f017e) (w 0x21b40cb80df09a1 0xbd4189850f132a 0x10c471889717aa 0x3444408035014a)) (q (w 0x60401e812714fe 0x4442b88490792 0x218c01889bb055e 0x6c00a800b0b9e) (w 0xc600a880a8037 0x180c2c88b9d08a5 0x121419f82eb0966 0xaa401540358c1e))) (q (q (w 0x25f42bf821f04e2 0x1b4c37f873d02ae 0x68c3bb86dd0da2 0x3ec3318a110636) (w 0x2bf41a987250d02 0x16dc01d8041003a 0x308c3d280351036 0x2d419984ef0792)) (q (w 0x10cc220842b100e 0x206c07f88108057 0xd607280550106 0x1afc5f8801d1035) (w 0x1a4454859d032e 0xaa01dc0b509de 0x5401a803b1026 0x2c00d8031015e)))))))) (q (q (q (q (q (q (w 0x188c00d4015807a 0xae01f8015802a 0x94018c28b0029 0x8ec2ad81d0804b) (w 0x1a8440a822d05fe 0xd627781e90cd6 0x1da432f817f0122 0x2dec5088371174a)) (q (w 0x1c94352870d1302 0x104238801d0d32 0x13bc199814504e6 0xc24157849b024e) (w 0x9429d85b70792 0x6c00a802b0062 0x1dca01dc03d0016 0x1d0430783030562))) (q (q (w 0xfe0c6818f0efa 0x7fa021c4130ef9 0xc640e18231176a 0x13bc1e48511096e) (w 0x183c18185db0666 0xc4012803f0086 0x2c00d80150056 0x2b4005c03b007a)) (q (w 0x2e00d800b01c6 0x2ba00ac46b00b9 0x184440c401b8516 0x3cc0088396804b) (w 0x2c012802b86b6 0xac0054031816e 0x39c082852a8057 0x4fa01dc0a7010a)))) (q (q (q (w 0x2b7401dc03b00ca 0xf63c383d70e96 0xb3c12580f70615 0x22ac5c582ef1022) (w 0x2dfc4ab86e109da 0x119c02c8179077a 0xad44b1403f8666 0x4f429c834b0ae2)) (q (w 0x1b8439e8bf30692 0x1b4c1d683b5112e 0x28b44fa86cd1126 0x29c3d280e502ce) (w 0xccc01f874b007a 0x201c005835b0022 0x119c2db85351026 0x202c407801b1036))) (q (q (w 0xc4005802b0c1a 0x160c5c8402b816e 0x13b435f86c50666 0x20444c48a4b096e) (w 0x2d41e488070606 0x1c62018c01b0056 0x1afc26c88ab0372 0xf9c316846704fa)) (q (w 0x206c0fb880f0b6e 0x2d4018860d0c2a 0xac01c80050792 0xa2c00d800b0022) (w 0x2c308814f0037 0x57c01d80ce8057 0xe620883968063 0xee3af82470ef5))))) (q (q (q (q (w 0x54c208801b0ecd 0x1c5c284403d8036 0x3d444381230b4a 0x5421d86a10e0a) (w 0xf5c01883ef0536 0xc242a987750eba 0x119c03985b7055e 0x2c1ad80390056)) (q (w 0x6c08183330936 0x54c02d84110022 0xea00ac01b007a 0x184402d80150822) (w 0xd6c01e81530072 0x126c00d800b0022 0x4424d8038802b 0x2c00a860d06b6))) (q (q (w 0x152200ac01b02a6 0x722015c45f08ca 0x54008801b081e 0xc4209876c8063) (w 0x4400d80150392 0x24dc355826e802b 0x1afc362845f08ca 0xccc27689950d1e)) (q (w 0x10dc1e483091022 0xd240f14031800a 0x1cf41268be10baa 0x1b34369889702ba) (w 0x2dac40d89eb0b6e 0xf2400585531022 0x6c0818005086e 0xc201cc0150022)))) (q (q (q (w 0xe425d868f08ce 0x10dc00585530666 0x4400d8103000a 0x18f410e4031802a) (w 0xa0c1428c27037a 0xc4c28784cd0b2a 0x10dc44b89bf1762 0x1242ce8005055e)) (q (w 0x40c005835b07c2 0x5401880110036 0x29c0c380bc8073 0x18f43ad852b184e) (w 0x1b343718885017e 0xf2443880490072 0x14005835b086e 0xc4081833301a2))) (q (q (w 0xf8424d801b082a 0x1ec201cc011002a 0x2dac2c5803b91c2 0x2c1ad8039178a) (w 0x10dc01883331432 0x40c00a83c9000a 0x152201cc0110036 0x117c232851b0df6)) (q (w 0xc643478a2117aa 0xabc19980d10072 0xc2400585530062 0x40c00284370792) (w 0xc600a80110036 0x72401cc6150605 0x2c008801b0062 0x6f416f8aa2807b)))))) (q (q (q (q (q (w 0x13b42d9858b050a 0xf43b98319096e 0x541e4841306b6 0xc40e486150206) (w 0x2e00580110036 0x26a008c1c10501 0x562ae855f0762 0x32c0db80c9003d)) (q (w 0x6e00582570186 0x4d2018c4d5099d 0x3740eb81db0c76 0xfe005848e807b) (w 0x1204102812d0061 0xc600580c1010a 0x232021c0050175 0x27843c3898b0162))) (q (q (w 0x2c13b4051886e 0x16e005827a80b3 0x9e2031c00b0261 0x2c13a40658016) (w 0x1c600580d880d3 0x36a03ac00b0191 0x2c147407b8016 0x216005828c8103)) (q (w 0x115a044c00b08a1 0x2c23f408b8016 0x23e0058480811b 0x1222048c00b04ad) (w 0x2c0f840938016 0x26600582ba812f 0x99a04ec00b06cd 0x2c25040ad8016)))) (q (q (q (w 0x2d600582bc815f 0x140a05bc00b098d 0x2c03f40bd8016 0x31e005851c80ff) (w 0x1682064c00b07c9 0x2c2b640cd8016 0x34600585ac819f 0x12fa069c00b0b5d)) (q (w 0x2c2e340d78016 0x36e00585ca81b3 0x80206fc00b0955 0x2c2e140e38016) (w 0x3de005850c81cf 0x31207fc00b02dd 0x2c19a40c58016 0x41600586408207))) (q (q (w 0x352000c00b0001 0x2c08040d58016 0x30600580c08203 0x8ba014c00b0051) (w 0x2c12f41078016 0x4e00580128213 0x3c2089c00b037d 0x2c06540f18016)) (q (w 0x11600580448197 0x522074c00b01d1 0x2c06141198016 0x30e06a801e8017) (w 0x18a06ac01b0829 0x3b602480ed052e 0x273c0e080b510fe 0x6c0cb80ad035a))))) (w 0x47607880c10122 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1878069771674361941),(1,4685981949313237065745),(2,8322211925),(3,14362550358),(4,454914145603846164),(5,135),(6,122060220776595),(7,212523987742980980700956184073507477238047535863595024),(8,12752142511),(9,532513),(10,500914421684394363645333125108622170791994),(11,9739988968855646052358),(12,12987070831176628543513),(13,1876181),(14,15237582630763826577495),(15,9798992004),(16,125358688600148),(18,141303418421312),(19,31435022933164384254590983),(20,86869740625950),(21,7261414632850847556016293257248834),(22,73753035317191154599231637),(23,16980295766),(24,127558718169224),(26,1280732414133514773013230411092413389368823805109520190705404261793824),(27,14228332628),(28,16175112417),(29,1148543261251239966),(30,127556033740935),(31,2089119),(32,4686022496005011423311),(33,14362312789),(34,2072749),(35,8412431456273702166628),(36,9372031484513366999213),(37,1630351),(38,13826056359),(39,8412377381734373883920),(40,386275075358302659485989568537),(42,38388006967737496038006809),(43,314470926044055363619035283487),(44,134153036513444),(45,134152365310100),(46,4686022487209388138528),(47,9731907719),(48,4686036006805034541148),(49,190),(50,134153036513428),(51,1540278906820091926),(52,12617810068),(55,9372081013107238641757),(56,14295474325),(57,37782510954693659789369373),(58,14295408787),(59,13245271212161470488653),(60,14056873898312282120217),(61,14295408773),(62,7822122132365992763416),(63,140204578144404),(64,2555928),(65,55531176370198),(66,2555968),(67,127555161342088),(68,245),(69,2072821),(70,2007253),(71,2007269),(72,179),(73,1540260),(75,16375865492),(76,12685000861),(77,2292174755704676234238833057022001),(78,1540229),(79,324019024651680902524878892591767276241559317702148112),(80,4686036006804832878640),(81,314474552637028750722156970008),(83,16174686353),(84,1409183),(86,2097384),(87,9298257996473999523988),(89,1139540462862303411),(90,16980091054),(91,175),(93,14362312790),(94,126037453139026699012972612),(95,1585320401322909713),(96,1876133),(97,86321663197318),(98,10537312403),(99,117109935161501),(100,134153036513413),(101,1876116),(102,125906028044421),(103,15369183365),(104,16980598956),(105,166),(106,125909115519128),(107,17047650452),(108,1148501473702182935),(109,684629065969401880),(110,1368199),(111,2089213),(112,32039855016569794759639046),(113,14295728275),(115,1998996),(116,2089125),(117,123151745474625),(118,76775681921133502457684142),(119,1085495063746674712),(120,1876156),(122,1819524075560116287),(123,107605171312670936087953412),(125,31435281426293639801413652),(126,114860939934234693262360653),(127,81922609545244),(128,84633256720417733956780040),(129,126035128849273411945013316),(130,131951932645510),(131,16845865108),(132,1351813),(136,125359426814036),(137,134151425695891),(138,5772050456),(139,34155881083312062117453853),(140,1351839),(141,138552828133500),(142,15368945776),(144,15385147560759206051860),(148,1134986279256858705),(155,954848891298914397),(162,69826572435543),(166,12544240884268098887705),(167,16912449560),(169,14227767320),(185,1458311),(187,1531271707766267929),(192,9298239993615932465245),(197,1657386792527921231),(203,1908965),(207,123159665344537),(213,4685864854623078293529),(214,1044939029345517732),(216,1720444885033033775),(218,3992318007128340082009273610316534004241170498),(221,12101532540046731223110),(224,1433767),(225,486444291402162261),(226,4685864854623413837849),(229,30528956027997583424258065),(231,4686036005155767066711),(233,16912449632),(243,4612140935321771155488),(244,8032775075259019681438149892390972),(247,6457081089159628685448),(257,131955824656408),(260,7464322918785112699623181562773608),(265,34155733455306929922613268),(269,13577312605488242499632),(276,1002837821204430749559618273311),(277,4612194980716322463769),(278,4686036006802752520230),(281,15089999660526313381934),(282,4686035998007800537153),(295,2089132),(300,563012082606972957),(328,8855139800492855173141),(329,6567608391626700038167),(335,37783433323425292444385340),(339,309517654655852341339720228884),(348,14020088508101261893661),(352,38388006841633956350369812),(353,131951194415241),(354,876630),(365,4686035998008135917599),(374,2072817),(388,548888),(398,1711436583985127484),(400,12544240884268098854917),(401,1135023664799686749),(404,138551150108828),(405,9298239995266139652126),(416,3837359667078278709280),(419,106394844035934000012558368),(422,29319587432472646057697300),(425,15053020595190753755202),(426,1008927826794635420),(429,1974505),(438,2515281262251981731508037960089628),(439,963856090553565245),(446,15348200035464847679556),(449,15385052987366524493860),(450,1873559573903409184),(453,15100198976),(463,17114759409),(476,37783433305404295186980889),(492,9335151503865624060082),(503,4612122917624860950560),(508,32039670540121858879578116),(529,69826572378143),(536,12987079838376621506589),(548,15938549880221713530900),(550,37782068079683264107937804),(573,2555846082366163931527589801771038),(574,2555846082063747991168796903096350),(594,12987070839973862440989),(604,1868003),(608,563012082607030357),(616,1062977070777794724),(619,1720444884832100414),(634,16175145189),(637,14027382918),(645,4686036006804832895036),(657,37480722248663321169739820),(661,11678351519),(682,34156249986663390040768556),(692,1144052860663226554),(747,1585335794821341216),(749,125359425880088),(752,2576145826757548934032338295726142),(756,1787965337627672585),(762,32039670540121858879045636),(786,1823994134176776196),(793,14021056788619625930829),(794,414379000178327572),(796,3318025),(797,12819341489),(804,563012082607071317),(810,309519165997544756919495245870),(812,3547421),(817,3252517),(828,1819512527466643500),(836,3252537),(839,454915245585653845),(846,188025011920983),(847,3547457),(848,14942340130748496445506),(853,3481929),(857,14610298737421724516418),(865,14020088513048594620445),(869,69826572460119),(876,1720444884026400827),(884,3514721),(888,126034501659974905484714052),(889,3449189),(890,3481957),(894,3449191),(897,4612235510914549817373),(905,3481969),(911,702645111263600673),(922,954848891298807869),(960,38387896170176713347817497),(994,1531305793096966229),(999,3579051200253008257049),(1014,12544222866020157857817),(1046,15385052987366054330388),(1047,1144039658134085701),(1091,1720444885033271358),(1095,3416421),(1096,279807698323500494243930701892),(1097,3383639),(1099,3416445),(1101,1589839396126687324),(1103,37783433323428041827393568),(1109,3383679),(1115,9371648634557662142485),(1121,12101532542244747419653),(1129,2109613264347393164022161720213529),(1136,17114218655),(1137,3416405),(1141,1873550777474744352),(1145,3449173),(1147,12987016787981905698841),(1171,1126034062563754162),(1175,3514709),(1179,3383655),(1183,4686036006804832895024),(1189,3449175),(1192,3449161),(1216,1711437685778513980),(1220,125350030385216),(1223,131951663906912),(1224,14020088513050473668653),(1232,1711471770639220828),(1240,31435650392705808942235656),(1247,15385147558010427047996),(1252,34155881083315910609518624),(1263,1612358493171130455),(1264,85768416796697),(1275,2150158273491163044391430960373764),(1276,1126034062429560979),(1307,12544348966810663755796),(1343,131955757547591),(1346,1873557925105778726),(1372,1135032458745126981),(1385,38388006895683750760792096),(1391,37783101282034714921107488),(1405,13209192872247667769350),(1436,1873554626168012838),(1439,122408425186410819356295234),(1440,119688342092277903713206338),(1444,12987070831177568526368),(1461,17114734821),(1477,1860056471401324606),(1491,279807698175895011507852148768),(1528,140204109005025),(1544,131948912214040),(1546,1157541660789178452),(1555,12819202207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720985 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x23c0678113003d 0x2dac07640cf8182 0x13d4093832901db 0x2c067877901b6) (w 0x173c06580f10036 0x14ac3d540db823a 0x124426813705b6 0x6c2048b6b1082)) (q (w 0xf407f81270652 0x3c406580c109ea 0xb3c03140498b9e 0x4dc2338ad30227) (w 0xe45b58841109a 0x3fc0938049107e 0x6c42484f5007a 0x4c07880cb0182))) (q (q (w 0x17a40804049823a 0x6b40e080ec8203 0x304048801b09ea 0x404359411f81e2) (w 0x1edc20c81470216 0x23842eb83af0256 0x185c32c80191692 0x1e6422486450dc6)) (q (w 0x6040908197015a 0x47c4318833020a 0xa8c06080910036 0x4c06580a501e2) (w 0x47402480db0b9e 0x10241fb82c50016 0x6407980d48033 0x31400f40db81b6)))) (q (q (q (w 0x3360658091019a 0x4141e482c10f31 0x2fc401e88571102 0x6406d81970072) (w 0x304047811d0092 0x6606580a501e2 0x3b201cc01b1015 0x13d42e783290036)) (q (w 0x3c400580cd102e 0x26a00cc11d0032 0x155410d84e10662 0x1774087810d0a2e) (w 0x24dc389812b0572 0x1b9c3d58659112e 0x238437686e30dc2 0x212c1918617094a))) (q (q (w 0x6f40e084b5016a 0x2b40d6802d09de 0x207407f8841032e 0x304048801b011e) (w 0x32c05280f10546 0xb1400980190aa6 0x12600580cd07ee 0x62a04dc0b70169)) (q (w 0xc4c07084d10a1e 0x4ac3f6810f0216 0x1b9c32c88e30e26 0x23dc01386ed0dc6) (w 0xcac21c83bb09de 0xa8c0a781d30f36 0xb1400980cb014a 0x12400580cd07ee))))) (q (q (q (q (w 0x70405a86170bd6 0x3c404880c1035a 0x642a98197015a 0x10dc0908384804f) (w 0x28dc2bc86c281b7 0x252070c8e3112e 0x8c035804b09f6 0x18ec2fc80310806)) (q (w 0x33c0788063049e 0xb42c980ad0016 0x65c00d808f0196 0x1e44226806d0182) (w 0x23840c8802701b6 0x6b40e080b50c2e 0x2440248197015a 0x29407882a30182))) (q (q (w 0x4c00c85530196 0x102400580cd019e 0x9e04d80f08047 0x6c01180370829) (w 0x1dc32a80148063 0x11d423882d305a2 0x14ec11684e70e1a 0x740a281bd096a)) (q (w 0xb442684ef0666 0xc40cb8bf1035a 0x207441f80271096 0x24400d808f108a) (w 0x6406580f10182 0x8c02140158046 0x8c06a4031802a 0x3040cb803d019e)))) (q (q (q (w 0x13bc542403781e2 0x216c3c7853b01c2 0xccc089822c8093 0x13bc1998b388097) (w 0x124025879d01c2 0xdc5f8802d096a 0xf40d680cd037a 0x8c00a8031032e)) (q (w 0x304048801b011e 0x6406580a501e2 0x1024028880e802b 0x202c05b80b51032) (w 0x2c06780cd0ece 0x6407882a30036 0x5401c4023802a 0x7a43448084805b))) (q (q (w 0xa4c449872f00ce 0x5dc0d586bf125e 0x3341e487670f0e 0x201c409880d019e) (w 0x46c0168197007a 0x6400a8023004e 0x6c06080f10546 0x1ec00f40158122)) (q (w 0x2c073801980ea 0x42402d401b811a 0x3da011c08d00f6 0xa8c05e40278cca) (w 0x189425e8026805b 0x14c44783830de2 0x26c437180b90156 0x10e41de80bf0396)))))) (q (q (q (q (q (w 0x1a2013c31902ea 0x38c00f807b0212 0xde06280c28063 0xe618f85130de1) (w 0xf628d889b0bad 0x35a024c4ed0369 0xde044800b006e 0x1c406b404b8bd6)) (q (w 0x24a028c0890bd6 0x10c402440538232 0x24dc35586f50dc6 0x1afc36288e3076a) (w 0x2c43f6834d0093 0x21bc41b879b13c2 0x53c60a80251572 0x202012c0150aa6))) (q (q (w 0x79c3818b410d12 0xc2408a87730eba 0x5400985b7058a 0xa5c2b4804c80b7) (w 0x100c2cc806301a6 0x11743d883c700a6 0x24438182db0582 0x17ac42187930162)) (q (w 0x16dc19184b90112 0x13b4081404d802a 0x128c3c686e30632 0x7cc12140678e06) (w 0x22ac61382ff0362 0x18c07a867d0d3e 0x2cfc1de87310e4a 0x1eac01e83b91302)))) (q (q (q (w 0xb1440e878d0e6a 0xf62db806708de 0x23cc379832101ed 0x198c11989810e56) (w 0x11ac2308b4106a6 0x1e24159829e80c7 0x1cdc0d84069860e 0x12dc276810300c6)) (q (w 0x1e44c040638632 0x79c034806280d7 0x16c0268067007a 0x16dc16283230026) (w 0x1cbc4d08092807b 0x534004892f0336 0x202c3b387870162 0x942db803d1022))) (q (q (w 0x101420685b30646 0x12c1ad85530112 0x37400c4025802a 0x24404b8063850a) (w 0x19c0a6883e80cf 0x1cbc47986e9068e 0xdbc21f89810e56 0x21443b7878f0e3e)) (q (w 0x9440680bb000e 0x5404485eb0096 0x21fc0588212800f 0x53c4258ab90f36) (w 0x1840264025802a 0xc8c012803d00b6 0x20640308816807b 0xc8c274803d1022))))) (q (q (q (q (w 0x224202840d0b66 0x18201ec0150096 0x1e3c42b84eb087e 0x12c01e80bb10a2) (w 0x542f580070c2e 0xb601689be800f 0x1e44159844300d5 0x103442087710096)) (q (w 0x54427885d080a 0x1e003880f03a6 0xd441f68337002d 0xc540dd86390fda) (w 0x1b642ae85230cf2 0x238c45589510e26 0x1b8c37086e50dce 0x12a411f823b047a))) (q (q (w 0x1e4c0ba8439174e 0x14ec27783bb0096 0x21a4408884310da 0x5e00a82ed0b9e) (w 0x2940cd882d0e6d 0x16d4083805909ae 0xf627885e70166 0xd0405c851307f1)) (q (w 0x10e410988911392 0x1db43ae8319022e 0xeec162840d0e3e 0x12dc10184eb0a76) (w 0xbc00d801705da 0x1f3a026c04b000e 0xc6421c814d0092 0x12641988490f32)))) (q (q (q (w 0x1eac02cc0450151 0x1f3c02c877e80b7 0xb1402b805b0632 0x5c0bd80490776) (w 0x6c02685cf05da 0x1d9a00bc04b000e 0x205c1dd87cf081a 0x5c40589890f0e)) (q (w 0xbc176801b0096 0x3200bc015000e 0xf400f83550932 0x143c04d809d00a6) (w 0x2441ec800b0bc2 0x17ac025801b1082 0x209442f82ed10c6 0x22400b885d101e))) (q (q (w 0x5425c8007005e 0xb3c05140078226 0x37405a8030801b 0x104407740178382) (w 0x6e0a98c1106b6 0xf3c2de87810051 0x49c063836d05ce 0x17c04340298122)) (q (w 0xa4057801901ba 0x2e2c05386e10946 0x234c1678129075e 0x24425b84ed0506) (w 0x21bc43b883702f6 0x10c04484671032 0xbb400a835b07ee 0x5c1424029800e))))))) (q (q (q (q (q (q (w 0x6c014887f0122 0x5e00383f70086 0x5c08d82ed1091 0x5e00383f70086) (w 0x1dcc048800d0505 0x36208801508ce 0x543c9833300e5 0xcc37e8afa8037)) (q (w 0x221c00c866d0e72 0xfbc16780af0d42 0xccc141805d096e 0x1c0c3c4879509da) (w 0x144048801b113e 0x173c044846702f6 0x27da00dc00d0b6e 0x3f446184010d3a))) (q (q (w 0x1c9435286e11296 0x15144438b8b0e72 0xccc14181cf059e 0x201c409809109da) (w 0x119c006801b1022 0x5c00a85b7000e 0x6e11a8152801b 0x10dc00d868f1021)) (q (w 0x67c00a846702a6 0x5c006800707ee 0x343658006801b 0x340758006801b) (w 0x35a003c00d101e 0x36048808d00c6 0x5e30a835b0159 0x6e00a800710da)))) (q (q (q (w 0x7c1ed80d1124d 0x24400580450192 0x74c04d80150116 0xa600b80068017) (w 0x1c014840910ad 0xc62f5800c805f 0x3ea019c413000d 0x13b418c808301f2)) (q (w 0xfdc019877914fe 0xa40188849005e 0x1024003401b8036 0x24fc17d850a8053) (w 0x126c005402f8036 0x282005c0bb000e 0xbc400d802f05ee 0xa4428802f805e))) (q (q (w 0x1a005c0150016 0x442005c00b0716 0x2c1fb8007000a 0x176c0034005802a) (w 0x1bec4ef4029802a 0x54c014803d8002 0xc400d80050016 0x210c02a87b08053)) (q (w 0x54002800b0036 0xbe0178004808b 0xa60188029008a 0x2c00d84230f49) (w 0xbc3b940298052 0x192019c0150066 0xd404c85d30f8a 0x18cc4c8820903de))))) (q (q (q (q (w 0x1afc38680470586 0x1d5434c87250d4a 0x740c28471009e 0x13bc0a280030666) (w 0x10441488690f26 0x154c003853b005e 0x50c2db80890122 0x4c1e480050052)) (q (w 0xc41fb8021038a 0x54019800b0036 0xc01e88108007 0x2c1fb80310042) (w 0xe00a801b000a 0xcdc37180390be9 0x27241a084a90172 0x13ac21c81170426))) (q (q (w 0x27e2002c3bb0632 0x42003c01f00fe 0x1a005c09105d2 0x31c0b9808d0032) (w 0x1e00580910046 0xeec21b80e111d5 0x54436885d0f26 0x21c41cf886c8023)) (q (w 0x6600180150112 0x2c04c80e90125 0xc006884c8017 0x1cd41918ade801b) (w 0x2c42588491086 0x3406f839f000e 0x5400984b90112 0x3c18e847c8037)))) (q (q (q (w 0x112449786590e5e 0xacc0a68009054e 0x10343ce88b70efa 0x128c015885b006e) (w 0xd0437186fb017e 0x220c03781e70206 0xf84009888105da 0x6c417883b10f6)) (q (w 0x54001887109da 0x7601b879c801f 0x21ec438800f000a 0x54001801b0026) (w 0x8a43458080800b 0x20cc009803f0f6e 0xc8c18c802d0dc6 0x37c1f0800b004a))) (q (q (w 0xe7c439801909da 0x3e00d8089000a 0x24153809f0891 0xfc3db800f0162) (w 0x13b415980270682 0x20cc3cc831903ce 0xc8c009801910e6 0x6c1f0800b004a)) (q (w 0x1406f8089073e 0x4405280e68013 0xeec25486e30002 0x2c19180250012) (w 0xf8400280df073e 0x4c044849b0036 0x21042048020800b 0x1425c800d000e)))))) (q (q (q (q (w 0x104c4334009802a 0x10a006c003000a 0x72007c0090812 0x343be800f0456) (w 0x21c443380171102 0x540018009000a 0x215c53f80fa801b 0x102427687790522)) (q (w 0x64431898f0632 0x340058089073e 0x1e42007c009000a 0x4600a885d04b2) (w 0xf843b9807d0981 0x39401d4013802a 0x214422180b10c6a 0x5e00a80910f26))) (q (q (w 0x10cc22080e508f5 0x1e3c26080830386 0x41be87890f2a 0x5c28883190456) (w 0x4420984090026 0x2c0e9800f09de 0x14004800d01be 0x192440540018006)) (q (w 0x203c06f80071032 0xe7c40b88110972 0xc00080891036 0x3640414005802a) (w 0x1024207880d1016 0x204440d80050826 0xa80030002 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h51 h58 h59 h64 h75 h81 h91 h96 h108 h115 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1086 21),(R (R Z2195 u44 44) u59 59),(R Z3260 u123 123)⟩,⟨⟨Z335,Z4164,Z335,Z335⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2414,Z3563⟩,⟨(R Z587 u44 44),Z1659,(R u37 (R u21 Z2716 21) 37),Z3791⟩,⟨Z804,(R u101 Z1935 101),(R u57 Z2928 57),Z3941⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u101 Z2304 101),Z3322⟩,⟨(R u65 Z441 65),Z1496,(R Z2457 u44 44),Z3620⟩,⟨Z651,Z1732,Z2777,Z3866⟩,⟨(R Z904 u20 20),(R u101 Z1995 101),(R u124 (R u121 Z2976 121) 124),(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4115,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1203 u20 20),Z2346,Z3427⟩,⟨Z486,Z1543,(R Z2562 u58 58),Z3708⟩,⟨Z723,(R (R Z1814 u100 100) u115 115),Z2814,Z3895⟩,⟨(R u91 Z967 91),Z2031,(R u121 Z3132 121),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z175,Z4136,Z175,Z175⟩,Z1288,Z2385,Z3488⟩,⟨Z516,(R u91 Z1591 91),(R u51 Z2617 51),Z3758⟩,⟨Z780,(R u101 Z1896 101),(R Z2883 u64 64),Z3920⟩,⟨(R u21 Z1050 21),Z2117,Z3206,(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4066 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R u124 (R u108 Z2255 108) 124),Z3292⟩,⟨Z382,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2421,Z3583⟩,⟨Z618,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3820⟩,⟨Z810,Z1958,(R u121 Z2933 121),Z3947⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4087,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),Z2325,Z3328⟩,⟨Z465,Z1507,(R (R Z2461 u44 44) u64 64),Z3654⟩,⟨Z678,(R Z1760 u100 100),Z2793,Z3875⟩,⟨Z922,(R u101 Z2000 101),(R u121 Z2980 121),Z3968⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1218,Z2361,Z3439⟩,⟨Z495,(R Z1547 u96 96),Z2580,Z3715⟩,⟨Z747,(R u36 Z1830 36),Z2830,Z3901⟩,⟨Z1018,(R u57 Z2067 57),(R u121 Z3144 121),Z3999⟩⟩,⟨⟨⟨Z184,Z4142,Z184,Z184⟩,Z1296,Z2389,Z3500⟩,⟨Z525,(R u91 Z1597 91),Z2647,Z3762⟩,⟨Z785,Z1905,Z2896,Z3926⟩,⟨(R u85 Z1064 85),(R (R Z2141 u44 44) u58 58),Z3210,(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4071 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),(R u124 (R u108 Z2265 108) 124),(R u124 Z3301 124)⟩,⟨Z401,(R u21 Z1449 21),Z2427,Z3608⟩,⟨(R Z639 u5 5),(R u101 (R u65 Z1704 65) 101),Z2764,Z3828⟩,⟨(R Z826 u96 96),(R u37 Z1970 37),(R u121 Z2941 121),Z3952⟩⟩,⟨⟨⟨Z87,Z4094,Z87,Z87⟩,(R u85 Z1169 85),Z2333,Z3337⟩,⟨Z472,Z1515,(R u108 Z2480 108),Z3663⟩,⟨Z705,(R u51 (R u36 Z1771 36) 51),Z2798,Z3879⟩,⟨Z926,(R u36 Z2017 36),(R u124 (R u108 Z3095 108) 124),Z3973⟩⟩,⟨⟨⟨Z141,Z4125,Z141,Z141⟩,(R Z1232 u96 96),Z2372,Z3447⟩,⟨Z499,Z1557,Z2590,Z3721⟩,⟨Z770,(R (R u36 Z1844 36) u44 44),(R Z2858 u115 115),Z3908⟩,⟨Z1025,(R u57 Z2080 57),Z3166,Z4013⟩⟩,⟨⟨⟨Z284,Z4147,Z284,Z284⟩,(R Z1313 u58 58),Z2394,Z3517⟩,⟨(R Z538 u27 27),(R u28 Z1607 28),(R u36 Z2659 36),Z3776⟩,⟨Z790,(R u37 Z1910 37),Z2908,Z3931⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u108 Z2156 108),(R (R Z3234 u59 59) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4077 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1131 21),(R u37 Z2291 37),Z3317⟩,⟨Z405,(R u85 Z1478 85),Z2432,Z3614⟩,⟨Z645,(R u36 Z1726 36),Z2768,Z3833⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1985 101),(R (R u121 Z2945 121) u123 123),Z3957⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4100,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2342,Z3357⟩,⟨Z477,Z1520,(R (R Z2537 u81 81) u115 115),Z3670⟩,⟨Z718,(R u51 Z1782 51),Z2806,Z3883⟩,⟨(R Z932 u81 81),Z2025,(R u57 Z3111 57),Z3979⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4131,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u121 Z1271 121),Z2376,Z3458⟩,⟨Z504,Z1573,(R u51 Z2606 51),Z3742⟩,⟨Z774,(R u101 Z1891 101),Z2869,Z3916⟩,⟨Z1038,(R u121 Z2102 121),(R (R Z3181 u58 58) u64 64),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z290,Z4159,Z290,Z290⟩,(R Z1337 u92 92),Z2401,Z3524⟩,⟨(R u28 Z568 28),(R u28 Z1612 28),(R u124 Z2691 124),Z3784⟩,⟨Z795,Z1931,(R u57 Z2924 57),Z3936⟩,⟨(R u21 Z1080 21),Z2183,Z3247,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1103 85),(R (R Z2222 u75 75) u123 123),(R Z3262 u123 123)⟩,⟨⟨(R Z349 u69 69),Z4167,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2417,Z3564⟩,⟨(R u108 Z606 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z3810⟩,⟨Z805,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),(R u101 Z2311 101),Z3323⟩,⟨(R Z455 u75 75),Z1500,(R (R Z2458 u44 44) u64 64),Z3632⟩,⟨(R Z669 u69 69),Z1737,Z2778,Z3868⟩,⟨(R Z906 u20 20),(R u101 Z1996 101),(R u121 Z2977 121),Z3964⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4116,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1205 u20 20),Z2348,Z3430⟩,⟨Z488,Z1544,(R Z2563 u58 58),Z3710⟩,⟨Z724,(R u36 Z1819 36),Z2815,Z3896⟩,⟨(R u91 Z970 91),Z2057,(R u121 Z3137 121),Z3990⟩⟩,⟨⟨⟨Z178,Z4137,Z178,Z178⟩,(R u28 Z1290 28),Z2386,Z3491⟩,⟨Z517,(R u91 Z1592 91),(R (R u51 Z2618 51) u59 59),Z3759⟩,⟨Z781,(R u101 Z1898 101),(R Z2884 u64 64),(R Z3922 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2135,Z3207,(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4068 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u108 Z2256 108),Z3293⟩,⟨Z391,(R u28 Z1406 28),Z2424,Z3586⟩,⟨Z619,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨Z814,(R u37 Z1959 37),(R u121 Z2934 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),Z2329,Z3331⟩,⟨Z466,Z1511,(R u108 Z2462 108),Z3656⟩,⟨Z694,(R Z1761 u100 100),Z2794,Z3876⟩,⟨Z923,Z2009,(R u121 Z2981 121),Z3970⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,Z2362,Z3441⟩,⟨Z496,(R Z1548 u96 96),Z2586,Z3716⟩,⟨Z748,(R (R u36 Z1839 36) u44 44),Z2840,(R Z3903 u96 96)⟩,⟨Z1019,(R u57 Z2070 57),(R u121 Z3150 121),Z4001⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4143,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u28 Z1300 28),Z2390,Z3501⟩,⟨Z530,(R u91 Z1598 91),(R u51 Z2648 51),Z3763⟩,⟨Z786,(R u37 Z1906 37),Z2900,Z3927⟩,⟨(R u85 Z1066 85),(R Z2142 u58 58),Z3211,(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4073 u96 96),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1112 85),(R u124 (R u108 Z2268 108) 124),(R u124 Z3302 124)⟩,⟨Z402,(R u21 Z1467 21),Z2428,Z3611⟩,⟨(R Z640 u5 5),Z1712,Z2765,Z3829⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1971 37),(R u121 Z2942 121),Z3953⟩⟩,⟨⟨⟨Z88,Z4095,Z88,Z88⟩,(R u85 Z1170 85),Z2335,Z3339⟩,⟨Z474,Z1516,Z2485,Z3665⟩,⟨Z706,(R u51 (R u36 Z1773 36) 51),Z2799,Z3880⟩,⟨Z927,Z2019,(R u124 (R (R Z3100 u92 92) u123 123) 124),Z3975⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4127,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1235,Z2373,Z3449⟩,⟨Z501,Z1562,Z2591,Z3722⟩,⟨(R Z771 u75 75),(R u37 (R Z1888 u5 5) 37),Z2859,Z3909⟩,⟨Z1034,(R u121 Z2093 121),Z3178,Z4015⟩⟩,⟨⟨⟨Z285,Z4154,Z285,Z285⟩,Z1331,Z2395,Z3519⟩,⟨Z565,Z1608,(R u124 Z2684 124),Z3778⟩,⟨Z791,(R u37 Z1911 37),Z2910,Z3932⟩,⟨Z1076,(R u108 Z2158 108),(R (R Z3236 u59 59) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4078 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1132 21),(R u37 Z2294 37),Z3318⟩,⟨Z406,(R u85 Z1481 85),Z2435,Z3615⟩,⟨Z647,(R u36 Z1727 36),Z2770,Z3835⟩,⟨Z883,(R u101 Z1986 101),(R u124 (R u121 Z2973 121) 124),Z3959⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4101,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1191,Z2343,Z3372⟩,⟨Z478,Z1532,Z2541,Z3672⟩,⟨Z719,(R u51 Z1785 51),(R u51 Z2811 51),Z3884⟩,⟨(R Z934 u81 81),(R u36 Z2028 36),(R u57 Z3112 57),Z3980⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4132,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u121 (R u91 Z1274 91) 121),Z2377,Z3460⟩,⟨Z505,(R Z1574 u27 27),(R u51 Z2607 51),Z3746⟩,⟨(R Z775 u75 75),(R u101 Z1892 101),Z2875,Z3917⟩,⟨(R Z1039 u92 92),(R u121 Z2106 121),(R Z3183 u58 58),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z331,Z4160,Z331,Z331⟩,(R Z1338 u92 92),Z2406,Z3525⟩,⟨(R u28 Z573 28),(R u28 Z1617 28),(R (R Z2696 u100 100) u115 115),Z3786⟩,⟨Z796,(R u101 Z1932 101),(R u57 Z2925 57),Z3938⟩,⟨(R u21 Z1081 21),(R (R Z2191 u44 44) u59 59),Z3253,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4049,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u124 (R u108 Z2252 108) 124),(R Z3263 u123 123)⟩,⟨(R Z352 u69 69),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2418,Z3566⟩,⟨(R u108 Z609 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨Z807,(R u101 Z1939 101),(R u121 Z2931 121),Z3944⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R u101 Z2313 101),Z3325⟩,⟨Z459,Z1501,(R Z2459 u64 64),Z3652⟩,⟨(R Z670 u69 69),Z1756,Z2790,Z3873⟩,⟨Z920,(R u101 Z1997 101),(R u121 Z2978 121),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4118,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,Z2353,Z3433⟩,⟨Z491,Z1545,(R Z2565 u58 58),Z3712⟩,⟨Z730,(R u36 Z1821 36),(R u51 Z2823 51),Z3897⟩,⟨(R (R Z985 u81 81) u115 115),(R Z2058 u100 100),(R u121 Z3138 121),Z3995⟩⟩,⟨⟨⟨Z179,Z4139,Z179,Z179⟩,(R u28 Z1291 28),Z2387,Z3495⟩,⟨Z519,Z1595,(R (R u51 Z2619 51) u59 59),Z3760⟩,⟨Z783,(R u101 Z1901 101),(R Z2885 u64 64),Z3923⟩,⟨(R u85 Z1060 85),(R (R Z2138 u44 44) u58 58),Z3208,(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4069 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u124 (R u108 Z2259 108) 124),(R u124 Z3295 124)⟩,⟨Z392,(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u60 60),Z2425,Z3593⟩,⟨Z621,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3826⟩,⟨Z816,(R u37 Z1961 37),(R u121 Z2939 121),Z3950⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),Z2330,Z3333⟩,⟨Z469,Z1512,(R u108 Z2467 108),Z3658⟩,⟨Z697,Z1765,Z2795,Z3877⟩,⟨Z924,Z2011,(R u121 Z2982 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,Z2367,Z3445⟩,⟨Z497,(R Z1550 u96 96),Z2588,Z3718⟩,⟨Z749,(R (R u36 Z1842 36) u44 44),Z2841,Z3905⟩,⟨Z1021,(R u57 Z2074 57),Z3155,Z4006⟩⟩,⟨⟨⟨Z247,Z4144,Z247,Z247⟩,(R u28 Z1302 28),Z2391,Z3505⟩,⟨(R Z533 u27 27),Z1599,(R u51 (R u36 Z2650 36) 51),Z3764⟩,⟨Z787,(R u37 Z1907 37),Z2906,Z3929⟩,⟨(R u85 Z1068 85),(R (R Z2143 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4074 u96 96),Z35,Z35⟩,Z1128,(R u108 (R Z2271 u100 100) 108),(R u124 Z3307 124)⟩,⟨Z403,Z1470,Z2429,Z3612⟩,⟨(R Z643 u5 5),(R u36 Z1723 36),Z2766,Z3830⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1974 37),(R u121 Z2943 121),Z3955⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4096,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),Z2340,Z3341⟩,⟨Z475,Z1518,Z2488,Z3666⟩,⟨Z714,(R u36 Z1774 36),Z2802,Z3881⟩,⟨Z928,(R u36 Z2022 36),Z3105,Z3976⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4128,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u57 Z1242 57),Z2374,Z3452⟩,⟨Z502,Z1563,Z2592,Z3724⟩,⟨(R Z772 u75 75),(R u101 Z1889 101),Z2862,Z3910⟩,⟨(R Z1036 u92 92),(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64),(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,(R Z1335 u92 92),Z2399,Z3521⟩,⟨Z566,Z1609,Z2686,Z3780⟩,⟨Z793,(R u37 Z1913 37),Z2911,Z3934⟩,⟨(R u21 Z1077 21),Z2168,(R Z3237 u59 59),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4081,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1133 21),(R u37 Z2296 37),Z3319⟩,⟨(R u1 Z408 1),(R u85 Z1482 85),Z2439,Z3618⟩,⟨Z648,(R u36 Z1728 36),Z2771,Z3854⟩,⟨Z901,(R u101 Z1987 101),(R u124 (R u121 Z2974 121) 124),Z3960⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4102,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1197,Z2344,Z3412⟩,⟨Z479,Z1533,Z2548,Z3680⟩,⟨Z720,Z1809,(R u51 Z2812 51),Z3885⟩,⟨Z936,(R u36 Z2029 36),(R u57 Z3117 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z172,Z4133,Z172,Z172⟩,(R u121 (R u91 Z1277 91) 121),Z2382,Z3467⟩,⟨Z507,(R Z1576 u27 27),(R (R u51 Z2615 51) u59 59),Z3752⟩,⟨(R Z776 u75 75),(R u101 Z1894 101),(R Z2880 u64 64),Z3918⟩,⟨(R Z1040 u92 92),(R u121 Z2109 121),(R (R Z3184 u58 58) u64 64),(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z333,Z4161,Z333,Z333⟩,(R Z1340 u92 92),Z2408,Z3550⟩,⟨(R u28 Z579 28),(R u28 Z1623 28),Z2700,Z3787⟩,⟨Z797,(R u101 Z1933 101),(R u57 Z2926 57),Z3939⟩,⟨(R u21 Z1083 21),(R (R Z2193 u44 44) u59 59),(R Z3258 u123 123),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4065 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u108 Z2253 108),(R u124 Z3291 124)⟩,⟨Z359,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2420,Z3569⟩,⟨(R (R Z612 u75 75) u92 92),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨Z808,(R u101 Z1941 101),(R u121 Z2932 121),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R u101 Z2317 101),Z3327⟩,⟨Z463,Z1504,(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨Z671,Z1758,Z2792,Z3874⟩,⟨Z921,(R u101 Z1998 101),(R u121 Z2979 121),Z3967⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4119,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,Z2354,Z3436⟩,⟨Z492,Z1546,(R Z2567 u58 58),Z3713⟩,⟨Z737,(R u36 Z1824 36),(R u51 Z2824 51),(R Z3900 u20 20)⟩,⟨Z1016,Z2064,(R u121 Z3143 121),Z3997⟩⟩,⟨⟨⟨Z181,Z4140,Z181,Z181⟩,Z1293,Z2388,Z3496⟩,⟨Z521,(R u91 Z1596 91),(R (R u51 Z2620 51) u59 59),Z3761⟩,⟨Z784,(R u101 (R Z1904 u69 69) 101),Z2886,(R Z3925 u96 96)⟩,⟨(R u85 Z1062 85),(R (R Z2140 u44 44) u58 58),Z3209,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4070 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1110 85),(R u124 (R u108 Z2261 108) 124),(R u124 Z3296 124)⟩,⟨Z400,(R (R u28 (R (R Z1418 u20 20) u27 27) 28) u60 60),Z2426,Z3596⟩,⟨Z622,(R u101 (R u65 Z1703 65) 101),Z2753,Z3827⟩,⟨Z818,(R u37 Z1969 37),(R u121 Z2940 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4093,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),Z2332,Z3335⟩,⟨Z471,Z1513,(R u108 Z2473 108),Z3661⟩,⟨Z702,(R u36 Z1770 36),Z2797,Z3878⟩,⟨Z925,(R u36 Z2016 36),(R u124 (R u108 Z3090 108) 124),Z3972⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4124,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1227,Z2371,Z3446⟩,⟨Z498,Z1553,Z2589,Z3719⟩,⟨Z765,(R (R u36 Z1843 36) u44 44),(R Z2855 u115 115),Z3907⟩,⟨Z1022,(R u57 Z2076 57),Z3158,Z4009⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4146,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1305,Z2392,Z3506⟩,⟨(R Z536 u27 27),(R Z1603 u96 96),(R u51 (R u36 Z2653 36) 51),Z3775⟩,⟨Z789,(R u37 Z1908 37),Z2907,Z3930⟩,⟨(R u85 Z1073 85),(R u108 Z2147 108),(R (R Z3233 u59 59) u64 64),(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4075 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1130 21),(R u37 Z2278 37),(R Z3314 u96 96)⟩,⟨Z404,(R u85 Z1475 85),Z2430,Z3613⟩,⟨(R Z644 u5 5),(R u36 Z1724 36),Z2767,Z3831⟩,⟨(R u21 (R u1 Z847 1) 21),Z1983,(R u121 Z2944 121),Z3956⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4099,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2341,Z3351⟩,⟨Z476,Z1519,(R u57 (R u51 Z2490 51) 57),Z3668⟩,⟨Z717,(R u51 (R u36 Z1775 36) 51),Z2803,Z3882⟩,⟨Z929,(R u36 Z2023 36),(R u57 Z3106 57),Z3977⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4129,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u121 (R u91 Z1265 91) 121),Z2375,Z3454⟩,⟨Z503,Z1569,Z2593,Z3735⟩,⟨(R Z773 u75 75),(R u101 Z1890 101),Z2866,Z3914⟩,⟨(R Z1037 u92 92),(R u121 Z2100 121),(R (R Z3180 u58 58) u64 64),(R (R Z4019 u20 20) u96 96)⟩⟩,⟨⟨⟨Z288,Z4158,Z288,Z288⟩,(R Z1336 u92 92),Z2400,Z3522⟩,⟨Z567,(R u28 Z1611 28),(R u124 Z2688 124),Z3782⟩,⟨Z794,(R u37 Z1915 37),(R u57 Z2923 57),Z3935⟩,⟨(R u21 Z1079 21),Z2170,Z3241,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),Z2299,Z3321⟩,⟨(R u1 Z411 1),(R u85 Z1488 85),(R (R Z2456 u44 44) u64 64),Z3619⟩,⟨Z650,Z1729,Z2776,Z3861⟩,⟨Z903,(R u101 Z1988 101),(R u124 (R u121 Z2975 121) 124),Z3961⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1202,Z2345,Z3424⟩,⟨Z480,Z1536,Z2551,Z3707⟩,⟨Z721,(R (R Z1812 u100 100) u115 115),(R u51 Z2813 51),Z3886⟩,⟨(R (R Z957 u20 20) u27 27),(R u36 Z2030 36),(R u57 Z3118 57),Z3983⟩⟩,⟨⟨⟨Z173,Z4135,Z173,Z173⟩,(R u121 Z1280 121),Z2383,Z3475⟩,⟨Z509,(R Z1578 u27 27),(R (R u51 Z2616 51) u59 59),Z3756⟩,⟨Z777,(R u101 Z1895 101),(R Z2881 u64 64),Z3919⟩,⟨(R Z1041 u92 92),Z2112,Z3205,(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z334,Z4163,Z334,Z334⟩,(R u91 Z1378 91),Z2412,Z3551⟩,⟨(R u28 Z582 28),(R Z1630 u64 64),(R u37 (R u21 Z2710 21) 37),Z3789⟩,⟨Z799,(R u101 Z1934 101),(R u57 Z2927 57),Z3940⟩,⟨(R u21 Z1085 21),(R (R Z2194 u44 44) u59 59),(R Z3259 u123 123),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
