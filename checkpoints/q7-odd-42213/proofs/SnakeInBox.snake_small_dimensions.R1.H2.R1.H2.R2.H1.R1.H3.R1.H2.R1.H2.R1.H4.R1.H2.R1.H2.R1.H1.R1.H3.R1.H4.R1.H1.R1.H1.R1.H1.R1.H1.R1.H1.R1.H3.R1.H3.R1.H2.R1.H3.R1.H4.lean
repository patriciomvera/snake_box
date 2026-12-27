import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2732225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (lf 22542605918217) (lf 1035941177349128326) (lf 68726792429645)) (node (lf 42333143965709) (lf 11879702695) (lf 5436448785) (lf 8523849851)) (node (lf 188435) (lf 3355754518) (lf 53332555816989) (lf 3227943)) (node (lf 6509830161) (lf 516155) (lf 1013430876934635680) (lf 125354795368476))) (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 101716168319113) (lf 1925325) (lf 69826438291503)) (node (lf 95667176464518) (lf 35737416605713) (lf 1794259) (lf 68726792364093)) (node (lf 12416376969) (lf 16845856923) (lf 123709890863261) (lf 3227975)) (node (lf 303139) (lf 35738154827808) (lf 128108474179749) (lf 14362001443))) (node (node (node (lf 7231862348606289805445) (lf 138553766936676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 14027432133) (lf 15906709681)) (node (lf 10134659219) (lf 12953460905) (lf 51682885648454) (lf 69827176546366)) (node (lf 102265051635858) (lf 68723570810909) (lf 8523620447) (lf 3244399)) (node (lf 55528894275589) (lf 565315) (lf 9076870068535266394310) (lf 105564391079976))) (node (node (lf 1122313) (lf 11611185293) (lf 7449862223) (lf 2056439)) (node (lf 12147925139) (lf 32988906012708) (lf 1843417) (lf 3293443)) (node (lf 8117288054694580748428) (lf 139100905971885) (lf 1144037465621479630) (lf 117657408552976)) (node (lf 56628003282983) (lf 1026932878448541828) (lf 860201) (lf 125356405981236)))) (node (node (node (node (lf 548883) (lf 15301640259) (lf 548883) (lf 548883)) (lf 468396903785332744) (lf 468418346409820168) (lf 16980484325)) (node (lf 112710479126669) (lf 11745419407) (lf 123709085573265) (lf 8523833403)) (node (lf 5838659591) (lf 12416622761) (lf 68725987057693) (lf 3244331)) (node (lf 53330676293661) (lf 8523341871) (lf 15504023779) (lf 138548935098396))) (node (node (node (lf 4630683653) (lf 15772336214) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 1794243) (lf 16040911055)) (node (lf 2951623176328392572936) (lf 106114751783081) (lf 14698569875) (lf 68726725247036)) (node (lf 14563942537) (lf 68723839311931) (lf 16980353181) (lf 3293515)) (node (lf 1351843) (lf 106115691389105) (lf 1044961022799544484) (lf 15301640227))) (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 14832738501) (lf 130857723297968)) (node (lf 12013723795) (lf 1466419) (lf 122610110881943) (lf 140203773386943)) (node (lf 119859250946194) (lf 106115557187765) (lf 69825364418639) (lf 3252619)) (node (lf 99517413531813) (lf 1614019) (lf 9076870068535266164902) (lf 123156577386536))) (node (node (lf 1140924421) (lf 8707709976289488437388) (lf 14027448463) (lf 2056419)) (node (lf 12147925139) (lf 103915996995749) (lf 4501428942933745877018) (lf 3326217)) (node (lf 4228128791) (lf 9298023808194401632412) (lf 53332555735073) (lf 15771762704)) (node (lf 6912598055) (lf 6912925767) (lf 15638241449) (lf 138550545711156)))) (node (node (node (node (lf 1335429) (lf 876611) (lf 1335429) (lf 1335429)) (lf 101716168335525) (lf 630851) (lf 16980484269)) (node (lf 918828892453707908) (lf 16040452239) (lf 14027432081) (lf 16980598971)) (node (lf 14429642887) (lf 4228358203) (lf 139103322218715) (lf 3178801)) (node (lf 15100813469) (lf 105565935583406) (lf 59930430971941) (lf 12080021539))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 5436448837) (lf 16040714415)) (node (lf 7674638247921714299016) (lf 12953460911) (lf 14832672917) (lf 139105000063164)) (node (lf 972878685320429716) (lf 35738221977645) (lf 53332690034775) (lf 3293523)) (node (lf 1351717) (lf 106115557105825) (lf 61029808365607) (lf 1925155))) (node (node (node (lf 11208302727) (lf 17046683755) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 14832738445) (lf 129757943038128)) (node (lf 7748434236364146507923) (lf 483379) (lf 8191327264458147414166) (lf 1148555359906676926)) (node (lf 51129505521685) (lf 139100906021045) (lf 123710025195735) (lf 85771570872336)) (node (lf 125905424130181) (lf 1613893) (lf 7047274597) (lf 15771959336))) (node (node (lf 9731907719) (lf 3288719375) (lf 16040845519) (lf 1859763)) (node (lf 12147925125) (lf 846777897163571348) (lf 14967070931) (lf 3293461)) (node (lf 279240770828025870) (lf 4362592315) (lf 53332622835744) (lf 10940022812)) (node (lf 127005338443943) (lf 56630687883271) (lf 909419) (lf 117660629778496)))) (node (node (node (node (lf 1597575) (lf 16912449603) (lf 1597575) (lf 1597575)) (lf 128104984289447) (lf 12175328519692063703106) (lf 139104127393965)) (node (lf 9961593105863934074886) (lf 26941189333009) (lf 6107619411) (lf 9372081034554964132026)) (node (lf 14563860629) (lf 12819341499) (lf 15101305037) (lf 3178813)) (node (lf 15100813457) (lf 292768064666468384) (lf 468429893160960036) (lf 548899))) (node (node (node (lf 13221601413) (lf 139653010145376) (lf 13221601413) (lf 13221601413)) (lf 1417379) (lf 7315497029) (lf 140203773255855)) (node (lf 1204243) (lf 106114751766673) (lf 120960373522580) (lf 2089087)) (node (lf 1269787) (lf 68723839311917) (lf 69825498701911) (lf 3178861)) (node (lf 55528894308389) (lf 869299194305052832) (lf 468430992672604198) (lf 16912769148))) (node (node (lf 11208417415) (lf 11879686309) (lf 6376005711) (lf 811091)) (node (lf 1243008891726479364) (lf 12550824083) (lf 9076798001593970114710) (lf 3187075)) (node (lf 103914386186381) (lf 106115557073053) (lf 140202833862863) (lf 98965710602256)) (node (lf 8412490009117514285188) (lf 11953940561512599404548) (lf 7047274537) (lf 12080144436))) (node (node (lf 11342520453) (lf 7449468967) (lf 6510223439) (lf 17114783959)) (node (lf 10537312389) (lf 4228276263) (lf 16846119067) (lf 3227941)) (node (lf 2214830097) (lf 8523358271) (lf 8302034753247350751392) (lf 10469531676)) (node (lf 8486285992611741450374) (lf 127007486173319) (lf 1958123) (lf 12885778496))))) (node (node (node (node (node (lf 548869) (lf 14362894422) (lf 548869) (lf 548869)) (lf 26940786663433) (lf 5436399685) (lf 68726792429613)) (node (lf 9887797121270329483268) (lf 12819243183) (lf 6510223377) (lf 8389615707)) (node (lf 5838659603) (lf 4161060886) (lf 68725718605853) (lf 3309863)) (node (lf 6510092321) (lf 8523341883) (lf 1859683) (lf 126454307012636))) (node (node (node (lf 1409359877) (lf 125358687682646) (lf 1409359877) (lf 1409359877)) (lf 128104447385737) (lf 1695939) (lf 13503516619794991923246)) (node (lf 113259362508934) (lf 35737416572945) (lf 1728659) (lf 68727664902236)) (node (lf 14563860617) (lf 1548349) (lf 139103322218653) (lf 3162443)) (node (lf 319523) (lf 106115691421881) (lf 130307497435301) (lf 14362632278))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 1925295) (lf 14832771277) (lf 15906513073)) (node (lf 10403094675) (lf 11879653521) (lf 51682885648406) (lf 69827176415294)) (node (lf 119857237680274) (lf 68723570745373) (lf 69825364451415) (lf 3285391)) (node (lf 88253503491431971867082756) (lf 581699) (lf 9076870068535266394278) (lf 11274838056))) (node (node (lf 22541129293831) (lf 15906218149) (lf 14027448519) (lf 2023651)) (node (lf 1220755) (lf 32988906012692) (lf 1794139) (lf 3326211)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 1843297) (lf 123154966773776)) (node (lf 2751782919) (lf 1630279) (lf 15638257893) (lf 126455917625396)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302418532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277372936) (lf 57179302821896) (lf 15906676941)) (node (lf 112711552966797) (lf 16040452263) (lf 14027448465) (lf 114248139091603012690067514)) (node (lf 712727) (lf 12953526441) (lf 68725718491165) (lf 3260715)) (node (lf 53330676293649) (lf 1040447) (lf 8634112179769926238370) (lf 139648446742556))) (node (node (node (lf 4630814725) (lf 138552827412566) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 1925339) (lf 16040911023)) (node (lf 114908697043081) (lf 97318524493969) (lf 14832836805) (lf 139105067180221)) (node (lf 14564139145) (lf 33539064504349) (lf 139103053652125) (lf 3342667)) (node (lf 1368227) (lf 106115691323553) (lf 1062975421309026468) (lf 15302156388))) (node (node (node (lf 4764917767) (lf 139653412798566) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 15906480325) (lf 1071986469257216176)) (node (lf 14161207443) (lf 434227) (lf 119311441649815) (lf 1148555360443678942)) (node (lf 1286173) (lf 106115557187741) (lf 6376054863) (lf 3187075)) (node (lf 125905692598437) (lf 1630403) (lf 9076870067985174806694) (lf 125355600674856))) (node (node (lf 2751537157) (lf 1433647) (lf 14966972615) (lf 2056403)) (node (lf 10537312389) (lf 103916265447589) (lf 14967087323) (lf 3293453)) (node (lf 6375612439) (lf 9298010295745849426076) (lf 53332622934096) (lf 138548129792016)) (node (lf 6912532487) (lf 5839052807) (lf 128108541542568) (lf 139650057355316)))) (node (node (node (node (lf 1597573) (lf 1925187) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 647235) (lf 15906480301)) (node (lf 1171471) (lf 8781505959783715618958) (lf 15101206673) (lf 17114816731)) (node (lf 117657878806662) (lf 4094124083) (lf 123709890977949) (lf 3211569)) (node (lf 123705863938193) (lf 139650796044462) (lf 59930162274341) (lf 12080930868))) (node (node (node (lf 11074084997) (lf 15033262176) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 6241787981) (lf 140203773452495)) (node (lf 7674638256168252850316) (lf 11879702673) (lf 120960776290500) (lf 139104999932092)) (node (lf 972878684649324680) (lf 35738221977629) (lf 69825498701915) (lf 3178845)) (node (lf 29140078370853) (lf 7121298999747529801888) (lf 61029808136231) (lf 1335403))) (node (node (node (lf 13355786375) (lf 17047576702) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 15906480269) (lf 1007715)) (node (lf 1220629) (lf 417811) (lf 9076798002144061571222) (lf 1148553160883421374)) (node (lf 3394345040695296950284) (lf 106115557138605) (lf 140202833862875) (lf 9663963152)) (node (lf 125906229502117) (lf 6778626117) (lf 57731273498665) (lf 138549740404776))) (node (node (lf 11342520455) (lf 7449485359) (lf 14966972559) (lf 1728691)) (node (lf 1220741) (lf 828761849185206420) (lf 16846151899) (lf 3293467)) (node (lf 423372451980984334) (lf 69823350956091) (lf 53332488618016) (lf 92369446043676)) (node (lf 127004935774343) (lf 98531217821735768159698950) (lf 876643) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 101716705222821) (lf 1695949) (lf 9298226494919463764140)) (node (lf 96216999387271) (lf 35737416622097) (lf 5839151123) (lf 2072701)) (node (lf 10805764233) (lf 12685107355) (lf 16980386013) (lf 3277117)) (node (lf 15101075617) (lf 35738289143856) (lf 486445941139210276) (lf 1597475))) (node (node (node (lf 11074183301) (lf 126459138850916) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 7315628109) (lf 16040960233)) (node (lf 1543675923) (lf 12953460909) (lf 120960776175764) (lf 69827243663423)) (node (lf 3959660571) (lf 68723839311901) (lf 6510338135) (lf 3309933)) (node (lf 55528088969221) (lf 869299194036617376) (lf 495453140528185382) (lf 17046683683))) (node (node (lf 13355901063) (lf 12685025453) (lf 7449747535) (lf 811059)) (node (lf 1243022086335799314) (lf 1482805) (lf 15101272279) (lf 3195139)) (node (lf 121508719730843) (lf 139101174472877) (lf 140202699612375) (lf 105562780467216)) (node (lf 8412526040113556504708) (lf 15369609413) (lf 860261) (lf 13087703092))) (node (node (lf 11342585993) (lf 4228243471) (lf 5436465169) (lf 16577781975)) (node (lf 12147990677) (lf 4228177943) (lf 9224371956933029675162) (lf 3309861)) (node (lf 4362346525) (lf 4362592303) (lf 1013431976714764448) (lf 13087506460)) (node (lf 1035923583015338118) (lf 127008023044231) (lf 1925347) (lf 15772155968))))) (node (node (node (node (node (lf 155655) (lf 15033172035) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 57179973926980) (lf 13429720636300764741676)) (node (lf 86321394720901) (lf 11879702671) (lf 12396644407632502292496) (lf 8389615675)) (node (lf 5838659603) (lf 106115288703145) (lf 68725987057741) (lf 3162411)) (node (lf 35736342732817) (lf 8523341883) (lf 6913040483) (lf 10469859356))) (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 128105521225897) (lf 1794255) (lf 13503584176538449985582)) (node (lf 113261375774854) (lf 11215841098488869093392) (lf 14698602707) (lf 68727664902204)) (node (lf 10805747849) (lf 35738222026805) (lf 16980353229) (lf 3195211)) (node (lf 417827) (lf 106115691421873) (lf 1062977070778040516) (lf 15033172003))) (node (node (node (lf 2617319431) (lf 15435915366) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 15906513101) (lf 15638077617)) (node (lf 12013707411) (lf 12953460881) (lf 47834259308566) (lf 69826371108926)) (node (lf 119859250954395) (lf 95507501207548606221221916) (lf 6376087639) (lf 3309935)) (node (lf 88255274378863047984037892) (lf 680003) (lf 8781695141208057757862) (lf 13087604776))) (node (node (lf 2751537159) (lf 15906349229) (lf 14966989007) (lf 2023635)) (node (lf 99516339626131) (lf 29140413874196) (lf 6376104027) (lf 3350935)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 53332690051153) (lf 125353990062096)) (node (lf 6912548903) (lf 5839118407) (lf 128108608659625) (lf 12080472116)))) (node (node (node (node (lf 1106053) (lf 15435874371) (lf 1106053) (lf 1106053)) (lf 468400752277356552) (lf 57179973926920) (lf 15906676909)) (node (lf 918828891648401540) (lf 12819226767) (lf 15101206733) (lf 17114833147)) (node (lf 5838659591) (lf 105565532881064) (lf 12839366271999406604316) (lf 3309867)) (node (lf 10805813393) (lf 140200686117051) (lf 1876069) (lf 11274616867))) (node (node (node (lf 2508919334607006007301) (lf 139652339056726) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8560118005452542083208) (lf 1053962173398220994) (lf 17114718415)) (node (lf 6493974569610265067656) (lf 11879702697) (lf 14832836757) (lf 139104127525053)) (node (lf 828750302433935496) (lf 68723570860085) (lf 9298167940976811278492) (lf 3178833)) (node (lf 1466531) (lf 106115557171377) (lf 1062977070777794724) (lf 15435874339))) (node (node (node (lf 4765048839) (lf 16912449643) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 13758931085) (lf 130857723101360)) (node (lf 12013756563) (lf 3959857203) (lf 122609976533143) (lf 1148555360443678910)) (node (lf 33537319477275) (lf 139101174472891) (lf 8523604055) (lf 3219847)) (node (lf 99517145063557) (lf 1728707) (lf 1908841) (lf 126455112319016))) (node (node (lf 2751602697) (lf 3288719399) (lf 16040714439) (lf 2056371)) (node (lf 12147990677) (lf 103915996881045) (lf 16846135515) (lf 3211535)) (node (lf 6375858209) (lf 1564735) (lf 436900847076114464) (lf 139647641436176)) (node (lf 88859811084653856798556166) (lf 6912794631) (lf 1925227) (lf 12885450816)))) (node (node (node (node (lf 1204359) (lf 1597547) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 745551) (lf 139104127590605)) (node (lf 1140973575) (lf 1450033) (lf 1008921229322190992) (lf 17114816699)) (node (lf 10805764245) (lf 8254890043) (lf 16980353243) (lf 3244337)) (node (lf 123708011454621) (lf 1581121) (lf 486445941139456068) (lf 12885426211))) (node (node (node (lf 13221568645) (lf 15772418144) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 7315529805) (lf 140203773452463)) (node (lf 7674638256168252850312) (lf 106114751766697) (lf 120960776290452) (lf 1139548160517701820)) (node (lf 972878685320429704) (lf 68723839311925) (lf 6510338139) (lf 3318163)) (node (lf 55528357437477) (lf 869299194305118384) (lf 495453140528414790) (lf 1925283))) (node (node (node (lf 10134610055) (lf 139654889193596) (lf 10134610055) (lf 10134610055)) (lf 7315234853) (lf 1695823) (lf 1007699)) (node (lf 29139004465171) (lf 12550840499) (lf 9076770979996205891734) (lf 9408965512754617893054)) (node (lf 88521223397525) (lf 106115557138589) (lf 123710025162959) (lf 10939924496)) (node (lf 125906229436549) (lf 5167947781) (lf 860263) (lf 139649252048936))) (node (node (lf 9731907717) (lf 4228243495) (lf 8781650092566125265038) (lf 1126035161941164210)) (node (lf 1482901) (lf 846776247694688404) (lf 14967070875) (lf 3178789)) (node (lf 423372451980951566) (lf 4362592303) (lf 123709890896033) (lf 98966515908636)) (node (lf 127005338427527) (lf 127008023109831) (lf 1007723) (lf 125357211287616)))) (node (node (node (node (lf 1597587) (lf 17046683715) (lf 1597587) (lf 1597587)) (lf 97318121808009) (lf 1679555) (lf 1957999)) (node (lf 113811198713999) (lf 35737416605737) (lf 12470404365078690807826) (lf 68727732019293)) (node (lf 12416458903) (lf 16845873339) (lf 15101304989) (lf 3350935)) (node (lf 1008911880453062800) (lf 35738289143840) (lf 130307766132933) (lf 1335363))) (node (node (node (lf 13221666949) (lf 15301697636) (lf 13221666949) (lf 13221666949)) (lf 1925293) (lf 7315496973) (lf 16040960209)) (node (lf 3422724115) (lf 11879686289) (lf 1761367) (lf 69826438225983)) (node (lf 6107144219) (lf 33538661785629) (lf 69825498701903) (lf 3342701)) (node (lf 29140078338053) (lf 869298094524989600) (lf 131407277777095) (lf 17046986878))) (node (node (lf 13356032135) (lf 15906250925) (lf 6375989319) (lf 679987)) (node (lf 1243022085866012676) (lf 33538661834773) (lf 1777879) (lf 3227907)) (node (lf 121508719763613) (lf 139101174472861) (lf 140202699579599) (lf 9664225296)) (node (lf 1368103) (lf 13758931077) (lf 7047258153) (lf 117659824472116))) (node (node (lf 756683911430455428) (lf 7449600047) (lf 53331750412305) (lf 139654554501334)) (node (lf 12147925125) (lf 4161159206) (lf 1810525) (lf 3326245)) (node (lf 6509830173) (lf 69823350956079) (lf 1013431976714698912) (lf 117658213859356)) (node (lf 1384489) (lf 1035945575865442498) (lf 2056427) (lf 138551351017536))))) (node (node (node (node (node (lf 548871) (lf 15033983072) (lf 548871) (lf 548871)) (lf 468400752277372964) (lf 43985163288584) (lf 13429788191944845393964)) (node (lf 95118293082253) (lf 12819226791) (lf 15101206735) (lf 8523833435)) (node (lf 188423) (lf 12953526453) (lf 53332555702301) (lf 3195179)) (node (lf 53328528777233) (lf 516143) (lf 106993846205060452603936802) (lf 15771861020))) (node (node (node (lf 2483200005) (lf 14362173526) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 1925327) (lf 17114718439)) (node (lf 44533509398543) (lf 11215908654132681342992) (lf 14430134419) (lf 68727664771132)) (node (lf 12416458901) (lf 35738222026781) (lf 14832738461) (lf 3244363)) (node (lf 811043) (lf 106115691421857) (lf 1062977070778040484) (lf 15033720928))) (node (node (node (lf 4764803079) (lf 15772467302) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 14027432077) (lf 130857723298000)) (node (lf 10403111059) (lf 7084346957107568115856) (lf 51682885550102) (lf 140204310388927)) (node (lf 981886983818403986) (lf 95509714830349899919622172) (lf 8523604059) (lf 3342703)) (node (lf 88255274414894044026257412) (lf 811075) (lf 9076843046387410583718) (lf 117659019165736))) (node (node (lf 22541129293829) (lf 15906218125) (lf 16040730831) (lf 2023603)) (node (lf 10537312403) (lf 32988905898004) (lf 6376087579) (lf 3211529)) (node (lf 4228128795) (lf 9298023808194401697964) (lf 53332689952801) (lf 126453501706256)) (node (lf 56627600613383) (lf 6912860231) (lf 15638257833) (lf 15772057652)))) (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 57179973910536) (lf 16980484301)) (node (lf 918828892453732493) (lf 16040583343) (lf 123709085556881) (lf 16980599003)) (node (lf 14429642899) (lf 1531963) (lf 15101305051) (lf 3326251)) (node (lf 12953329821) (lf 140200686117039) (lf 59930162520101) (lf 11275624488))) (node (node (node (lf 9463472261) (lf 125359358771296) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123400) (lf 1679437) (lf 17114718383)) (node (lf 7674566190327676371080) (lf 106114751783057) (lf 14564237461) (lf 139105000063196)) (node (lf 972865490509791368) (lf 68723570860061) (lf 1826911) (lf 3227987)) (node (lf 1859747) (lf 106115557171361) (lf 1892455) (lf 15436374118))) (node (node (node (lf 10134560903) (lf 16913358972) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 15906611405) (lf 130857454665904)) (node (lf 14161240211) (lf 3557187603) (lf 9076798002144061571270) (lf 1148555360443547838)) (node (lf 51129505521691) (lf 103916399665309) (lf 8523604047) (lf 3277179)) (node (lf 125906229469349) (lf 1859779) (lf 7047274597) (lf 11275165736))) (node (node (lf 9740061023700435124228) (lf 4228259887) (lf 13893165199) (lf 1859795)) (node (lf 1286293) (lf 846777897163571364) (lf 14832853147) (lf 3178773)) (node (lf 6375858199) (lf 4362592315) (lf 53332622934048) (lf 10469269532)) (node (lf 96218610196615) (lf 56630687948871) (lf 893035) (lf 13087801408)))) (node (node (node (node (lf 1335431) (lf 1925315) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 745539) (lf 139104127590573)) (node (lf 5301739535) (lf 35737416622121) (lf 1728595) (lf 16846119099)) (node (lf 10134659209) (lf 4501284810151336230938) (lf 14832853149) (lf 3309873)) (node (lf 12953329809) (lf 35738221944865) (lf 486445941139456036) (lf 12886237248))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 6241755205) (lf 131407143362735)) (node (lf 7674638256168252833928) (lf 11879686313) (lf 118761350267028) (lf 139104060407996)) (node (lf 972878685320413320) (lf 35738221912093) (lf 53332690001999) (lf 3309923)) (node (lf 29139809902597) (lf 869299194305118368) (lf 495453140528414758) (lf 16912449571))) (node (node (lf 13355835527) (lf 7315365933) (lf 5436465223) (lf 1007667)) (node (lf 29139004465157) (lf 12148170899) (lf 9076798002144061472918) (lf 3162371)) (node (lf 88521223397517) (lf 139101174472885) (lf 140202833862871) (lf 92368640737296)) (node (lf 6641602578041397330052) (lf 6778560517) (lf 7047274537) (lf 105565196386356))) (node (node (lf 92918464454789) (lf 3154436111) (lf 1712209) (lf 17114783975)) (node (lf 99516339626117) (lf 846777897163456660) (lf 14698569883) (lf 3195173)) (node (lf 1318945) (lf 532543) (lf 1013431976714764496) (lf 105563585773596)) (node (lf 783718705347707014) (lf 118211393151111) (lf 1941739) (lf 126456722931776)))) (node (node (node (node (lf 873787397950718084) (lf 17047249022) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289445) (lf 1794253) (lf 69826438291535)) (node (lf 113811198697607) (lf 26941055115281) (lf 1761491) (lf 68727732019261)) (node (lf 14563942551) (lf 12819325083) (lf 139103322218701) (lf 3342661)) (node (lf 1335331) (lf 35738289045536) (lf 130307766132901) (lf 1597603))) (node (node (node (lf 13221798021) (lf 15772450916) (lf 13221798021) (lf 13221798021)) (lf 1433763) (lf 3984911095072614285324) (lf 16040960177)) (node (lf 5570207763) (lf 106114751733905) (lf 52232641372183) (lf 69827176546398)) (node (lf 10404369013426366930962) (lf 68723570810925) (lf 6510338127) (lf 3211631)) (node (lf 55528894341157) (lf 1597507) (lf 131407277777063) (lf 98967321215016))) (node (node (lf 7305658333200028598407) (lf 12684992677) (lf 7449731143) (lf 67076786634802)) (node (lf 10537312403) (lf 33538661720085) (lf 15101272279) (lf 3252619)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 1008928926708973774) (lf 13087408144)) (node (lf 3154452519) (lf 15369543813) (lf 7047258153) (lf 123157382692916))) (node (node (lf 15944059559941) (lf 4058562945784431820814) (lf 6510223437) (lf 2056315)) (node (lf 1237015) (lf 4161159190) (lf 68725987057755) (lf 3211559)) (node (lf 4362346513) (lf 8523358271) (lf 1013431976446263456) (lf 123155772080156)) (node (lf 26940786663461) (lf 963883583311200390) (lf 1941613) (lf 139650862661696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe72345c5f50d15 0x21660bd885786ee 0x1b0a42dc3e90981 0x217e1c5885d8d02) (w 0x21861c6838f0491 0x232431c6550d85 0xc1c1784865889a 0x133a434c35510cf)) (q (w 0xc02435c6790aba 0x131a436c5b90cb6 0x150442f486f87d2 0xe240ef82fc90e3) (w 0x1bd438481c5046a 0x1b5c36e86d90dbe 0x19ac36548738016 0xf41f048758cca))) (q (q (w 0x1abc25984b50c12 0x50243bc4a10d1e 0x5220aac1550186 0x21e60b081650636) (w 0x1b0c43dc65705fd 0x21fe32e84c290fb 0x2206357866b0969 0x42c441c2cb05fd)) (q (w 0x221e34686ae910b 0x1312444c67909a5 0x199426b488b8216 0x18243f044d189a2) (w 0x198435744d78fd2 0xc2418387c0911b 0x22462c285b4911f 0x12d2449c68d0d65)))) (q (q (q (w 0x18bc149489581ea 0x22663048886912f 0x226e3fe87ff0fea 0x1f543e988990f95) (w 0x227e3a68724913b 0x1ac2450c4e10f91 0xde436148a38d1a 0x229e0f78248914b)) (q (w 0x1dd2454c1c90491 0x199c17848ab81ea 0x22be15a8248915b 0x9de13d827705f9) (w 0xb9213dc2c10779 0x3d43df48b18596 0x22d630486b69167 0x223c3eb830b0f7d))) (q (q (w 0x22e607a87ea916f 0x106438687350e51 0x18bc12448bb846a 0xb5c17848bd8bf2) (w 0xed2460c0e9117f 0xd5c35948c38582 0x8d4372870e918b 0x231e077812e8e1f)) (q (w 0x12d2464c18f0fad 0x218c26048cb893e 0x72443083b4919b 0x196c2cc48cf86ae) (w 0x234e1b186b291a3 0x12d2455c0ef1155 0x96412448d58a52 0x236630786b691af))))) (q (q (q (q (w 0x66c3eb452b8a56 0x66c3f848db8fbe 0xb0411848dd9042 0x63c3f948df839e) (w 0x6ac11648e18322 0x17fc35b48e38352 0x239e0c8812e91cb 0x15da474c6870d85)) (q (w 0x1c3411a48eb8a3e 0xc6414383928e1b 0x13ac224842c91db 0x23be2bf858108d6) (w 0x23c615a81c90461 0x8ba479c8630985 0x44c12480590552 0x23c447180c905aa))) (q (q (w 0x63c076813691e3 0x63c1ae83bc91eb 0x23e628486a691ef 0x12da47dc4fd0d4d) (w 0xde417e48fd87be 0x2406075813691ff 0x15ba34bc6970ce9 0x227c39f49038306)) (q (w 0x2416311889f8832 0x60c483c37f073d 0x242e34686ca9213 0x2c38487490db9) (w 0x243e1b08248921b 0x243a488c4fd0971 0xdfc42e490f86a2 0x22a645482f29227)))) (q (q (q (w 0x1a9248ac2cb05c1 0x14e426049178646 0x246e19182f09233 0x166248ec2cb05f9) (w 0x1b94371491f8372 0x1b9616b80d08dc7 0x1740fbc1ab03ed 0x22fe07288be9243)) (q (w 0x81a491c67f0d85 0xde448e49258372 0x24a63478674924f 0x1662495c6810d4d) (w 0x24be0dc892d8bbe 0x11ac1ffc3cb07fd 0x118c309842c9263 0x24ce1e5864f0c92))) (q (q (w 0x976327825d0c8d 0x92249ac6470c36 0x118c32749378d2a 0x193c14a83a09273) (w 0x1b7c36e800a9277 0xa1c14083b48dbb 0x193c222861a8dbf 0x15042b7493d8c92)) (q (w 0x250607f8302927f 0x1a8a4a1c70f0e8d 0x7c412449458872 0x24364868234928f) (w 0x8d24a4c5ff0d45 0x196c17e47098e12 0x1c9e39384189297 0x9224a6c3490491)))))) (q (q (q (q (q (w 0x22a21afc35f069e 0xc762fe866d063a 0x169a454c23b0721 0x97c178494f8c12) (w 0x254e32b88a492a3 0x1b0a4aac6170b4d 0x1b5c00549578cae 0x17f449b46d78db2)) (q (w 0x24de297856e8db3 0x1b324acc3770605 0xb2c180495b8d1a 0x34c27e84b492bb) (w 0x25861ef85a892bf 0x134a4b1c65d0989 0x1a9a4b2c0ff0a5e 0xaf405949678cae))) (q (q (w 0x25a606984b8857b 0x25ae3e385390fa9 0x24724b6c075015d 0x127c269496f86ee) (w 0x25b6042896c92e3 0xe821b3c31b06cd 0xd043bb49738546 0x25de32a84c092eb)) (q (w 0xda24a6c3531299 0x14ec2b7497984be 0x25f61e884ba92f7 0x12da4bfc51d0f15) (w 0x5dc1ce4981893e 0x26162a688a49307 0x261e172865b0b2d 0x262632784450c91)))) (q (q (q (w 0x262e26286590b69 0xeec1db82af1299 0xef415c8860931b 0xac41dd42b9876e) (w 0x4ec09e88ba931f 0x264e31a82489323 0xbda4cac555099d 0x19424cbc3bd04b2)) (q (w 0x25322dfc64d0b7e 0x9224ccc357109e 0x16aa1a5c34b06b2 0xaec1de499b87a2) (w 0xb540ec82ee933b 0x188445d499f8476 0x19642dc49a18c3e 0x269627781469347))) (q (q (w 0xbca4d3c0510269 0x26a607881370066 0x26724d5c54d10bd 0x14bc2bf499d86a6) (w 0x26be243857e935b 0x26c624385550afd 0x26ce24685210b01 0x144e2a885130af5)) (q (w 0x4c24dac3e30b95 0x12ea4dbc1350062 0xc644bc49b989fa 0x13124bcc2f305e2) (w 0x136c4b849bb9346 0x26f61e8859892e3 0x26fe018803305ed 0x235a4e0c6090d61))))) (q (q (q (q (w 0xbc417b82d50506 0x3d425b48d7877a 0x27161c983b29387 0x19dc2e586690d99) (w 0x263e430898e938f 0x103a4e4c67105dd 0x189c36549cb87a2 0x273e33882f2939b)) (q (w 0x270a4e8c67b0b95 0x11142c049d3893e 0x1b8e371800a93ab 0x13424ebc6770b85) (w 0xa3c32649d98aa2 0x171a4edc2b10776 0x27762c485e30cf6 0xeda4efc06d081d))) (q (q (w 0xda24f0c32306da 0x75417949e38482 0x279e2ff864c93cb 0xbca4f4c5850b6d) (w 0x155c444495192a2 0x27b630485aa93d7 0x27be007800d0225 0xfa44f8c5850b71)) (q (w 0x27d636c86cc93e7 0x9224fbc51b0969 0xdaa4fcc35b069a 0x17024fdc2370482) (w 0xd425b49fd8b12 0x280634086c093ff 0x1b62501c6811309 0x281636986cf0c5e)))) (q (q (q (w 0x281e424833b0f05 0x19fc17f836d0d9d 0x19a42d54a098cae 0x17dc3584a0b8d5e) (w 0xedc17888d70cda 0x198436948d786ae 0xb5c08946d18da2 0xdc13081d88da7)) (q (w 0x219601c8864941b 0x1a62506c1a91419 0xf2c1fe46998bfa 0x10061e5840087fb) (w 0xf822c5c3cf0b15 0x6ac0fd43e18792 0x7e60d581f883f7 0x76230dc5f70c35))) (q (q (w 0x6a40eb41d98352 0x76e0d481da83af 0x21a24e9c4dd13a5 0x17bc303486981da) (w 0x18162f786048c0f 0x12720f6c1a303d9 0xf041ec449d878a 0xfce1e183f287b3)) (q (w 0x18920e1c1a10385 0x17c431146258be2 0x161e2f985868c47 0x71a0e2c1a10389) (w 0xc1c47a41c78342 0x25b60c6896c91eb 0x25624f9c5d113e5 0xf2447749598216))))))) (q (q (q (q (q (q (w 0x24ce11e893291df 0x21da4cfc245133d 0x17c44d048778852 0x233e0d488ce9343) (w 0x21ca478c30511e1 0x1b8400548738342 0x2e36d800a8dc3 0x8d236dc7050469)) (q (w 0x1c2c11a47058e0e 0x1c1e3918418846b 0x1062385c7250831 0x1cac20c47238e52) (w 0x1c96398849c8833 0x161a24ec72f0939 0x1d3c34545878e6e 0x1b6e3a586da8d17))) (q (q (w 0x1bda383c74b0e0d 0x1d3400546f78e9a 0x1c163a687048017 0x1be2385c74d0e15) (w 0x1d2438046f98e92 0x1c863a487208e03 0x8d224ec7490939 0x1cd437542358e86)) (q (w 0x1bc639a86f08dd7 0x1b82379c7350de5 0x1cd439146e18e6a 0x1c9639a87248e47) (w 0x1ba237ec71d0df9 0x205c00f46e98e3a 0x108e211801e8e3b 0x7a1e6c3cd003d)))) (q (q (q (w 0x1e6c00f43c98792 0x1cae40a801e8e53 0x7a1dfc3bf003d 0xf3c00f43cb8796) (w 0x107620e801e879f 0x7a214c429003d 0x202c00f472f8f8a 0x1cd63f7801e8e63)) (q (w 0x7a39bc81b003d 0x200c00f4743903e 0x1d2e407801e8e93 0x7a3a6c807003d) (w 0x1d7c00f474f8fb6 0x7e3bd801e8ebf 0x10b200ec01d0859 0x4c216477b8f3e))) (q (q (w 0x6600c842c8027 0x1c72216c7b50ef5 0x6bc2c5471d8f6a 0x1ca60cf87288b17) (w 0xefa395c7b30e55 0x6bc1e743bf8f3a 0x161e0d38586879f 0x1cc2397c78f0e5d)) (q (w 0x1e5c39a47318f56 0x1cde3dc87368e6b 0x1d223a1c7bd0e85 0x1ebc3a547498f46) (w 0x1d363d3874c8e97 0x1d7a3a7c7930e9d 0x1dc400f47558eaa 0x1d7e20f8876803f))))) (q (q (q (q (w 0x261a3bdc305119d 0x4c1e6479b8372 0x21d4316879f8032 0xddc44247c58946) (w 0x1fbe0dc859a8fb7 0x200e0dc88d105c1 0x183c3e285590f3d 0x220425184a10bee)) (q (w 0x1e223cfc51b096a 0x24323e2c333066a 0x6dc403c2cf059a 0x762405c2e705c6) (w 0x203e17989510066 0xddc40ac10b05fd 0xb543068368902f 0x273c17b82f30b4e))) (q (q (w 0x191a40dc5e9039e 0x6240fc60b091a 0x1aca43bc5530ab2 0xe2c44248cf84ca) (w 0x25441b482f091a3 0xb8a4c3c66d0d2a 0xb5c1794a0f8596 0xdfc1ce4a11839e)) (q (w 0x38c079872e9427 0x285e1998a12942b 0x17bc12884391175 0x1f8a50cc5970b32) (w 0x189c3244a1b87d2 0xa3c1c84a1d8bce 0x287e346890b0d9e 0x131c24d83eb0db9)))) (q (q (q (w 0x120421f4a218986 0x180428583d30102 0x10fe0e682f28103 0x288e19a833b0ee9) (w 0x1564512c4870aed 0x28a625183c8944f 0x1f82515c4bb112a 0xcec42c4a2d8bb6)) (q (w 0x28c61998858945f 0x12e2519c38f0775 0x3fc26a4a3587a2 0xa0c14680ac946f) (w 0x28ee01d82ee9473 0x5924cfc99f05aa 0x1a8a51ec2f7141a 0x243251fc5970ca6))) (q (q (w 0x1b3a0f0c1e103ce 0x98c0ec4a418d1a 0x19b417782f10076 0xbc2521c6b70d66) (w 0xeca4cfc2d5133e 0x14cc4744a4586da 0x291e0f289e891d3 0x81a524c5350add)) (q (w 0xbfa525c1a30342 0x14cc2b74a4d85a6 0x294633c8a40949f 0x1aca529c1b105e9) (w 0x14045274a558d22 0x295e2268090949f 0x2966225803f07c1 0x1b1252dc1e50b71)))))) (q (q (q (q (q (w 0x297e1c58a5d8a82 0x135429780ff10f9 0x7439a4a61899e 0xbf2531c0130032) (w 0x78c1804a658cae 0x4c00c874294cf 0xe143614a6990a6 0x24460698910870b)) (q (w 0x17bc2fa86a51099 0xd1638c834494d7 0x1a8a38cc0d30969 0xb4432f4a6d8bea) (w 0x29c634286a694df 0x19e436a432f865e 0x9bc13986c094e7 0x9bc13986c494eb))) (q (q (w 0x1c1c39c860694ef 0x299453a4a798bde 0x1c42532c26f04da 0x166a153c2a70db6) (w 0x1c1c39647118052 0x29ee12886068e5b 0x281253ec5f30b2d 0x196c2dc4a7f86a6)) (q (w 0x2a0e13782fc9503 0x822536c5ef14d9 0x1aa2542c1a30342 0xca45384a87849e) (w 0x163e2c7865e94e3 0x27a2025c04b0b71 0x165a544c27304da 0x11842da4a8b8b0a)))) (q (q (q (w 0x1240254a8d88ba 0x2a3e1b682fc8097 0x1652548c6270c9d 0x6ec3884a938b0a) (w 0x2a5648782f48e23 0x2a5e21b843b0b35 0x2a6617a866d0d65 0x17bc53d870f0e79)) (q (w 0x17d42f886be94f7 0x2a7634486c29537 0x189c3684a9f86e6 0x2a8e2c2804a9543) (w 0x29f2552c49f0971 0xdcc1ce4a7d8bde 0x1a7634e858e954f 0xf22554c4790819))) (q (q (w 0xdc41ce4aab807e 0x120c2074aad8652 0x2ac630881d8955f 0x1cc2559c0270411) (w 0x2ad6009801d0032 0x1b52543c251150d 0xdec1cf4ab78c4e 0x2aee1bb839e9573)) (q (w 0x266255ec54110b9 0x15c24ccc3570f72 0x3ec25c4abf88f2 0x6a45554ac1893e) (w 0x2b0e29784d09557 0x1c9a531c7fb14c5 0xf8c5614ac58a6a 0x1db2563c0ff1587))))) (q (q (q (q (w 0x11242964ac9858a 0x18b44854acb896e 0xd8430888a2959b 0x2b463a38622959f) (w 0x2a9a569c36d0d99 0xa743864aa78652 0x643a44ad5852e 0x2b5e414801d0026)) (q (w 0x22ea56cc6690da9 0x254c17f4adb953e 0x2b764308a0492a7 0xaec158886113e9) (w 0x2b7e1eb840a93eb 0x174c523845f0b71 0x292570c1e50b0a 0x11241f04ae3802a))) (q (q (w 0x3a4572c4b5096e 0x1a443584ae7801e 0x2bae2a0885495d3 0x2aaa576c3d10815) (w 0x4c1f04aef8032 0x12d425b844915e3 0x14f4299872295e7 0x214c00e8a6895eb)) (q (w 0x28de1f18a3694d3 0x1b5257bc4fd0add 0x14242b74af988da 0xaec158824895f7) (w 0x17f4365885295fb 0x6b40d482ee95ff 0x2bfe2fc8afe9603 0xbca567cacf10c1)))) (q (q (q (w 0x1d1c3124b038cda 0x2c1e57e83b4960b 0x7a584c3fb09a9 0xf2a585c0fb01fa) (w 0x3a45854b0d81d2 0x6b4494842c9617 0x254a587c3cf0796 0xa2c0fb495386f2)) (q (w 0x162a588c5c70b82 0x3a425b458b8bf6 0x28ee51d82f09627 0xf324a0c94109a1) (w 0x1a0435f4b15894e 0x2c663168934962f 0x221a58dc08902c9 0xbc258ec60f0a4a))) (q (q (w 0xbd258fc0fb06be 0x267c5834b218962 0x28ec55882ee960f 0x2ac633086670d62) (w 0x15c2591c3910da9 0x2c9623c840508ba 0x189214dc29b1571 0xe7a4a1c1e91286)) (q (w 0x1652544c3751512 0xbfa55cc3d30c02 0xf8c2674b2786ee 0x2cae22583e09653) (w 0x2cb623c853f0ae1 0x1e02597ca8d0ae1 0x7a417e4b31945e 0x7ac1804b3386ea)))))))) (q (q (q (q (q (q (q (w 0x116c22b85b4966b 0x1892597cb2f166f 0xf042024b398e7e 0x156c2674b3b8786) (w 0x2cfe32a86a6967b 0x10025a0c3350d49 0x2d162de8b4388da 0x15c25a3c0c70291)) (q (w 0xbc0484b498906 0x292017c0b3016a 0x265a059c47300aa 0x1b0a4cbc86106a6) (w 0x14bc2604b4b8a5e 0x2d3e28d84ba969b 0x27d25a8c6090d5d 0x23ea4fac6770c4e))) (q (q (w 0x184435b48fb8646 0x2d5603a813696a7 0x1354269846b0801 0x2d6603a872e96af) (w 0x2d6e4ce8861076d 0x7625aec5d50f99 0x4da5afc03f0b42 0x7625b0c131009e)) (q (w 0x12e24a8c2f312a2 0x14ec2b54b638942 0x268e4d1885a96cb 0x2d9e30681d30b4d) (w 0x2da60c1853b0ae1 0x13525b5c5890b4d 0x3a43974b6d893e 0x11dc3264b6f81fa)))) (q (q (q (w 0xd74294889296e3 0x166412a8a7896e7 0xf442594b758b2a 0x2de615883b496ef) (w 0x1ada5bdc4db1195 0x2a1c1d04b7d8a36 0x69417e4a878672 0xc1413d4b7f8346)) (q (w 0x12cc01e84b484f7 0x2e060cd857a807b 0xbdc17882d71555 0xefa5c2c4b91707) (w 0xf0c44540c38186 0x6242b74b87878a 0x2e2e31786d09713 0x16d2061c0f30185))) (q (q (w 0x1874313880d0b9e 0x197c340881d0d96 0x20241e383c50786 0x13744458800971b) (w 0xf141e180c3096a 0x15ba445c4f709de 0x2e4629d8b8f82fa 0x1843e188df1011)) (q (w 0x101c2e685e10bb6 0x237e1e083c3080a 0x1a2a5c9c4e11129 0xde41b7824d046a) (w 0xe7417083a106ea 0x20443cc83330312 0x165220bc2cb082e 0x1824404868b8bb6))))) (q (q (q (q (w 0x2e561e383c10bfe 0x12d25cbc32310ad 0x2e1c4004b998186 0x2ade33b8ab69737) (w 0x1bc404180dd02a5 0x1e6456a82a30dd6 0x104400480031022 0xb5416b81468013)) (q (w 0x243e1830905e2 0x1de419983270fb2 0x93c44984fd0a52 0x4e41ce839f0646) (w 0x73c17b40098186 0x19dc4e640838612 0x55c193877881bb 0x1bb405880b50e0a))) (q (q (w 0x29c3ae809900f6 0x1e64209857108ee 0x93c14a80071022 0x5cc1388093073a) (w 0x60c1bb839f0272 0x1c1418a8a6e8127 0x1f0c15180990dda 0x5cc12782710126)) (q (w 0xf14209839d073e 0xf1c00388110f32 0x24e0c183770272 0x18b41ee83df15e1) (w 0xc7c3ec86d513a6 0x2d1c19a83bf0642 0x244448819018e 0x19e4409849f09ba)))) (q (q (q (w 0x20140c18377073a 0x14bc2a0881d0fda 0x20043f688050126 0x2e62004c88b170e) (w 0x50a04cc4df093e 0x121c2bc40a78322 0xcec44988188163 0xf0c262413990b2)) (q (w 0x17843e14153878a 0x2e6a138c40b02e7 0x170a04cc0090132 0x15643684315841e) (w 0xc7c375c62d0643 0x1bb60a18145003a 0x273600e8013077d 0x14743764b99890e))) (q (q (w 0x24aa376c8130a32 0x147440c87790676 0x1bb440e84fd0a36 0x1fb444580090132) (w 0x18403d82708013 0x120c3ae8197025a 0xc1c1e083c311be 0xc6c1aa81468133)) (q (w 0x202449687c284e3 0xbdc0d881d5039a 0xf1c1e083bf04e2 0x512138c3070186) (w 0x33417888690636 0x9c6061830704e2 0x13744028b911001 0x2072376c4fd09c2)))))) (q (q (q (q (q (w 0x15bc29785411112 0x237c4bd880091bf 0x4c40bb819b100a 0x33c3bc84fd0dda) (w 0x13745cd40cf818e 0x33c0c781310ddb 0x63c0a140cf818e 0x1474557880491bf)) (q (w 0x1d743e181430bc2 0x4dc030807500f2 0x237c5c3880109ba 0x30c1e080cf077e) (w 0x102a067c88b0012 0x24b61e083c30bc2 0x24b25cec67b09a9 0x24ba5cfc7c300c2))) (q (q (w 0x24b2497c3c70782 0x65c5d0c75d00da 0x31c3e18b9f025e 0x2e7e340865e818f) (w 0x12dc1ef80c7077d 0x2022063c49f0186 0x9c43ec80c7125e 0x33c18587c31116)) (q (w 0x98c0eb40098012 0x1bb40048b9a818f 0x33e1ae86b68013 0x30c5c388cb1001) (w 0xf0c52d40c38dda 0x155c2bd4271878e 0x2600480c29117 0x12ec22084651399)))) (q (q (q (w 0x66c27085810af6 0x12345cc40c39026 0x73c18282f69733 0x2e962d184b89747) (w 0x1ac25d3c5290d69 0xbfa5d4c68d06b6 0x185c5d44bab86da 0xf1433f865e9753)) (q (w 0xd041714bad878e 0x2ec62f48960975f 0x135218fc31f0291 0x4c25d9c4d308d6) (w 0x11ac2b04bb58336 0x1ec0964bb789aa 0x12d422484b69773 0x2b2e56584b49777))) (q (q (w 0x2da5dec113025d 0xfd44354bbf8586 0x17662ec82709783 0x2f0e32f82cb0fb1) (w 0x2e625e2c2a3073d 0x146425d4b999026 0x133c02d84d2978f 0x2f2e1fb84d09793)) (q (w 0xddc5e6c183073d 0x2f462328018979f 0x16025e9c05909a9 0x14bc2bb4bd5891a) (w 0xf8422586ae97af 0x182430783e097b3 0x2f7629c891297b7 0x2f7e039830b045d))))) (q (q (q (q (w 0x51a5f0c33305c5 0x24a0a3c69109f2 0x3bc46a44f98a82 0x2f9624f84dd17c7) (w 0xf1c1e282cb0cbd 0x4c427788de97cf 0x127c26e80f5112a 0x231c0a14be9860e)) (q (w 0x222402984f511be 0x19e424f84dd09aa 0x26920a1c111002a 0x2e5435886af0636) (w 0x1a0440c8be5118f 0x2fa43ec8be70cfe 0x50c40e8111002a 0x222429780928287))) (q (q (w 0x127c08884f9103a 0x240a187ed09ba 0x13dc27784b48127 0x13e618388d68287) (w 0x13f446fc1770add 0x24e0498b9a934b 0x231a5f4c4830eb9 0x51e0048015028e)) (q (w 0xf0c3768b4d0af5 0x112c5e848c7878a 0x2f4635785810af6 0x50c25a8b4f0cd6) (w 0x204c0c884e101de 0x20140a385230012 0x19ac35941438126 0x19843358bc8828f)))) (q (q (q (w 0x27564ea86b697d7 0x2f0a5f6c333141d 0x222440e8681112a 0xf1c1e284df0222) (w 0x2fbe50188189787 0x2fc627784f50af5 0x5043bc831b0271 0x20742778bf10322)) (q (w 0x2f0c40084e117de 0x13d427b8819002a 0x54c400413989de 0x283a0a0c0ff0222) (w 0x3d407787d91446 0x1f0a27ac12f01a6 0x13de0308073125a 0x29c27ac14109ea))) (q (q (w 0x206409c84e1002a 0x24c40280090286 0x3bc1a08778802b 0x1f64053c2cb05c6) (w 0x4bc09a80d3060e 0x4e60cd814109c2 0x4e25e1c2cb175d 0x14bc42f413989ee)) (q (w 0x5409c87ec89ef 0x24c40281431032 0xb0432840098012 0x182407a881a802b) (w 0x64418481cf0b4e 0x28bc3bc40938336 0x66c3f681910273 0x1f0c0cc8ba08287))))))) (q (q (q (q (q (q (w 0x645cc40938126 0x206c27888949037 0x16042bd848d090e 0x24e27080931026) (w 0x24e049866f1725 0x11dc3ae81990b01 0x13c64968b3b00da 0x17a440685d90f85)) (q (w 0x24e04985d98bc6 0x38416b84a701a1 0x4e43f6492d821e 0x1cf40a186069733) (w 0x70a0a1c4110dfa 0x11dc2c0814309e2 0x16642ca8b3b04aa 0xc04988090bb6))) (q (q (w 0xb6c27083c70782 0x66c51787ec8127 0x206428e81388287 0x2bf209cc0930a36) (w 0x66c3f641c38d22 0x644e641398272 0x8a414383ba89e3 0x182457446fd855a)) (q (w 0x121c409881a939b 0x13c2574c4431037 0x14bc26088011362 0x143c28c8ae90afe) (w 0xf1440983c30272 0x13c2049c09309c2 0xa0c32641399026 0x2e860888bca89e3)))) (q (q (q (w 0xf0c2054bcb8aaa 0xde41cd4bef8782 0x1544260880097e3 0x2f9c33f84fb0a5e) (w 0x128400483c50786 0x26cc28e85811036 0x138404987d90322 0x154c34984fa9037)) (q (w 0x119423386d09367 0x231c445880097e7 0x2f44061488b8336 0x12ec4fb84a10336) (w 0x1acc19182e301a6 0x222c40e86811032 0x30e33f82cb1026 0x2f9c0618a310fd9))) (q (q (w 0x1f6440d877909c2 0x2ba42bf40c38126 0x1a0440e85590286 0x143c28c88190272) (w 0x1de45f380c30a36 0x24c3ec84e11036 0xf1c1e28b9e8127 0x12cc33586ae8187)) (q (w 0xbfa0a1c441088a 0x66c2bf481b8716 0x231e1bc82fe9117 0xb82574c4a51791) (w 0x3fc17f4b9f866a 0x2fd634689c097a3 0x2fde2488089016d 0x2fe634683631381))))) (q (q (q (q (w 0x29825fdc3230739 0x6c42d64a618716 0x1f6406988b10bb2 0x127c26e89d3096e) (w 0x2ffe318864897fb 0x1fb44e089f90562 0xb2c5f38bad082e 0x24c40288130f3a)) (q (w 0x1fb220bc6090d36 0x134404c852f1712 0x1f6449684230282 0x2014004879d082e) (w 0x118c32341418126 0x12c42ec814108da 0x13f43048bfd07be 0x4e426e85290ef2))) (q (q (w 0x191a0a0c5250a2a 0x2e262368463172a 0x9c4406867b14c1 0x181c39e86e900de) (w 0x166459d82550906 0xc2ed859517de 0x10441e383c1000e 0x21ac40e8093100a)) (q (w 0x298634d8b8904e3 0x1bc5c4c1fd0bd5 0x9c45f7848307ea 0x181c39e86e91676) (w 0x17342ca859904aa 0x127c0a0880914c2 0xf04003800309ba 0x24c4028411078e)))) (q (q (q (w 0x149428a81390d36 0xb141d087ec8007 0x19343ae8323052a 0x11dc24185670d62) (w 0x207459d868d0c5a 0x165448c84c10bfe 0xf0c2e685d91012 0x20141e383c1078a)) (q (w 0x18b432340078126 0x2464202881d08ee 0xf0c2ed8b950283 0x24c40283c1078a) (w 0xf141e1814084e3 0x182404988050782 0x1f620a0c2711012 0x16242d381cf082e))) (q (q (w 0x17842ea87c3101a 0x9c440486090282 0x6241ce4007800e 0xc00388008283) (w 0x1de429285150272 0x43c1df40038a52 0x6fc4a140078222 0x166434289f10b6a)) (q (w 0xf0c2e780c30cbe 0x20443cc83c50826 0x30e16583c70782 0x19fc165852f1719) (w 0x30c40686770b1a 0x9c65f38681103a 0x5f43bc85271269 0x9c42b7856b08ee)))))) (q (q (q (q (q (w 0x20343e185e70c4e 0x204c2c680c3125e 0x207427e8093100a 0xc40c8be70d02) (w 0x4e4316864e8187 0x1d7428b8527058a 0x5f40c087ed0ef2 0x15bc2b584771206)) (q (w 0x4e627e8093100a 0x1c138c0f311f9 0x137424f867909a6 0x176409c852f1736) (w 0x20645f38681103a 0x30e06188090006 0xefc04c84f50fd9 0x24c40283df000e))) (q (q (w 0x2449684dd01ea 0x804181400993a6 0x2fbc3f687c306ee 0x3fc18383090b32) (w 0xd409781370bb6 0xf04004880907c2 0x127c5dd89d3078e 0x65c5cc409981ea)) (q (w 0x15cc5f48139831a 0x24c402809902ee 0x1f6404cc6ed1736 0xc40c84fd0186) (w 0x1cc03c83be8007 0x104620084ce8187 0x2eec296842509d6 0x105e5f9864c8827)))) (q (q (q (w 0x73c1188a110185 0x229c1df44f58612 0x30c4b082d5045a 0x28444e782f304b6) (w 0x20240e7808309ea 0x1e7418480f50bb6 0x30e0b985cd1026 0x1d7409c80091735)) (q (w 0xf0c1e084050906 0xe82004c093100a 0x2cec5f78569040a 0x1fb43e18093100a) (w 0xbd417983550612 0x142435082c90ef2 0x16540d880990d3a 0xf1c1e083c50b32))) (q (q (w 0x202407a8093100a 0x2640c80c30012 0x243ec80d3014d 0xb143f640999032) (w 0x1c01c8377016e 0x3fc17f81531002 0x120c3ae8139025e 0x2fbc202806108ee)) (q (w 0xc1e083c30976 0x1f6404988050596 0x1bb404c88190012 0x774569891c800f) (w 0x207433b86270b86 0x202433f86810b12 0x17542ed8be7101a 0x173440c80090fb2))))) (q (q (q (q (w 0xf043454007800e 0x1aba004c5ff078e 0x1c0018093975a 0x232a004c0090596) (w 0x29e07a809989ba 0x2e1c40080090fb2 0x29a004c8090006 0x30e5c388010006)) (q (w 0x30c3ec82cb0125 0x1c00486090006 0x1e25284d28007 0x1692004c17d15f5) (w 0x24e33785a9018e 0x12ca061c36d0735 0x146c44340c78a36 0x54e07a82f28273))) (q (q (w 0x285a0b9c41f0ac1 0x384179420582f6 0x155c36543c1839e 0x159e2ac8acc89eb) (w 0xe722b4c26103ad 0x121c58c45d9866a 0x21fc18046078836 0x134c1fd8b148d17)) (q (w 0xbba34ec67b09a2 0x22ba374c1cf05aa 0xab411746ed8552 0x19dc2e0473d83e2) (w 0x171433d83fe8ebb 0x139420c47798b86 0xe2445d47998876 0xfc0eb47ed8706)))) (q (q (q (w 0x20362d2825f1013 0x1b92408c3630eed 0xbfa372c4a301d2 0xc6412448a790fe) (w 0x22be35986af04ca 0x1a9401386e30f31 0x1e6617086a705c6 0x2cf2403c80705c5)) (q (w 0x23e2465c679094a 0x23f634088f98682 0x250e24181810ae1 0x712530c4df09a1) (w 0x1b8437c810d14ce 0x1aa2566c70d0e12 0x2b4e19f82e104aa 0x434180804d0989))) (q (q (w 0x1e45088728962b 0x1cfc3114b1980e6 0x2cf61f184c69677 0x6842cc83d11385) (w 0x16844e14b8d834e 0x3f421f4b9582a6 0x2e660bd839c887f 0xc8c5094b9b8676)) (q (w 0x3840788728975b 0x2fa62ff859697cf 0x2fbe24981990169 0xc1c0cd80f511ad) (w 0x2ff630788a291af 0x29a600c5e10f19 0x19cc1794c038a36 0x6400e8728980b))))))))) (q (q (q (q (q (q (q (q (w 0x74c4aa4c078026 0x302e08583009813 0x189c606c67712b5 0x30461bb8b7e981f) (w 0x2c1a609c3070f2a 0xd5c1da89c10582 0x2c1e60987b1033e 0xdb458383770f29)) (q (w 0x30565bf87bb0d1a 0x305e0d281a311fd 0x67c58381c30769 0x70e1ab8c130f62) (w 0x70c583c36d16fd 0x70e60a8c170f2a 0x1b42609c5d70f59 0xeea60ac61d0a5e))) (q (q (w 0x14e435f4c178336 0x1e43944c198d02 0x66c0988137021e 0x7c41134c1b89be) (w 0x4dc17b894d0762 0x132c3948079039a 0xc1c3d8819f021e 0xfec5f38c110f2a)) (q (w 0x65c5a487528997 0x134c098852f02ee 0xc1c5f38c1b0f4a 0x132c26e8c110f2a) (w 0x1d4a265c3fb0cf6 0x184036812d032e 0x68c1808a8501fe 0x30443ca8307034a)))) (q (q (q (w 0x132c3c68c010e53 0x1ca2265c3fb17ce 0x20a394c5e101ea 0x13ac29687a906aa) (w 0x13740538bbb171a 0x30443ca81c301ea 0x1d4e2b187290f1a 0x1d4c542c4dd099d)) (q (w 0x1eea3a9c67b0996 0x133c297855710be 0x70e0e187b709be 0x19ec0e187530f49) (w 0x2f9c58c41c38996 0x73c11881f30ea7 0x176c3d482c113ba 0x1ca43c681c30b9a))) (q (q (w 0x132c6088795060e 0x120c2b941c3893e 0x2c6607f84d88997 0x2d260d281a31815) (w 0x1ba20e1c1c30f42 0x1d4a5c6c3050692 0x30443ca830500e6 0x2e3437685e90462)) (q (w 0x1ec40cf8305039e 0x1e323a9cc110f2a 0x2532394c7530e52 0x1d4e5ad899d131e) (w 0x6842cc83d113a5 0x1ca43d485cf034e 0x18924c7c1c30f5a 0xfa43d0499d913e))))) (q (q (q (q (w 0x1ea42e785b9131e 0x68c0e187ad0e52 0x11b41ff41c3834e 0xc8c47247298b86) (w 0x6840d282e48f53 0x25f23d6c1c30f22 0x18bc4fc48e581a6 0x146c0a389f692fb)) (q (w 0x11942c0414789c2 0x2c1e58383b8931f 0xc2c5adc079026d 0x30063d88c0697cf) (w 0x18b42ad89f917fa 0x67c4ad8a510c5e 0x19e45a487a10f62 0x1e841b6838b0f76))) (q (q (w 0x1e440d1891d1692 0x149435741a38386 0x15742ad8c010c1e 0x30065a487a10d1a) (w 0x3004603c37f0f75 0x30060d1879516fe 0x1e541b68a51180d 0x1e846008b7f0346)) (q (w 0x123432841a39692 0x147c4ea4c018c1e 0x664249857e93ab 0x127c26d89f6980f) (w 0x68e0d187b69837 0x1e8428e84db0969 0xb841a0876f1692 0x1e440d181a50342)))) (q (q (q (w 0xb0458347a18386 0x1e923dbcc110f2a 0x1eb406987a110e2 0x694340865f092e) (w 0x292a0d3c1a3034e 0xa544fa878d1826 0xdb419183b90f6e 0x67c0d28b7f05c2)) (q (w 0x70c3c881a10f62 0x69c3dd8c110f2a 0x1dbc1a082e0833f 0x6840d2819f031e) (w 0x1e540d181c30f22 0xf1c2c3419f9822 0x68e2e789f08343 0x50a0d2c5cf13d1))) (q (q (w 0x179c39e41438886 0x70e18483c0834f 0x261a1e0c5150ebd 0x5fc14d43c78d1a) (w 0x161e21386068537 0x1722303c0f51455 0x70a2e2c5c50cc6 0x174c52341c385ae)) (q (w 0x1cf62518ae68b93 0x1d7e2eb85dd1075 0x247a3b7c1b91161 0x74577478d8b0a) (w 0x19ac52c84b88f23 0xd8c4698a990d6e 0x2d723cac52901f6 0x173c3c647a18bc2)))))) (q (q (q (q (q (w 0x2ec025890c8f1b 0xb94170826f0622 0xb2c48e8301040e 0xb823d2c19f03ca) (w 0xb2c3d28207049e 0x8c17247a583ca 0x1e9600182cb0f4a 0x174c10485c90be2)) (q (w 0x18922e4c58503ca 0x70417247ad8e82 0x1ede0f283008f63 0x1e561b188b50f29) (w 0x1e523ddc58b0ce9 0x112c35b47958a52 0x243623b840c91a7 0x9bc48fc94b0b6d))) (q (q (w 0x16841f0494b84e6 0x270c5dd8987807e 0x1cc1e649f181ea 0x6a43398033101e) (w 0x16d61f485b4901f 0x20fc55a4a2b8b0a 0x18441b086b6948f 0x444087874286c3)) (q (w 0x29662ee87d49497 0x2c3254cc3e90989 0x129426c4ab581fa 0xb4c1804ae78cf2) (w 0x9340e34aef820a 0x2c1e0788b54838f 0x2c3608780e10261 0x104a5a4c0f512a1)))) (q (q (q (w 0x2d5607a80a709ba 0x20c45aa89f31041 0x1bb411381dd03e2 0x4441a882f129a) (w 0xd5c16a866700f2 0x3d40e682f706aa 0x2d56183843f0ce6 0x2d76270819b026d)) (q (w 0x89c4a681f10825 0x2b2c1d8842b13de 0x4409b803d0266 0xd5c3338079001a) (w 0x3d40e682f706aa 0x104e183843f0ce6 0x12ac0208451011d 0x23e284893e8083))) (q (q (w 0x11463be882b105a 0x212a5bfc3e90809 0x2dfc3c18849011e 0x1b34326847708a2) (w 0x23e2e681f10516 0x1e1c3b485090995 0x186c047894d1332 0x12e41e883df07ba)) (q (w 0xec411382310082 0x440bb8197074e 0xd4c336866700f2 0x73417b835506ae) (w 0xc1c21f867301ea 0x61c2b9404189ba 0x89a047c5090906 0x17e44a686ed0516))))) (q (q (q (q (w 0x1044f7812c96ff 0x104c26e8bb116aa 0x3403c81cd139e 0x12e2020c30701ea) (w 0x10a41e484138a5a 0xb041134b55883a 0xb5c5aa80591763 0xd5c17981ad0ce6)) (q (w 0xf8425c4c1186aa 0x1a6420f84ed1827 0xd241ab85fd0ea6 0x150429d882c8d33) (w 0x14ec4148752983b 0x69c3c14c1f983a 0x1e1c3be894d10de 0x307c0048c2186aa))) (q (q (w 0x69c33e87ba9847 0xd5c42789990ea6 0x1eee0d48c228cfb 0x3fc26e86990cfa) (w 0x304417481a9023e 0x3d418380410246 0x212460f886e8cfb 0x2f7c2f387bb1056)) (q (w 0x128c1e680590582 0x3d460881a90cfa 0xd5c26e8041060e 0x19f6091811f01fe) (w 0x20a44238c1d10dd 0x172c1d286ed0d9a 0x2d5402c805b044e 0x19b40d6867316fe)))) (q (q (q (w 0x73c17989cf0cce 0x3fc091867d0386 0x1374020830701ea 0x19f61aa834906ae) (w 0x25344cc8afb0f0d 0x1b341138c1d03de 0x2dfc0bb83a70762 0x19cc5aa8073025a)) (q (w 0xbcc333866d035a 0xc1c07a81c3039e 0xd241ab84dd0082 0x193234cc67d06aa) (w 0x108421385f7092a 0xec411381ef129a 0x1cc0968b7f032e 0x6b433982d716aa))) (q (q (w 0x10418380f505e6 0x1eee1aa834906ae 0x203c09683a70d99 0x24ac33284a310a6) (w 0xf8429685090972 0x1084215884f0f0e 0xc1c07a85fd0bf2 0x2dfe1aa83570646)) (q (w 0x15bc284810b1841 0x42c43788489823 0x304660e83571822 0xa4c22880570b96) (w 0x7bc1aa83570d9a 0x16f423683fc983f 0x2f7c60f829100be 0x19ac33783cd03de))))))) (q (q (q (q (q (q (w 0x17a2dec3070cca 0xa46148863107fa 0x157c20f84eb1825 0x1b446088450983f) (w 0xa44149809f183e 0x69c0f7835506ae 0xd5c26e85bd16aa 0x2dfc376894d06aa)) (q (w 0x1eec0d483490082 0x4b41d381770d32 0x27e07a867d060e 0x51420f84ef1825) (w 0x27c228c4a30dca 0xd541a4804101ea 0x2d5204fc6990cfa 0x16f60d480f5101e))) (q (q (w 0x1daa209c3e10825 0x16f2407c7510a12 0x1eec04f807308a2 0xd241aa867d0d32) (w 0x10418380f506ae 0x17dc3588412813f 0x9ec0c784210856 0x19cc3368ba30082)) (q (w 0x27c07a830705e2 0x106c21284128cfb 0x2d5402f83fd0827 0x1a6660e856e87fb) (w 0x69c1fe88c509fa 0x47c0948861051a 0xed436f8177031e 0xb0433e824904f6)))) (q (q (q (w 0x19cc16b82d50392 0xbc458082f70cda 0xc1c07a809f1746 0x2cf204fc4dd0082) (w 0xa3441c805f0a9a 0x7bc3d3883510c2 0x15341c588f2834f 0x47c0d343fd8216)) (q (w 0x1cc08583b5077a 0x7243a686ed0492 0xbc417b82d705aa 0x20d4020830701ea) (w 0x27c26e88210f4e 0x128431c855e834f 0x19f633a86cd0d9e 0x19f2209c413183d))) (q (q (w 0x29fc209866b0cde 0x19f64a6835506ae 0x19dc20982910da1 0x26ac41c867d0cca) (w 0x1144174874d03de 0x208402080f50f76 0x20dc4a6835509ba 0x1e9c41a834906ae)) (q (w 0x47c0d383a7013e 0x7bc11342918252 0x70c0e7874d05d3 0x10418381290522) (w 0x69c1a486ed129a 0x4a604f87a7106a 0xeec43089ab1071 0x137441083070252))))) (q (q (q (q (w 0x1bb41ab883706a6 0x1e9c41a81a70692 0x70c39e409f813e 0x3d45b0874d0253) (w 0x4a604f8128834f 0x25341d383b1112d 0x23c2148c7a7106a 0xbc417b867313e2)) (q (w 0x69c41a82910827 0x4cc088805900aa 0x27c18380f500e6 0x69e02081290e9a) (w 0x4cc08888350825 0x27c18380f500e6 0xa4602081290e9a 0xa441ab89ab106d))) (q (q (w 0x44441081a71072 0xc1c07a80730266 0x104094874d013e 0x69e3398ae48253) (w 0x2f7c2de429185e2 0xd5c0208307045e 0x4da209c1cf06aa 0x104a228c3b1043a)) (q (w 0x27c22881cf0e7a 0x24f2209c0f5060e 0x922145c2490516 0x10ac03986ed05d2) (w 0x19cc16b8acb16aa 0xd5c1a48355035a 0x3d417b82f306a6 0xba604f8041060e)))) (q (q (q (w 0xa2a228c3cd16a9 0x11442518acb0856 0x6a402083570692 0x85410781c9039e) (w 0x84c099805911ea 0x27c18380f505d2 0x2e0c4e986d28517 0x4cc02c828b05e2)) (q (w 0x27c18380f50426 0x3d4148421385d2 0x73c04f8041060e 0x1b3c60e428b85d2) (w 0xa4633586650a5e 0x130c3be8afb1055 0x4444f884970522 0x5dc1ab83550252))) (q (q (w 0x4cc07f8137074e 0x84c14584130446 0x27c18380f505d2 0x4a439e84508253) (w 0x73c145835706aa 0x10404f82e90352 0x6043a8404181ea 0x17e44c9412982fa)) (q (w 0x1d52109c6770b96 0x1da400c8013003a 0xa2e4c7857a8447 0x31a148c5230d69) (w 0xce435342e989b6 0x3a4508873c8827 0x16402e84d081d3 0x13c02984d088a3)))))) (q (q (q (q (q (w 0x1a1c2a186be809f 0x19f643d86c08b7b 0x67c2a185491175 0x1eee33784b88dbf) (w 0x225e2b884330add 0x2682478c19f1321 0x67c405498f833e 0x7860cf81e09017)) (q (w 0x1b5a4c8c19f1431 0x67c00546d7833e 0x1b8e0cf86e28017 0x1b8236ec19f0db9) (w 0x67c38646e1833e 0x1c3e0cf870e8e1b 0x1b6a384c19f0e11 0x67c38246db833e))) (q (q (w 0x8d60cf82348e0b 0x2b6a4c9c19f1441 0x67c45d49a1833e 0x27c60cf8ad49177) (w 0x29ea153c19f054d 0x67c3f64a11833e 0x201e0cf88068fdb 0x2b323ccc19f0f31)) (q (w 0x11e445d419f833e 0x1b8438181ec9433 0x288627585608e07 0x1d0253dc6e10e19) (w 0xe723a0c6230dba 0x2b361bf8a7f8306 0x2b5641181b90f8d 0x89a56dc07b044d)))) (q (q (q (w 0x120c3b54b5583ba 0x98c12c864a96ff 0x71437086fa9747 0x4c00c874c8df7) (w 0x1062608c835003a 0xdbc4f84c138dc6 0x101260fc39d0742 0x2bea610c47907ca)) (q (w 0x7944f94c238312 0x309e1b68884984b 0xb92469c44911a5 0x25f44ad4c298372) (w 0x1a0c30088ba92fb 0x66c26f85809857 0x251e0d58946985b 0x30be088804f025d))) (q (q (w 0x143638387330a19 0x1cce34e840109a1 0xb8417180270df5 0x1a0417187ea8df7) (w 0x1302618c6a70cae 0x171a619c54907ca 0x30d633d81f307f6 0x2bfa61bc2730c45)) (q (w 0x2bfe0098a690cf2 0x1f424dac1dd1369 0x7742e54c398582 0x30f62f08c389877) (w 0x30fe2fb85fd0d61 0xffa620c3410f0d 0x31045074c4380a6 0x3fc09880d301de))))) (q (q (q (q (w 0xea41b682cb05fe 0xe9461f884f0756 0x3116036820c9883 0x170a623c0d31161) (w 0x312e41f8c498bc6 0x291c626c1b90419 0x138424a86470bc6 0x1f44162822300da)) (q (w 0xa546208c3d0582 0x10ac21384210bf2 0x3d417b4c418bee 0x1f44036820d0362) (w 0xa5416282c10446 0xea421584270842 0x30f41d28c410fce 0x313e2f285a69883))) (q (q (w 0xbc45c186731385 0xc52628c0f516c2 0xc562fd85f9043e 0x314e2e1805d0b81) (w 0x12dc555831516be 0xbc4333867305ae 0x17ec2fc823d05ee 0x17ec2fc8c5296bf)) (q (w 0x73461287d098ab 0x108421581d5148e 0x315e07882f7084e 0xe4a51dc6671475) (w 0x315c56b84c90d96 0x3c409681371476 0x90c2fc85fd137e 0x10ac2138421048e)))) (q (q (q (w 0x26fe07a82f08993 0xbf251dc5a7107d 0x27c3e88c5783ca 0x3d417882c909c2) (w 0x310442383a506da 0x32438e409f8752 0x3d45b0813105e2 0xeac1d2809f0992)) (q (w 0x27e62088470752 0x315a264c1e50415 0x31661b68c578596 0x30e262dcc3f109d) (w 0x1f9c620884718b2 0x30409b409f813e 0x4346094c41826a 0x175c61c4c5d820a))) (q (q (w 0x317e2a08c109873 0x1b0442e8547131d 0x318e0d8899a98c3 0x1f4414a806d0991) (w 0x10ac21382c50446 0x1c7261ccc390842 0x319662081350222 0x3192633c30702a5)) (q (w 0xc0a634c13701e6 0x3fc0f28c6b8716 0x31be0798b5c98db 0x90c4278999187d) (w 0x30e61608c3898e3 0x1a8a639c6770d99 0x1c3c5684c758d02 0x315662a81f695a3)))))))) (q (q (q (q (q (q (q (w 0x178c523806d1899 0x10ac21384210b9a 0x6c40dc8a3a989b 0xa5461e806d041a) (w 0x1f4416282230bee 0x109c21585fb0582 0x20242d24a3b8842 0x31542e14c3d8b4e)) (q (w 0xb14626822298ab 0x10ac2138421052a 0x28ec3e88c39108e 0x313608284c29477) (w 0x214a51dc2c11475 0x17f41fe8c7798e6 0x3c438e4c798bf2 0x31e44144c7b81c2))) (q (q (w 0x31e661c8847013e 0xc8c4cc892b18ed 0x13740538b5f09fa 0x28ec3f3830701ea) (w 0x27c12185f90bfa 0x27e61c884718f2 0x269a51dc05903ed 0x5ec48349a780b2)) (q (w 0x43c0718132920f 0x30e6249864696bf 0x214c33d83fd1051 0x17dc2fc8c3898ef) (w 0x90c11e82c71873 0x24244294c79813e 0x31e463ec835052a 0xf2a63cc09f0ff6)))) (q (q (q (w 0x63409780eb01be 0x31e433b8c5498ff 0x315612185fb0bf2 0x31e6191833518b5) (w 0x2fc442980c318e5 0x1fec14a85f90bfa 0xe4463940c3813e 0x90c12385f90bfa)) (q (w 0x14742be4391813e 0x320448488349903 0x21741cf852f02ee 0x1e1c1c8885306f2) (w 0xc8c61f884f0676 0xa5462a86450186 0x179c061c09f0ff6 0x62c16187688723))) (q (q (w 0x17dc2fe86ae98ab 0x27c63e87fa9903 0x255e4ab82fc98fb 0x1f9c17b80ed0f0d) (w 0x247419181891907 0x77410b839b073e 0x1b5418a85c306da 0x20d41c88c7d0cee)) (q (w 0xa542fd85f90bfa 0xc56061809f0ff6 0x1e1c07b80e50e39 0xe6c191833b05ee) (w 0x242c36a884f06da 0xa542fc85fd0cee 0x85c0f9809f0ff6 0xc0a072c0c3041e))))) (q (q (q (q (w 0xde44ab839f02d6 0xa540ee80e510a6 0x31da072c09f0ff6 0x17e407285c30cee) (w 0xa443c340e58bf6 0xc8c19a8333109e 0xa542fb85fd0736 0x1b5207bc09f0ff6)) (q (w 0xdb41bc88530cee 0x1f9a10bc5f90bfa 0x85c18a80e501ee 0x30c2f3809f0ff6) (w 0x3de24f82e881cb 0x85e28d849f0079 0x19dc42983791199 0xfec41483910b86))) (q (q (w 0x1fec2fd85f900ba 0xf8c072852f013e 0x155c5e7883485d3 0x27c3fd80e5052a) (w 0x214c1bc8956862b 0x27c3fd8315119b 0x170c0ee80e50a5e 0xe4433d85f90bf6)) (q (w 0xba621382e907fe 0xc562fc83910b89 0x77410c875d1199 0x1fec2fd85f9062a) (w 0x39429780c3013e 0x26f425c40c385d2 0x8661ba88ba81cb 0xc0a174cc55073d)))) (q (q (q (w 0x95c2cb4315897e 0x5fc3b4439184a6 0xa541bb839f0586 0x1c7225fc09f0ff6) (w 0x13d2466c073161a 0x13d62fc85fd0cf2 0x23fa4dec52f1225 0x2f3262ac1e51502)) (q (w 0x27c3fd829506da 0x268e1f489a2979b 0x30e441a8295179d 0x90c11e84bf058e) (w 0x26ea25fc09f0ff6 0x268a4ddc3f1021a 0x19e4297882903ca 0x17e42fe86cd0da2))) (q (q (w 0x17340618847179a 0x54c3f34bcd897e 0x131c17d839b18f2 0x14bc41483e91346) (w 0x1b3436886670cf2 0x211c14a85f90bfa 0x30e604f87fb0186 0xa5461c836d05d1)) (q (w 0x87c2e6809f0ff6 0x12fc5e687d1044a 0x2f3619d878685d3 0x2d82258c4b10d69) (w 0x17a425f4c3989c2 0x31f6085886e98ef 0x2a060f28a8105f9 0x1fec1bb80c3108e)))))) (q (q (q (q (q (w 0x13d441483e9013e 0x31dc3e880c3108e 0xba441a84bf0b9a 0x321606185ea98ef) (w 0xc8c63c833b1905 0x17dc09c884f0736 0x27c3fd8377052a 0x12fc642821f044a)) (q (w 0x87e63b82e9106a 0x255a112c52f12ad 0x1f4429782e983ca 0x191416184df0afe) (w 0x5dc0bf88350ed2 0x12fc14a839f1212 0x214c1bc80c3108e 0x191604f87fb043e))) (q (q (w 0xde462a831512ad 0x12fc2e687d103ca 0x27c3fd80c3108e 0x1914414821f10a6) (w 0x31de0bf83a0862b 0x1da404f87fb052a 0x244a641c3150586 0x213c1948ab90dbe)) (q (w 0x320c19183910d62 0x20fc2c28a2b0c42 0x17dc2f685fd0bd2 0x20a406188471026) (w 0x12fc2e683150c8a 0x87c429809f0ff6 0x30e02e8bd2813f 0x1a9210fc70f0e8d)))) (q (q (q (w 0x17e432443158d02 0xb9a25fc09f0bee 0x1c463246458362 0x65c5868b070e3a) (w 0x2c1e1aa87868d63 0x7942dd8a370601 0x2c3629c856a946f 0x214a5e9c0ef0261)) (q (w 0x1c409a4c658a82 0x26e61e889b89907 0x75a642c1b905c1 0xb341704c878076) (w 0x322e07f84c29913 0x323629e861f0d7d 0x16e2647c6db0e71 0xa7410641e183c2))) (q (q (w 0x1cb42424c91836a 0x79c1f881a2890b 0x17f41b1829083cf 0x78c36e42918bee) (w 0xcb4352472d8e12 0x146c6404c938d0a 0x325619186b69903 0x3fc17f82c90ce9)) (q (w 0x17ec2fe849f12e2 0x7b438286fe992f 0xdf41b9870c9933 0x1da40c2839c9937) (w 0x193461f84930646 0x1e1c04f85f70bf2 0x213c3fd837f0522 0x280c3fd429198e2))))) (q (q (q (q (w 0x19ec64b4c3f8522 0xf8c1bc8c55108e 0x1fec489852f09a2 0xa4461f882909be) (w 0x4d44db88cc992f 0x137c64b87d10612 0x1d02466cc3f1052 0xb4c4098c6d03c6)) (q (w 0x3fc181827905fe 0x43c38e802106f2 0xc245ad47418222 0x31ec38e87410fa2) (w 0x11844668111021e 0x1fec1bc86c11226 0x20a426f82910d02 0x2f345094741987e))) (q (q (w 0x1fec3a081770322 0x13c38e42918522 0xeea3a0c135136e 0xa440cd83070726) (w 0x1ae404f82470486 0x20d4640884e8523 0x2d6e01a84ba919b 0x118427281510a19)) (q (w 0x244c50786c1073a 0x1a94495843b06f2 0x1fec4668681066a 0xa443f388130bda) (w 0x26ac4274151906a 0x3fc40d48cd9902 0x1a9c27e857a979b 0x315a61fc4df0336)))) (q (q (q (w 0x1a744238c6d8716 0xb2c5e687b501d6 0x1ccc01a85aa992f 0x1ed40d881b9107e) (w 0x32762fd85f7084e 0x794423867b12e1 0x4bc0308c9d0412 0x2f3426f8c97185e)) (q (w 0x30be14887e70596 0xc2c09880df0e81 0xd043c38c2f0fa2 0x137c27b8bcd187e) (w 0x1a0416588cd1052 0x5440cd8c81109e 0x54641a82910fce 0xa8c3b484930b7d))) (q (q (w 0x184028820b03f2 0x77404f85f70486 0x318c41f41f98fa2 0xfa44f982090816) (w 0x310c2e5884703ca 0x17ec2fb84270bf2 0x822148c061097a 0x14740f2836914a6)) (q (w 0x199c33b84b5108e 0x1840fc82910cca 0x320407a8247047a 0x1e1a0fcc7d10ff6) (w 0x4ba148c191145e 0x213c14880f503f2 0xffa0fcc7fb1902 0x109c2fc85cb00b6))))))) (q (q (q (q (q (q (w 0x7944ac45bf8bf6 0x12f42df88470e83 0xc0419d89668b7f 0x13f428e81e50f0e) (w 0x199433b84b5108e 0x7e407f8a3b0b7e 0x213c07a82430fa2 0x214c27087fb1902)) (q (w 0x1c720fcc83502a2 0x2d8409b807901d2 0x3d414881f90612 0x20d42708c81109e) (w 0x2e5432441f98ff6 0x27c2fb85f91692 0x27bc065830701d2 0x2d8409881130da6))) (q (q (w 0x66c18384e101ea 0x32e25e883503f2 0x32c3f387db0ff5 0xa460f28c0a83f3) (w 0x17f46138c73108e 0xeea2dfc2cb0bf2 0x16fc3e8830b184e 0x32c3f381f90336)) (q (w 0x5444298835013e 0x32c27a88288197 0x32e41a815110a6 0x32c0a8c5cd097d) (w 0xa5c44b8a188197 0x60c5b488e9053a 0x214a0fcc37f1212 0x194c2db44bf87fa)))) (q (q (q (w 0x16fe22d88ba89eb 0x77417d8b3d0425 0x17ec12387b5047a 0x42c43f88168427) (w 0x32c3fd82478a76 0x79410988468f6b 0x42c345887f05fe 0x84e25f80cb0a76)) (q (w 0x1ed410980410fa1 0x84e06585630fce 0x24723dac10d0db9 0x1b4241ac39b03fe) (w 0x10ac21385f90abe 0x12f461380cb0ac6 0x26ea109c213097e 0x9f42db44bf83d6))) (q (q (w 0x60c06548cd84ea 0x3cc0994909873a 0x18426e812e9377 0xddc4844a5381a6) (w 0x137409849098ff6 0x61c58383b2967b 0xc1c065809f02ee 0x2c1c5b88570960f)) (q (w 0x32c04f85f70bf2 0x1da426e86b0960f 0xc1c1098829160e 0xf8c0308aec8d63) (w 0x137426a812f0b56 0x5dc2fd85f7093e 0x2bb6109882901a6 0xe241538a530991))))) (q (q (q (q (w 0x19ec42988470706 0x1f442f68aed0cf2 0x294e109882902ee 0x120c036899b081d) (w 0x32c2fd85f714a6 0x17e4326499b8fa2 0x15c423b809f0bee 0x266e1ca80cb1336)) (q (w 0x1b5442384cd0b95 0xc0442981e50cf2 0x17f407f8a3b179a 0x1f442fd82430bf2) (w 0x6cc4cd883e8487 0x90c17081b10372 0x1ac43f382cb141e 0x84c414890906da))) (q (q (w 0x158c02042438fa2 0x242412180cb0d63 0x1ec4a1876890a7 0x32c0bb812d1337) (w 0x65c5dc4a3b81a6 0x28ec2b884830ed2 0x1da6069830b0196 0x1c740ee8079044d)) (q (w 0x3fc088810f0602 0xb840d88769013e 0x84c41482cb141e 0x1f9c48482430616) (w 0x269459e424390a6 0x20a406580f5014e 0x24243b4c3070426 0x20fc301870c90a7)))) (q (q (q (w 0x844f286e10d4a 0xb4c0ef81e318e2 0x31ec38e82c905a2 0x43c17f887b0606) (w 0x17b442980ff0222 0x90c10988291026 0x1043e88909060e 0x17b648480cb0ac6)) (q (w 0x211c0dc867b1895 0x247462b82e103ba 0x20a42fd85f90596 0x1f9c3e882430426) (w 0x266c11348138bda 0x247417081dd0362 0x90c065809f0596 0x204c18585ed0fce))) (q (q (w 0x13f448142439212 0x32c1098829014e 0x11f445d45ed8fce 0x211e2f481da9027) (w 0x1fec2f68c790485 0x274a3b4c7690bdb 0x31ec38e82f7007e 0xc1c3b48111021e)) (q (w 0x90c19182131052 0x1e9410447698bda 0x16aa3d2c1b90b0a 0x20fc1a0884f0962) (w 0x3bc3b781d70f0e 0x17f411e80d301e6 0x1f9c19185fb0bee 0x2dc42b5423d8fa2)))))) (q (q (q (q (q (w 0x17e411e84b509fa 0x90c065809f0bee 0x20a426e849f0ed2 0x63c5e9409f8426) (w 0x1e1c1a08c5a847b 0x20a426e823d0963 0x1f9c12183230426 0x17b404f830b0ed2)) (q (w 0x31a40c784b08bef 0x43c38e807909ba 0x27c18585f70222 0xc8c2f687690fce) (w 0x27e10988290486 0x3192121c18b1789 0x32c24f84dd1112 0x27c29782131052))) (q (q (w 0x1c742978afe8963 0x10842138111021e 0x32c04f85410856 0x54410988290962) (w 0x32e22f8b16813f 0x20420a8c6030d49 0x134104421386ae 0x109e34286a48843)) (q (w 0x1e2a215c3790d81 0x22d45a883630d1a 0x8240e3820a8963 0x17d45a087f8838f) (w 0x8d438d45ed8bde 0xd1e1278235868e 0x17de19881bf05cd 0x28f20a8c33902a1)))) (q (q (q (w 0x17e618380ed06aa 0x1fa43f588990fc1 0x17e60c785f88bf7 0x8322fec0231565) (w 0x197a38dc023004e 0x1c2238ec5f50be6 0xcc417342998532 0x1a241c247698366)) (q (w 0x1e1e31585ca870b 0x6e416581b310e5 0x1a2418886c28fa3 0x189c2c4875c8fcf) (w 0x1c8c0d047fb8bc6 0xa6614f82988343 0x1a8a408c32d1911 0x2a543fe48298cae))) (q (q (w 0x20fe04f87d70f2e 0xbda427c30705ed 0x282a429c3071332 0x182445a83230c8a) (w 0x131402384208c8b 0xdc2b444218212 0x21ce08484c48ad3 0xb9a484c0610415)) (q (w 0x13124ccc1b3067a 0x189c624499b820a 0x16ea4d2c6770b12 0x6141d04a3b83ca) (w 0x21ce1f58872947b 0x1692529c6690b49 0x4145264a958bc6 0x1ffc0cd84f8949b))))) (q (q (q (q (w 0x2a5227cc7bd1072 0x27c4304a958b12 0x92604f824890c3 0x1dea477c09f11dd) (w 0x27c49e477b813e 0xd7e04f835e927b 0xd2a4a6c09f1299 0x27c49a434b813e)) (q (w 0x27e604f89f8926b 0x2632487c09f121d 0x27c009498d813e 0xae604f82b88027) (w 0x7200cc09f0031 0x27c43b401d813e 0x2ace04f8af290ef 0x2bc256ec09f15b9))) (q (q (w 0x27c58f4aed813e 0x265e04f899695e3 0x1d4a579c09f15f9 0x27c5674753813e) (w 0x27d604f89f4959f 0x1bb2457c09f115d 0x27c3c846ed813e 0x251e04f89468f23)) (q (w 0x1eba04fc09f12f9 0x6ac3d587bd134a 0x2bf64d2883092fb 0x1a145374aff905e) (w 0x63c0cd877e94df 0x2c7e009874e960f 0x1d7259ec3750e19 0x1b6c1a24b718c4e)))) (q (q (q (w 0x2e5632d8816868b 0x1d2a5dcc01d0e6d 0x2f4e009801d0032 0x2c7a605c35310c1) (w 0x2182617c01d0032 0x30fe1db83bd056a 0x1bf60e786fd1299 0xbc43bd82d50dd9)) (q (w 0x1dee1ab8b0105ee 0xd5c5808acf1185 0x4c00e872e9187 0x218437683ba9893) (w 0x312e61f835b069a 0x316e33382d5143d 0x22f436a4c6385e2 0x1aa245ec66d05aa))) (q (q (w 0x195c1704c65866a 0x4c00c8bb898d3 0xc94198870c9773 0x31e619d877298e3) (w 0x1662634cc690d4d 0x124c5df4c7b8b0a 0xc8c42c4bbf8332 0x322630e86d09903)) (q (w 0xe7264bc07b026d 0xdc445d4c9d8652 0x37c075874c993f 0xab415b82489943) (w 0x1bd637a81c49947 0x157a652c46d0d95 0x2906520895b08e2 0x4c00e8019003d)))))))))) (q (q (w 0x32a634184e8994f 0x32ae19881bf05c1 0x32b60c881990ea1 0x7b2624c0191891) (w 0x17fc2cd4caf84ea 0x7bc03982269963 0x89c423822e9967 0x32d613e8622908f)) (w 0xe6a65bc25505c1 0x61bc6c1186e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,9076798003793396162710),(4,68725987065885),(5,1769950938648330244),(9,119860593524869),(10,1062977069368484009),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,515044718053547161499015979150),(30,120960776290437),(32,123158255804585),(37,468430992672219143),(39,999917878961578119),(64,563005483926134801),(65,1031427680908943508),(71,68725986533393),(73,70126147096801536703266948),(76,14765711508),(79,77078356160925530878091426),(83,14765711541),(88,8302034753247350743200),(89,122607224676495),(97,9076770979996205637767),(99,1139534415280095428),(101,572025878461669447),(103,1139540462862344349),(110,140204511650014),(114,66498668377905488854794276),(116,972878686729871507),(123,139103322169540),(148,85771571437601),(156,140204713017569),(160,436884902144081949),(161,139102718140621),(163,139103321948308),(168,563017030409134125),(169,101167217918116),(170,102265387180181),(185,1144037465621381325),(207,144296340689158281091032394228289358675972),(208,262474119626695511910847709250),(209,56631627399206),(210,60480052568102),(211,1026939474309972100),(225,125906229469331),(226,10773348923201055662084),(227,722988418703555085364703068164),(235,810742502202318980),(236,1026915284316102788),(237,1026919682631049348),(240,144297005627753958997277645950011090026500),(243,463926292795170823),(246,10847144907794660253702),(251,95668787273862),(252,2576128492272010149849650237489193),(253,126455515504774),(258,69823350874141),(265,1139514621720789020),(267,1139534415280136325),(268,2150158270771006118245676999983148),(271,1652879341253935148),(273,981897982155816976),(274,122604069830694),(282,307041168638452088749129302044),(286,972883634733424790),(289,436884902143926289),(291,6510272577),(292,102266259734690),(302,130857454665901),(312,125908578615429),(315,3355828239),(317,869298094323605664),(325,1013430876934627488),(328,56630687711273),(332,14610298719827592028177),(333,4362461201),(339,32038895664264827462058000),(348,77076142290422957662797969),(350,7674624745369370738828),(372,572013783833624617),(394,69827377856572),(398,621503028255454755554388623508),(399,119859586490514),(400,1148548761964372158),(407,68725651234845),(418,262462633392378466706752110620),(419,307041168638452088749330645020),(421,869298643609600157),(431,851279847053607069),(432,139102986346669),(435,9298023808193998979227),(450,8523595835),(456,468429893160902701),(479,80273342496835),(480,16980336856),(483,77078282130749907755303060),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(492,1459221259950268420),(496,125358017388676),(505,12027736550504854511622),(510,1040471),(511,117661570228358),(512,126457663250566),(520,609136020754362200886062203014),(521,563017029805154349),(523,9408911464059450671280),(524,15053020595190753755202),(526,923326993851793540),(528,3837314625581896466439),(529,932334193106534532),(531,68726724984891),(532,986377388634980484),(533,69827176546369),(534,119860593524899),(543,828761849185247365),(552,999917878961823879),(578,262472305868950137102397882384),(590,1787978535861379090),(600,9335083946570127753244),(607,57181517570055),(612,468430989316923400),(613,53332488224785),(616,999917878962077846),(619,1067452076055625780),(632,1071986467646464175),(634,554003234286264358),(635,14966317181),(636,76776124413263154497978432),(646,262472305979671133941301526556),(649,8302021240249377882269),(661,139101979771037),(691,1148557009711014095),(692,98967322140813),(707,9408974512256620175567),(709,15436906723),(711,4501496501875354517541),(730,495453140528414807),(734,69826371084375),(735,2251609936497483573855380341899308),(738,1071984270166769830),(740,463926290513469476),(748,562985691710398496),(758,105561505751093),(763,454899300049461268),(764,8412706195644597207197),(765,8117378109642684268596),(766,468396903785209861),(770,1639370194458083372),(771,8117540269468389785732),(781,1135037413527748780),(785,1648378493358686254),(786,1648386740299874350),(802,9335083946571133788180),(830,69826370846742),(837,51682885287958),(843,9076816018191502762162),(844,1144031959606591520),(846,69823657410009289765077124),(856,106115020169313),(872,140203706269886),(873,963869838073323654),(875,1751936540138848260),(876,1148555905367113890),(877,1751958533056086060),(878,1787965337157812228),(879,2576128491667288936085707345477676),(880,1823994134176776196),(881,1842008532686258180),(882,99516138307731),(884,8449455565305607004329),(885,140202833731774),(886,869296994543542434),(888,3318037),(889,3318043),(890,14315123785353289572356),(891,3219749),(892,3252517),(893,2028404386586195586886435954900998),(894,4706086062922824736949234568544416),(896,3252519),(897,252559716987521837668862312452),(898,1769972931565568044),(899,14352044320389790793794),(900,1783483730447679532),(901,14499618272979467206722),(902,1819512527466643500),(903,1842030525603495980),(904,3984965149810598518789),(908,120960776290325),(909,468400752277233669),(910,7181320242),(912,3252551),(913,14942340130748496445506),(914,1824007332880343058),(915,14610298737421724516418),(916,609136625549358436973200851078),(917,80273342496875),(918,2150098843603384418182525842767876),(919,756685010740740136),(920,1026900988382969956),(921,549710667369995814319500083332),(922,864771401797632064),(923,1134987379439861884),(926,125358822563987),(928,56630687834153),(929,1143994578694602878),(932,963850593599782998),(933,1035908187637710950),(934,1008886589873487968),(935,810728206269186100),(937,9408708773487171616928),(938,657604719426961424),(942,9408911461862038323398),(943,126459138875433),(948,292763115857453076),(951,55528894308372),(956,71939646596776409689276550),(957,77078355922229802220986516),(963,9076838540037124907174),(966,463926291520200745),(968,981897982156251301),(970,16980025501),(972,170161456337575601869779096912309474443270),(973,3984965149811403989012),(975,9408979012007151026324),(976,15436415081),(978,32040371606481295229919270),(980,139102985756733),(982,1783494729120989230),(984,454892702778163205),(986,14647106643978392584196),(987,56628204609558),(989,124809335308436),(994,1134992872366907445),(1000,21103644531929143125007023640412209156),(1005,5839003701),(1011,69825297096763),(1014,314468809833471633322033012780),(1015,3984965149812410720297),(1021,140203236565190),(1025,3837377668281373466665),(1027,2150098844208105591415719610859524),(1028,887308094182588581),(1029,2150098844208105591415721020260358),(1030,584377824689863841435209760933),(1031,9297861653862831333392),(1032,68723436593188),(1033,17614238560735380151424580822902341649),(1034,5838979122),(1035,5839003698),(1037,8523235350),(1039,1071984270032773325),(1044,68726725247027),(1050,2398355985748044619813),(1055,475422778704764485921533329460),(1059,455616342612931225477283119236),(1063,869298094323564692),(1065,7121258459652959666300),(1067,4362567712),(1068,4362567709),(1069,56631157776466),(1070,69827377741886),(1071,8523849822),(1072,1148524020670759074),(1073,69825297276990),(1074,108313439240333),(1075,869298094323679380),(1076,106115020243101),(1077,9408812373322977894598),(1078,468430990793293846),(1079,56631157776406),(1080,8523849825),(1081,5839142919),(1082,140203706269907),(1083,1148541615004549255),(1084,66498963579883003948712076),(1085,8254898198),(1086,69825297104918),(1087,51682885394454),(1088,1139540462862532756),(1089,4161183766),(1090,5838979125),(1091,140204713017564),(1092,9408839395470833500310),(1093,1013431976446263489),(1094,139104798736604),(1095,101716972797992),(1096,495453140528439366),(1097,140204712886460),(1098,120960776290485),(1099,53332622811168),(1100,140204712960220),(1101,8117432152838212714560),(1102,8117324066447155822632),(1103,13540387581146570522690),(1104,119308286689320),(1105,140204713017532),(1106,69827176415297),(1107,51682885484566),(1108,105565935485101),(1109,9999646748),(1110,1112492474403037332),(1111,9335178522162974015650),(1112,3557064724),(1113,92368976379944),(1114,139103590645948),(1115,101709120962600),(1116,139647976980532),(1117,262470492037476332793191841836),(1118,631423777164660392066855305378),(1119,846777897163399315),(1120,103366442524819),(1121,9408978994412817653929),(1122,1139548159443738805),(1123,69823350849558),(1124,810736454149341236),(1125,1148538315999994054),(1126,468430992672546863),(1127,1139548160584810669),(1128,8523538485),(1129,139101979844796),(1130,1139529467074683028),(1131,1139534413736353954),(1132,139102986543292),(1133,810736450055700532),(1134,963858837386477632),(1135,88517196365916),(1136,88521222914112),(1137,1044936279962443912),(1138,120960775135253),(1139,8302007697010540576904),(1140,69825498669118),(1141,9335065933273479381197),(1142,139650796069031),(1143,8302007725051375820960),(1144,262466865186185465618499870747),(1145,572008835561537558),(1146,972883634532098184),(1147,1139516820946288797),(1148,563017030140600349),(1149,121508719468666),(1150,572025878662783005),(1151,69823350849574),(1152,7969822190145429897349),(1153,53332622934081),(1154,274854729019115366590001463342),(1155,69823350833181),(1156,617050326775963686),(1157,1148557009711120606),(1158,114905944997896),(1159,1139514621721690274),(1160,115461875015701),(1161,69827377741889),(1162,4026966052),(1163,103912238432364),(1164,572010484829143110),(1165,828761849185075261),(1166,4161183782),(1167,495453140528119846),(1168,109413085282471),(1169,137997232881726),(1170,3837377660034230853670),(1171,69823350874150),(1172,9335160511064878760114),(1173,69827377725500),(1174,118209647952019),(1175,55529833930793),(1176,122609909424262),(1177,8781695134059420057773),(1178,9298230997419579539660),(1179,122602056810528),(1180,1071984268556165296),(1181,8781695128552868380704),(1182,9298230997419579277484),(1183,69825498677280),(1184,8191327264457340993574),(1185,6510329873),(1186,563017029805252677),(1187,1040433780048076967),(1188,130300517498972),(1189,468430989384081446),(1190,869298644079460514),(1191,1139538264443338916),(1192,68915560935102388437680260),(1193,69825297129494),(1194,9335097462319832473764),(1195,69825297104934),(1196,5839003686),(1197,1148557009711120574),(1198,3557081110),(1199,118761349423125),(1200,1044961022799282309),(1201,47833453846550),(1202,9076770979996205047831),(1203,68725651243059),(1204,120960373522453),(1205,9371909852130196578344),(1206,936835043887792261),(1207,4362510374),(1208,1108009218291196054),(1209,292766963879641105),(1210,7084252354570109820981),(1211,67626274054214),(1212,623979815286658158755778363540),(1213,53332488675360),(1214,89618654216292),(1215,1144038015242321948),(1216,118761685811348),(1217,88515048620092),(1218,69827176357953),(1219,128106796458149),(1220,130857454641328),(1221,4058752127208035762198),(1222,58337681387915715420618897),(1223,314470321470415540720478142508),(1224,17282012711237326575327518455906025508),(1225,14647138180723541983236),(1226,74357239914028594649227462),(1227,631407757753825344061393076372),(1228,238715522013962260),(1229,47834259308563),(1230,311994441502525245713119985710),(1231,8412562077158187901096),(1232,21103644601263457654040081686669410348),(1233,468430992404308006),(1234,140203236565158),(1235,972878685790273671),(1236,7969822201691711471749),(1237,8523849815),(1238,1013428677374115935),(1239,1013431976446255264),(1240,1013428677844263072),(1241,9408852908469007302810),(1242,9076870067985173766183),(1243,972878685320429701),(1244,118757188673605),(1245,972878684649226373),(1246,122604070346817),(1247,103366442524850),(1248,139105000005820),(1249,118761350267061),(1250,628931877564583127918799339680),(1251,9408911461310067622054),(1252,1022420481855627428),(1253,108308875313160),(1254,139103590383803),(1255,1022418282630906004),(1256,8781690634858913120422),(1257,14430011573),(1258,9335065929974206136480),(1259,9408911461862038323366),(1260,8302021240249378193558),(1261,8707800057628622971040),(1262,1040457422433992870),(1263,468418346275381265),(1264,869295893890195517),(1265,9298023808193663434908),(1266,8449437547608159715461),(1267,130855843790957),(1268,495453140528439334),(1269,9408852906269715611798),(1270,1139536614974324900),(1271,14362534021),(1272,14905446628855839596585),(1273,56631627538470),(1274,1148544911525945506),(1275,1139534415280095380),(1276,1139516821281816738),(1277,1135011022027219100),(1278,9076870068535266418886),(1279,972892978166177925),(1280,69827377872958),(1281,69827377684545),(1282,9408947485158747242658),(1283,9298194926832661831741),(1284,1148553159808868374),(1285,9335115476717939490980),(1286,125355601207437),(1287,4026966036),(1288,37480722140567033904218156),(1289,69823350931488),(1290,92368977051688),(1291,571992890360987677),(1292,2150175605558518084890695901233196),(1293,1035926876180766772),(1294,1148547662855143593),(1295,9408979023552426016954),(1296,1144037465621504206),(1297,810733703222796349),(1298,1013431976714764495),(1299,1148541614803321039),(1300,950367834143244420),(1301,495453140528439383),(1302,125356406022196),(1303,8389140509),(1304,4362510365),(1305,9408708773486836179104),(1306,120960373129285),(1307,4990007617582793140820196918181929),(1308,7047444454062500708488),(1309,495453140528185385),(1310,292766964349378577),(1311,4612172464368527310884),(1312,77078356160942575187574974),(1313,76472970796818191319736488),(1314,7121289990348714803263),(1315,1026940575633997924),(1316,53332488708128),(1317,1144032512986611838),(1318,5838979091),(1319,572010485097168925),(1320,1148557008100319422),(1321,1130533264413204676),(1322,139102986404027),(1323,887303695062114436),(1324,1144006672785416293),(1325,468430992672604201),(1326,69826371133502),(1327,8523726945),(1328,1013431976379072662),(1329,981897982156210240),(1330,8523227183),(1331,27490542338055),(1332,1144034165945630846),(1333,16912310332),(1334,8389484636),(1335,68726054076475),(1336,68725651284027),(1337,9408965508355497582782),(1338,69827176046639),(1339,69825296998447),(1340,37480722203628425615786028),(1341,262463237744553761983627837444),(1342,58830852235300),(1343,53330676531260),(1344,468430990793490473),(1345,27491079413798),(1346,1108007568553951430),(1347,563000535318634528),(1348,3837386693622905561120),(1349,486445941273698340),(1350,468430992672809039),(1351,12818202662),(1352,1148545463832150192),(1353,486445941273698372),(1354,129757876101316),(1355,468429892825489444),(1356,56630687973398),(1357,8523702366),(1358,69825297104955),(1359,69825297129531),(1360,140203236507838),(1361,468430992873545735),(1362,120960709066900),(1363,572025876515348512),(1364,468427692862652424),(1365,108312969494662),(1366,68723839295520),(1367,468427692124020744),(1368,76473671809121789301661864),(1369,8412697201091672653972),(1370,896315842521899142),(1371,1148555359436914878),(1372,563007134804754509),(1373,4362469408),(1374,69827377766462),(1375,53332622827552),(1376,990910128676315293),(1377,972895727079120967),(1378,119687567288493310613225538),(1379,972895723387936791),(1380,1144020420103487504),(1381,76170591758970140002320532),(1382,69825498456124),(1383,9408978994413287415970),(1384,33551602663459632861003820),(1385,563000534513369133),(1386,8412679160296561352741),(1387,981902380337037398),(1388,9408947493957323702462),(1389,6789194545579406164113),(1390,9408947485158948569250),(1391,468429891281420293),(1392,56631627472937),(1393,113261375807631),(1394,1026939476390346884),(1395,9408839397120100843670),(1396,9076798003793396162695),(1397,1144052852139499615),(1398,1026940575633998021),(1399,5838782483),(1400,6789217068525882196125),(1401,106115355779234),(1402,122408425186410819356295234),(1403,121502545199136),(1404,77078245480477032680317118),(1405,563003286043754525),(1406,9408870925062982385760),(1407,9408848375174713344096),(1408,103366442524835),(1409,1130504673687797908),(1410,1837537924649435182),(1411,106113677393948),(1412,74357461274957479163379847),(1413,99515802632220),(1414,572010485164728400),(1415,5132058759699407531524040141357188),(1416,74357498236005667501834374),(1417,972892981387763859),(1418,47834259144711),(1419,69827377872990),(1420,9076798001593970114583),(1421,66498484090639526938181777),(1422,17114833101),(1423,65894058146388948185825332),(1424,8154348193072454975652),(1425,631424986976139917557063172270),(1426,468427692862636064),(1427,4362485782),(1428,9076798002144061571143),(1429,130307430326404),(1430,6510207008),(1431,3837386691975785865248),(1432,1026906485336866881),(1433,56629211316271),(1434,56628204453895),(1435,468430992672694351),(1436,1765480330611507246),(1437,1765472083670319150),(1438,14905446628856175214636),(1439,68725651431484),(1440,563017030878896181),(1441,131407076188294),(1442,131407277514886),(1443,119859250946199),(1444,8412544059460740776068),(1445,122604070322238),(1446,122601385640006),(1447,1139534415279980692),(1448,139105000005852),(1449,139102986404013),(1450,6789194545579271716903),(1451,74357424381469331744276614),(1452,6198763614035793461288),(1453,990910675210543237),(1454,1013416031379685512),(1455,972895729361248392),(1456,972878685320413319),(1457,120960977502356),(1458,53332488675408),(1459,1044961022799421613),(1460,53332153073729),(1461,1062977070912282788),(1462,1108004270018969750),(1463,815243901531111464),(1464,1148545463832297670),(1465,140204712665245),(1466,2515276312909971404141324428410946),(1467,120960776290373),(1468,869299194305118383),(1469,123709823836308),(1470,139104060448956),(1471,1134986279256858705),(1472,1013431976714764481),(1473,7268863942938726662278),(1474,66498668558093459783843974),(1475,712771),(1476,128108541542441),(1477,140202632265903),(1478,1031430430090764457),(1479,53332622934045),(1480,53332488675357),(1481,123709823795381),(1482,6644490305),(1483,12684107808),(1484,35738289143837),(1485,68723839320093),(1486,8523368657784919343254),(1487,562985691106394148),(1488,999917878962151559),(1489,1071984268623061157),(1490,8744788136213368578196),(1491,1139548160517439645),(1492,1148557008569901229),(1493,12818202646),(1494,103912372183072),(1495,562979093835128852),(1496,7121271967703197057160),(1497,9076770979996205965462),(1498,8302007716804031594644),(1499,5152341173534926822957440892027030),(1500,1135026966690889852),(1501,118761350340756),(1502,65289890186310837160968326),(1503,1013402834622840968),(1504,9408879927867479834831),(1505,68723033743380),(1506,292768063391268881),(1507,1013428677173084308),(1508,9076798002144061571207),(1509,1013428677844263047),(1510,10134478898),(1511,6510092336),(1512,10133946418),(1513,1035947774888738918),(1514,1013430876934611104),(1515,1013430876934635615),(1516,9335178526562966872196),(1517,139104127328388),(1518,572025878663061569),(1519,8560158541697680457863),(1520,292763116192899092),(1521,139102718148765),(1522,16980304029),(1523,7969862727490079981701),(1524,1067410293070250020),(1525,1130525566757953671),(1526,35737684910100),(1527,1013406682913554568),(1528,69823350931504),(1529,140201759989950),(1530,140204712960188),(1531,7563957791726800871560),(1532,1148557008569802909),(1533,103908211408928),(1534,140204712763580),(1535,1062977069301235887),(1536,1139538264174731440),(1537,139103322169525),(1538,950360688592978068),(1539,123709958062225),(1540,9335097462319832539309),(1541,9408708777335999340706),(1542,1148557009174192318),(1543,140204712976574),(1544,1008926177124515936),(1545,262470492037476332790507159556),(1546,140200484135007),(1547,1013416031782633648),(1548,572025879535558743),(1549,139103322169492),(1550,139652338819167),(1551,14905446628855973748768),(1552,468427693399597124),(1553,563003286044024861),(1554,56631627538473),(1555,12818505781),(1556,454892702778335252),(1557,20771682440423528494610438377968091180),(1558,1013430876867526849),(1559,981897982156111924),(1560,9371756706103030153236),(1561,69824827506767),(1562,8560329705974398263431),(1563,906210496653136089734894305340),(1564,1013411081966747783),(1565,9076870067985174806567),(1566,71335183677961894102401192),(1567,77076142290422958132576416),(1568,972878685320405128),(1569,117661570228361),(1570,468400752277356561),(1571,9999654948),(1572,981897982156013608),(1573,77078355922229801415622816),(1574,51682885648403),(1575,8707903660214080315556),(1576,972880885954551968),(1577,9076870068535266394247),(1578,4685941425713019625513),(1579,56629010014249),(1580,105010273099817),(1581,9408979010356273127603),(1582,262470492369526738817313333252),(1583,8265123243004034801759),(1584,2576175541549621358745259415650348),(1585,631425892784853728715792097428),(1586,563009333223759925),(1587,106115020243108),(1588,563000534983155748),(1589,8523137046),(1590,69825901010985),(1591,1013416031379587205),(1592,14905446628856040955950),(1593,1148555359906750654),(1594,69827377856604),(1595,35738154827793),(1596,6198808639032118452264),(1597,468430992873914404),(1598,6912983127),(1599,534850247008262334054359171206),(1600,12684107805),(1601,7969822190144960209031),(1602,454896551270432809),(1603,810742502202318997),(1604,140202632265839),(1605,83019436843090),(1606,572024229798355023),(1607,1643872141999194156),(1608,3837377666631099293704),(1609,68726724976693),(1610,139104060407869),(1611,7969822195093433647249),(1612,262474118076930293647676858374),(1613,14905541226988472623148),(1614,562985691710447648),(1615,2150158270771006118245676999884844),(1616,1008892638194090080),(1617,102266461036706),(1618,9408965512753544028359),(1619,981897982155915292),(1620,4612109407376003186714),(1621,454899300049502253),(1622,123705862881296),(1623,10847144917140509089798),(1624,1067410293070004260),(1625,6789194548878142374023),(1626,1648378493358686271),(1627,490925348289396781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732225,get4 s2732225 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732225 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294a53aca750735 0x294e5a885e90c12 0x1012380c7010e4d 0x1ca42e344338866) (w 0x9f412b83448e53 0x32ee0e589549973 0x132a65ec62b0b85 0x124c2c0418b8316)) (q (w 0x3306318864c997f 0x330e30485e90b4d 0x1ba44e489550491 0x8b41188281121e) (w 0x1e40398736845b 0x3b41af82f68dd3 0xd441ab8a1e81db 0xd46179866705ee))) (q (q (w 0xd7e360861d0b85 0x8b60e788e30459 0xbdc16a81c90491 0x9e4360495585e2) (w 0x242c14788ae9393 0x1e403983ce998b 0x70c2f4822d1986 0x19dc485422d839e)) (q (w 0x16246614cc78c66 0x144428f8c2e9993 0x29d61be8a749997 0x304a666c61d0b89) (w 0x198c2d44ccf87d6 0x240e29d890299a3 0x291210cc36f0431 0x323c3024a458646)))) (q (q (q (w 0x30fe1a58c3e991f 0x334e0c7834b0779 0xeea61fc18f187d 0x30fe61f838f0552) (w 0x33560d481ab0451 0x304a61fc18f187d 0x29ea1f7c3f107de 0xf8c66643f183d6)) (q (w 0x304e23b840494f7 0x922463c2cb118d 0xdbc59e4ccd8c22 0x8d61298234967b) (w 0x1f42661c1a91985 0x120c4ef47d1836e 0x335e5d4886093bf 0x30ba66cc9430eb5))) (q (q (w 0x1ea43cd4cdb89d6 0x184443047a985ce 0x337e60788a319bb 0x189c6078cdd0c91) (w 0x1642e34ce193ea 0x1f242ee882e80b3 0x17744a787aa8b8f 0x17340d481af0f1e)) (q (w 0x238c376822e99c7 0x238e52c88428ddb 0x332231ac6351819 0x218431a4a59839e) (w 0x230a31ac9f906b6 0x273457948c3860a 0x33263078650981b 0x29a2672c5d50fed))))) (q (q (q (q (w 0x29a2673c6270c52 0x174c5454ce98c1e 0x30f412c85a69517 0x29ee0ee8a7a99d7) (w 0x196c16782cd03c1 0x33be33f898499db 0x7825b5c5e316d5 0x11f42b841e187d2)) (q (w 0x31c63708c7088fb 0x30f2678c7231935 0xb82679c6af0cd2 0x162461e4cf58fa2) (w 0x33e618c836499ef 0x295a67dc1b305c1 0x156c5734a578072 0x85e26d821695cf))) (q (q (w 0x2efa5afc4dd16bd 0xc143bd4bbf80f6 0x330e0d78cc28ef7 0x1322508c2511421) (w 0xc2c61f44c98bae 0x8b6184822c987f 0x22f24aacb0112a9 0xf0c1f748bd8cce)) (q (w 0x252e0f4894a87df 0x172237ec3050df9 0xc2463145c98372 0x2e140068b2a9603) (w 0x1ad433984b90b46 0xbdc29482f10cda 0x28aa5c2c36301f6 0x6b445e45d18ba2)))) (q (q (q (w 0x1dee3bd8b00917b 0x1acc35b86911999 0x22bc141864e9457 0x21dc00e8b1e915f) (w 0x1b1243bc5590aa6 0x243c4aa4b0186f2 0x1f2c2e787cc92ab 0x176c3e5475f8ebe)) (q (w 0x175c4254b1f8bc2 0x29ec3624c638faa 0x29ee29c891912ae 0x2daa666c5e10fa9) (w 0x212a406c589101a 0x1f8a67ec8430b9e 0x1f8a67fc7e10b9e 0x29541244d018baa))) (q (q (w 0x189c4eb4a55921e 0x275e0d581af0f7a 0xf3a681c5db0f55 0x341600c801d0026) (w 0x2b32683c6690d65 0x6e43d44d098666 0xb9c0e088068f53 0x203445a45f78bee)) (q (w 0x3122403c5e30c12 0x2352685c5150a4a 0x33a073c0e70946 0x18d444940cf8a52) (w 0x343e315864e9a1b 0x221a688c03b0975 0x922467c68d119e 0x16246274d138506)))))) (q (q (q (q (q (w 0x16240e88960989f 0x345e22584b29a2b 0x346619383370e19 0x150c24c868709d1) (w 0xcac19e870c9a37 0x347e22083e09a3b 0x2bca690c2cd05c5 0x18d466f4d23869a)) (q (w 0x14e44318a7a8c6b 0xc0402684c694f7 0x19fc1af404d821a 0xf221afc6610cd2) (w 0xf6c2168019003a 0xf3425c4cdf87be 0x640098aed003a 0xf444014aed885a))) (q (q (w 0x10341e98cce9a4b 0xf1426043d3881e 0x6cc0cf4ccf8786 0x2462693c1b9033f) (w 0x24ea1e1c3c3078a 0xb2c69343c58646 0x107c2af493b8006 0x1494617441f8836)) (q (w 0xc6c1b24d278a2a 0x34ae24c84c29a53 0xc36b86ef01b1 0x1b7408489928daf) (w 0x313624d8c4c8213 0x2472696c65d05c1 0x22ea697c38903be 0x3cc3a64d318a0e)))) (q (q (q (w 0x5ec1cf4d3381c6 0x66c1fe87fe9a6b 0x153408589529a6f 0x299e0868a669a73) (w 0x1aca69dc2050ee5 0x5dc509832319de 0xf341e480c69a7b 0x64009801d085a)) (q (w 0x160414583c1091a 0x34da69fc4e10a36 0x28d269bcd3f0fb6 0x28d63d4880301a6) (w 0xb9a6a0c1b90b2d 0x1b82472c80311ca 0x20e26a1c0d501ae 0x236a69bcd3711a2))) (q (q (w 0x1fac3ef8d3f1a72 0xf840634d379a6e 0x34766a18d1c9a8b 0x27e26a1c2cb1909) (w 0x351e1dd83bd050e 0x27e435683b11981 0x7660ec82f49a93 0x1a2a3d8c0d70f61)) (q (w 0xe1c64c4d4b83ca 0x353e16587b69a9b 0x1b442398cb30145 0xb8431782930362) (w 0xdb41da832313f2 0xb2c345888503ba 0x312c0cb82c10216 0x33741da40a38616))))) (q (q (q (q (w 0x2fcc24a42939146 0x31f266ec64f1967 0x30a441d4d518a76 0x21141918d1d1382) (w 0xb8406b819e9077 0xe0441d8c85141e 0x22145338c4d03be 0x14ec05187cd0d16)) (q (w 0x1a346a888450216 0x1dca0cfc0030596 0x14ec08580a31a96 0x28e5b9819f0f06) (w 0x14ec085886f0f5d 0x35443fb40a38146 0x105c2af419f8146 0x105e36885150d5a))) (q (q (w 0x221c259803d1655 0x18bc33284171132 0xa4c1d389f9013e 0x20ee160830b1896) (w 0x6ac0d789310b95 0x176c3fa4931802e 0xb0418583b49897 0x20362f1880c9aa7)) (q (w 0x14041e94d558c12 0x10342b683d707ca 0x177c036848313be 0x352e0858d4a87a7) (w 0x130c17184970e31 0x1964260471990fe 0x1db4245864c9aaf 0x356e08584c69ab3)))) (q (q (q (w 0x18d4313893101b9 0x31f231ac6770d1a 0x3926aec4bd183a 0x1f8a072c4970cb2) (w 0x12f431a83571aa2 0x8fc42987929abf 0xc1c45648538352 0x218463e8a410fc6)) (q (w 0x12f431a869b10a6 0x762429c8a30c22 0x76645186111186 0x1e4a429c56310a5) (w 0x7660d6801103b2 0x1454256853b10a5 0x1652256cd5f1126 0x33fc2c285ff07a2))) (q (q (w 0x22642fd88870966 0x18bc04f84170cca 0x1f8c579824910c2 0xd5c1ad834d0f26) (w 0x1efa2fdc6350d36 0x12f42b18d4b1076 0x214e1838ab09077 0x2184520883b1186)) (q (w 0x224c28a868d1382 0x158c2fd88a30c22 0x352c5b74611897a 0x5c3c981d91186) (w 0x158c2fd89c10c22 0x29020ecc68d097a 0x1ebc4618acf10a6 0x270431a81d90fc6))))))) (q (q (q (q (q (q (w 0x17ec44985150d1a 0x12b429d84bd0ac6 0x2954330878683b3 0xd5c46283611a0e) (w 0x1db40cb83b8895b 0xbfc1b683d31592 0x2074428887f189a 0x1fac3ca878b06ae)) (q (w 0x3024315824887a7 0x178c60689cd0c92 0xf4c42186090b12 0x31f442586b10faa) (w 0x5f41ab87bd0216 0xf4e3f587950f16 0x1fdc607836d114d 0x17ee085853b1aa2))) (q (q (w 0xe4a308cb210b55 0x27a358c2370476 0x19d204fc35b10c2 0x6b40d7842d0942) (w 0x20ee11b88a88f0f 0x2d44529868f19bd 0x3044316841690a7 0x4e428a83a3075a)) (q (w 0x182458e88991146 0x2df41d78d3e8747 0x182425e83a31072 0x2fcc6a489da8747) (w 0x1e9c608824919ae 0x228c09c8515069a 0x182458e8ba91132 0xebe0cd8d3e875b)))) (q (q (q (w 0x12e420bc3d10fdd 0x1adc3f7c66b0bfe 0x2fa435748a98d66 0x28d4642866b0cb6) (w 0x1aca461c1b90a36 0x230c1918b7d0fde 0x1ea628d87a901a6 0x1ea43d547ef8bba)) (q (w 0x23443ef48c399c6 0x12e40698644918b 0x16ac64384b88c8b 0x27e45798cc093b7) (w 0x13841e0434d869a 0x29062a980dc946b 0x1fbe52387ef1891 0x19dc36885eb115d))) (q (q (w 0x146c2b385590c5a 0x1ea43ea4567890e 0x159c457c84311c6 0x1aac3078a350fde) (w 0x146c44388ae8acf 0x1fbe0c88d3e8d57 0x1aac2b388c30f1d 0x1aae0cc8d3e8acf)) (q (w 0xf44205806d0eda 0x1f5442583e90c8a 0x201c3d088990fd6 0x22be28d8b510cd6) (w 0x12e41e88b950b29 0x42c453459581ea 0x3741b6852f1187 0x1a346128831181e))))) (q (q (q (q (w 0x219a51ac7c9105e 0x2704336886781ea 0x13843cf4a4786ae 0x294e3c787d501ea) (w 0x146c3cf8a270f0d 0x1ffc4b9876c8f0f 0x19ac22583230f0e 0x22040bb81990cca)) (q (w 0x34fc5c98b4f028e 0x294c28d80f509c2 0x6ec1eb85988f0f 0x19ac5c949738bbe) (w 0x31f2529c51b16a2 0x218441886d10a5e 0x1e9c25e86350c5e 0x27e45154ab1846e))) (q (q (w 0x2b261fe88389457 0x176c4174ab19562 0x2e5624c885a9643 0xb043d382931591) (w 0x1e9c55889f90616 0x2ac63ed87de8527 0x14bc43a4ba98fe6 0x221c2ff8595114e)) (q (w 0x233c3d38a550c5e 0x2ea408583771642 0xe622cac7f3105e 0x6c432d82d11322) (w 0x1dec1a888170646 0x9ac453852f0a8a 0xddc085830912aa 0x2c845d480f502f6)))) (q (q (q (w 0x14543bf8c1108aa 0x1e9c40285950a52 0x20e458e87f3105e 0x14542928c1086a3) (w 0x9222cac8530733 0x1a4465d8ca317fe 0x1dee2f486090cd2 0x25561608bff13f1)) (q (w 0x2df24c8c38f0641 0x2c8628d889319d2 0xf04440860f15d9 0x2ea60698a0e95db) (w 0xf04590832315da 0x26ca590c51b09c2 0x30bc1b284a10636 0x64458e8893119e))) (q (q (w 0x2c8428d87eb1a7e 0x233e246857686cb 0x146c27080f515d9 0xccc085871895db) (w 0x1e2c3ff87eb0a5e 0x34fc0c88a270aee 0x1c66243851b09c2 0x2d3c339843f07c1)) (q (w 0x13845c980f50612 0x106c38c843f8a36 0x146c01e8d448e33 0x2fa61fe87189643) (w 0x1dee5a8877b10a5 0x16025ffcc151315 0x31a604c4e10336 0x2f8c69440c7879a)))))) (q (q (q (q (q (w 0x224c25089b31726 0x26424d9c4e10a36 0x2e4c67c46398c72 0x6442338bf310ea) (w 0x1564270828b0aee 0x7d41fc85ca9323 0xa5448441f58c6e 0x183c3358b2087f3)) (q (w 0xf3231bcb7d0d66 0x15646634909885a 0x205c32e8a98990f 0xd8452a4ca38216) (w 0x1e960f287a49977 0x1f22663c3830e19 0x12f431a8395033e 0xe540cf883099c7))) (q (q (w 0x1eb2674c4bd0c6a 0x27cc42d8279151a 0x2f401486dd0ba2 0xc8c64282e70cba) (w 0x1e342cb85ff1146 0x24bc2c281b903ce 0x67c41740bd8d72 0xe546718ce9017a)) (q (w 0x2f625e86350f42 0x1ae405e81d91469 0x28d41238a350bf6 0x79e1fe87d4817b) (w 0x347407285290f15 0x221408583870986 0x34c53e8b8707fa 0x17740dc876f190a)))) (q (q (q (w 0x12f460e804d03ce 0xd1c38d40e58596 0x39469b41e78dae 0x210a072c0bd05b6) (w 0x2f4072834787fa 0x1e2c29488a881cb 0x321406983230666 0xb2c3ea88e30ede)) (q (w 0x14e454d81f88f1b 0xf4a0fcc539153e 0x1ffc1e9c4bd183a 0x39405e83fd0f5b) (w 0x22a405e8ac89153 0x238e68c8c1e9153 0x24be23f85070ae5 0xdd451ac297073d))) (q (q (w 0x1f640fc87ea94fb 0x196448c4b878f7e 0x9342cd85970806 0x22ec68c83a11422) (w 0x1c8c1b08a5504d6 0x15c42b7847909fa 0x2a7c0c48a4f125e 0x1f3c3ea896b0ee6)) (q (w 0x12f434d87c30f1e 0x9ac47144038bb6 0x1404391836114aa 0x15c42b7847909fa) (w 0x24bc3de88510006 0x12f43c58c1d0312 0xc0fc87950806 0x22a45c387950806))))) (q (q (q (q (w 0x3242072c0bd01ca 0x1cfc005870500d6 0x255c61982790c46 0x313408688630d8a) (w 0x2a7c612895306f2 0x171c3e48833100a 0x22a407288390a9a 0x2f605e8347017a)) (q (w 0x1eb416d81d90bf5 0x42c47940e585b6 0xdf451a41f98716 0x1f5467181d8868f) (w 0xfa460944038f82 0x337c2e6854d869a 0x276c67987cd07a2 0x1a3c1ad83571aaa))) (q (q (w 0x2d4445a86690cd6 0x2e3a2cdc78f0c12 0x14e42cd85c789fa 0x1f0406787730806) (w 0x337a067c0bd0c12 0x212c63183d10a9a 0xd6c1ab8d5513b6 0x1ef4334866b0d1e)) (q (w 0x226c44c8b51116a 0x100e304858d0d36 0x100c2a6c4fd12f5 0x228c6aa819e8b37) (w 0x5f43c546238c12 0x100c29486230f5b 0x7643f544038b36 0x39607284030fae)))) (q (q (q (w 0x299c626838319e9 0x2a6c1e184038596 0x19fc36188b50646 0x166e072853916a2) (w 0xf443268a1b1825 0x35543c989db15e6 0x22d4304835706b6 0x2d44348866b0cd2)) (q (w 0x19342458cde8c47 0x1d6c07a82b30972 0x120c3ad4691830e 0x15c423b864d0566) (w 0x1f5c65d82130d22 0x18742cd86230f2e 0x19ac33f868f0d7e 0x14e43048b51116a))) (q (q (w 0x2a743e8421381ca 0x313420182e114ce 0x14e41918a9b0596 0x61c3aa43c38786) (w 0x6c00880170ee2 0x187432682c5181a 0xf0c4e0867f0d7e 0x61e29485390c12)) (q (w 0x61c1e1c17d0eed 0xd3461741878a52 0x1e4a201c3570f26 0x193460681a90c22) (w 0x19b433f86bf0c3a 0x182420189c10cd2 0x61c1e185250a2a 0x14a42b7856b08ee)))))))) (q (q (q (q (q (q (q (w 0x39429c821309fa 0x33e05e80cf0bc2 0x12f444e896b1149 0x80469640e58cfe) (w 0x102c60e89a310b6 0x2b3425e884b07d2 0x19141e887a101ca 0x163434d82db1aaa)) (q (w 0xc8c5a8866b1132 0xbb425c40e5916a 0xa8c6ac41879416 0x337c31883a1052a) (w 0x32ec2588189030e 0x1a6c44e87eb0f7a 0x19ac44c86090b1a 0x22d41918b510d1e))) (q (q (w 0x84e6778b50830f 0x240a072c0e5030e 0x2f406780e509fa 0x20e41d183ac819f) (w 0x33c05e8a47118a 0x61e62c883081cb 0x228c2948c810efd 0x1fcc05e86091132)) (q (w 0x2f2176c0cf01ca 0x20e407287f30426 0x2eb2109c0cf05da 0x14a43bf87f302f6) (w 0xbb441c80e50426 0x33bc4e04213819e 0x1fcc17688390426 0x2f605e80cf01ca)))) (q (q (q (w 0x1b5a017c09d005d 0x3d425c409d989a 0x264c0818108819f 0x40e2b180bc81cb) (w 0x4b2084c30718a1 0xa741d0421380e2 0x32d435f42ed866e 0xe540cf884a8747)) (q (w 0x193c3158a2a833f 0x15c42b7847709fa 0x28e0518d5c875b 0x67a0ecc1d907a5) (w 0x5f41d640a38146 0x179c31a89d70f16 0x23dc25e81d90146 0x7e4081830b0582))) (q (q (w 0x91c2fd87fe8147 0x1d52051c1f90146 0x5c0d481ab15b6 0x40e160801b0022) (w 0x67e25983d116e9 0x21120ecc1050f69 0x2ce20fcc5f10ba2 0x27cc1d6c70b04f2)) (q (w 0x1c120fcc1f90ba2 0x126c4cd43d386de 0xfa425f86d70807 0x1b9c201800a8963) (w 0x1014206802500de 0x2e00183e9097e 0x28a037c6690b95 0xf3c2d240a38a76))))) (q (q (q (q (w 0x7466f80130032 0x19241e0814308ce 0x5630482c1002a 0x50e65d82ad1a1d) (w 0x1fd2201c5d51095 0xebc46d87c10f52 0xff427c459b9a7e 0x138457680f5144e)) (q (w 0x2f42cd851b0146 0x17ee3af84f98146 0x1f2441787a50fbd 0x210a308c8331062) (w 0x34f42b388930f1a 0x1f82311cd3f0a36 0x188c3df87e3184a 0x18463af80a30c22))) (q (q (w 0x18c40a381770789 0x2bb407a8d3f090e 0x146c65d8611017a 0xf162fd8611017a) (w 0x1e3c3d58c250f5d 0x284c3c343c5878a 0x3d40a38323072a 0x17ac1e2414782ee)) (q (w 0xf141fe88ae878b 0x1abc3358b93017a 0x2f428d83c50c12 0x1f542b38892878b) (w 0x64428d87bf1a76 0x1ea43b245679a7e 0xc8c31b45fb8eb2 0x159c2fd82a30742)))) (q (q (q (w 0x6640bb84e10a36 0x5b443745679a7e 0x17ee1d0839b02d2 0x1fca308c0f30125) (w 0xf14149c0a30526 0x2fa41fe83648c47 0x10fc20d8aec86cb 0xf141b2c3af06ca)) (q (w 0xd42311c623087f 0x18ae05183951a72 0x2cd2318c3331731 0x2cf438486e103b2) (w 0x18ac1e2463586de 0x2bb221fc43f0c46 0x255444d46238e32 0x1a6c28d88b510a6))) (q (q (w 0x330c30485e90b1a 0x16544aa88a28c57 0x17a431587f31072 0x16563ed8cc30c12) (w 0x18ae661851b0ef5 0x16cc368852f1ab5 0x337c5a746458c3a 0x224c27089911366)) (q (w 0x1a4609c86170a36 0x6466f842d018d 0x26444d980e301e6 0x146c44984e10d22) (w 0x31e09c86170c2a 0x10fc1e280a30b29 0x262c17d85ba8273 0x4e61fe81388b2b)))))) (q (q (q (q (q (w 0x10fc09c822d0fbd 0xf1431580a3078a 0xa4c05e4139887e 0x170c02e83fe845b) (w 0x1ae469b43c58b82 0x2f41ca8350887f 0x28c21f80a3045a 0x2164164891a86a3)) (q (w 0x10fe07a8309102e 0x8b61a880bd045a 0xd4411687950efd 0x28c2cd422d8146) (w 0xd461168567045a 0x8b21bec37d0735 0xd461a8836586ca 0x8b41a881471a7d))) (q (q (w 0x5dc2bc414789f2 0x9141208cba89f3 0xc1462186ec8483 0x50c31184ad090e) (w 0x251c2f384bd13ae 0xd8409c81470482 0xff4116851b06a2 0x51e19189828287)) (q (w 0x50e0a18365163d 0x1ad2116c0bb0dad 0xbdc3368673174a 0x9061ab830710ce) (w 0xa4c52c80a31561 0x2f609c8143017a 0x146c0a188070271 0x20fc2d186b48527)))) (q (q (q (w 0x1cd453181f5121e 0x12843cb83db07be 0x199433586730946 0x3d45c98241169e) (w 0x146c2c4869b09c2 0x50c05e829305b6 0x31c69b41398272 0xe5452981430146)) (q (w 0x18ac0a180bd0272 0x22ea051c143017a 0x350441e40bd86e6 0x3f607e89e4818f) (w 0x127c09cc4db099d 0x7d631489fc8287 0x1b5a120c1df0e59 0xc36e87270a06))) (q (q (w 0xd4609d83168527 0xd8625d86110965 0xd9659b84591aad 0x17021b9c1e913d1) (w 0x1fc2256c5c31242 0xc6c0aa45678146 0x1a3c25089f709f6 0x15ec34786b30a22)) (q (w 0x2d4459541558a22 0x6b40d786748b37 0x185642b87fe8c23 0x1e8a30bc35b16a5) (w 0x11b432646238146 0x169c1308c3c8d23 0x1f1c2ee88228dcf 0x133c33785ca8ddb))))) (q (q (q (q (w 0x19e448547198cf6 0x118c00c84008e5b 0x1dc62468c2e8ecb 0x5523bdc48d1859) (w 0xfd43ae47878aa2 0x1744d2475d8c66 0x1464259405d8ff6 0x33ea3d4ccdf0f1b)) (q (w 0x2d2c26947b5867e 0x201e330866b0cfe 0xda241ec6731775 0x10620adc15b0636) (w 0x3ec5bd483f89fe 0xf2c1e684ce90a7 0x80c486857890c7 0x226e353839b09fa))) (q (q (w 0x152418b814f0a19 0x217436f8bdd0a86 0x1424560801e829f 0xddc53f46df89fa) (w 0x1cd4451c323113b 0x22be1518c449153 0x23160ca834b076d 0x238e2ae855b185d)) (q (w 0x3352479c0a30fb9 0x944103490d8582 0x274248cc1b51516 0x216a48dc1af0356) (w 0x18245b5485b951a 0x254e24f86109243 0x19ec3de837906be 0x443dc80a30e92)))) (q (q (q (w 0x189c0d580170036 0x28c3a4867b0b86 0x440d781ab0f72 0x275a1afc01b002e) (w 0x28044eb495586f2 0x6bc33d85c30c3a 0x1ebc1af89550356 0x6ac00b872886bf)) (q (w 0x34e43de4729835e 0xd7c3d187290cee 0x5c00887af0e6a 0x22ac17a435f8036) (w 0xc8c19a833b0f26 0xe72394c1a9035a 0x1b541b6816b82d6 0x1a9c26084c50cfe))) (q (q (w 0xf8c05187b9167e 0x6c3a186770b96 0x6bc3d78011002e 0x139426049558356) (w 0x10dc219496b8932 0x27c42f3878e8867 0x25ee3d9879d0e46 0xa544bd89e7084d)) (q (w 0x25ac21987290736 0x1d0c33b85cb07c6 0x17340d581af0f5e 0x6c00b80a30f72) (w 0x5a426349838022 0xdc44bd83a102da 0x25544b584331306 0x172c1f1846b08c6))))))) (q (q (q (q (q (q (w 0x6bc0d587430cee 0x28c3dc87290f5e 0x1734008801b002e 0x1ee41af8a0308aa) (w 0x4400d87350146 0xb440a74371802e 0x2994128843b12f6 0x1a942a48543073a)) (q (w 0x24ac452837917e2 0x172c33b87bd0d02 0x1ee4394837107fe 0x6bc0d587a30146) (w 0x1ebc39a87b30f3a 0xd7c00d80170022 0x94621d850c829f 0x1a9442c88710a8e))) (q (q (w 0x280442e84611256 0x1ecc3ce87290d02 0x34c5f6874e86e3 0x7c2928bbb014e) (w 0xdc43dc8be5161e 0x6c00884dd093e 0x1a344a94371802e 0x3d4507874e8a93)) (q (w 0x1a4c2168bbb01a6 0x127c00b80110036 0x155c591495389ba 0x1ca44a98a7f0f4e) (w 0xdc43a185490f72 0x4439a8245047e 0x1cd41bb80170036 0xfd400b80110036)))) (q (q (q (w 0x1ebc0a7867b1236 0x8fe2978b00829f 0x134407f83790cf9 0x1e9a11fc4df047e) (w 0x2d143de823f14ba 0x1cd40a7861d06be 0xde400b80110036 0x5c00887350f7a)) (q (w 0x1ebc0a786270036 0x189c50187bc847f 0x8fc3d180a30f72 0x4400d8735029e) (w 0x1aa20a7c7af002e 0x59211fc4bb09fa 0x6a42d3435f8a3a 0x226c1524371835e))) (q (q (w 0xe6c0bb84e1030a 0x327438b87a70a1a 0x1c8c29785390d7a 0x188430f89a1131e) (w 0x1cc42e889f30c06 0x25ac21d85ff06e2 0x1e74340892b0d4a 0x175439483e90f66)) (q (w 0x6c00b80a30f72 0x8ac3c7467d8022 0x11dc20680610406 0x6ac0d482950c96) (w 0x1c5e17d886e8d7b 0xfa42ff86bd0bf5 0x17444f9861d0e52 0x1af605187b90baa))))) (q (q (q (q (w 0x2a64260846118b9 0x1a941eb86550d06 0x174455c86bd1526 0xfa43d9879d0b0a) (w 0x28c3dc85d50e52 0x16d41d685b887af 0x194c3418433166e 0xf4435286a9080a)) (q (w 0x1eac1b885a90bfe 0x6bc0d4867d07ae 0x1ca41f487b30f3a 0xeb605187b90baa) (w 0x130413c84611339 0x1a0c21985b50b72 0x1aa432986550d02 0xfa43d9879d0d4a))) (q (q (w 0xf5e05187b90baa 0x17a439782030bf5 0x16ac1e8840b075a 0x6a439483d70bfe) (w 0x17541f487ab035e 0x1cd405187b9029e 0x80e00d80170022 0x1b44b585650909)) (q (w 0x196439786a70982 0x80c2dc85e90ca6 0x1014205843506ca 0xf5c2ff85ab07a2) (w 0x1e740d781a90f56 0x175439483e90f66 0x53c1d680a30f72 0x5c008801b0e6a)))) (q (q (q (w 0x138427c8c9c8407 0x7e43d3898f1936 0x25ac2b286030e46 0x1e7435386a509fa) (w 0x174439485af0f66 0xd9423b85851572 0xfa405187b90baa 0x1a0c0fc43d78a5e)) (q (w 0x7e2242c5af0d02 0xf5c4b586031342 0xd9424286a70d4a 0xfa42d787b30f3a) (w 0x9e42c28ab90e52 0x1ee42ea85d113e6 0xc240a943658146 0x1c321ebc1a9035a))) (q (q (w 0x164c0df86e1084e 0x94258891501aa 0xf5c3a785f7080a 0xd9420680450bd6) (w 0xfa41d685af0b1a 0x9e43ce87290f66 0x175410185d113e6 0x1cd405187b9029e)) (q (w 0x9600b80110036 0x1161e88593047d 0x80e59b83e70809 0x184211fc6790a91) (w 0x1a9c3a1867f0cf2 0x34c25a84fd1256 0x137424f8729141e 0xd9600b801b0022)))))) (q (q (q (q (q (w 0x2f941d6ca31003d 0x441b287b907af 0x1cd43a480170036 0xd9600b80110036) (w 0x1e9c28d851d06d1 0x3d405382f51152 0x6b411c83650f26 0x6c3a482450352)) (q (w 0x3152122c0170022 0x2b0c4ab43658bae 0xd960f2837906ca 0xf9e2ad855d0859) (w 0x6be0d781a913d9 0x1032012c0250489 0x2ebc00f42458baa 0x12161a0801e884f))) (q (q (w 0x6c06980ef084d 0x1cba213c0170022 0x4400d830b0f6e 0x262a258c025002e) (w 0xc041b6864507d2 0xff408588850e86 0x442ea82cb0f46 0x2ec227cc0170036)) (q (w 0x16e601281ab0352 0x155c4d884010285 0x17de33c84dd0336 0x250c122852f1651) (w 0x1d542fb87a70906 0x6c2dc806100f6 0x16bc01280170022 0x16e633c84dd093e)))) (q (q (q (w 0x8f44f584f31595 0x187407f86d10d9a 0x315c51b830106da 0x6c2dc872f03ca) (w 0xb2c01280170022 0x19e42a484dd093e 0x157420045b98baa 0x12c407f888909aa)) (q (w 0x15243dc84270b72 0x127c16585af0cf2 0x109e00b84f909ba 0xebc3d389430205) (w 0x94185885f0f72 0x1004231888a8207 0x14bc2a084d10f4e 0x3fc01280170206))) (q (q (w 0xe2c62b82ff0f1e 0x13e426e84270f7a 0x92081c2cb0b5e 0x6a4081879318ce) (w 0x6b40a94103835a 0x1e4c0d6c3070352 0x12c629f856a884f 0x25c227cc51d0975)) (q (w 0x143c2bd45498aae 0x147442945b98aa2 0x1464287842c8bef 0x3fc165881a8bf7) (w 0x218c26f8c5e8c23 0x191620e84230852 0x13f42848b0b0971 0xf9438081ec8cfb))))) (q (q (q (q (w 0x138407784ba83db 0x13fc2818c11194e 0x138427c46bd89fa 0x1c0632a84c489f3) (w 0x2f240878271079d 0x19bc33184dd09a6 0x1d4038874884e3 0x1cc03c87488f3b)) (q (w 0x2eec4c384b68f57 0x1ede4b38c848f67 0x29a240dc2a318ed 0x2a62247c489091e) (w 0x163437d84030096 0x214e42581fd103a 0x78244dc5ff16d5 0x210c44d884b18c6))) (q (q (w 0x207442887d50372 0x9540d886a70ca6 0x307426041e18d52 0x214c421860107de) (w 0x195c25e88511096 0x1a9c34186550ca6 0x3540f086a904aa 0x31a416d8c3101ae)) (q (w 0xfbe2848341065e 0x2c5436e8c210e4d 0x21442c885930c02 0x313c42144c1903a) (w 0x3540f083ef0982 0x1a0c0d885ff01ae 0x1aa461886570caa 0xd0419786a718d2)))) (q (q (q (w 0x15ca0f0c2db0a12 0x7d21f7c47f0a0a 0xfc68841f587ea 0x2dc23480ac8983) (w 0x16461658b9e88d3 0x8dc11d825f1389 0x130427e8c6890a7 0x29a244dc4e10362)) (q (w 0x15542a88cdf0f1a 0x17a400a478d893e 0x34c45888b89153 0x28bc3c5491b8362) (w 0x12d44fb88550a3a 0x254e24f891b09ba 0x1d944a9888b0ffd 0x1e3428784d10d3a))) (q (q (w 0x292c5dd84b50f7a 0x127c26e84b7007e 0x2774425478d9236 0x102c0ee81e507c6) (w 0x1843ea85e10412 0x254e098812f0616 0x5dc0cb84cb0ed9 0x13f41e881b112a6)) (q (w 0x12dc01f8a4b096a 0x22ea4a9c49f09ba 0xcdc29a839f1296 0x100c3c58377064e) (w 0x1a740c686151096 0x120c23f852f0eda 0x5dc2b9856f08b2 0x207442887bd025e))))))))) (q (q (q (q (q (q (q (q (w 0xfc52584b509fa 0x1ffc24f84dd096e 0x1e3441c891b12a6 0x11c4275879092a7) (w 0x11dc1f1864b09a2 0x834207840b052a 0x2eec25a81b10faa 0x292c2d183d10f66)) (q (w 0x127c26e84b7007e 0x1e464a980611236 0x1e4403d8aaf0ed9 0x127c26e84b707a2) (w 0x1843c688391236 0x11ac66f478d92a6 0x1e4634e84d509d6 0x292c3c684030cf6))) (q (q (w 0x137425b84b5007e 0x1e3648d849f0f7a 0x1e4633d849f0f21 0x11c6236847109a1) (w 0x254e16581dd0601 0x4a02cc0591621 0x57a4aac5270a2e 0xfd44ca4957968e)) (q (w 0x127c57249678cf6 0x33f463d496b807e 0x13744b549719096 0xfec071874292d7) (w 0xfc24f867b09aa 0x6c44b8896b095e 0x12be3c683d11086 0x12ba3c6c1b11161)))) (q (q (q (w 0x12da257c03f1496 0x12be257849f1236 0x12ba48dc51917a9 0xdb444144af89ba) (w 0x594277814892d7 0x25c62518b128293 0x215a4bdcc1d0ae1 0x20b405188550676)) (q (w 0xb9c45c4983895e 0x295a4c3c1b101a6 0x1a6441c499184c2 0x185234cc4fd0a3a) (w 0xe5434c81650646 0x34230ac18d01de 0x4ac09188bf02b2 0x2ac328415985ae))) (q (q (w 0x56458987b30b46 0xa5430a8a0d0ad2 0x1d0c2f084a3041a 0x6c403d80710faa) (w 0x2ae019806101de 0x1f5415185e10419 0x16443f5415980c2 0x25ea34cc0e90c2b)) (q (w 0x1a6427088390906 0x56411080730e86 0x6c401980ab0eda 0x2ae41680a310aa) (w 0x64409b83090c29 0x250a110c0ef09c2 0x6c41108839183a 0x2ac41680a310aa))))) (q (q (q (q (w 0x8864c1878b095e 0x4dc27082471071 0x21542c887eb0612 0x1db40c686158146) (w 0x3bc41681b10442 0x12bc4c1878b0156 0x212c2d080588443 0x19bc0b281e5141a)) (q (w 0xbac4ac805b0cca 0x12ec1868607112a 0x138428e8137025e 0x1f5407783950f7a) (w 0x16e123882c80b3 0xbae41680591072 0xa6c19c84ff1025 0x2ab44818b69112e))) (q (q (w 0x20e460e876d1036 0x20744288191031a 0x2d8c43c4699905a 0xfc007890309fa) (w 0x14742604037806e 0xbac01b883909c2 0x2ac11087d50d32 0x21544c1878b01de)) (q (w 0xde257882d0146 0x1384055c1831071 0x2aa175c4c10443 0x2aa175c2eb0a3a) (w 0x20b4175817700b2 0x10e421e802c80b3 0x1bc439186e101b6 0x27c4341842108aa)))) (q (q (q (w 0x1aa43538b3f14d2 0x149c28b8a7118d2 0x52c40e885109fa 0x28c42a820d072e) (w 0xdc0d884af105a 0xb411084b4805b 0x1d0c2f080b90946 0x1840ac876d00e2)) (q (w 0x6c407782eb00b2 0xb63ea8037095e 0xb402cc17b0f15 0x6c430a402d806e) (w 0x16602c80ef02ee 0x2ae0b0836702c9 0x16403d817f0ed9 0x12bc4168037005a))) (q (q (w 0xde01d8be6805b 0x14743c583411229 0x128c07487eb096a 0x21540d88b610226) (w 0x66c185882d0146 0xc2c423405989c2 0x66c01b81cb0582 0x96442940db89c2)) (q (w 0xc2c02c813082b3 0x76a02cc19b09c2 0x1cc4d380f501b6 0x56402c80e30e86) (w 0x12bc270819b006e 0xde01687ff0616 0x307402cc9430ed9 0xcb46a640db80f6)))))) (q (q (q (q (q (w 0x21bc345804d067e 0x30741658915110a 0x3fc41681fd10a2 0x215402087eb0362) (w 0x1ffc41c882d0146 0x56406d812c82b3 0x7843c580ef031e 0xdc41c80410fd6)) (q (w 0x20b405188550616 0xde01687ff095e 0x15bc1968181054d 0x82427e826d18d2) (w 0x97c6668165041a 0x15a40eb878b0496 0x6c442882db03c2 0x36e05188550faa))) (q (q (w 0x21a40acc0090f15 0x1c43a186e5019a 0x36c3f589430eda 0x18405188550ffe) (w 0x299c03586d6819b 0x36c45882cb189a 0xc1c3f581e101b7 0x6c460e80cd025a)) (q (w 0xdc3ea802d0ffe 0x12bc41680a310aa 0x14ec62640cd9072 0x22c41658a670dae) (w 0x4b418387eb03c2 0x6c406680210066 0xdc3ea802d0ffe 0x20b441c80a310aa)))) (q (q (q (w 0x7843c540cd895e 0x28c42a88b901de 0x36a0b0c4af105a 0x1f5401681b1183a) (w 0x21540f08161006e 0x27bc257882d0146 0x267c57940db895e 0xecc16a8af283c3)) (q (w 0x564183835510d2 0x307443f82ff06da 0x1ffc3de80db0fd6 0x20b40518855005a) (w 0x58406680ff095e 0x307457d40cd9072 0x3340bb818f0f16 0x20b405188551072))) (q (q (w 0x33601687ff095e 0x29a424782af005d 0x181c28c850f00fa 0x97c4a683550066) (w 0xc1c0848b5d16c2 0xdc3de87eb1172 0x1ffc066819b09c2 0xd7c3c5402f805a)) (q (w 0x75c12f89150682 0x66c05188550362 0x226a06dc2db0ad2 0x130428e878b0682) (w 0x20b4051885501b6 0xd044c340db89c2 0xbc06d80ef0f16 0xb43ff8037019a))))) (q (q (q (q (w 0x12bc41680a310aa 0xbe21883d8805b 0x1a01bc33b1479 0xb0411440cd8aa2) (w 0x145c25a40db860a 0x1e2c5f1885482c3 0x13e2110c3350666 0xd4514425981de)) (q (w 0x9645b08137096a 0x2f12175c1910a3a 0x43c26a430582fe 0x106c212852c86bf) (w 0xf662848b9086cf 0x12d2218c52f0e65 0x10f627e85091156 0x30ba247c3db178d))) (q (q (w 0xc641c944af8a1e 0x444087874e8983 0x1856147824889f3 0x332234cc3fd0fb9) (w 0x15043f546f18922 0xfce03283f28f67 0x26c46658bd5185d 0x121c3b847bd8f0e)) (q (w 0x15ec2c085510ee3 0x1f8c50d81a29027 0x175c2da481b8fc2 0x1b412248478f7e) (w 0x11dc24988538eb2 0x211c30e85b3126a 0x23cc3df891b1036 0x1f8c3f08585097a)))) (q (q (q (w 0x286c429481b89c2 0x211e3f184770926 0x33ac2c1861d0b69 0x1efc2eb86510c8e) (w 0x13f427085808c8f 0x211c32385ff18ea 0x1f8c3df819b1036 0x191e25e88f30fd2)) (q (w 0x28041b689170771 0x194432785ff0c3a 0x12f447987e90d02 0x1d3a40dc6470582) (w 0x310411780f3134e 0x18445b8b5d09c2 0x206c23b8a1b048a 0xb040fe87e3072a))) (q (q (w 0x99430a42458c8e 0x185618c86510c9e 0x12ba122c19b0489 0x136c40989b11236) (w 0x1322323c19b095f 0x1f72409c75900da 0x902122c2450c8e 0x2fcc2bf481b85a2)) (q (w 0x63c5198cd290a7 0x226e0be877490d3 0xee245fc53910b9 0x204c3f149179756) (w 0x1e4c14a89f5058a 0x25ee0c085729027 0x260e15889f91819 0x160428e81790ee9))))))) (q (q (q (q (q (q (w 0x190c67b498782ee 0x1efc2708987108e 0x15a443285a88c87 0x190c0c087de8ad3) (w 0xb143ac82c10576 0x1fa404787748c87 0x15362a68164908f 0x15a4423834b01de)) (q (w 0x15322b4c7590f26 0xd2e07787930696 0x21943dd84fd0995 0x15a43ac80ef0696) (w 0xd2e3ac8847031e 0x286c2e2863f16d5 0x82c20581dd07c6 0xa541e8880900da))) (q (q (w 0x1d6416087bf0576 0x2ef22a6c7dd058a 0x24c2d4800d0066 0x138425b866f0946) (w 0x162412287ea8127 0x30bc2d4857f0ab2 0x3cc28781d70ee2 0x246c2a6809306c2)) (q (w 0xd2c3ef88db09c2 0xac41ca87dd0c86 0x260c16082c50576 0x182c66d40938f26) (w 0x33442d68bc91766 0x38c27c81d70e9e 0x137425b836101e6 0x236c257434b893e)))) (q (q (q (w 0x1b455783618fbe 0xe541a583d10a9b 0xb1404987590f7e 0x4b2049c2bb0582) (w 0x5fc55d45699156 0x24e04987d7052a 0x19d22d6c7a9185d 0x30406284d309e6)) (q (w 0x1e4406486748183 0x30425a84b709da 0x3062c4867b093e 0x2a52062c67b03e9) (w 0x30bc064ccdf0c16 0x34543a780c1018a 0x17842c487bf186a 0x7d62e687931a02))) (q (q (w 0x28b2279c4fd0ae5 0x3020fac4dd03ea 0x13e426a400f801e 0x18fe33d874f07f6) (w 0x38c0608cdf096d 0x1d3c060c49f09ba 0x16243c98c351a2a 0x10a2321c5e3018a)) (q (w 0x337c27c80c11612 0x19ec24f879307be 0x2a54306834a8183 0x1374060434b8bc6) (w 0x178c06286430696 0x191c19d87d68183 0x10f425a87df1156 0x127c3528c7509fa))))) (q (q (q (q (w 0x135c34085ff09ba 0x238c444434b8b1a 0x65c62a87d68c87 0x8240368759015a) (w 0x169c67581e50362 0x13c1f180570dce 0x1e4c39984d104e2 0x1efc06087e303ea)) (q (w 0x13e432187eb0696 0x127c1ed84dd07be 0x10f41e087e880af 0x12d4455817d0ade) (w 0x14bc2a884eb0fbe 0x337c24f84dd00ae 0x232c574840080af 0x127c27c8642815b))) (q (q (w 0xf6c1ef87eb09ba 0x11943b284d08c8f 0x198c2d38c3d1746 0x13e41a58bb308e2) (w 0x15c212864709ba 0xf6c1ef80c1093e 0x87410d8b5e80af 0x135a10ec5a70c96)) (q (w 0x13f410e85ff18ea 0x118c3a780e3096a 0x1fac2c684711742 0x15c24f83db0c86) (w 0x13e426e84d104e2 0x24c3ac421d87be 0x24e2d1822b0586 0x1f5c09989071155)))) (q (q (q (w 0x86e14a82c10436 0x1f7c35a818917f5 0x18ac693868f0eea 0x86c324434b97ca) (w 0x1fa4500861d00e6 0x169c39984dd0fd6 0xde4489852f04e2 0x190c3f5869b0f26)) (q (w 0xf6c26e83df09f2 0x1fa210dc057093e 0x1fac1bc821b0696 0x127c1ed84dd0c86) (w 0xf7c02b84f919be 0x1ccc2288bde8437 0x543f484f704e3 0x1e4c10d87d70582))) (q (q (w 0xf6c26e86430fd6 0xf7c02b84f9093e 0xd2e04787588437 0x1dd42a8807b0fbe) (w 0xb0411e82710462 0x7f43c987d7116e 0x24a138c4f909ba 0x26f4399845100e6)) (q (w 0x86c26b85a304e2 0x16340fa879319be 0xf7c27c86430fd6 0x15c24f83db09ba) (w 0xa540c4839e8127 0x5432587750fae 0x21743f484d717ca 0x155423287df0716)))))) (q (q (q (q (q (w 0x24c238821d0a5e 0x137427c86430fd6 0xf6c1ef858d093e 0x127c542401580ae) (w 0x1fec02e83fe80af 0x86e28787708127 0x216210ec67b00ad 0x145c61742719446)) (q (w 0x15cc44d84430916 0x1d621edc4fd08ee 0x11dc2b983db0302 0x15d425743db89fa) (w 0x21aa1edc3db0fbe 0x2d943ef445190ea 0x1f7427e84770436 0x118c228421b87b6))) (q (q (w 0x13f40cf43db88ce 0x15c42b7889708b6 0x127c0fa877502fa 0x1f843ec84dd17ca) (w 0x1efa0cfc7e911e6 0x146c35742e985d2 0x1dd442c87d688b7 0x148c6658323069a)) (q (w 0x19fc5a889c10436 0x18243c9838b0d86 0x12c59a434d8fd2 0x119e47180dc8097) (w 0x2e3a245c5411601 0x226c2b744af8a82 0x5ce20d817289af 0x1cb22bacc951425)))) (q (q (q (w 0x3122d3c62d0aba 0xe8c36140c58bc6 0x1afc22f84048747 0x293a22fc53d08f2) (w 0x166412a8a7902fa 0x1f8c2c28a930406 0xf441f0863f085e 0x12cc01e80e31156)) (q (w 0x127c26e8d27096a 0x23cc3f085db0fb2 0x183c2ba462b8d36 0x1ef43eb8c2f02ee) (w 0x13841d78ccb0f0e 0x15d6479862b0fbe 0x155c0aa87710aed 0x55647984e11996))) (q (q (w 0xc8c04f889d0fad 0x19e43c9860f0d6e 0x1fac0aa87df11e6 0x238c056462b8aea) (w 0x19e43158c2f08ce 0x15d43f5868d11e6 0x119e69388f309ba 0x14f629e84790ad5)) (q (w 0xc443518cb9162d 0x15d6340885d1256 0x18ae2bf821b0af5 0x2e7231fc67915b9) (w 0x236c315464787f6 0x1fa428e877504e2 0x1d3c07189f7096a 0x3cc4ff46758ac6))))) (q (q (q (q (w 0x137424f86750d1f 0x1ade08d862a8ceb 0x137427c811716b5 0x1b9e0798b5a822f) (w 0x38c4fb885f0fd1 0x30bc28c86e70e9e 0x19d429785550aa2 0x1f5a33ac4dd093e)) (q (w 0x16b42f58365048a 0x27643df85550fc6 0x1cc029804f0c8e 0x137424f86750222) (w 0x27ac2ab86b6848b 0x137424f82450fd6 0xd96241897a848b 0x45c03a84fd0eb2))) (q (q (w 0x149c26b411789f2 0x1fac44486430a5e 0x135e27e849f10e2 0x190c0be893f0fd5) (w 0x1fa45f285250eea 0x13f426e849f09ae 0x38c25a811709af 0x45e26e849f0e9e)) (q (w 0x13c3ac852f1285 0x45a2d6c4dd00e2 0x137424f85ad0d1e 0x45c12287de822f) (w 0x2dc10d8164822f 0x288c14a8085031a 0x60c53f839f0646 0x91613887748437)))) (q (q (q (w 0x4dc1868085177d 0x3cc10d87df0332 0x86e1228377072a 0x5d40b884e7027d) (w 0x1c3437986e1012a 0x5fc14d839d0672 0x9140a5821b0eb2 0xddc17f82d105a6)) (q (w 0x25601087e50fb2 0x30410681b50fc1 0x79412087e3053e 0xbfc18182d105a6) (w 0x4fe0fa87e50fb2 0x1a940e385930a99 0xa7c14c83450df2 0x195c17c820b0412))) (q (q (w 0xe1c1c0814b0fca 0x4dc45b806d027e 0x7d404a87d7031e 0x8426e811701e6) (w 0x1b420b8c0ff09f2 0x1f8c31389c7099a 0xc040bac1dd03ca 0xdb41c587eb02e2)) (q (w 0x22dc010806d027e 0x2543eb818f026e 0x45c27c80f301fe 0x5d445b413f89ba) (w 0x3cc09b80ff012a 0xdb426e811709f2 0x28120b8c38b0fd6 0x2dc1ac849111c6)))))))) (q (q (q (q (q (q (w 0x1fac33c88130772 0x22dc3c9836d0716 0x2543eb818f026e 0x137408b80f301fe) (w 0x13e409f8759010a 0x6d43018596810b 0x9043f180c10fc2 0x196c16882d303ca)) (q (w 0x22dc04282ff0606 0x1f943ec818f026e 0x2543eb80f30042 0x45c07f84f903ea) (w 0x180c3f0408589ba 0x1f8c1a180c10d4a 0xb4416981e50482 0x1f6417f83030cae))) (q (q (w 0xd2c46d413f8fca 0x18aa0bac7d7032e 0x14d445d41c78aae 0x15bc1a184790417) (w 0x142449786a70ae6 0x195c0e387df02fa 0xe1c0b887eb0602 0x22dc09f838b0702)) (q (w 0x2143ba8175026e 0x3cc01087e50fb2 0x45c07f84f9012a 0x169c3d9408589ba) (w 0x13f4693817d0ade 0x85c3ba803d0fbe 0x127c04287e917ca 0x1dd2042c4f909ba)))) (q (q (q (w 0x1c141978a711192 0x13fc35386a304ae 0x189439f870b0d06 0x5dc59787e50fb2) (w 0x22aa04ac42f025e 0x119c3f480950012 0x161444881a304f2 0x1ae432181f5022e)) (q (w 0x14bc4f587df1766 0x19e426a83e31112 0x163424f808509ba 0x142423387e8812b) (w 0x31fc3ba817d0ade 0x1f8c1fd89430eb2 0x45c3c9858d012a 0x1f7c33c8bb309aa))) (q (q (w 0x1374444852f13d6 0x22aa04ac085093e 0x337c25b84b30b8e 0x19e45d980950fc2) (w 0x156c29789eb0fbe 0x21424f84dd1112 0x1f8c2f482e8812b 0x67c25980c1002a)) (q (w 0x21426e849f09ae 0x1b0c34386530d8a 0x2543f5838b10ba 0x3dc1a68bd8802b) (w 0x543ef82170a36 0x217436187e90cfe 0x5604a87eb0716 0x3bc47340c18a5e))))) (q (q (q (q (w 0xc8c28d86b2827f 0x1dd412288590fd2 0x15043ef8361027e 0x3042698661002a) (w 0x21408b84dd093e 0x134a00ac0950fd6 0x288425a40858cf6 0x30646686c0812b)) (q (w 0x1b3a08bc24f073d 0x15e20b8c68d198a 0x96c68941758326 0x16bc0fc419f8632) (w 0x1f9c13e821e8347 0x150c2de885d0746 0x11ac57c41c78d02 0x12a434b41f587fe))) (q (q (w 0x1ee40d4892083f3 0x86e2528928841b 0x1d8a10fc5250d69 0x337c2d2425b82fe) (w 0x118427289048533 0xe6c36186c104e6 0x2d0421d869b14d6 0xa6e19a892b0d02)) (q (w 0xa7e28785191891 0x1aa413784351175 0x2a1c53883a1073a 0x30dc21d889e85d3) (w 0x1394340892b0d4a 0x217423086810d4e 0x197443942f99402 0x176c1c886a48687)))) (q (q (q (w 0xd2e32a86030cb2 0xf9c1a6c5270969 0x3fc1a084d3003e 0xbfc48a87b901a6) (w 0x127c11f84dd1162 0x22143c787490372 0x19dc4eb82cb0bce 0x6b43d7897d0f26)) (q (w 0x6c1b686b90206 0x6b643080170022 0x6c051823f0e91 0x25f211fc0170022) (w 0x19e42a443618baa 0x15c427f8a1887cf 0xc021ffc8970ade 0x2c5a233c2ff195e))) (q (q (w 0xe62254c85d04fa 0x129c1af43998a36 0xf6e2ae83da86bf 0x351a09fc4e1027d) (w 0x67c30a44cd8356 0x11462ae8450833f 0x246226bc5f115a1 0x333c4c944e78ba6)) (q (w 0x39666780e489f3 0x1e922a1c52f0c89 0x29b417445498ba6 0x2bc14280a485d3) (w 0x2fc43f840a5816e 0x251c06d40af905a 0x16245b381cf171a 0xa163498a4081b7)))))) (q (q (q (q (q (w 0x19a436c82810b85 0x121c23a42818cee 0x1c740d0865e88eb 0x15362f087d28343) (w 0xcfc18a82551229 0x16b611b89e28b27 0x139634184e50d4d 0x1d322deca83040d)) (q (w 0xbfa2e3c10f0222 0x2f22188c3130622 0x2f12189c6790aae 0x64c65f45d3830a) (w 0x20920c9c4db0a46 0x64e0c986158146 0x2f4c312c5551449 0x1fdc0bf8a128c87))) (q (q (w 0x212c295832306ba 0x18540c987670aae 0x1e1c3218523119e 0x18520bfc6150a46) (w 0x32a0bfc17f09b6 0x28c3e940cb88ba 0x9d413e85ba8327 0xbfc4f082e286bb)) (q (w 0x66464b445d8596 0x175c0f2886c8a47 0x16ee07486e88a57 0xc2c1dd464389c2) (w 0xff442a46458582 0x18d659986348ceb 0x205c19182c9137d 0x10fc3fe468790b2)))) (q (q (q (w 0x190c5ae443f8f12 0x10fe21f83090082 0x15c234bc4e11769 0x14ec0cb8b7f02ee) (w 0x19d234bc697106e 0x1a5c35bc7b90ea6 0x225427e856c8d2f 0x14ec5bf84c3092e)) (q (w 0x66c08f8197106e 0x47e34b80ff02ee 0x15b634786731351 0x314208fc11f0d6d) (w 0x22c235bc7891902 0x1cda36cc9151a3a 0x1cda03ac07500e2 0x20aa379c111021e))) (q (q (w 0xbd2343c6f30d0e 0x1cdc36989711322 0x124c5f780b700aa 0xe7c191876b052a) (w 0x91c41b88590ba6 0x1f4c343811d0242 0x5ec379882b087e 0x192a02ac14b06ee)) (q (w 0x2ee42d088550c5a 0x143c17a85a307fa 0x181c16b8971091e 0x4bc03880750e7a) (w 0x1dac14a81990926 0x21642e9839f0646 0x1f4c3dc837702f6 0x2e4a2d0c3070ffa))))) (q (q (q (q (w 0x229a2e9c4a10a1e 0x1ff4085837717ae 0x3d425d8441060e 0x1464053882b09c2) (w 0xbac21f89508c0f 0x12ec41583dd0c0e 0x146441e848f014e 0x181e27080f50f72)) (q (w 0x1adc0cc88af0ed5 0x1ff40d887d30a9a 0xbac08f8153087e 0x19cc27080f50f72) (w 0x1a1e053882b1726 0x3d402ac0550b41 0x1ff4053882b09c2 0x16863438309060e))) (q (q (w 0x16843c481910515 0x13842e986071772 0x289c42a45a1906e 0xbd40bb83231426) (w 0x1b9c4f7803f025e 0x1a1c18387fd0b42 0x2e4c05384bb0ce6 0x181c5dc84e101ea)) (q (w 0xb1a2d0c8370ba6 0x186c32682838506 0x21d441d84b707be 0x15643168c070da2) (w 0xb1e24384e10cea 0x1934327859d0c35 0x20ec25b82830b3b 0x18b460386d110ea)))) (q (q (w 0xa0e24384e10ab2 0x138407a82c700a9 0xc242e986071772 0x14743c483070ffa) (w 0x250202ac8370b42 0x2154163cc5507c6 0x1554424828303ca 0x154415849f12ce)) (w 0x1ff43e9854d06ee 0x138407a83070612 0x20dc2e986071772 0xab)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,9076798003793396162710),(4,68725987065885),(5,3837386685927330742288),(7,69823915677937673893593235),(9,119860593524869),(10,14429880372),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,1573027),(22,17047003262),(23,1459221260285812740),(27,562985690770677777),(30,120960776290437),(32,123158255804585),(34,65287455058441276850929701),(37,468430992672440327),(38,51682885386247),(39,999917878961578119),(42,1135008823070654560),(43,135254830145734),(44,1143993478645817438),(45,1144031961552789569),(46,140203236565127),(55,9261373541367915528358),(58,1134987380178100348),(64,563005483926134801),(65,1031427680908943508),(66,8523395679932775022742),(71,68725986533393),(73,1148544913942167758),(74,76775054691295452726935700),(76,14765711508),(78,3468379714419549061124),(79,9408979023550479835298),(81,2072663),(82,62871743399174749788635270),(83,14765711541),(85,5111711971772587458231506138464396),(86,631423777459952433327488295118),(87,9371909865323597627440),(88,8302034753247350743200),(89,122607224676495),(94,21103644591356310488466182758950354988),(96,38387896273771601955930159),(97,9076770979996205637767),(98,127008962699471),(99,68912756696696125531791401),(100,1040457422635385037),(101,69827377619015),(102,9076811514592278274198),(103,120960373522613),(109,8560329707622189408425),(110,140204511650014),(114,218259367059460),(115,139102717714579),(116,972878686729871507),(118,6789217066326187851933),(123,139103322169540),(126,1031425481885761669),(129,1335399),(132,972883635002056864),(139,292768064733552672),(143,76169447907695937065025623),(148,85771571437601),(156,9076811516241478566086),(159,123705595445384),(160,436884902144081949),(161,1108009218291196102),(163,103914653884478),(164,465521675725580317569332691084),(167,12886237286),(168,563017030409134125),(169,101167217918116),(170,9408979012006480085044),(172,9371648620263943970910),(173,9298154414233064145051),(176,986407079744086164),(181,427877702889340951),(184,9408979023552426246306),(185,139653010940109),(186,68010268698602297355378833),(191,1139537164662710374),(195,8486511185232728072233),(197,53332488495121),(201,92367298945064),(207,1044949475578585250),(208,2474706541639984282934696663859250),(209,311992023466418580665611681858),(210,60480052568102),(211,1026939474309972100),(214,140200686117036),(215,139103590449315),(225,125906229469331),(226,10773348923201055662084),(227,2576175536713881254364135654137900),(235,810742502202318980),(236,1787976885251268612),(237,1026919682631049348),(240,564558995521734344775589757090),(243,1382790499313735283148478972880297312118784006),(246,144296673057056455053546659013461293719558),(250,77078245480472634096861318),(251,95668787273862),(252,9076816018189959184531),(253,126455515504774),(257,468430992672677956),(258,69823350874141),(261,2150175607069564678944540112306220),(262,127008962273404),(265,6789122477538799657095),(267,139103322169477),(268,262470492037476332793661743148),(269,9335160511064878801074),(270,127008492937414),(271,1139548160517578940),(272,76774759484793990463070261),(273,981897982155816976),(274,122604069830694),(278,126113435359428612),(282,307041168638452088749129244700),(286,972883634733424790),(287,17114833059),(288,262463237744544753136515039236),(289,436884902143926289),(290,810733703222796340),(291,6510272577),(292,102266259734690),(296,269902968640626434001976442908),(300,15101100189),(301,1008885487811174433),(302,130857454665901),(312,810733703222796317),(315,3355828239),(317,869298094323605664),(320,631425288912419899384035377314),(321,631425590664146852291796074644),(322,140203236532443),(325,1013430876934627488),(328,56630687711273),(329,2535563671855190644012429787316228),(332,8707908163813708087502),(333,38388006918186353922916405),(335,1013431426019033128),(339,32038895664264827462058000),(348,77076142290422957662797969),(350,7674624745369370738828),(355,36890458415858408358765175043472564262),(372,2535529008627506978150144409042976),(373,8302007711854752931988),(374,292758717542432797),(380,314474552821518694062750154812),(386,35738288988177),(392,4094124054),(393,9408852906269715611783),(394,69827377856572),(398,621503028255454755554388623508),(399,119859586490514),(400,1148548761964372158),(407,68725651234845),(417,5838888967),(418,262462633392378466706752110620),(419,571992889958408224),(421,68726255411245),(422,972892981991547028),(424,4501284810151336230941),(430,468430990793498671),(431,1108004270018969747),(432,89618654240868),(434,6510313489),(435,1135030266232430748),(440,129757943210147),(441,495453140528439343),(446,571992890830880815),(450,8523595835),(456,468429893160902701),(460,139103053660256),(465,13503588686185123004494),(470,5756041750219114160181),(471,16980385985),(479,80273342496835),(480,16980336856),(481,864776896872185889),(482,74357719601440902302318798),(483,77078282130749907755303060),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(489,14499618259234564980780),(491,76472490848176212141416501),(492,68725987008541),(493,1148536666665394383),(496,125358017388676),(499,140202833797270),(503,68725986926624),(504,2150190453584585906418744278794244),(505,98531217821735768159494153),(508,797212457570738214),(510,1040471),(511,2535563673064706714421764238442528),(512,126457663250566),(513,139653412798569),(520,609136020754362200886062203014),(521,563017029805154349),(523,7268503610982702424105),(524,15053020595190753755202),(526,923326993851793540),(527,123160269340877),(528,3837314625581896466439),(529,932334193106534532),(531,12953346100),(532,986377388634980484),(533,69827176546369),(534,119860593524899),(536,534855084334876789054897160287),(537,57180846399558),(542,7969939264490261159988),(543,76169005118270429729882199),(552,9408911453064871403718),(557,139105000063201),(558,7121271962747810267156),(559,4686022491057880162372),(563,10847144909993683369990),(564,7637744768020833730696),(568,1076479072627450006),(570,8781663611061588770958),(574,436900846203306001),(578,47153494017794987226800181),(581,69826371133505),(583,1031448024223162516),(590,1787978535861379090),(596,69827377741871),(598,74357719601440902301991080),(599,69825498677277),(600,53332488618063),(607,57181517570055),(608,139650796069038),(612,56628070391816),(613,53332488224785),(614,9334921797191997907104),(616,999917878962077846),(619,4095636594410358423596),(626,68725852823612),(627,463926289976598566),(632,1071986467646464175),(633,121502545084448),(634,554003234286264358),(635,14966317181),(636,1787980734951243780),(646,262472305979671133941301526556),(649,8302021240249377882269),(657,8302007711855222620305),(661,56629546786838),(670,69825498677327),(673,609131485068614060672138862687),(676,477438192128532521),(678,138549740404841),(691,139102583783488),(692,6789122477537993588764),(694,7969822201690503323781),(698,314474552821482679559315161116),(707,9408974512256620175567),(709,15436906723),(711,4501496501875354517541),(712,68723839246372),(713,69827377405997),(714,4058752127208035762239),(717,9335178531510769197188),(718,76171108222761609654042796),(720,1135028064524140640),(723,140204712845519),(726,1135012671898640540),(730,495453140528414807),(732,1013430327178879136),(733,76170296457923329113792636),(734,3837147973154230288420),(735,2251609936497483573855380341899308),(738,1071984270166769830),(739,1008924524165496928),(740,56631627259945),(744,60480052568151),(745,15101288629),(748,562985691710398496),(758,105561505751093),(763,123709488013469),(764,8412706195644597207197),(765,123709890871459),(766,468396903785209861),(770,1639370194458083372),(771,1135030814914289788),(776,10134478901),(778,139103657705574),(779,139102986444973),(781,1135037413527748780),(785,16980295843),(786,1013430876934693071),(789,8302034751045911183412),(792,35738289086493),(794,17614360247760827948069403178936975364),(795,9335079445721897435324),(796,1148541613930717359),(799,9408839394919600980130),(801,76170628499316655885721724),(802,106115624149152),(803,8523368657784918950023),(830,63475837468670134038831197),(837,51682885287958),(839,118761349783685),(840,1062963875161890992),(843,623980117259845117537812447319),(844,117659824807988),(846,69823657410009289765077124),(853,16980385937),(856,17047216301),(859,623987068583307907153662017601),(862,65894058146397742869225563),(872,140203706269886),(873,963869838073323654),(875,126112335646474244),(876,32038969428721474224758790),(877,1751958533056086060),(878,1787965337157812228),(879,4361203391989789400602839052197981),(880,1823994134176776196),(881,1842008532686258180),(882,99516138307731),(884,1135000024628928636),(885,140202833731774),(886,1026938374059794518),(888,1139538262832316561),(889,1135025313731870844),(890,14315123785353289572356),(891,3219749),(893,2028404386586195586886435954900998),(894,574473396352883877372050555040),(896,67625804152854),(897,252559716987521837668862312452),(898,1769972931565568044),(899,14352044320389790793794),(900,1783483730447679532),(902,1819512527466643500),(903,1842030525603495980),(904,3984965149810598518789),(907,463922444504653863),(908,71939609662750368669941926),(909,468400752277233669),(912,3252551),(913,14942340130748496445506),(914,1824007332880343058),(915,14610298737421724516418),(916,89618586804285),(917,80273342496875),(919,756685010740740136),(920,1026900988382969956),(922,864771401797632064),(923,1134987379439861884),(926,125358822563987),(928,56630687834153),(929,1143994578694602878),(932,963850593599782998),(933,1035908187637710950),(934,1008886589873487968),(937,9408708773487171616928),(938,657604719426961424),(942,9408884439714182652111),(943,126459139391593),(948,292763115857453076),(951,55528894308372),(956,71939646596776409689276550),(957,1013430876867502273),(963,1139534415481471191),(966,11073396756),(970,16980025501),(972,170161456337575601869779096912309474443270),(973,3984965149811403989012),(974,963850594338021462),(975,9408979012007151026324),(976,15436415081),(981,963863238788849750),(982,1144000075715584033),(984,454892702778236933),(986,562979093835259945),(987,4612140932571314167849),(990,76472860098354193691312180),(994,1134992872366907445),(1000,2576128482901506729126833940480006),(1005,5839003701),(1011,69825297096763),(1014,314468809833471633322033012780),(1015,16980385949),(1021,140203236565190),(1025,3837377668281373466665),(1027,9261238420729274294334),(1029,2150098844208105591415721020260358),(1030,8707903660211597377704),(1031,9297861653862831333392),(1032,68723436593188),(1034,5838979122),(1035,5839003698),(1037,262463237486290336104581316612),(1039,1071984270032773325),(1044,68726725247027),(1050,2398355985748044619813),(1053,12886466733),(1055,1010196854899879905402200621122),(1063,869298094323564692),(1065,77077323035183657610887328),(1067,4362567712),(1068,4362567709),(1069,3837386691975114801231),(1070,69827377741886),(1071,8523849822),(1072,1148524020670759074),(1073,609133602681357510002217107588),(1075,106115490029746),(1076,9408708773486836072605),(1077,9408812373322977894598),(1078,468430990793293846),(1079,56631157776406),(1080,8523849825),(1082,140203706269907),(1083,9408852910117267865652),(1084,66498963579883003948712076),(1085,8254898198),(1086,69825297104918),(1087,51682885394454),(1088,1139540462862532756),(1089,4161183766),(1090,5838979125),(1091,140204713017564),(1092,9408839395470833500310),(1093,1013431976446263489),(1094,139104798736604),(1095,101716972797992),(1096,495453140528439366),(1097,140204712886460),(1099,53332622811168),(1100,140204712960220),(1102,6510092348),(1104,119308286689320),(1105,12684369985),(1106,69827176415297),(1107,51682885484566),(1108,1139536614303211689),(1110,1112492474403037332),(1112,3557064724),(1113,92368976379944),(1114,139103590645948),(1115,101709120962600),(1116,139647976980532),(1117,262470492037476332793191841836),(1118,9408839381174900383916),(1119,572025878663061566),(1120,103366442524819),(1121,6308945982),(1122,68009198652320438912565405),(1123,69823350874134),(1128,8523538485),(1129,139101979844796),(1130,1139529467074683028),(1131,1139534413736353954),(1132,139102986543292),(1133,810736450055700532),(1134,963858837386477632),(1135,88517196365916),(1136,88521222914112),(1138,544758903117204174813905887268),(1140,69825498669118),(1141,9335065933273479381197),(1142,139650796069031),(1143,8302007725051375820960),(1144,262466865186185465618499870747),(1145,139102583685172),(1146,972883634532098184),(1147,1139516820946288797),(1148,563017030140600349),(1149,121508719468666),(1150,572025878662783005),(1151,69823350849574),(1152,7969822190145429897349),(1153,53332488675393),(1154,274854729019115366590001463342),(1156,65894242622850078675615876),(1157,1148557009711120606),(1158,1044941228771451043),(1159,1139514621721690274),(1160,115461875015701),(1161,69827377741889),(1162,4026966052),(1163,7121289985949593649174),(1165,123709555318944),(1166,4161183782),(1167,495453140528119846),(1168,139103724937380),(1169,137997232881726),(1170,3837377660034230853670),(1171,69823350874150),(1173,69827377725500),(1174,118209647952019),(1175,53331481591837),(1176,9076870067984973611171),(1177,8781695134059420057773),(1178,9298230997419579539660),(1179,122602056810528),(1180,1071984268556165296),(1181,2150150837085292667578302660231172),(1182,9298230997419579277484),(1183,69825498677280),(1184,8191327264457340993574),(1185,6510329873),(1186,563017029805252677),(1188,130300517498972),(1189,57181517258799),(1190,869298644079460514),(1191,1139538264443338916),(1193,11207614486),(1194,121509860581509),(1195,539798683504857145109359263884),(1196,5839003686),(1197,1148557009711120574),(1198,3557081110),(1199,118761349423125),(1200,1044961022799282309),(1201,47833453846550),(1202,9076770979996205047831),(1203,8523409190731657134287),(1204,120960373522453),(1205,12818227222),(1206,936835043887792261),(1207,4362510374),(1209,55531914207237),(1210,7084252354570109820981),(1211,67626274054214),(1212,623979815286658158755778363540),(1214,89618654216292),(1215,1144038015242321948),(1216,118761685811348),(1217,1139536612759576738),(1218,69827176357953),(1220,130857454641328),(1221,4058752127208035762198),(1222,58337681387915715420618897),(1223,314470321470415540720478142508),(1227,631407757753825344061393076372),(1228,238715522013962260),(1231,8412562077158187901096),(1233,468430992404308006),(1234,140203236565158),(1237,8523849815),(1238,1013428677374115935),(1239,1013431976446255264),(1240,1013428677844263072),(1242,9076870067985173766183),(1243,972878685320429701),(1244,118757188673605),(1245,972878684649226373),(1247,103366442524850),(1248,139105000005820),(1249,118761350267061),(1251,9408911461310067622054),(1252,572024227046481959),(1253,108308875313160),(1254,139103590383803),(1255,1022418282630906004),(1257,14430011573),(1258,9335065929974206136480),(1259,127558852305022),(1262,1040457422433992870),(1263,468427692124217361),(1268,495453140528439334),(1269,9408852906269715611798),(1273,56631627538470),(1274,1148544911525945506),(1275,1139534415280095380),(1276,1139516821281816738),(1277,1135011022027219100),(1280,69827377872958),(1281,69827377684545),(1283,9298194926832661831741),(1284,1148553159808868374),(1287,4026966036),(1289,69823350931488),(1290,92368977051688),(1291,571992890360987677),(1293,1035926876180766772),(1294,1148547662855143593),(1295,9408979023552426016954),(1299,1148541614803321039),(1301,1139531664957227170),(1303,8389140509),(1304,4362510365),(1308,7047444454062500708488),(1309,495453140528185385),(1310,292766964349378577),(1311,4612172464368527310884),(1313,76472970796818191319736488),(1314,7121271971551084273725),(1316,53332488708128),(1317,1144032512986611838),(1318,5838979091),(1319,572010485097168925),(1320,1148557008100319422),(1325,468430992672604201),(1327,8523726945),(1328,1013431976379072662),(1329,981897982156210240),(1330,8523227183),(1331,47832111587335),(1333,16912310332),(1334,8389484636),(1335,68726054076475),(1336,68725651284027),(1337,9408965508355497582782),(1338,572024227247915055),(1339,69825296998447),(1341,8560329651540653170750),(1342,35737282355232),(1343,53330676531260),(1344,468430990793490473),(1347,563000535318634528),(1348,3837386693622905561120),(1351,12818202662),(1352,1148545463832150192),(1353,486445941273698372),(1354,129757876101316),(1355,468429892825489444),(1356,56630687973398),(1360,140203236507838),(1361,468430992873545735),(1362,120960709066900),(1363,572025876515348512),(1364,468427692862652424),(1365,108312969494662),(1366,68723839295520),(1369,8412697201091672653972),(1370,896315842521899142),(1371,1148555359436914878),(1372,563007134804754509),(1373,4362469408),(1374,69827377766462),(1375,53332622827552),(1378,119687567288493310613225538),(1379,972895723387936791),(1380,139653009899607),(1381,76170591758970140002320532),(1383,9408978994413287415970),(1385,563000534513369133),(1386,8412679160296561352741),(1387,981902380337037398),(1388,9408947493957323702462),(1390,9408947485158948569250),(1391,468429891281420293),(1392,56631627472937),(1393,113261375807631),(1394,1026939476390346884),(1395,1148538315932745878),(1396,9076798003793396162695),(1397,1144052852139499615),(1399,5838782483),(1400,6789217068525882196125),(1401,106115355779234),(1402,122408425186410819356295234),(1403,121502545199136),(1405,563003286043754525),(1406,9408870925062982385760),(1407,9408848375174713344096),(1409,1130504673687797908),(1410,1837537924649435182),(1411,106113677393948),(1414,572010485164728400),(1418,47834259144711),(1420,9076798001593970114583),(1421,66498484090639526938181777),(1422,17114833101),(1424,9335079445721628950732),(1426,468427692862636064),(1427,4362485782),(1429,130307430326404),(1430,6510207008),(1431,3837386691975785865248),(1432,1026906485336866881),(1433,56629211316271),(1437,1765472083670319150),(1438,1819512527936544812),(1439,68725651431484),(1440,563017030878896181),(1441,131407076188294),(1443,119859250946199),(1444,8412544059460740776068),(1446,122601385640006),(1447,1139534415279980692),(1450,6789194545579271716903),(1451,74357424381469331744276614),(1452,6198763614035793461288),(1454,1013416031379685512),(1455,118209849221256),(1456,972878685320413319),(1459,1044961022799421613),(1461,129757876101284),(1462,1108004270018969750),(1463,815243901531111464),(1464,1148545463832297670),(1465,140204712665245),(1467,120960776290373),(1468,869299194305118383),(1470,139104060448956),(1471,1134986279256858705),(1472,1013431976714764481),(1473,7268863942938726662278),(1474,139100570427549),(1476,128108541542441),(1477,140202632265903),(1479,53332622934045),(1480,53332488675357),(1481,123709823795381),(1482,56631157809239),(1483,12684107808),(1485,68723839320093),(1487,562985691106394148),(1488,999917878962151559),(1491,1139548160517439645),(1492,9999712309),(1494,103912372183072),(1495,562979093835128852),(1496,7121271967703197057160),(1497,9076770979996205965462),(1499,5152341173534926822957440892027030),(1500,1135026966690889852),(1501,118761350340756),(1504,9408879927867479834831),(1505,68723033743380),(1508,9076798002144061571207),(1509,1013428677844263047),(1510,10134478898),(1511,6510092336),(1512,10133946418),(1517,139104127328388),(1518,572025878663061569),(1520,292763116192899092),(1521,139102718148765),(1522,16980304029),(1525,1130525566757953671),(1528,69823350931504),(1530,140204712960188),(1531,7563957791726800871560),(1532,1148557008569802909),(1533,103908211408928),(1534,140204712763580),(1535,631406847849362325410199158806),(1536,1139538264174731440),(1537,139103322169525),(1538,950360688592978068),(1539,123709958062225),(1540,123709823779009),(1541,9408708777335999340706),(1543,140204712976574),(1544,1008926177124515936),(1546,140200484135007),(1547,1013416031782633648),(1548,572025879535558743),(1549,139103322169492),(1550,139652338819167),(1553,563003286044024861),(1554,56631627538473),(1555,12818505781),(1556,454892702778335252),(1557,20771682440423528494610438377968091180),(1558,1013430876867526849),(1561,69824827506767),(1564,1013411081966747783),(1565,9076870067985174806567),(1567,1148524019194282141),(1570,468400752277356561),(1571,9999654948),(1572,981897982156013608),(1573,125357211328576),(1574,6308945939),(1576,972880885954551968),(1577,9076870068535266394247),(1579,56629010014249),(1581,9408979010356273127603),(1584,2576175541549621358745259415650348),(1586,563009333223759925),(1588,563000534983155748),(1589,8523137046),(1590,69825901010985),(1591,1013416031379587205),(1592,2150098845719558045365482201071620),(1593,1148555359906750654),(1594,69827377856604),(1596,6198808639032118452264),(1598,6912983127),(1601,7969822190144960209031),(1602,454896551270432809),(1603,1148557008704381135),(1604,140202632265839),(1605,83019436843090),(1606,572024229798355023),(1607,32947139744644019507281964),(1609,68726724976693),(1612,262474118076930293647676858374),(1614,562985691710447648),(1615,2150158270771006118245676999884844),(1616,1008892638194090080),(1617,6912925761),(1618,9408965512753544028359),(1619,981897982155915292),(1620,4612109407376003186714),(1621,454899300049502253),(1622,123705862881296),(1624,1067410293070004260),(1625,9408848398821059182736),(1627,490925348289396781),(1630,9076843046387410395302),(1632,1062963875161702575),(1635,14905541226988338266156),(1643,9408979014204631015586),(1644,864770299802665024),(1646,631421359682109179315149471888),(1647,125908712800453),(1648,9408979015856448610466),(1650,126456722956352),(1651,1076487319165960318),(1654,17614380569785721819540063253036343300),(1656,2576128490155799620174094575067180),(1664,126455917649972),(1665,15302156393),(1666,124809201172684),(1668,572010483352510493),(1669,1139532215585407016),(1670,9408979015305954599074),(1675,1067474072463098061),(1676,14905446628856040898589),(1677,572007736318550042),(1678,262463237855265752723526688774),(1679,125358352932996),(1680,32989308690452),(1681,1139516821281841314),(1682,7268485594932174037033),(1685,51683154124822),(1687,69822545518633),(1688,17614238568165740544017971682778382365),(1689,123155302629472),(1690,35738289045533),(1692,8523538497),(1695,16980385952),(1697,55529364168745),(1702,262474118261451777580300820486),(1703,56628405936150),(1704,6913007703),(1705,106115624304809),(1709,6308945990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732225 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181c5dc80f50505 0x214a141c8370ba6 0x1564141819b132e 0x2ee427080f50f72) (w 0x15441b85d30c0e 0x47c35b87fc8507 0x4dc2b686f31056 0x147427080f50262)) (q (w 0x19d602a88370b42 0x1ff43b5837f0609 0x215433a819b0332 0xa0e41b87d30506) (w 0x21aa33aca130ff9 0x19d442a8679194a 0x1ee40cd85ad063a 0x1e24291876b02f2))) (q (q (w 0xc8c21f882b0aaa 0xc743218136863b 0x127c2aa8ba11706 0xa0c21f882b13a6) (w 0x2ee42d0851d00aa 0x20dc27085d30c0e 0x16ec09b405581ea 0x1ff2141c0f50612)) (q (w 0x1bcc415889d023e 0x4dc628856d0646 0xc7602a80f50262 0x22ec44480ff0621) (w 0x11fc297853515d6 0xf442b9856f164a 0x29c4e9849f09fa 0xe7c415829d052e)))) (q (q (q (w 0xddc0c1889d048e 0x1f4c2a68819109a 0x15418387fd0506 0x22245754283863a) (w 0x127c27e856f0a5e 0x1ff4123882b014e 0xa0c0bb8055060e 0x1d4121876a8623)) (q (w 0x15444e83231182 0xc4409983770fa6 0x13ac027407581ea 0x127c01a8acb00fa) (w 0x1a5c41580a713a6 0x1542b18197031e 0x90e07a81330506 0xc4412180750ff9))) (q (q (w 0x3a4374813280eb 0x1d603a80f50612 0x274c08883231705 0x3d4123882b073a) (w 0x5dc3fe837700aa 0x90e1418075023a 0x29c27e8b7f0ae5 0x90c0cb811f1056)) (q (w 0x4740bb805501ea 0x301203ac28300ea 0xce07a868f0066 0x15418382470ff9) (w 0x90e03a84dd1056 0x1374415824700a9 0x47c415405580ea 0x1ff412180f509ba))))) (q (q (q (q (w 0xe8202ac07500aa 0x47e191807582ee 0x1d4a121c38b10f9 0x129c4f54283860e) (w 0xc12188c4df021e 0x173c549431d86ee 0x129e57983bc887f 0x99e13384530c35)) (q (w 0xe4630183910629 0x15bc495814d0ae9 0x53629c84ff1a36 0x18aa229c5390951) (w 0x1f8a254c91b10ee 0x148e30e86270ba2 0x8222a6c3e51551 0x25cc0dd85831876))) (q (q (w 0x258c17f41bb8bbe 0xf761ee84ba8aeb 0xe8a2d0c183127d 0xaf22d6c7230e8a) (w 0x1ac56f42bd810e 0x125c5a686d48b77 0xf8c0dd46038cd6 0x1a8a035c5bb00d6)) (q (w 0x1814136827309ea 0x22ec1bd8a89073e 0x1c8c39d8aad150e 0x9ce17485728377) (w 0x1a8a174c4e10951 0x12a6282856b086a 0x1f722ddc3750db5 0x1fec50d46078a76)))) (q (q (q (w 0x1fac3038d5b07c6 0x181e3f080150fba 0x31341c0834b0481 0x14ec453868b0986) (w 0x1f8c33b806b0216 0x1f743038523184a 0x1f7c3ec87e5002a 0x1f7c43887eb0f7e)) (q (w 0x148e00a88f28697 0x148c3f485e10695 0x1c5c4d1434b8f7e 0x5dc28485688a47) (w 0x15340308571161a 0x3fc1a581fd116e 0x148c48283e5098e 0x1a042548bdd029a))) (q (q (w 0x1f6442e83891832 0x14e447987e90fca 0x11e43ef80150fba 0x12a460c8523120a) (w 0x1f9442e814d0712 0x2f7434085390fb2 0x543ee88f30fd2 0x173453d414d8fbe)) (q (w 0x543ee814d1a02 0x1f5a0a6c38b0fbe 0x1e4c61f8523848e 0x1dd40a687eb0696) (w 0x23cc3f487df0a12 0x2e443ba454d897a 0x1fac1a58793187e 0x148c2a687df029a)))))) (q (q (q (q (q (w 0x543ee414d8fbe 0x179c548414d829a 0xba40a6434b8582 0x23cc2d3815485d3) (w 0xba40c882450fd2 0x137c3de4155829a 0x1a62122c14d11e6 0x1f5c0aa87eb002a)) (q (w 0x556270814c802b 0xde40f285d7058d 0x8c402881fa858f 0x17a40e585238452) (w 0x13dc315454d856e 0x1fac12287e902aa 0x541ca88db05d2 0x5d200ac14d0ac6))) (q (q (w 0x111c048414d8a3a 0x8dc1578a39016a 0xd5c4c181e08123 0x307446f41558582) (w 0x235c41083bd02eb 0xd5c0aa83b5159e 0x290a0aac7a3060e 0x13f40aa41e1916a)) (q (w 0x104183835703c2 0x1020aac7a311ae 0x91613d81e18336 0xd4c16086fd1279) (w 0x138439e87aa84f7 0x17a407a804116ba 0x7841dd828f04f6 0xc1c3d18245129a)))) (q (q (q (w 0x16fa0f0c2c102aa 0xe1444b8571049e 0x284c2458a7711d2 0x9161bf8183073e) (w 0x26ba127c1df0b79 0xa0c00a427b8ab2 0x16242f184ac851f 0x2e02174c6770c4e)) (q (w 0x111e287839f8aa6 0x52245c94d0029 0x10dc4a2435786ae 0x154c2ac8ad6886f) (w 0x16242f18b66895b 0x16e626d85b88ad3 0x24521a1c34314cd 0x14641ee45bd906a))) (q (q (w 0x181e08886468b7f 0x15b21e3c3c70029 0x206a08dc1230236 0x12a43f6456d85a6) (w 0x18ae340859310ba 0x18840f4894b04fd 0x9fa321c38904ee 0x9dc31081e914ca)) (q (w 0x105c25d46478712 0x1b5220bc4fd0d42 0x9d41f8406f80de 0x9d616588830602) (w 0xfc63238c8d1175 0x1e33c855b000d 0x186a33acb831301 0xd0418a444f889e))))) (q (q (q (q (w 0xd640a4815e8d0f 0xc5412a82e68293 0x29144954255867e 0x28c410469790ba) (w 0x1ade05188228d33 0x2d020fcc1f90039 0x34c20b46e78cae 0x105e0dc8a3f0f36)) (q (w 0x1ba631983f508a1 0xb8a37cc3390e1d 0x6e447246fd8dce 0x1c2c27e87b68e17) (w 0x189c3348c728e17 0x18a41fa85c48e2f 0x1c76132861a8b8b 0x2aca396c5311a55))) (q (q (w 0x25541ee473392ce 0xcd450743dd8026 0x4341f584c68e77 0x1cfe19a889c87d7) (w 0x2cf408680270dc1 0x2bbc17082e31956 0xb2c001891d0602 0xbfc2b68302821b)) (q (w 0x18cc190456d8006 0x10261f184088643 0x523a2c3350b79 0x302c4c646758cea) (w 0x12840b042b98572 0x19be3378ae482c3 0x24223a7c5290ef9 0x31e43e947598026)))) (q (q (q (w 0xcec3be47658f82 0x643ac47718fe2 0x1dd61368c988eb3 0x7e23c8c3251931) (w 0x32dc35241f985b2 0xdbc2dd42d9867e 0x1e4e68586b28b77 0x31221aac3550029)) (q (w 0xff43e3479b8ab6 0x1ea666f84b28f4b 0x2d84087868f0e5d 0x63c077823d026e) (w 0x11b448547b3893e 0x1ee633c855d10d6 0x127c3dc809f0f25 0x1a3405187c70cf2))) (q (q (w 0x14bc5c7409f8f1e 0x26023c9c7d30a12 0x19e424f8bc9142a 0xdb443d86a68f73) (w 0x2b2c25a84ed0d9e 0x52c2b18341142a 0x127c26980ff1792 0x1eee3e985090cf2)) (q (w 0x21841a9888f1705 0x2b2c25a84ed0d9e 0x1ee43dd801516de 0x52c2b183950f1e) (w 0x127c33c8bc9013e 0x13b63ea809f0f26 0x1b7437d86010e4d 0x1a0c06a80d7162a))))))) (q (q (q (q (q (q (w 0x1a9c50786a90caa 0x35e165834115a6 0x1bee04f83d90fa5 0x35c353845712ed) (w 0x1bec3e344578682 0x64a276c7d509da 0x13b426e87c707b2 0x1a94168834489db)) (q (w 0x3fc50482ff1106 0x22440f483e315ce 0x18343e5875f034a 0x92c1ca87cf0bfe) (w 0x1b3c1b6878f0c7e 0x1b2c30e80dd0f9a 0x17e21a2c6790d26 0x55c14146fb8b1a))) (q (q (w 0x1bec3e581d304d2 0x5415d83590f1e 0x129427d878f0c7e 0x2dcc3e983450d26) (w 0x137426941578ee6 0xdb40ab888301fe 0x19e425286930d9e 0x22dc623816482af)) (q (w 0x6c41ca8869031e 0x184c1ac808b04d2 0x22e3c7863f0576 0x4665a3811902c5) (w 0x24cc326860d0bd5 0xbba0b1c46307ea 0x1142130c261111e 0x220c00a82610232)))) (q (q (q (w 0xdb40b184d901fe 0x21d436586d10cda 0x55c0458c490c5a 0xd6411d8679072a) (w 0x1e3c31f82bb0ee6 0x312426e83da8117 0x19fc4a441198886 0x31220abc6cb0c9a)) (q (w 0x4640ab862d0a4e 0x2dcc27e86790fa6 0x4663c7863f0576 0x4620abc0ff1105) (w 0x22e3b9808b0a2e 0x127c08cc0ef1775 0x15742ad8c4909ba 0x52045c7730116))) (q (q (w 0x13b404541638cfa 0x31f40f6408b8faa 0xe1c25487cf0f86 0x131c34582ff0caa) (w 0x21fc02684c30e5a 0x2dcc3e9853b0216 0x13b43b9808b0f8e 0x156414f408b8faa)) (q (w 0x22820f6c57f0b02 0x154c2bd42618116 0x7b4243829f1892 0x9840cd81ed9236) (w 0x22e04587c90faa 0x348c1db42618f4a 0x15942d642698776 0x1504122428388f2))))) (q (q (q (q (w 0x5c458e879a848b 0xbbe33c878f0b4e 0x1dcc3e0876510b1 0xd140cd89b0868b) (w 0x127c4fb80990a3a 0xa7c25a409989ba 0x26624f84df0132 0x3bc1658baf0ee5)) (q (w 0x26604c80d31166 0x52228c5f70029 0x43c5ac40fb81f6 0x65c098813716c2) (w 0x13b624688ea894b 0x13ee3048cdf1529 0x13c631784f10d99 0x2b6212855b0159))) (q (q (w 0x16fa16bc2d70029 0x2132212c4e101e6 0xc1c00a45658146 0x4260848014860f) (w 0xcec53145ad8682 0x522f5cca71772 0xbcc00a41c98392 0xbc6178801485e7)) (q (w 0x521a4c3490029 0x3d400a435386a6 0xbd617a801481eb 0x5217bc2f70029) (w 0x3c400a40e181c2 0xc26184801481e3 0xdaa0e6c1cd0029 0xb5400a436b85b6)))) (q (q (q (w 0xd3e1a7801485ab 0x520e7c1cf0029 0x75400a41d383a6 0xc3616d830c83ab) (w 0x76a0ebc2db03ad 0xd8c00a41db85b6 0x17de47a801486c7 0x52336c9c30029)) (q (w 0x25e400a467d93a6 0x1d7e48780148df7 0x523c9c98d0029 0xb6c4fd479b939e) (w 0x1ee64cf80148f4b 0x52369c6d30029 0x2bc400a473d8e7a 0x1d4e3a980148f77))) (q (q (w 0x52041c0830029 0x2e4c00a47bd9706 0x1f2e49680148f7f 0x523ebcc030029) (w 0x54c00a47d997f2 0x1b96372801482a7 0x52053c0a70029 0x10400a41c38386)) (q (w 0x1e563ca80148083 0x52074c0e90029 0x2ad400a47dd9692 0x17e62fc80148fbf) (w 0x523f0cc5b0029 0x22b400a47e3917a 0x3b607680148fcb 0x523f4cb850029)))))) (q (q (q (q (q (w 0xb6c40647eb90ce 0x1b7e36f80148fdb 0x52404c84f0029 0xb6c055480d937e) (w 0x33e06780148157 0x52409c8c10029 0x2d9c00a40db81b6 0x3f607e80149037)) (q (w 0x52138c2db04e1 0x15400a42db8ba6 0x174e581801480ab 0x52019c0330029) (w 0x78400a415582aa 0x46e08d801483c3 0x522b4c5690029 0xba441240158572))) (q (q (w 0xeec1fc812c8573 0xe041c3870c87f3 0x2fd441648358dc2 0x35e28480d6907b) (w 0x35c29b84570ad5 0xc28486a70bea 0xd3c17a40d78682 0x13bc0a2434f85aa)) (q (w 0x136c24f87a8828b 0xbae27082ea88af 0x31822b5c3290df1 0x65c14746f98d02) (w 0x1a4c2ad86ca8f53 0x2f6c07b48478cf2 0x193210bcb7d042e 0x16cc4a042b38566)))) (q (q (q (w 0x199c17945b387c6 0xdb46448a3a909f 0xc1c00a48539502 0x52611d8148802b) (w 0x78e0f181070601 0x199c5d9811d12ad 0xfc17b82f5069e 0x19f45728ab30072)) (q (w 0x47607d8161093e 0x20aa11dcc1d10b9 0x1d3c41548658f2a 0x18123a7c3350666) (w 0x18e456b443b8876 0x3d416d84e1091e 0x23c3d487608c0b 0x18143be882b1042))) (q (q (w 0x1e8c245835506ae 0xabc0cb83b28c0b 0x21845bc8248855f 0xbdc17881d305aa) (w 0xc1c07a87a30c0a 0x2374047877c8c0b 0x208231cc7f1031e 0x2174084854109c2)) (q (w 0x554415838b0c72 0x8ec43241098fe2 0x2d741b680911042 0x65c3ce809b055e) (w 0x1d2412481090ec2 0x204c0ea81d305aa 0x3d43d182f705e2 0x1fc4302882d060e))))) (q (q (q (q (w 0x14243df88208137 0x24ac416410989fa 0xc8c30281090477 0xd5c41583550efa) (w 0x208446e8c388213 0x3f43a4823b0a12 0x3d408486730946 0x1df41918605060e)) (q (w 0x26c1ab882b06aa 0x14d4391409b8fe2 0x3f62b9856f08fe 0x65c2b984830ec1) (w 0x16ec37a410982ee 0xd1c17680bc8477 0xc5a05ec1890282 0x129a157c32d0d0a))) (q (q (w 0xaba18bc38d0f46 0x335c120882b0276 0x40436c8ad5036e 0x247444181e303be) (w 0x20043d188270f8e 0xb2c0d6824b06da 0x175c15c86ec8277 0x4ec3be424b8f8e)) (q (w 0xe3c18b848b06b2 0x208209dc1ad0f46 0x1ec2708761011e 0x77407f82270262) (w 0x4ec5d4891d1106 0x27e412f877d1056 0xc8c2458359074a 0xdb40d6838f062e)))) (q (q (q (w 0x9f448e413b8f46 0x4ec322427d84f2 0x3fc1fc42af905a 0x283c0f280d312ba) (w 0x27d4191824b104a 0x1e8c1dd83b70562 0xabc41687c70276 0x4ee41687a30ea6)) (q (w 0xbac41081830135 0x2082157c7a301ea 0xddc09b84e114fe 0x20c0e183230f56) (w 0x1df20e1c09b01ea 0xabe04d817b055e 0xabe15788570135 0xbfc3b080ff0425))) (q (q (w 0xb243a48377060a 0xbdc178881303aa 0x70c3e382af0646 0x20a0e1c09b01ea) (w 0x5dc04d80f5172e 0xc8c15740838386 0x337c22a80fc83ab 0x20ac4fb85151042)) (q (w 0x209c3be87711a32 0x3f627e83951002 0x634109c31d0ec1 0x19b407e84b48563) (w 0x20f207ec0f50136 0x3f42708821048a 0xabc15887711056 0x19cc16a824904d6)))))))) (q (q (q (q (q (q (q (w 0x75417b82f103a6 0x70c0bb80830f8e 0x209c07a809b072a 0x2fd2041c8010f46) (w 0x26e3b8882b0646 0x204464981b90875 0x6cc41a40fd8466 0xb2c50782e10bfa)) (q (w 0x1ed403388348387 0xb1441584c90ec2 0xc8c1dc8bf5052a 0x172408088230386) (w 0x175c62b895d03c6 0xb2c400882703ca 0x2b542ff87ec80cf 0x19fc19182e10d4a))) (q (q (w 0x303c63983b91056 0x19c41289f50c4e 0x19e3e382cb0f46 0x160c23b84090b95) (w 0xa42ff85990c9a 0x1b5c33b80230e22 0x208c56a8c290db2 0x7740ef862705d2)) (q (w 0xbfc17e88250202 0xe3c1258c5703c6 0x1f1c033836d0752 0xa3c09d82cb0616) (w 0x1ae440087a3104e 0x77c56a86d880cf 0xdb41c782fd05d2 0xb2c3e38801104e)))) (q (q (q (w 0x20ac33f88f88387 0x78c0e18c0f18e6 0x70e31387c70596 0x70c0aa86391055) (w 0x1d840c7877d11ba 0x70e3f88067032e 0x17fc32684770ae5 0xed41b682fd1052)) (q (w 0x74e18381551056 0x1e8c0e987b915e5 0x30aa0e9c3070106 0x122c35386a904d6) (w 0x2b8430e81d30646 0x1424273832f13d2 0x554041882b1046 0x20043d18827060e))) (q (q (w 0x20d20e9c7c703ca 0x40436c81b3036e 0x315c4ae81e3070e 0x20940f281d30596) (w 0x5dc40088270386 0x19c0c7877d11ba 0x1f1c2f087c70fe2 0xd0428486a88387)) (q (w 0x17fc670882b03a7 0xb043d18a1d0bce 0x6b436841d583c2 0x13f429786170467) (w 0x120c08485711056 0x23740cb87610c72 0x2452125c7f102ee 0x6c46a9826b8646))))) (q (q (q (q (w 0x17a42a68523035a 0x7540f082c10616 0xa3e033818f0efa 0x20ac27e863b110d) (w 0x6c431c81090a46 0x69402581e90db2 0xa3c41185cf0b0a 0x2094125861d0c5e)) (q (w 0x78416082cb03aa 0x1df43b081c30616 0x19c46e818f032e 0x19e3f88801104e) (w 0xcd43e2851d106d 0x70e221852c834b 0x1d620eac5011a61 0x2562125c4a30942))) (q (q (w 0x324c1f8428f83ba 0x1a0400182cb0b26 0xabe63a84ff0a0a 0x22a158c66315b1) (w 0xae60c987c11356 0x25e04b847b0151 0x312420782850f41 0x1a421783d50902)) (q (w 0x1a0c28184e88153 0x2a445d88f10932 0x394034807f012e 0xdb455687090dd6) (w 0xe743ab826f0542 0x7b40bb81990742 0x1f244508d390faa 0x64c15c833b1846)))) (q (q (q (w 0x1a63b987c30f9e 0xf9c08a879f0689 0x1e3c3ea808b03da 0x5dc50b87c080ff) (w 0x25e3eb8d3f075e 0x1fc04b80990fa5 0x147425a407f8ee6 0x1fc24f80ef012f)) (q (w 0x22c1a2407f89b6 0x1f1c05181931356 0x26ac3ea409980fe 0x64c04c814d0ab2) (w 0x266244807f0f8e 0x33c2054ca270fa9 0x1f54495850b0a06 0xe74150836d0dd6))) (q (q (w 0x1f043b28185006e 0x1dcc22a87c30f9e 0x121c4d68068806f 0x16b2072c07f0f8e) (w 0x66c07241158646 0x1f1c0c980a3006e 0xde04c875700fe 0xdc28e81950515)) (q (w 0x2a450187c08133 0x64c01b851d0132 0x98201bc07f0f8e 0x26143e0409980fe) (w 0x1f1c0c986810132 0x2ddc202409980fe 0xa143e687a107d2 0x11dc2468c490496)))))) (q (q (q (q (q (w 0x2643ea8037053e 0x1a2054c07f0f8e 0x2a42bb852f0322 0xdc14f807f0f8e) (w 0x138404c87d503da 0x11e02386e2806f 0xdc3e482470571 0xdc44e87c880d3)) (q (w 0x1fe04587c1066a 0x1fa04cc5410709 0x1fe01b87c910e2 0x2a633c88710fa9) (w 0x60c1bb8bfb0239 0x444087872f07be 0x19f426e80370f92 0x2eca072c0690f8e))) (q (q (w 0x58462480e50152 0x13745dd80370f92 0x1a43e3849f01ea 0x2c9a054c7c100fe) (w 0x195c3ea888901fe 0x2b2c353892b09d6 0x1a6c3e080a90eca 0x137421e80f5014e)) (q (w 0x127c01b87c900fe 0x132a054c0690f8e 0x1ecc25287570252 0x3d421e80a9060e) (w 0x127c01b87c909ba 0x1fe03f80690f8e 0x912054c5271635 0x1f1a072c7c30f9e)))) (q (q (q (w 0x1fc3e9806917ca 0xbbc2d38d0a823b 0x3943e441938faa 0x1a43e38193006e) (w 0x2f22072c07f0fa6 0x22320c9c111176e 0x28540c986610b36 0x127c25a84b3007a)) (q (w 0x1f0426e83c1013e 0x1a43e3803701ca 0x12ba01ec07f0fa6 0x22c01e806989fa) (w 0x4743b980e50f82 0x245201bc0370f92 0xe2c500403d849a 0xddc441407f8c3a))) (q (q (w 0x45c1ce408b81fe 0x151c2a78418813f 0x45e0c181ba81cb 0x12648e80491105) (w 0x45e29a853f022d 0xda08ec51f11b1 0x19ac3df41938616 0x1df20ddc51b0d66)) (q (w 0xebc05187f110b2 0x6ee0dd83630646 0x9640698be10ef9 0x7b61e884e1169e) (w 0x2e9c270866b11a9 0xb8c3be832301de 0x2202125c5ff17c2 0x92c069851b09c2))))) (q (q (q (q (w 0xb2c0f6843f0bfe 0x1adc1d785670376 0xb7c65886b48497 0x12438142618646) (w 0x2bc1bc826d04df 0x112c56b8c87105a 0xebc2b3800308b6 0xdd41e940af8c2a)) (q (w 0x2ec23388830dfe 0x2ba002c2cb000a 0x98448a80050382 0x27dc33584a112de) (w 0x34c28d84e1169e 0x7b44138cab03fa 0xb2c1d785db0ace 0x2f843f7877c815f))) (q (q (w 0x159c0dd82cb015e 0x2be12586b7075e 0x18d417d849b1531 0x61415241ed8006) (w 0x29340ec86d70e2a 0x7b42ba839d0736 0xc59984bf07d2 0x159c40b80ae830b)) (q (w 0x2be1d781bb0596 0x1d820ddc51b0c6d 0x6ea0ecc2a30d56 0x7642708d3f023e) (w 0x2bc01b85670146 0xfa442940af875e 0x6ee1c08884823f 0x7661c489c91239)))) (q (q (q (w 0x1a9a018c0311301 0x2cb410541ed92be 0x8c023424b87fe 0xa6a011c40f080a) (w 0x164c663404786f2 0x177c38542618712 0x22d45d6882c8517 0x34fc28d81771132)) (q (w 0xebc3f880af0537 0x193430e86c0853f 0xebc14d87f08543 0xae6033882c8537) (w 0xc1c04181e10dd9 0xbf40f2890483c3 0x14f41b685331402 0x6c412783b30d2e))) (q (q (w 0x1ee440482c915e6 0x31d41918601101a 0x1e8c41380031256 0xc1c041882303c2) (w 0xae4020803701ea 0x1df20f0c563072a 0x20c27e85090bf2 0x1062b18041060e)) (q (w 0x1ae4020817503c1 0x20aa020c3950572 0x1f72020c04102aa 0xcc369811301d2) (w 0x13845ae813116c2 0x10441088dd01ea 0x10618383950106 0x20e41c586810541))))))) (q (q (q (q (q (q (w 0x20dc27584950d9e 0xec41d3852d06ce 0x213c1ab871d032e 0x4dc5ae85f70ba6) (w 0x34347803f0f7a 0x137407a830715ca 0x29c33e8449093e 0x5143e5403f8082)) (q (w 0x1ef41e483550692 0xc1c33e80a7084e 0xd5c296415581ea 0x13c5b684eb0fca) (w 0x4cc11e819b00a6 0x3d4183811116c2 0x29c33e844909ba 0x5541ef803e80a7))) (q (q (w 0xfe020867d00a6 0x1cc20bac231006d 0x176c3a5803701b6 0x36e2e685d50bc2) (w 0xbc20f0c5d30d99 0xb0401b42318ce2 0x73e0e780368543 0xc1c029803302a9)) (q (w 0x1db4047878a82ab 0x55626e815485bf 0x102174c1030f5d 0xb5c179415582aa) (w 0x24ac16f40e181c2 0x2b2c0cb84eb0c7e 0x17dc09b832306a6 0x127c0298675087a)))) (q (q (q (w 0xc1c21380a709ba 0x55407a869b0ac6 0x19d201fc03f0082 0xc1c07a84dd00a6) (w 0x10401f805506ae 0x1060cb8c82807f 0xed41b682c91029 0x1fac18382d515e6)) (q (w 0x14e01f88090352 0xfa0aac3fd007d 0xb40a942ef9592 0x5401f83fd060e) (w 0x12f408986d30036 0xc1c0988b61007e 0x1f200ac4e10336 0x2d74270803316c2))) (q (q (w 0x5600a819b060e 0x12f418380e90225 0xc1c5b08131007e 0x5627080150336) (w 0x1ea4317898919b9 0x14c1a9848b10c2 0x275c3d740e9802a 0x2bcc07441138206)) (q (w 0x1ae402983490226 0x44e20f8cb281d3 0x186c2cf884f03c1 0x2e2c20f81130c9a) (w 0x122c43087a90c5e 0xd5c1a9803f097a 0xc1c074801500a6 0x109c029834915e6))))) (q (q (q (q (w 0x1dfc0bc876281d3 0x21740ac41138252 0x1e4c177836d183a 0xfc25e8307084e) (w 0x14c1ab805506aa 0x5660cb80e9002a 0x30740aa8afb0f15 0x1541aa803f097a)) (q (w 0x44c07482ef06ae 0x14c1aa801502b2 0x1cc01b401581ea 0x1ce290877a80a7) (w 0xbaa074c1ed141d 0x217c16f411381de 0x5545bf857082ab 0x6e45d8803682ab))) (q (q (w 0x56642088b10362 0x283c1a089430ea1 0x2c1a0acc01502b2 0x1aba0bcc8371786) (w 0x5dc0aa81e197b6 0x2bac2a082de83db 0x7b60f681e105d7 0x784177cbc3106d)) (q (w 0x34c0cd81ed160e 0x8f44448beb002a 0x44409a81330082 0x250c3b341e18966) (w 0x315c454803683db 0x7b402c80150716 0x181c0b9815507c2 0x221c0ac40598a5e)))) (q (q (q (w 0x157400c8cdf0896 0x10411e8059000e 0x34c09a819b02ee 0x14bc25981110266) (w 0x19e402c415983c2 0x10411e81590186 0x44409a819b02ee 0xbba02cc1e10966)) (q (w 0x2c1c00a813301a6 0x56608881350336 0x30441cc8d17110d 0x24720b9c0070aba) (w 0xfdc239805f03ba 0x20e41c583c10ac2 0x4d40cd815902e6 0x16202fc0150222))) (q (q (w 0x5dc297805f15ee 0x55202cc111026a 0x145400c405f85d6 0x17c0bc41558a4a) (w 0x22245d081e102aa 0x10411e801500b2 0x34c09a819b02ee 0x24e2020c1110266)) (q (w 0x1fec313809313ea 0x262460840598bc6 0x245a02fc0c50bc6 0x1bbc06c8b070202) (w 0x20cc40883410db6 0xc8c1658c290372 0x110c32640d99a86 0x6b460886190c2e)))))) (q (q (q (q (q (w 0x27d433c895b0b4e 0x55631388470f4e 0x1ac12787b501b1 0x1ae0dc85e10596) (w 0x15743ae866901b9 0x179c2228c1101b3 0x1e9c4fa8a1d0696 0xfa0acc627108e)) (q (w 0x12f401b867700d6 0x17c4178155106e 0x189c423815913ea 0x221400a403f8f4e) (w 0x17e01f882106da 0x774035c10b0d15 0x14bc0aac46b138e 0x2084313805f1542))) (q (q (w 0x1a4c550855f007e 0x189c33b805f0d9a 0x9b4381403f807e 0x56623084d680bf) (w 0x9c11641738856 0x96a0f0c04902f3 0xe7c35841ed8306 0x12da116c50f09c2)) (q (w 0x1d240dc84dd188e 0x1cc41e483cd0146 0x18f45b5425b806e 0x19ec4ee85c311de) (w 0x9417484df0336 0xf240d58aab079e 0xc1e2f182e885d7 0x30b2175c3c905d6)))) (q (q (q (w 0xf841e480250a32 0x1cda175c2eb1a3e 0x941e443179356 0xd1622484411812) (w 0x18b42bf83ab0b39 0x12ac2fd85590dd6 0xd141e482391812 0xa141744349875e)) (q (w 0xf241a48487085a 0xebc18b4345868a 0xd143a182eb0e92 0xda175c3c9004a) (w 0xc8c1ab85e71006 0xf4416288d30de2 0x179c185890c862f 0x7a1a2c2e9004a))) (q (q (w 0x65c39b8165022a 0xc8c0698755062e 0xdc6428c2913be 0x340c224844d068a) (w 0x109c26e82cb07c2 0xf443a4802505d2 0x1cc4175874d0792 0x277c0548754822b)) (q (w 0x63c077832307c2 0x1d344018341003e 0xd1401b85dd05d6 0x1cdc21383d10e62) (w 0xf2401281150146 0x101c06588ba8153 0xcfc115806103b2 0x1cd406d82c11926))))) (q (q (q (q (w 0x13fc18a82830e52 0x178401b8c750a0a 0xf441df872b0baa 0x1a04175874d0356) (w 0xf3c555894f0e6e 0x2a41e483710bfe 0x16341b040db8b9a 0x36e1e480db0152)) (q (w 0x10640d080bf0045 0x141427f828305ba 0x117c2ff8c75062a 0x109c4be8b6b0d02) (w 0x1634081802505d2 0x2aac1e883bf0e56 0xf2405482eb0e9a 0x1c841f9402381b6))) (q (q (w 0x1c9c207840508a6 0x141427f82831176 0x117c2ff8c751926 0x2dac01b868104aa) (w 0xba41a2842712fa 0x1cac0118103004a 0x36c55583d1077e 0x1d3405483c90b1a)) (q (w 0x834174402385d6 0x8e05483c90046 0x3da054c0a30e91 0x9143a640db8046) (w 0x8fc3a1872b01b6 0x188c39b83bf0f2e 0x311c4c040db8e6e 0x109c0dc862309ba)))) (q (q (q (w 0xdc01181af0e62 0x36e06d8737068a 0xdb40928b551239 0xb8c1918d53077a) (w 0xb0418588b10362 0xb2c39b80db04b6 0x16aa07bc0d3002a 0x34c07b86090f1a)) (q (w 0x28c3a484dd1302 0x1cdc01183cf002a 0x1cd41eb873681ef 0x3de39b80a901ee) (w 0x8c07b867d0151 0x6c06d40a98e6e 0x3de2ab84ac81b7 0x46a07cc0f907b9))) (q (q (w 0x106c06441158242 0x2b633c80ac8193 0x323a08dc38f16f1 0x8c36f41218bde) (w 0x686310837282cb 0x2420d7c5f11209 0x52c1384091851a 0x8fe19a86fc841b)) (q (w 0x180a12ac4e30d79 0x1a0453a425b8cca 0xa0e0db893a84e3 0x71a146c0031069) (w 0x105c38541c7882a 0xad615a80368583 0xda15bc2b7006d 0xaa401b41c98392))))))))) (q (q (q (q (q (q (q (q (w 0xafe15f80368553 0xda16ec5e9006d 0x179c01b42eb8bca 0xb0e16180368617) (w 0xda107c20f006d 0xaac01b42ad855a 0x1ee03d80368557 0xda03cc079006d)) (q (w 0x73401b407780ee 0x7be0f78036839b 0xda0f8c1f1006d 0x72c01b41f383e6) (w 0x7460e880368397 0xda108c211006d 0xc2401b4215842a 0x8a611480368613))) (q (q (w 0xda113c227006d 0x8ac01b422f845e 0x7de0fe81f6806f 0x1f20ebc1fd03ad) (w 0x7f4186407d83fa 0x3dc635874283fb 0xf2c26a886301fe 0x8ae25e841d079a)) (q (w 0x31ac42f80ff0861 0x5bc1c383fe861b 0x25743da81690702 0x5a60f282cb18ae) (w 0x5a20b7c4ff1491 0x2a418bc3bf0e56 0xc3433c8742868b 0xd143a684db0456)))) (q (q (q (w 0x1d2c0f284230152 0x8c33e82dd0bc6 0xc360e785a88457 0xd1627e89691161) (w 0x15cc23f81170add 0x16843a187fb0e96 0x60c1e583bf0e56 0x4e208bc0a902ca)) (q (w 0x4e625e867901ee 0x1d0c18a84510bd5 0xe5408b874d0272 0xf341e580a90d36) (w 0x17fc2118429083a 0x8ac1e780230b4a 0x45c00a8734822f 0x16a413181d6822f))) (q (q (w 0xf3c08b81658b4a 0x298208bc22b0046 0x1d34297888301fe 0xf2c1c58abd10ba) (w 0xf3c011822b061a 0x15a131c1170152 0x64c43443158796 0x8bc0c987348693)) (q (w 0x257444181dd06ee 0x1ec26e84d501fe 0x14bc4a187550586 0x8c1868679062a) (w 0x45c09c8c11079e 0x108c21483cd0456 0x1fec3a585d5083a 0x10a443185610796))))) (q (q (q (q (w 0xc562b184dd0846 0x19ec3a182af0e95 0x16942ff83150cf2 0x8c18680a90e56) (w 0x1d0a157c22b079e 0x1fec33d85c100fe 0x1d0a03fc0a9079e 0x1d2c2ea82630272)) (q (w 0x10741e683cb00fe 0x45a03fc74d0456 0xabc03f41398bc2 0x1b24431407f8272) (w 0xc6432483930d8e 0xeec1de87a50e3a 0x1cd415081930336 0x19f412c801f041a))) (q (q (w 0x1074054869b0046 0x2aca09cc4df00fe 0x3044047801f01de 0x10741e680a90272) (w 0x137403f84230852 0x30631080c08273 0x5d2115c2dd0b51 0x8a2092c125024e)) (q (w 0x53c17481930616 0x40e0d481ab0206 0x7ea093c9f30e91 0x49a0a7c5af046e) (w 0x8c0a781db0cfa 0x14b2093c1dd0e62 0x164406782d50f76 0x19b20a7c69b09c2)))) (q (q (q (w 0x8c054814f0b22 0x10a420e83cd0362 0x31d20a7c1a90492 0x1fec2ff8743068a) (w 0x1cd400a81db0532 0xf3c01180a9029e 0x10a41e583cd0362 0x12120a7c1a90846)) (q (w 0xdb41d98915031e 0x1cd40d5c0a9123a 0x2a412f81c90b22 0x83c10881dd0362) (w 0x8540f8814e83f7 0x6aa0a7c1fb0422 0x2a42c8873504d6 0x6ac0e781268357))) (q (q (w 0x7740d8814f0e96 0x2e7a093c20f0422 0xcbc384414f8dce 0x5e405d85090dba) (w 0x245450781c1037e 0x6ae15083488177 0xcd41a08735003e 0x11410141fb8152)) (q (w 0x1d2434184dd1176 0xefc54c865f14de 0x17542c28ab90e56 0x142436b42038152) (w 0x84605f8b3f041f 0x1cac1df80bb0405 0x70410880d3037e 0xb2c0258a0f122a)))))) (q (q (q (q (q (w 0x12e05485d50b0a 0x12c13e81e90b6d 0x1d342ea85c903f6 0x240c3a440bb8b0a) (w 0x540dfc67d0e6a 0xf3401180bb02c6 0xb9a05dc74d0152 0xdaa101cc691222)) (q (w 0xef41dd82118632 0x2a210ac2590336 0xc7c0af42638d52 0x13f413183230766) (w 0x7c077818f0972 0x23410a874d03a6 0x64c150822f00f6 0xf34214814f0e6a))) (q (q (w 0x49c0e585ff0c16 0x8ac2d281a90362 0x1a6c1e7802305ba 0x150434b408d8152) (w 0x1d0c0c982a1031e 0xd040fd8735003e 0x1d2a093c0a9066a 0xf2c1e780bb16e2)) (q (w 0x1d2427e8b0c829f 0x57e011867b0972 0x306435f85430e91 0xf3c0af85c10c3a) (w 0x2a434083cb079a 0x174409c874882bf 0x24d43a587310c3a 0x23c00f80ef02be)))) (q (q (q (w 0x2a434d814f0e86 0x107424a808d0e62 0x1d5424184230ac6 0x49c12a88ba8273) (w 0x8c39583bf065a 0x3041c88423083a 0x32342c285db1572 0x2ec3a180a90d02)) (q (w 0x12c2b1808d0e62 0x2ec3a186810182 0x2a42b1874b0b0a 0x12e04687310bb6) (w 0x11dc05b82670ca1 0x7c077818d02be 0x1d0c161807b11fa 0x12c185814f0272))) (q (q (w 0x158c04687310d36 0xa84081404b8152 0x28f43aa408d804a 0xa5415082c30e6a) (w 0x1d3412c801f0682 0x2a4011808d0096 0x1d3412c83ac816f 0x2ee04680230096)) (q (w 0x1ac407b86790285 0x8541dd8c270e92 0x2ec39a81930336 0x1074025874d016e) (w 0x1a6c011808d0796 0x23c3aa404b8152 0x66c0cb801f0e9a 0x1d5205bc0a9031e))))) (q (q (q (q (w 0x6e414a82c5188a 0x60427940bb8096 0x3bc3a684bb0906 0x88a060c02304b2) (w 0x52428b8527010e 0x7c37481ad0182 0xc8c1a0874b0772 0x34c14584bb0b92)) (q (w 0x12c01180a90ede 0xe8a043c74909ba 0x9643a6853d15ea 0x1c34387801f0e8e) (w 0x17241a086a10c02 0x93c14582c11022 0x21c3a186810b26 0x1cac1df81b90176))) (q (q (w 0xb2c02580a90046 0x21e3a484dd016e 0x1cc408b830702c9 0x12c1e78023010e) (w 0x1c2c39840878e92 0x1cd4012833500fe 0x2a43a484dd010e 0x1d3203fc04b0bc2)) (q (w 0x13840148421041e 0x1edc173865d059e 0x6e4642870b1006 0x244411f40878152) (w 0x6c42d585ff18ca 0xf3404387310406 0x8c39a8025066a 0x12c2f080a9079e)))) (q (q (q (w 0xc5c3a540b780fe 0xf3c01181650bc6 0x33b205dc0a90096 0xb9c1718999036e) (w 0x7c25b834101a6 0x2ec3a6825909c2 0xba43a583cd07d2 0x1cac1df81650bc6)) (q (w 0x178405483cf0046 0x12a05dc07f0096 0x138405d87310516 0x8c12c801f0682) (w 0x172439840c18152 0x7da07bc04b0176 0x172c1dc8103850e 0x1d0c673867713ea))) (q (q (w 0x10a420e83cb079e 0x180429e81ae822f 0x19642cb4127947e 0x49c26b86a11866) (w 0x49e2298c19038e 0x189c11c89310465 0x49c3a181170cee 0x7c0c780f70e96)) (q (w 0x20441918341067e 0xefc060874d010e 0x12f42f080a90e56 0x1cc40dc80b700fe) (w 0x6fa00fc04b0176 0x1384067874d09fa 0x5401283cd096e 0x7e011801f01ea))))))) (q (q (q (q (q (q (w 0x5940eb86410b55 0x9ca012c2a10576 0x12e2b9845909ca 0x92203fc2b702e9) (w 0x31ba043c2b7055a 0x9c0e240a980f2 0xcb4166881105c6 0x10205bc6f70e0a)) (q (w 0x14c09f404180a6 0x2ee44181fd01fe 0x4da060c0e3003d 0x3de3f988e10326) (w 0xc240e6832305ed 0x3dc0f685d9073a 0x1b441b68a8100f2 0x171c418896d0baa))) (q (q (w 0x2f041f1846308de 0x15744358bb30c5a 0x20dc0778679093e 0x304207bc82117ca) (w 0x2eec07780f702c2 0x3de41080ef093e 0x12d208bcb1d1821 0x2f0430383991a66)) (q (w 0x169c1cc4127893e 0x49c51788368273 0x127c0568aca824f 0x1dfc05381270272) (w 0x49e00a87f301ea 0x29ca09cc36d156d 0x296c30e865b151e 0x26ea09fc1e51476)))) (q (q (q (w 0xb0c0ba414980f2 0x16240e88960829f 0xf7c4c0415f85d6 0x12d447d82f082cb) (w 0x127c0c980408353 0x2f843bf4041801a 0x7161ef867c837f 0xb1a0e3c10118e1)) (q (w 0x73417b41d1844a 0x127c5ab40f181e2 0xc601a803083a7 0x1cf416b81cf05e5) (w 0x14c65040358612 0x6fa0ebc131026a 0xbe20dfc0d301de 0xfc41c41f786f2))) (q (q (w 0xa445841fb87fa 0xcb414140298056 0x3482015c8b1141e 0x30542634203865a) (w 0x20e417f836d0b2a 0xfa400a82cb07fa 0x175408581fb1062 0x2bfa0fdc1fb1062)) (q (w 0xff441c85d50bb6 0x128c4d28ae4841f 0x1140174215803e 0x1b8c206840b0e3e) (w 0x85441884bf07d2 0x1e4095801f0172 0x201401b806100a6 0x6fc19a83fd1072))))) (q (q (q (q (w 0x9c0d8820f0596 0x20dc18485910e76 0x7ec3f984bd0d32 0x4346558184805f) (w 0xb74185882f1062 0x164439d8027005e 0x20cc18483350596 0x1a6441b81fb0fe6)) (q (w 0x20c2017c20f097a 0x7ec3f9830b1946 0x347c317864a806f 0xc6c06782491656) (w 0x72409180d102b6 0xd416b8813039e 0x34cc00f85910946 0x8a402980790362))) (q (q (w 0x1e9c0178037045e 0x20e425e8699106e 0xa3c0fd87f307fa 0x1fca017c1fb0fe6) (w 0x2aea01bc1fb12b2 0xa540fd87f303da 0x902017c02f0586 0x5441b7804592e6)) (q (w 0x196424d830105fe 0x20cc402865d0caa 0x1a6441b81fb0fe6 0x25cc37040cf897a) (w 0xc04181865b167a 0x5440ee834315de 0x2014334867f0b96 0x7ec3f9802f1066)))) (q (q (q (w 0x19dc25e8699106e 0x4361fe88390c4e 0x196c16881510089 0x293417f830310f6) (w 0x14bc0868ab706da 0x33c26284c307c6 0xff441c8833100a 0x20dc0fd87f3005e)) (q (w 0x20c408584bd0d32 0x7ec3f9802f0e82 0x7740f28afc808b 0x20e4022882f006e) (w 0x53a017c02f07fa 0x1754418403780ee 0x5c42ad8116808b 0x118c34840778732))) (q (q (w 0xa840c988f6819f 0x82403182a6821b 0x1b6406a8241124a 0x30a4127833d0656) (w 0xb2c3d88d430372 0xa840c9822680c7 0xc046a7807903ba 0x5416580ff0b8e)) (q (w 0x4ae02081d28247 0x1c5d98bbb1821 0x48c33c849f09ba 0x283c17080d30362) (w 0xc8c01f88310596 0x17f44584007802a 0x1ed4091c28d036e 0x41c16581e518ae)))))) (q (q (q (q (q (w 0x3fc26e812b0202 0x19e401f88311066 0xa840c983b48257 0x4ac4418d4f06da) (w 0x1c00a803f1062 0x110c2784007906e 0x183c5fe86af0ebe 0x27342c5403f8d1a)) (q (w 0x287c10d8a510632 0x30442ad80dd0fc2 0x169c34687a7007e 0xfe41b86990cf2) (w 0x156c52880dd030d 0x169c08b868d0d32 0xfe41b803f0d32 0x19e42d387a700ed))) (q (q (w 0x36a03bc8370d32 0x5d206dc011002e 0x7bc02882490392 0x45e29d806a80a3) (w 0x230a095c25f03b5 0x5542af414f86da 0x53c6398aa10d26 0x53e31380670a76)) (q (w 0x30e24f84dd0185 0x110c22084dd0965 0x157468286130c9a 0x271c33481ad01ba) (w 0xfec42380c30b96 0x19dc313814f093e 0x356a061c0db13ea 0x354403340db8a76)))) (q (q (q (w 0x70c012864c829f 0x12cc2c1861d01de 0x296c51d860b1776 0x135400c8cdf07c6) (w 0x137408880ad1766 0x53c33c849f002a 0x21242eb800d1082 0x152400a400d8186)) (q (w 0x3fc6a74025909a 0x212400a84dd03a6 0x18c420414f8cf2 0x4c07c80c90f12) (w 0x5426e86f31782 0x178424f884d1032 0x1e24069834c81f3 0x32442080631852))) (q (q (w 0xb2c26e8bb31772 0x127c4268819002a 0x53c313884701f2 0x193a031c6790bc2) (w 0x46a07cc62d07b6 0x1ac41da411b8f4a 0x1e40ed414f86b6 0x5560ee822f0452)) (q (w 0x1e4266812515c9 0x5d4114849f09ba 0x64c150802d1242 0x3fc4ae41258616) (w 0x89c00f81dd0292 0x26020adc4dd16be 0x1db407184831396 0x18403c807b003e))))) (q (q (q (q (w 0x1374020840302b6 0xa840c98125005a 0x7c465e4125802a 0x6c4114415b8616) (w 0x61e0f2891e830b 0x4c00c801d003d 0x7628f85110027 0x1b603682a30991)) (q (w 0x2e8438c82890141 0xfd423a84df180e 0x16cc0c340a18aaa 0x1cd20c3c38b1502) (w 0x6b645b80f11026 0x19e42ab83130821 0x6fe2f1881e8373 0x189c548825d0501))) (q (q (w 0x1b4423681b88387 0x155c24f84db0286 0x64c0cd83bc83b7 0x7ee0c98c1683db) (w 0xdac116827b0025 0x7b40fd891b0632 0x64c0cd808d10d2 0x23615084e1002a)) (q (w 0x4a028c0510451 0x13840cd891b088e 0x143c2a9857c8413 0x8562438012841f) (w 0x4c28c848d1811 0x222a10dc2850642 0x31b4424422389c2 0x246c009422590aa)))) (q (q (q (w 0x121c28780128457 0x66c111891b0af6 0x16e4115422389c2 0x4a116c4db1362) (w 0x66c4d8851300e6 0x8a447681fa80e7 0xc2c150819303da 0x72c3068b6a8453)) (q (w 0x8ce03c801e8397 0xbc410405380a6 0x95659788ba8473 0x19ac5f58b43099d) (w 0x97633c86cf0da2 0x213212fc07b02e9 0x8cc0ba42638bda 0x3b41a782ad00a2))) (q (q (w 0xc2407082dd01f6 0x11e42584051839e 0x8ce517877e81db 0x21b2041c3090105) (w 0x7ae1f6810703d6 0x8fa133c18f1201 0x1fa090c2030242 0xaa4462407f8392)) (q (w 0x1e420cac1950776 0x22741368049013e 0x25bc0c18377179e 0x1d742468012847f) (w 0x155c06e86690386 0x364009426d850a 0x8ba06cc627108e 0x7c618582ad03e2)))))))) (q (q (q (q (q (q (w 0x189c185898901b1 0x313438140d98542 0x14ec035838707d6 0xf8c09f406b910a) (w 0x19e426984d10cd6 0x2c6a09fcd4f01fe 0x71c2de4273831a 0x25bc1bb81df1106)) (q (w 0x92a0e3c2cb03c6 0x93c36c424b87de 0x404091424f8596 0x78c62b8d4f03ca) (w 0x1b5c01541238596 0xaa143c2cb14ce 0x7fc13542898e36 0x42c1b6895d0772))) (q (q (w 0xe820ffc295110a 0x1de19980770312 0x40e4d2805d0205 0x1a8a135c2cb0f69) (w 0x1fd212bc6a704ae 0xce41d0428b802a 0xa5c125428d853a 0x60c5e78aad051a)) (q (w 0xa140df8012851b 0xc8c10f41bf8c4e 0x12cc069844b141e 0x25aa10fc5251776) (w 0x19e412e84d301fe 0x1454009425d893e 0x2c742d38171051f 0x22c26941718cf2)))) (q (q (q (w 0x22e24f867909ba 0x7c0ae8031026d 0xd4224852d0cea 0x3d418480ad1792) (w 0x19e426e867d014e 0x14240254031893e 0x7a025c33b1846 0x4600d8011002e)) (q (w 0x1ba00bc1890095 0x220c4ae836d03ba 0x18cc1fa84d901fe 0x216200dc49f0cf2) (w 0x12e3fe87890f8a 0x972037c0110355 0xac43bc40ad89ba 0xbfc4ae836d03ba))) (q (q (w 0x137430384d301fe 0x6c165849f0cf2 0x2b6056830b0c4e 0x4405681710061) (w 0xdc0ce81368063 0x7c555816100f2 0x2f045dd80350026 0x181c33e80f50612)) (q (w 0x364185849f09ba 0x20ea018c031015a 0xb74227826503da 0x1a5404380f9019e) (w 0x76c3168a270d96 0x136c0b8849f0372 0xde00886790286 0xdc008830b04d9))))) (q (q (q (q (w 0x22c3fb40318062 0x2adc3498ab2806f 0x220c1b680370036 0x3fc01885e1027e) (w 0x43c00f80f302ca 0x127c33c8bc909a6 0x2e2407c401b89ba 0x211c55940378802)) (q (w 0xaec01b86271782 0x3cc0b2801b15ba 0x134c5e4810f003e 0x127c33c84dd00ae) (w 0x3200dc0110062 0x1d12006c849004a 0x5c402a402586ee 0x4e201bc0110036))) (q (q (w 0xb4c00982ff0d26 0x10643fb86e307ea 0x3d45dd816f051a 0x3fc295843d14da) (w 0x2f2400f8021006e 0x127c26e84d3021e 0x194202847f08f2 0x6c33e83d10816)) (q (w 0x178433c805707c6 0xfd405240658062 0x1943fb875b02ee 0x45401c8477051a) (w 0x7c202852b13be 0xf4453680ff021e 0x10f42698bc907c6 0x19e426e80570cfa)))) (q (q (q (w 0x178401b801b093e 0x6c00a80030062 0x4c5e08830806f 0xf8c28b80ff0a56) (w 0x3d42698bbb024e 0x19e426e8057014e 0xdc00d8031093e 0x7145c48586806f)) (q (w 0x259c60d8311003e 0xc42878bbb0026 0x50c18987df096a 0x127c01b84db0cf2) (w 0x9ca00dc01b0022 0x1dac27e803181de 0x250c2b783230f8a 0x1ff41bb8183073a))) (q (q (w 0x155c2978b1d106e 0x6c2ae855b0026 0x15e079801e806f 0x65c032cb5f026e) (w 0x64c4a1876b00f6 0xdc58e88370082 0x4c2ab852f09ba 0xde00d855d0ab6)) (q (w 0x15742ad8b1d0025 0x337c55240798036 0xdc03c8054810f 0x1cfc07b8232806f) (w 0x137425e801b0aae 0x22e0c68bf680f3 0x1ec04580090eed 0x1fcc4a1875b0586)))))) (q (q (q (q (q (w 0x4c01b852f00f2 0x6c2ab855b0aba 0x4a403d80648013 0x2d2032c4dd02ee) (w 0x65c0e9811b0166 0x1374020819300f6 0x15c42b78477101e 0xa8434d852f0cf2)) (q (w 0x64c032407981b2 0x250c03c84dd0082 0xdc00d852f00de 0x11400340658012) (w 0x364032801b0aae 0x2601b869b0012 0x127c26e80f51775 0x156c0098009006f))) (q (q (w 0x2102004c01b0aba 0x21c25d83231a4a 0x137400980ef0062 0xbb414b8c9e8063) (w 0x32022c0770c62 0x155c3fe80630186 0x15742ad8013163a 0x1404022400d8036)) (q (w 0x2cb427e80310f12 0x1dac00681830ade 0x155c297884d1286 0x156c0098b1d085e) (w 0x1784001801b0aba 0xe1c48e400d8012 0x3f413583ff03be 0x4643c287070e72)))) (q (q (q (w 0x4c217849f09ba 0x11e457d855d0ab6 0x242b784ff0ae2 0x34001801b0a5e) (w 0x8dc57182bc808b 0x149c07780ab10f2 0x1d6c3bb84910112 0x4c4a1817d0306)) (q (w 0xb02031c52f02ee 0x32432687810bfe 0x1e140b487830c4e 0x124416285e102fa) (w 0x127c26e81190252 0x6c2ae855b0026 0x3402280630012 0x15742ad8013163a))) (q (q (w 0x4c01b80030036 0x3600d855d0ab6 0x11641b8be50efd 0x2eea031c3350666) (w 0xfc385812101a6 0xe741d0837b053a 0x10bc24f87f300c6 0x156c009803709ba)) (q (w 0x3400485e10aba 0x1a01fc01b0aae 0x15742ad8013163a 0x155c00680090bc2) (w 0x3dc3bf40078036 0x1c3f9803f02f6 0x155c00684bd09ba 0xcd44ba40078036))))) (q (q (w 0x360c183c28013 0x6e4588235141d 0xfe2fa85f10855 0xc1224065848a) (w 0x1e642881c680ef 0x20c2043c1010db9 0x1894009408982fe 0x115a045c4ed0f0e)) (w 0x302052c5510aaa 0x2ae26f80410152 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,262474118335216235877002027027),(3,2089175),(4,864776898751209525),(5,3837386685927330742288),(6,105563586043937),(7,69823915677937673893593235),(8,163),(9,14631420108),(10,1581108),(11,563003284164976669),(12,119860593524871),(13,307041168638438575201467990036),(14,139103322218702),(15,9798992004),(17,108311694327940),(18,68723839246377),(20,4630945797),(21,309517049565537041295142453266),(22,17047003262),(23,15033172055),(24,343041184048287726436015965806757436366889),(25,972878683776786484),(26,972858893237911592),(27,14430085172),(30,32988906004525),(31,8523702337),(32,972895729965129768),(34,1008924522353262620),(35,4686036000755170156597),(36,4161183751),(37,1135012669683630133),(38,51682885386247),(39,999917878961578119),(40,1031413385646211112),(41,9799016488),(42,16912449588),(43,10000416902),(44,9408879935014238167202),(45,1144031961552789569),(46,140203236565127),(47,252559717098202302111119622148),(49,8265109671722684489781),(50,69825498464321),(51,140202094542912),(52,121504558489629),(53,30831187460372798630068228),(54,56629211242513),(55,140200685838376),(57,1013428677844148381),(58,88515048603696),(59,69826102698049),(60,76771438422308840492310532),(61,9731907624),(62,648593671881523241),(63,8560118007649551155240),(64,563005483926134801),(65,1031441968183803944),(66,8523395679932775022742),(67,1787965337493356548),(68,1139537160098857056),(69,9335065933273747882199),(70,1148556458545651752),(71,68725986533393),(72,477902587829124472164515381380),(73,1148544913942167758),(74,76775054691295452726935700),(75,1013428677508309140),(76,8523620411),(77,77077470573094252705398845),(78,3468379714419549061124),(79,35738289020960),(80,1071983720008442063),(81,2072663),(82,1031448024693047511),(83,14765711412),(84,1013416031379562536),(85,8302003213204404215848),(87,139103523578070),(88,8302034753247350743200),(91,973058653721331985961728704552),(93,68009161736299447331569717),(94,172881056634397473912851360449038502928413),(98,127008962699471),(99,68912756696696125531791401),(101,69827377619015),(102,9076811514592278274198),(107,4612122915423555747869),(109,6510272582),(110,140204511650014),(112,101166076813364),(114,15053115179580162408514),(115,139102717714579),(116,7969939264491938611253),(118,6510313551),(120,846777893941313576),(122,1220660),(125,10537312308),(129,1148544913941979177),(132,7896075746792966946902),(134,139101174210600),(137,123707407483037),(139,6510272550),(142,139103322087612),(143,9408839333890665144361),(145,3911178174616077434921),(146,76776124566410280840208424),(149,1026924629963341877),(157,7896075759441578803286),(160,436884902144081949),(162,121508518396059),(163,103914653884478),(164,972878684649201704),(166,8302034751047790207121),(167,9372085506265398509741),(168,563017030409134125),(169,101167016476724),(170,574473093789329028637241180199),(171,10133946421),(172,4095636603756207259692),(173,1108012517094187048),(175,127008962027560),(177,63475837256996001871011892),(178,1031443076353261701),(181,427877702889340951),(183,68725987041312),(185,314473645979548504753575411756),(186,8560118009300698333224),(188,166648580919173126),(194,8560118009300831764517),(195,67103352950395507575676969),(197,53332488495121),(201,12953526312),(202,68009198652320438107217960),(207,1044949475578585250),(208,572014334193737775),(209,311992023466418580665611681858),(210,9298154361448183603253),(211,1026939474309972100),(212,534853572366017588019130744884),(214,7084396474705987928104),(215,33551455035463848864268334),(221,5838954549),(223,1148544913942257870),(225,9408970008657193992354),(226,125908510875700),(227,3911007016939516403716),(228,95118829191208),(229,127008962355240),(230,90718635196456),(231,125905154768936),(232,534855081420025466296696381478),(233,9076834030941080043654),(234,2150175606465101724096830399414301),(235,554662426383232034517465956392),(236,69827176079407),(240,2287634976263079387157),(241,3355779079),(243,1382790499313735283148478972880297312118784006),(245,6980165639),(246,1013416031648350248),(247,96218475716648),(248,1040432680737505320),(249,127004801294376),(250,77078245480472634096861318),(251,38388006936220543708831804),(252,9076816011044274528403),(253,1013416031782567976),(254,105565531840553),(255,7121163836224579182633),(257,68723436593172),(258,69823350874141),(260,140202833723585),(261,2150175607069564678944540112306220),(262,68723839246365),(263,1148541614736146592),(264,9298019304593834606645),(265,963849490866380841),(266,123709689569484),(267,139103322169532),(268,262470492037476332793661743148),(269,1148544913673560254),(270,127008492937414),(271,9335178519965226082357),(272,76774759484793990463070261),(273,15101313217),(274,9372081023002708713513),(275,6789194543930004275240),(276,9371986444666386284584),(277,1013429777422991520),(278,15101255840),(279,8560118009300832550952),(280,1022420481855356980),(284,15034138720),(285,262473513872351464558688509956),(286,972883634733424790),(287,3911169164119093190696),(288,262463237744544753136515039236),(289,8523595798),(290,572015433302425665),(291,6510272577),(292,102266259734690),(293,309517049934530476161894809632),(295,262474722835019529689472671750),(296,269902968640626434001976442908),(298,1182081070102560498961714816132588662172254240),(299,68727664771117),(300,15101100189),(301,9408911450314413629510),(303,8560118009300698406952),(304,14905541237436584550453),(305,138551350878261),(307,7969862735736215765125),(308,9334921800491069620384),(309,68723033874473),(311,2068969206397961819525047444979716),(312,572025876515356719),(314,2150190453584585937943940529537028),(315,3355828239),(317,1148541614534811808),(318,7449518127),(320,631425288912419899384035377314),(321,262469584605138265085242023954),(322,140203236532443),(323,2535563670040879442289807514025988),(324,20771337627075121854693708975929704453),(325,125351036977204),(326,4612163453318632841257),(327,139103053660364),(328,56630687711273),(329,2535563671855190644012429787316228),(332,8707908163813708087502),(333,1139536614907363414),(335,139103322161238),(336,12953460776),(339,32038895664264827462058000),(341,97318524297256),(342,11879702568),(345,1071986467646333073),(346,106114751766568),(348,117656200593472),(351,106114751537192),(352,65286606431654343961124905),(353,11879456808),(355,67103352950395507508256809),(362,12550823988),(363,12013690932),(364,563017027187785773),(365,15101288500),(366,15638241320),(367,9371648630159615959137),(373,128108608659496),(375,9298167872246260146196),(377,828760198978109492),(378,846774597487591476),(379,846777896022474804),(380,314474552821518694062750154812),(386,35738288988177),(388,12415565864),(389,15638257704),(398,4362412049),(400,1148544913673674942),(417,5838807047),(419,571992889958408224),(424,4501284810151336230941),(430,468430990793498671),(431,1108004270018969747),(434,6510313489),(437,9298010295745312423989),(446,571992890830880815),(460,139103053660256),(471,16980385985),(480,16980336856),(482,74357719601440902302318798),(483,77078282130749906077515828),(492,68725987008541),(510,1040471),(513,139653412798569),(521,563017029805154349),(529,932334193106534532),(530,15101173893),(533,69827176546369),(537,57180846399558),(539,68727664648261),(552,123709487816756),(558,7121271962747810267156),(564,7637744768020833730696),(568,1076479072627450006),(574,436900846203306001),(583,1031448024223162516),(590,1787978535861379090),(596,563017030140936269),(599,69825498677277),(607,57181517570055),(608,139650796069038),(614,9334921797191997907104),(634,554003234286264358),(635,14966317181),(636,1787980734951243780),(637,1139537714687459534),(646,262472305979671133941301526556),(661,56629546786838),(690,8322375767),(691,139102583783488),(692,127008962355252),(693,15089999660526313381934),(694,3910988990995329368068),(698,47833453936662),(707,9408974512256620175567),(711,4501496501875354517541),(713,69827377405997),(730,495453140528414807),(732,123709756727456),(734,292768064666509353),(735,1013428677172691077),(738,1044962121573064870),(758,105561505751093),(766,468396903785209861),(771,1040450275608510599),(776,10134478901),(778,139103657705574),(786,1013430876934693071),(789,2576175536713696800435846708215861),(792,35738289086493),(801,572014334193319983),(803,69825900986415),(823,1026945524106952836),(830,14430011444),(835,572025879400980509),(844,139103255052384),(846,69823657410009289765077124),(859,139103523487844),(872,140203706269886),(876,32038969428721474224758790),(878,1787965337157812228),(880,1823994134176776196),(882,84672462872628),(892,314474552710721136029979852844),(893,623979815286658157105034461236),(896,67625804152854),(898,1769972931565568044),(900,1783483730447679532),(902,1819512527466643500),(903,1842030525603495980),(907,140203236548798),(909,468400752277233669),(913,14942340130748496445506),(914,1824007332880343058),(915,14610298737421724516418),(918,53332421566486),(921,571997215223580457516104564884),(925,68723839246356),(927,68725986828341),(930,562985691710398505),(935,8154424698183241670709),(943,1139514621251829812),(948,292763115857453076),(951,55528894308372),(952,7896071240446439505981),(954,262474118076943804446558969862),(963,1139534415481471191),(970,16979828788),(972,170161456337575601869779096912309474443270),(973,1022418281489924148),(978,1135011021691519029),(982,1144000075715584033),(984,454892702778236933),(989,6789203555527171481652),(994,1134992872366907445),(1000,2576128482901506729126833940480006),(1003,139103322169396),(1004,1148557008569606196),(1005,5839003701),(1009,9408839381174766108724),(1011,69825297096763),(1012,139100570230836),(1021,140203236565190),(1027,9261238420729274294334),(1029,2150098844208105591415721020260358),(1030,103366442500148),(1032,68723436593188),(1033,103366442246196),(1035,5839003698),(1037,1044961022799355956),(1055,1010196854899879905402200621122),(1063,1112490274037334068),(1068,4362567709),(1069,3837386691975114801231),(1070,69827377741886),(1071,8523849822),(1079,56631157776406),(1080,8523849825),(1085,8254898198),(1089,4161183766),(1090,5838979125),(1097,140204712886460),(1099,53332622811168),(1102,6510092348),(1105,12684369985),(1106,69827176415297),(1107,51682885484566),(1112,3557064724),(1115,101709120962600),(1116,139647976980532),(1117,262470492037476332793191841836),(1119,572025878663061566),(1123,69823350874134),(1128,8523538485),(1134,963858837386477632),(1136,88521222914112),(1140,69825498669118),(1150,572025878662783005),(1151,69823350849574),(1161,69827377741889),(1162,4026966052),(1165,123709555318944),(1166,4161183782),(1169,137997232881726),(1171,69823350874150),(1173,69827377725500),(1175,53331481591837),(1179,122602056810528),(1183,69825498677280),(1185,6510329873),(1189,57181517258799),(1191,1139538264443338916),(1193,11207614486),(1198,3557081110),(1202,9076770979996205047831),(1203,8523409190731657134287),(1207,4362510374),(1209,55531914207237),(1215,1144038015242321948),(1216,118761685811348),(1221,4058752127208035762198),(1223,314470321470415540720478142508),(1237,8523849815),(1242,9076870067985173766183),(1243,972878685320429701),(1244,118757188673605),(1248,139105000005820),(1258,9335065929974206136480),(1274,1148544911525945506),(1276,1139516821281816738),(1280,69827377872958),(1283,9298194926832661831741),(1287,4026966036),(1301,1139531664957227170),(1303,8389140509),(1304,4362510365),(1317,1144032512986611838),(1319,572010485097168925),(1327,8523726945),(1330,8523227183),(1331,47832111587335),(1333,16912310332),(1336,68725651284027),(1342,35737282355232),(1344,468430990793490473),(1348,3837386693622905561120),(1353,486445941273698372),(1355,468429892825489444),(1361,468430992873545735),(1363,572025876515348512),(1369,8412697201091672653972),(1372,563007134804754509),(1375,53332622827552),(1378,119687567288493310613225538),(1379,972895723387936791),(1381,76170591758970140002320532),(1385,563000534513369133),(1394,1026939476390346884),(1396,9076798003793396162695),(1402,122408425186410819356295234),(1410,1837537924649435182),(1411,106113677393948),(1420,9076798001593970114583),(1424,9335079445721628950732),(1430,6510207008),(1432,1026906485336866881),(1433,56629211316271),(1437,1765472083670319150),(1439,68725651431484),(1454,1013416031379685512),(1456,972878685320413319),(1462,1108004270018969750),(1482,56631157809239),(1485,68723839320093),(1487,562985691106394148),(1497,9076770979996205965462),(1505,68723033743380),(1509,1013428677844263047),(1510,10134478898),(1511,6510092336),(1512,10133946418),(1521,139102718148765),(1522,16980304029),(1528,69823350931504),(1535,631406847849362325410199158806),(1536,1139538264174731440),(1548,572025879535558743),(1549,139103322169492),(1550,139652338819167),(1555,12818505781),(1571,9999654948),(1573,125357211328576),(1574,6308945939),(1577,9076870068535266394247),(1579,56629010014249),(1586,563009333223759925),(1588,563000534983155748),(1590,69825901010985),(1594,69827377856604),(1598,6912983127),(1605,83019436843090),(1612,262474118076930293647676858374),(1614,562985691710447648),(1617,6912925761),(1620,4612109407376003186714),(1621,454899300049502253),(1622,123705862881296),(1632,1062963875161702575),(1644,864770299802665024),(1647,125908712800453),(1650,126456722956352),(1668,572010483352510493),(1670,9408979015305954599074),(1676,14905446628856040898589),(1678,262463237855265752723526688774),(1687,69822545518633),(1690,35738289045533),(1697,55529364168745),(1702,262474118261451777580300820486),(1703,56628405936150),(1704,6913007703),(1709,6308945990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732225 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1ca056c19b0459 0x145c009407389be 0xcfc38440b38a4e 0x4412440b5865a) (w 0x30e00889f88183 0x108a064c0110ebd 0x443dd40cf8022 0x3de00889f481b3)) (q (w 0x343207cc0110d39 0x4451540fd8022 0x466008819e822b 0xa02007c011001d) (w 0x44134411b8022 0x44e00881128243 0x14202cc01100b1 0x440ca40518022))) (q (q (w 0x4600881c2824f 0x136c28d80a50115 0x4e607180528253 0x242079c0f302c9) (w 0x4b411380c30076 0x1ec2668121077a 0x28201dc2a1032e 0x37c02940918c52)) (q (w 0x21a050c1350262 0x137c5e54087820e 0x29428c80128187 0x4445d940a58aaa) (w 0x94435240cf819e 0x15a083c6811256 0x4f4654405781c6 0x347417240e38a8a)))) (q (q (q (w 0xb2c148412185c2 0x4fe138880a827b 0x50e17f872d0431 0x58629885370345) (w 0x21220b2c0491931 0x28c3be41698c2a 0x2ffc43741718f12 0xebc3fc417b87d2)) (q (w 0x17c4428884d0856 0xebc3f8417f8bea 0x28c42a418d9056 0x67614f882a832b) (w 0x67e42580071049 0x6ae42a80071055 0x31a0dcc36d0e2d 0x20ca063c5ef0be6))) (q (q (w 0x1fc20e1c5f11832 0x20e20edc7ff000e 0x85210cc821000e 0xc0324215891a) (w 0x8d63a788928467 0x8de413800710a1 0x1c8a124c5670ff9 0x24bc5278af5157e)) (q (w 0x283c12988b084a3 0x9460c4825084a7 0x45212ec003008d 0x18240ad82990a2a) (w 0x19ec18580c50b12 0x25742328b18822b 0x18a41fa81dd0c9e 0x2292132c67b0b8a))))) (q (q (q (q (w 0x5ae1bc88c702d6 0xf6198803d17e1 0xe0c40881e105fd 0x201c10f41e18596) (w 0xde409484db1642 0x1a040b54129893e 0x216c149416b866a 0x6f421986530caa)) (q (w 0x24540828ad305b2 0xfa416584bf04a6 0xb62082c33f0baa 0xfa416581050e02) (w 0x87e06284fa820b 0xc82129c525051d 0x1e0a134c0930206 0x2472044c8490112))) (q (q (w 0x163c170426d84de 0x6360c6882084df 0x63400383af1071 0x59449342718356) (w 0x1c411416586f2 0x209c12242739086 0xa3e2b288268503 0x1df2138c27103b5)) (q (w 0x20fa148c78b000e 0x180454942938a0a 0xcd409f4299886e 0x309c07b83b4827f) (w 0x6760ce823881ef 0x44c0fd821103d9 0x372108c1930542 0x123c0fc40118022)))) (q (q (q (w 0x3043038057003e 0x137c0af81cb093e 0x19ec2c4815b018a 0x7ec26081ec818b) (w 0x153c59d415b8542 0x1fda05bca01016e 0x99c00f415f815a 0x284087811100a6)) (q (w 0xf14212866e8143 0x189c2c384e10026 0x11c41682850cee 0xc19a8a0f01a6) (w 0x7e634d88250616 0x2a40f6812b0451 0x1fc4095c1930542 0x20940ce81f900ce))) (q (q (w 0x25c02540678472 0x127c30380571836 0x25e12e839509be 0x25bc024805f0735) (w 0x245400281c106ee 0x32ac00183350e76 0xa5403a40058596 0x47460085810646)) (q (w 0x244009801d091a 0x9cc00281ab0f0e 0xc2c26f8097046e 0x56c3d281ec800b) (w 0x17e00380730542 0xe2c42f89651105 0x1ce33d849f09be 0x66c02b8c1b0095)))))) (q (q (q (q (q (w 0x127c116860711c2 0x17c0ed404b89be 0x14025869b00e6 0x814044400580ce) (w 0x12e0af819f02d6 0x112002c067000a 0x8640018047040a 0x140c3928260808b)) (q (w 0x354495826f04da 0xbbc1a087b10d0e 0x1a6c16588330006 0x17e10c868103b2) (w 0x2c1c26e861103ad 0x64c10c805f0efe 0x247202fc0450fe6 0x20dc0a7838b02aa))) (q (q (w 0x1fcc0c982a100be 0x20c4417830b008a 0x19c00380050432 0x17e0c980a0800b) (w 0x2ac0548a4b0261 0x19e0c9819b09be 0x1ce3f881cb0421 0x4624385590021)) (q (w 0x1cc023882d0126 0x209414d819d05d6 0x217a023c0050006 0x164c34081d9016e) (w 0x12c02340738716 0x11e0028047018a 0x11602380450471 0x163408a8073106d)))) (q (q (q (w 0x8e441888330432 0x11c02287f3000a 0x12022c3fd000b 0x1f1450740478fb6) (w 0x1ffa025c0d301de 0x6e444240738256 0x19dc3138587078a 0x28c25e830b00e6)) (q (w 0x140178045008e 0x4600881be80e7 0x72c00882110ffd 0x4e409a401185d6) (w 0x2f0c3bb40758262 0x42044c0d301de 0xbc0518045008e 0x212a008c073000a))) (q (q (w 0x11c3fb89ab011a 0xbc008861502d2 0x91c008c005097a 0x42023c5af008b) (w 0x16bc0238237047e 0xb840bc82e2808f 0x137424f808480e7 0x1b142978c1d010b)) (q (w 0x1cc192816504f2 0xf447f8049007e 0x4444180ff1a12 0xde435c82cb0b5e) (w 0x13f40844047808e 0x25e416813b01fa 0x65c15f803908d1 0x2ecc3b68a4b00f6))))) (q (q (q (q (w 0x12d427e825306ca 0x1c33d80571302 0x25c26e849f0082 0x4402381db0326) (w 0x97c16f40398b5e 0xae4003830b0542 0x14241a08c690362 0x11c0ed81930296)) (q (w 0xe40d585af0022 0x25e26e805e8073 0x2860c9818f0276 0x76c05080390521) (w 0x3fc4a94039808e 0x1ec15f812d044e 0x9c03540a98326 0xb2c00182e105c6))) (q (q (w 0x3da055c5af0022 0x64c42a80ab0646 0xe405180470ffa 0x9c026809c8157) (w 0x27616582e305c2 0x2de00880d70a76 0xe4008800300d5 0x35344ae406b8b5e)) (q (w 0x4062c10b110a 0xcb419f87f900d6 0x16bc0238039016e 0x13406240018156) (w 0xcfc00882cb0a76 0x16bc01c80b7065a 0x1bc3c2404d8156 0x35c000804d10a2)))) (q (q (q (w 0x16bc00880390156 0x4201cc3fd0003 0x13600085af10e2 0x12d202fc18f00bd) (w 0x1ddc303805700d2 0x1fc45f284dd093e 0x11c2d780110ffa 0x11e02680390002)) (q (w 0x4340c780971055 0xf0402b8ab280d3 0x127c020811504ca 0x1a43c4817109ba) (w 0x13401c830b0542 0x9e40d74039808e 0x24744748507165a 0xe2c52f84af02fa))) (q (q (w 0x401c80110006 0x1143fb40018b5e 0x9fa01ccd510002 0x9dc4a5827d06ba) (w 0x262a022c2cb03d2 0x42c2a5870f160a 0x28c13181050376 0xfa46ad83e9008a)) (q (w 0x4400087db19ca 0x1143ed87fc808b 0x1e0a01cc0390146 0x212442580d700de) (w 0xe40518d510002 0x9c0828274808b 0x29ac48a830f0172 0xad4191836b00a6))))))) (q (q (q (q (q (q (w 0x49c0fd83b716ba 0x220c22e836d01a6 0x1d407f80a30006 0x11e0c9819b09c2) (w 0x136000808d0805 0x2154441836d02f5 0x1d407f804d008e 0x4411c819b09c2)) (q (w 0x28c01c8193008a 0x20b419182348023 0x4439f882b113a 0x7ac03982fe8073) (w 0x1754165820d06ee 0xe40ce8045866a 0x4008819f0fe2 0xe41ca82b88073))) (q (q (w 0xe61fe80118022 0x401c80451049 0x1364388010808f 0x23742708bcd00e9) (w 0x64c008804d1042 0xb2c01c80470fe2 0x39c05d8022808f 0x2084270811304b2)) (q (w 0x1c24043802100ee 0x1240b88073064a 0xde4102803d118e 0x20ac41380030fe2) (w 0x441658647008e 0x8e0008039104a 0x90c3b080ff0075 0x6340868c1d1286)))) (q (q (q (w 0x1ae401183950326 0xe4023882b0022 0x12f439f81da8023 0x2a8c37040238022) (w 0x93438682750476 0x50406a83a106de 0x6ac5f282910312 0x2ccc42880030046)) (q (w 0x283c013884b0596 0x13740ed8221122a 0x12f40008007093e 0x1140d540238022) (w 0x212c01182191836 0x76c1108a0f01a6 0x1c25e849f09ba 0x21c4011c0010022))) (q (q (w 0x1c9c0de86dc804f 0x187c4c781010db2 0x90c52788970092 0xe2c2a08a5f0132) (w 0x1ff45f28777001a 0x1fe41658647004e 0x400880030fee 0x8c00180650046)) (q (w 0x3a428e8008804f 0x13743408089096a 0xc8c10b4009893e 0x1ff460d80d3141e) (w 0x4a2004c7f30012 0x12d201cc8c701fe 0x18c01c804b034a 0x814463804900e6))))) (q (q (q (q (w 0x127c26e82cb06f2 0x4401380090022 0x175400240098046 0x2400884bd0466) (w 0x100c004800119ca 0x4400380010012 0xc6c4e08aca8013 0x2b94068814509de)) (q (w 0x74c00f8667096a 0x3fc33f8149047a 0xe2c2a082ff0d86 0x127c2b182cb0002) (w 0x137402080570326 0x42000c0090022 0x1c092402380be 0x65c05440278022))) (q (q (w 0x15c01381ab05be 0x137402080a1005a 0x240088007097a 0xebc3c440018002) (w 0xb740c240278efe 0x20cc57286d90542 0x52403a80570336 0x44001849f0082)) (q (w 0x1240ee80ff0326 0x190c1c5891d05fe 0x9c25e80050596 0x4426e80110046) (w 0x1e6424e80b48047 0x17c42d881010cbe 0xbfc024854f0a8e 0xe2c42f8a01123a)))) (q (q (q (w 0xb2c32184bd0006 0x1401180110d02 0x142ea8011097a 0x862002c011097a) (w 0x12f4000800500ce 0x60048011000e 0x160008d4f0fed 0x41198c6d0fed)) (q (w 0x15bc4dc840a8013 0x14bc1f1806102ee 0x2145b681330262 0x127c30380570cf6) (w 0x2400081fd0c22 0x127c110889c8013 0x1c25e800903b6 0xde403185bc8013))) (q (q (w 0x425e82190fe6 0x4426e80088023 0x414b837c8013 0x43b480031016) (w 0x8446380788023 0x2d8407f810f003e 0x400181fd0262 0x240c884df000e)) (q (w 0x418e876a8047 0x13c2a8801913aa 0x137c0fe813500e2 0xc8c08880c30322) (w 0xc01f813f0022 0x43b4801f0086 0x8c06980df01d6 0x1c43b640118012)))))) (q (q (q (q (q (w 0x40fe8135063a 0x240c884df000e 0x37c075801f0222 0x4c2008c0110046) (w 0x71c65681b7188e 0xc102837f060a 0x7f41bf81570002 0x2426f8001007e)) (q (w 0x6451882908033 0x1f42008c011097a 0x283c458852f0fce 0x4c44db80d301f2) (w 0x315c07f81010fee 0xb2c1c581e305fe 0x2426f800303fa 0x1c00887ff0ff2))) (q (q (w 0x442b188e10002 0xcac1a840098012 0x93c08087d10d12 0xb2c1c581e305fe) (w 0x1fe400cc0010006 0x243bb80070ffe 0x178400040098022 0x31b441840098012)) (q (w 0x1e0a008c0010432 0x31b400040238032 0xe442280228073 0x89426e849f17c6) (w 0x1b62011c001000e 0x78c09183870366 0x6ac62b8be50522 0xc01188511096)))) (q (q (q (w 0xb2c0008007097a 0x21c405680108047 0x460118009097a 0x4442881231095) (w 0x4003802304d6 0x2ecc04a80848023 0x127c30380570cf6 0x44003802389ba)) (q (w 0xee2b186110073 0xfd410e87ad126d 0x2f9425a84fd04a6 0x1c25e803b0356) (w 0x4424f860700ae 0x3b445d403b89ba 0x1a7c350860109d2 0xb040b68167017e))) (q (q (w 0x9cc1258d430ede 0x3cc1c383810482 0x292c441895d0042 0x21c4428802301fe) (w 0x137400884bd0006 0x1c01d826b0ac6 0xc401340238002 0x16fc28c801900fa)) (q (w 0xebc0bf8013025e 0x21401c85510336 0x19ec00080071766 0x4424f860700ae) (w 0x241ca827109ba 0x9c43088023097a 0x8c0048395097a 0xc6066822a804f))))) (q (q (q (q (w 0x9c00884f70109 0x10942dc8012804f 0x9e30880268073 0x240cd867b0061) (w 0xc626e849f12ce 0x259c01880391495 0x12f401382190336 0x137400880070012)) (q (w 0x1ca004c023093e 0x6c441810103ce 0xe2c0f188710132 0x469782cb0032) (w 0x42f080088023 0xc12280108013 0x6600482488023 0x2444980771059))) (q (q (w 0x6c08986988037 0xc8c3a7882b02e2 0xddc2de88170c62 0xb2c004828f0002) (w 0x6600081fd0032 0x46004828f0021 0x2454458812103cd 0x14ec1c38c4d0506)) (q (w 0x400188850376 0xae41658009051e 0x400481e30022 0x4600c83950596) (w 0x241ca88d10319 0xdb410d81688037 0x240008885027a 0x8e40c6801b032a)))) (q (q (q (w 0x2400c83950022 0x1fc200cc8710023 0x6e0008009004a 0x319421a8439081d) (w 0x257414981430402 0x2740bc870f0a6e 0x2e7c00b837506de 0xc3a283350e76)) (q (w 0x41658a6704d6 0x1fd40148598802f 0x1fec14382830cb2 0x141f18c4d0986) (w 0x6ec29d83d9070e 0x1ffc442810b01b6 0x42f6801b002e 0x1dda002c0190022))) (q (q (w 0x8e400081fd0226 0x35414140178012 0xe1c00b8bc3049e 0x299c00188850376) (w 0x1400d87db0596 0x1600880010bda 0x5e00488710571 0x5a00cc1e10405)) (q (w 0x32c3154017872a 0x17f417d872d098e 0x3134384802b0dba 0x22fc29c81c30032) (w 0x9ac0018d2f11fa 0x41658a670ac6 0x22ec0c0847c8033 0xac38d84a9054e)))))))) (q (q (q (q (q (q (q (w 0x130c62682410caa 0x14ec1c3895d0e5a 0xc442810b0376 0xe5400b800104d6) (w 0x16d402c88448037 0x17c42f98851018e 0x2400b80190036 0x13dc11140178002)) (q (w 0x6600480170472 0x6e00483950572 0x42c626828909f1 0x22141c381bb0e12) (w 0x88a011c00104d6 0x66c0ff80230a5e 0x1400d80170472 0x6e00480010022))) (q (q (w 0x6c428827b0411 0x5c11c84e10336 0x2400880050032 0x246c1078012800b) (w 0x664249800984f6 0x1784002401189c2 0x1e6c4a740018002 0x40e782dd0612)) (q (w 0xde40f281d0800b 0x2f200cc783002f 0xfc52782511a32 0x6242b9847f068e) (w 0x2f9426e80030032 0x29c129845509fa 0x32200cc00100aa 0x199c3b682f50566)))) (q (q (q (w 0x2ecc23884770906 0xb452581890ae6 0x12f407a80190522 0x13f45f2849f09ba) (w 0x1c02a80a704a6 0x12bc3bb40198002 0x87c00280190ffe 0x71400a80f50c12)) (q (w 0x29c28a84fd17ca 0x16000800700aa 0xc2401a884f019d 0x127c26e80f5039e) (w 0x20c200cc001038a 0x143f98839002e 0x14543eb84dd043e 0x29c1298019000e))) (q (q (w 0x16000801500aa 0x181c1fa835f003d 0xa3c03b401b8cf6 0x28c00a8567033a) (w 0x8e000800500aa 0x20b43ec809b1139 0x542b3819d0046 0x400280550146)) (q (w 0x7c2758ae8800b 0x71442780e10026 0xc2400c84dd014e 0x4041401981ea) (w 0x40e780188047 0x660118001006e 0xb74028881b06d1 0xbdc17982d50002))))) (q (q (q (q (w 0x1a6c07a83090f36 0x62011c1cf000a 0x21c4002401987fa 0x20c42288a06804b) (w 0x2174495852f058e 0x9e00083790d36 0x7c007801b19bd 0x19f426e849f0c0e)) (q (w 0x9c007c001038a 0x1426e80a709fa 0x13f449540278002 0x6640a685790ee2) (w 0x13840368761090e 0xa61bc885d0a5e 0x1dc40c8851d0161 0x2174297802903ee))) (q (q (w 0x138416d848f0026 0xde401388271042 0x3d400c8003000a 0x1fda013c001004a) (w 0x3c16d80a5030e 0x1fc43f985e109ba 0x400c8025004e 0x400a400f87fa)) (q (w 0x8a007c00f0033 0xa32011c001002a 0x540ed82370006 0x20b2012c001000a) (w 0xa4465684510012 0x76c517800109c2 0xb6c0098487002a 0x123c18e80278002)))) (q (q (q (w 0x3d4012821909c2 0x4002801503b6 0xbd2014c247004b 0x1a8c19181630b46) (w 0x46c32585ff0d4a 0x7d412d87e30cfe 0x189c1f1846b08c6 0x1fec02e81030cee)) (q (w 0x1fdc2b485e30126 0x3d401487ff1aa2 0x1401284bd002a 0xa600780230002) (w 0x14bc004897f0af1 0xddc18e88a7195a 0x26270810b145e 0x123c0098487000a))) (q (q (w 0x416d80f509c2 0x9a408f87f6800b 0x5400287ff0ab2 0x13842478013097a) (w 0x42f082db01ea 0xae1f4852a800b 0xc62ba89b50605 0x940148005005d)) (q (w 0x38a002c023001e 0x244a007c4990a06 0x1a041a38aa702e6 0x13d435d82fc8047) (w 0x543f840258cae 0x417a40158002 0xd600082f68053 0xb5a01cc00101f5)))))) (q (q (q (q (q (w 0x416a403b8002 0xfe00088b6807b 0x322020c0010df5 0x41e340458002) (w 0x12600080d8808f 0x1b92025c00102a5 0x4053404d8002 0x1460008794809f)) (q (w 0x1142029c0011171 0x440640578002 0x176000881280b3 0xca02fc00101e9) (w 0x402a40338002 0x18600087e880ab 0xb6a031c0010fad 0x418440658002))) (q (q (w 0x1a6000823080cf 0x722035c0010399 0x4078406f8002 0x1ce000807e80e3) (w 0x6b203ac0010351 0x414540778002 0x6000803680f3 0xde2eb84f7030d)) (q (w 0x2804194833902b1 0x15b203ec2f910ba 0x2b1c540407f810e 0x79401286c30606) (w 0x20e01e80c0804b 0x34d2017c02f0431 0x21c402a408586ee 0x24fa043c04f0a52)))) (q (q (q (w 0x21c006804f09fa 0x1c40ae8136801b 0x17c24f8ae50066 0xce002804f09ba) (w 0xc00682810fe1 0x20c41fa821c801b 0x18043bf86f90166 0x28bc53884130a5e)) (q (w 0xde4340885d18ea 0x14417804f09fa 0x20c4010801a810f 0xde4419801700fe) (w 0x19c0388ae4802f 0xc9c5328709002e 0x21640428323066e 0x1545f283990efe))) (q (q (w 0x17c02784dd010e 0x20843f98833093e 0x360028003001a 0xd200bc0670065) (w 0x17402f801f00d6 0x3600c800c8037 0x7c403980830091 0xff400640338616)) (q (w 0x12605187fc801b 0x20e00286b71081 0x95a042c2ab045d 0x1c2439381b5152e) (w 0x18c00640878bba 0x1442080051046 0x22425e80828113 0x15c5cd87808113))))) (q (q (q (q (w 0x208c0448379000a 0x15e0028079001a 0x127c02f80650e65 0x15a044c00509be) (w 0x51c116405787fa 0xa62046c29f042e 0x15ac08340938b9e 0x158c5cd854701ca)) (q (w 0x28042f8885d001a 0x280430f80938126 0xde400185cf0342 0x19c08940958d02) (w 0x1e0c044877c812f 0x25c04a8a2f0133 0xde40468055001a 0x24a04ac00d00ae))) (q (q (w 0x280423080030342 0x1a042ee837910ba 0xb24014409380ae 0x26447f81b10072) (w 0xc8c19d81df040e 0x8c17c807d072e 0x28042f881510126 0x15434080950bba)) (q (w 0xc0068379011a 0x30c00f402380ae 0x474038805d0026 0xa626f878700ce) (w 0x7435684871981 0x19fc3574039808a 0x14bc00986c30c1e 0xab401c808b0c4a)))) (q (q (q (w 0x137c3c38029008a 0x248c3574029801a 0x4c045860f0a5e 0x943fb8091003a) (w 0x1e1c1c580290bba 0x3426f801900aa 0xb245e88bb28027 0x19403a8ab30cce)) (q (w 0xfc1c5849f00be 0x4c340800d09be 0x2243fb401d800a 0x4c00684df006e) (w 0x8c00a8019003a 0x1dda006c3fd00ae 0x643fc40138032 0x20bc0898b30802b))) (q (q (w 0x140338273048e 0x210c0038083001a 0x75200ec00d000a 0x1c4c152818b165a) (w 0xcdc5e78a890e0a 0x173c1488859064e 0x60c0068003046e 0xddc04682188047)) (q (w 0x7403380610046 0x8e02a80a3001a 0x19c02c8071034d 0x252c12a4025800a) (w 0x60c0b78c9d013e 0xc55c8377179e 0x173c11b80230b0a 0xa4200ec00d003a))))))) (q (q (q (q (q (w 0x340898029945e 0x8c00e8219006f 0x2e5200ec00d00ce 0x8e23c81a302c2) (w 0xba00ecca30039 0x14c03180351146 0x34033882d005a 0xbf40218774806b)) (q (w 0x3400b80288073 0x34416803510aa 0x12c1648816802f 0x5c0068067005a) (w 0x6c1648038802f 0x27c191832700b2 0x6241bb8859179e 0x184148829f005e))) (q (q (w 0x1c033801d046e 0x314a014c00d002e 0xc2c313801b00d2 0x19dc033889d0646) (w 0x20ac01b802f00be 0x740cf80670052 0x5e0068017000e 0x1804286401b848e)) (q (w 0x152c2a286a70d4a 0x42c1bb88a710f6 0x943c087850646 0x6c01784e1012e) (w 0x28c02a800300be 0x6e0068005002e 0x6c0518a2f00a9 0x4640124017802e)))) (q (q (q (w 0xc2c31382150d9a 0x194270805f0cee 0x7c0f780848037 0xec037806b0182) (w 0x643ff401d807a 0xa60068017004b 0xcc03d853b19b1 0x58463e402d802e)) (q (w 0xb43fb85851572 0x312c3fa80070572 0x19c002800d002e 0x5c15c80490006) (w 0xb60068029000e 0x16140058ab90045 0x14bc645400b801a 0xc6c36a8b3f009a))) (q (q (w 0x1dc00f80410646 0x3040f9806b003a 0x189c039822f02ea 0x1fdc0f8830b0cee) (w 0x17c03d80470016 0x1fd400382b90146 0xb0c3bb85091896 0x3400280170eb6)) (q (w 0xb43bb808f00ce 0x1c15c80030092 0x6400680170052 0x68c2a5886e8017) (w 0x204085800f0fee 0x4c023875b0036 0x19c02f8011012e 0xc3f987f50092))))) (q (q (q (q (w 0x5c01480070572 0x2c00c8005001a 0x1fc23f8ac48017 0x3b404f85730ade) (w 0x13f401083770306 0x127c26e804f15ca 0x34005881d10a2 0x29f4005400f800a)) (q (w 0x20e4007805a8027 0x940068053001a 0x82c2b7400f801a 0x1df427e8327125e) (w 0x15419180511126 0x227404f8b2d0026 0xc1bb8183051a 0x91c0058007104e))) (q (q (w 0x4e007800d005e 0x196404389730db9 0x31341c083e50caa 0x1cb445384c70986) (w 0x45c085853b03be 0x28c02a800b0686 0xc003802f0572 0x140068079002a)) (q (w 0x9a001c013001e 0x402a884b00da 0x2c41680630112 0x8540044001801a) (w 0x154005800d00ca 0x425e80af0013 0x84a000c0050006 0x1e00580070022)))) (q (q (w 0x400380a30011 0x3401240018006 0x19a41b68030800f 0x189c33b80dd0da2) (w 0x130c24b8ab28013 0x1fdc004852f0ab2 0x13840ed810b0056 0x1c00c805f00ca)) (q (w 0x4006800b000a 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h58 h59 h60 h64 h76 h91 h100 h106 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2732225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4083,(R u1 Z3 1),(R u1 Z3 1)⟩,Z992,(R Z1814 u100 100),Z2770⟩,⟨Z262,(R u85 Z1156 85),(R u36 Z2024 36),(R u57 Z3106 57)⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2333,Z3501⟩,⟨(R u15 Z786 15),(R u27 (R u15 Z1565 15) 27),(R Z2487 u128 128),Z3953⟩⟩,⟨⟨⟨Z35,Z4124,Z35,Z35⟩,Z1029,(R u101 Z1892 101),Z2824⟩,⟨(R (R Z347 u69 69) u79 79),Z1196,(R u121 (R u106 Z2096 106) 121),Z3178⟩,⟨(R u76 Z599 76),(R u85 Z1493 85),Z2370,Z3645⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2583,Z3997⟩⟩,⟨⟨⟨Z87,Z4146,Z87,Z87⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u120 Z2898 120)⟩,⟨(R u65 Z434 65),(R u120 Z1226 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z665 u69 69) u79 79),Z1519,(R u15 Z2392 15),Z3821⟩,⟨Z903,(R u37 (R u1 Z1666 1) 37),Z2641,Z4019⟩⟩,⟨⟨Z141,(R u85 Z1108 85),(R u37 Z1972 37),(R u121 Z2935 121)⟩,⟨(R u76 Z488 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 (R u76 Z2262 76) 106),Z3325⟩,⟨Z719,Z1544,(R Z2432 u79 79),Z3908⟩,⟨Z943,(R Z1761 u100 100),(R u60 (R u36 Z2667 36) 60),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4087,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1013 u28 28) u148 148),(R (R u36 Z1841 36) u164 164),(R u120 Z2790 120)⟩,⟨Z288,(R u85 Z1167 85),Z2046,(R u57 Z3118 57)⟩,⟨(R u15 Z530 15),(R u76 Z1434 76),Z2345,Z3521⟩,⟨Z793,(R u27 Z1571 27),(R u121 Z2516 121),Z3959⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4128,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1037,(R u101 Z1898 101),(R u120 Z2838 120)⟩,⟨(R Z375 u136 136),Z1213,(R u121 Z2109 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z609 76),Z1504,(R u106 Z2374 106),Z3668⟩,⟨(R u85 (R u65 Z862 65) 85),Z1637,(R Z2591 u122 122),Z4001⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u65 Z446 65),Z1235,Z2203,Z3257⟩,⟨(R (R Z670 u69 69) u79 79),Z1527,Z2399,Z3854⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),Z2645,Z4025⟩⟩,⟨⟨(R u36 Z154 36),Z1128,(R u101 Z1988 101),(R u121 Z2939 121)⟩,⟨(R u106 Z495 106),Z1319,(R Z2299 u173 173),Z3359⟩,⟨(R u15 Z730 15),Z1550,Z2450,Z3913⟩,⟨(R u27 Z954 27),(R u36 Z1773 36),(R u120 Z2686 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4091,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1017,(R u37 Z1874 37),(R u120 Z2794 120)⟩,⟨(R Z298 u69 69),(R u85 Z1171 85),(R u120 Z2053 120),(R u121 Z3138 121)⟩,⟨(R u76 Z547 76),(R u21 Z1449 21),Z2358,Z3545⟩,⟨(R u76 Z816 76),(R (R Z1600 u79 79) u91 91),Z2554,Z3983⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4134,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1041,(R u37 Z1906 37),(R u120 Z2842 120)⟩,⟨Z402,(R u120 Z1217 120),(R u106 Z2161 106),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u76 Z614 76),Z1511,Z2383,Z3704⟩,⟨Z883,Z1646,Z2607,Z4006⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4160,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R u101 Z1940 101),(R (R u120 Z2911 120) u128 128)⟩,⟨Z455,(R u57 (R u27 Z1248 27) 57),Z2218,(R Z3261 u128 128)⟩,⟨Z684,Z1533,Z2409,Z3896⟩,⟨Z925,Z1712,(R u36 Z2650 36),Z4029⟩⟩,⟨⟨(R u76 Z172 76),(R u21 Z1132 21),(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨(R u76 Z499 76),(R Z1337 u122 122),(R u101 Z2313 101),Z3418⟩,⟨(R (R u15 Z745 15) u143 143),(R u15 Z1556 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3942⟩,⟨Z969,Z1785,(R u37 (R u21 Z2716 21) 37),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,(R u37 (R Z1888 u5 5) 37),Z2799⟩,⟨(R Z323 u5 5),Z1188,(R u57 Z2076 57),Z3155⟩,⟨(R u76 Z595 76),(R u85 Z1475 85),(R u106 Z2366 106),Z3598⟩,⟨(R u76 Z821 76),(R (R Z1627 u28 28) u160 160),(R (R Z2565 u58 58) u178 178),Z3989⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4140,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1061 85),(R u37 Z1911 37),Z2852⟩,⟨Z406,Z1222,(R (R u106 Z2168 106) u122 122),Z3211⟩,⟨Z618,Z1515,Z2388,Z3810⟩,⟨Z898,(R Z1656 u128 128),(R (R Z2618 u59 59) u179 179),Z4014⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1103 85),(R u37 Z1960 37),(R u57 Z2926 57)⟩,⟨(R (R Z481 u12 12) u42 42),(R u121 Z1280 121),Z2222,Z3318⟩,⟨Z705,Z1540,Z2416,Z3901⟩,⟨Z932,(R Z1737 u42 42),(R u36 Z2657 36),Z4036⟩⟩,⟨⟨(R u76 Z181 76),(R u21 Z1142 21),(R u36 Z2016 36),(R u121 Z3037 121)⟩,⟨(R u106 Z503 106),(R u27 Z1352 27),(R u101 Z2322 101),Z3491⟩,⟨(R u15 Z779 15),(R u27 Z1560 27),Z2483,Z3947⟩,⟨Z985,Z1810,(R u101 (R u85 Z2742 85) 101),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4084,(R u1 Z7 1),(R u1 Z7 1)⟩,Z995,(R u36 Z1819 36),Z2771⟩,⟨(R Z270 u5 5),(R u85 Z1157 85),(R u36 Z2029 36),(R u57 Z3111 57)⟩,⟨(R u15 Z525 15),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2339,Z3505⟩,⟨(R u15 Z787 15),(R u27 Z1566 27),Z2488,Z3954⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4125,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1031,(R u101 Z1894 101),(R Z2829 u56 56)⟩,⟨(R (R Z348 u69 69) u79 79),Z1199,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z600 76),Z1500,Z2371,Z3661⟩,⟨(R u21 (R u1 Z842 1) 21),Z1633,Z2586,Z3998⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u120 Z2901 120)⟩,⟨(R u65 Z437 65),(R u120 Z1227 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z666 u69 69) u79 79),Z1520,Z2394,Z3823⟩,⟨Z904,(R u37 (R u1 Z1672 1) 37),Z2642,Z4020⟩⟩,⟨⟨Z147,(R u85 Z1109 85),(R u101 Z1985 101),(R u121 Z2936 121)⟩,⟨(R u106 (R u76 Z489 76) 106),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,Z3327⟩,⟨Z722,Z1545,Z2435,Z3909⟩,⟨(R u27 Z944 27),Z1765,(R u120 Z2674 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1014 u28 28) u148 148),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2791 120)⟩,⟨Z293,(R u85 Z1168 85),(R u120 Z2047 120),Z3129⟩,⟨(R u27 (R u15 Z531 15) 27),(R u76 Z1437 76),Z2349,Z3522⟩,⟨Z797,(R u27 (R u15 Z1572 15) 27),Z2537,Z3960⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4131,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u101 Z1901 101),(R u120 Z2839 120)⟩,⟨Z392,Z1214,(R u106 Z2154 106),Z3193⟩,⟨(R u76 Z611 76),Z1506,Z2375,Z3670⟩,⟨(R u85 (R u65 Z868 65) 85),Z1640,(R Z2592 u122 122),Z4002⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u101 Z1937 101),(R u120 Z2908 120)⟩,⟨(R u65 Z447 65),(R u57 (R u27 Z1239 27) 57),Z2205,(R Z3258 u128 128)⟩,⟨Z671,Z1529,(R u15 Z2400 15),Z3866⟩,⟨Z922,(R u101 (R u65 Z1698 65) 101),Z2646,Z4026⟩⟩,⟨⟨(R u36 Z157 36),Z1129,(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨(R u76 Z496 76),Z1325,(R u101 Z2304 101),Z3378⟩,⟨(R u15 Z731 15),Z1551,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3916⟩,⟨(R u27 Z956 27),(R u36 Z1774 36),(R (R Z2697 u100 100) u124 124),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4092,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,(R u37 Z1878 37),(R u120 Z2795 120)⟩,⟨Z300,Z1180,(R u120 Z2057 120),(R u121 Z3143 121)⟩,⟨(R (R Z564 u79 79) u91 91),(R u21 Z1452 21),Z2359,Z3546⟩,⟨Z818,(R (R Z1605 u79 79) u91 91),Z2560,Z3984⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4135,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),(R u37 Z1907 37),Z2849⟩,⟨Z403,(R u120 Z1218 120),(R (R u106 Z2164 106) u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u76 Z615 76),Z1512,Z2385,Z3742⟩,⟨Z894,Z1653,Z2613,Z4007⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4161,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨Z459,(R u57 (R u27 Z1251 27) 57),Z2219,(R Z3262 u128 128)⟩,⟨(R Z693 u142 142),Z1537,Z2411,Z3898⟩,⟨Z927,(R u36 Z1724 36),Z2651,Z4032⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1133 21),(R u101 Z1999 101),(R u121 Z2944 121)⟩,⟨(R u106 (R u76 Z500 76) 106),(R Z1338 u122 122),(R u101 Z2316 101),Z3447⟩,⟨(R (R u15 Z748 15) u143 143),Z1557,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3943⟩,⟨Z972,Z1791,(R u37 (R u21 Z2719 21) 37),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1026,(R u101 Z1889 101),Z2804⟩,⟨Z332,Z1190,(R u57 Z2080 57),Z3158⟩,⟨(R u76 Z596 76),(R u85 Z1481 85),(R u106 Z2367 106),Z3602⟩,⟨(R u76 Z822 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3990⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4141,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u37 Z1913 37),(R u120 Z2886 120)⟩,⟨(R u1 Z408 1),(R u120 Z1223 120),(R (R u106 Z2169 106) u122 122),Z3226⟩,⟨(R u15 Z621 15),Z1516,(R u15 Z2389 15),Z3816⟩,⟨Z899,(R Z1657 u128 128),(R (R Z2619 u59 59) u179 179),Z4015⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1104 85),(R u37 Z1961 37),(R u57 Z2927 57)⟩,⟨(R (R Z482 u12 12) u42 42),Z1288,(R u106 Z2250 106),Z3319⟩,⟨Z707,Z1541,Z2420,Z3903⟩,⟨Z934,(R u106 Z1755 106),(R u60 (R u36 Z2661 36) 60),Z4037⟩⟩,⟨⟨(R u76 Z184 76),(R u21 Z1143 21),(R u36 Z2018 36),(R u121 Z3039 121)⟩,⟨(R u106 Z504 106),(R u27 Z1358 27),Z2325,Z3495⟩,⟨(R u15 Z780 15),(R u15 Z1561 15),(R Z2484 u128 128),Z3948⟩,⟨(R Z988 u91 91),Z1811,(R u101 (R u85 Z2745 85) 101),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4085,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2776 u56 56)⟩,⟨Z284,(R u85 Z1158 85),(R Z2035 u56 56),(R u57 Z3112 57)⟩,⟨(R u27 Z528 27),Z1431,Z2343,Z3517⟩,⟨Z791,(R u15 Z1569 15),(R u57 Z2490 57),Z3955⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1033,(R u101 Z1895 101),(R Z2830 u56 56)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1205 u56 56),(R u121 Z2102 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z602 76),Z1501,(R u106 Z2372 106),Z3663⟩,⟨(R u21 (R u1 Z847 1) 21),Z1634,(R Z2588 u122 122),Z3999⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4148,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),(R u101 Z1934 101),(R u120 Z2904 120)⟩,⟨(R u65 Z440 65),(R u120 Z1228 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z668 u69 69) u79 79),Z1521,(R u15 Z2395 15),Z3824⟩,⟨Z906,(R u37 (R u1 Z1677 1) 37),Z2643,Z4021⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1111 85),(R u101 Z1986 101),(R u121 Z2937 121)⟩,⟨Z491,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3328⟩,⟨Z723,Z1547,Z2437,Z3910⟩,⟨(R u27 Z945 27),(R u36 Z1770 36),Z2677,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4089,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1015 u28 28) u148 148),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2792 120)⟩,⟨(R Z296 u69 69),(R u85 Z1169 85),(R u120 Z2051 120),(R u121 Z3132 121)⟩,⟨(R u27 Z532 27),(R (R Z1442 u91 91) u124 124),(R Z2351 u42 42),Z3524⟩,⟨(R u76 Z814 76),Z1583,Z2541,Z3981⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4132,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1039,(R u101 (R Z1904 u69 69) 101),(R u120 Z2840 120)⟩,⟨Z400,(R u120 Z1215 120),(R u106 Z2156 106),Z3204⟩,⟨(R u76 Z612 76),Z1507,Z2379,Z3689⟩,⟨(R u85 (R u65 Z873 65) 85),Z1643,(R Z2593 u122 122),Z4003⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4158,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u65 Z449 65),(R u57 Z1242 57),Z2214,(R Z3259 u128 128)⟩,⟨Z674,Z1530,(R u15 Z2401 15),Z3868⟩,⟨Z923,(R u101 (R u65 Z1703 65) 101),Z2647,Z4027⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1130 21),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨(R u76 Z497 76),Z1331,(R u101 Z2310 101),Z3384⟩,⟨(R u15 Z734 15),Z1553,(R (R Z2457 u44 44) u176 176),Z3917⟩,⟨Z959,(R u36 Z1775 36),Z2700,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,(R u37 Z1879 37),Z2796⟩,⟨(R u15 Z305 15),Z1182,(R Z2059 u100 100),(R u121 Z3144 121)⟩,⟨(R u76 Z592 76),(R u21 Z1456 21),(R u106 Z2361 106),Z3547⟩,⟨Z819,Z1606,(R (R Z2562 u58 58) u178 178),Z3987⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4136,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z2850⟩,⟨Z404,Z1219,(R (R u106 Z2166 106) u122 122),(R Z3209 u122 122)⟩,⟨(R u76 Z616 76),Z1513,(R u15 Z2386 15),Z3756⟩,⟨Z896,(R Z1654 u128 128),(R (R Z2615 u59 59) u179 179),Z4008⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1083 21),Z1958,(R u57 Z2924 57)⟩,⟨Z465,(R u121 Z1268 121),Z2220,Z3263⟩,⟨Z698,Z1538,Z2413,Z3899⟩,⟨Z929,(R u36 Z1725 36),(R u60 (R u36 Z2655 36) 60),Z4033⟩⟩,⟨⟨(R u76 Z178 76),(R u21 Z1140 21),Z2009,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u106 (R u76 Z501 76) 106),(R Z1339 u122 122),(R u101 Z2317 101),Z3488⟩,⟨(R (R u15 Z749 15) u143 143),(R u27 Z1558 27),Z2476,Z3944⟩,⟨Z981,Z1808,(R u37 (R u21 Z2720 21) 37),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4101,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1027,(R u101 Z1890 101),Z2806⟩,⟨Z336,Z1193,(R Z2086 u42 42),Z3166⟩,⟨(R u76 Z597 76),(R u85 Z1482 85),(R u106 Z2368 106),Z3613⟩,⟨(R Z827 u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2579,Z3991⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1064 85),(R u37 Z1915 37),(R u120 Z2888 120)⟩,⟨(R u1 Z414 1),(R u120 Z1224 120),Z2170,Z3231⟩,⟨(R u15 Z622 15),Z1517,Z2390,Z3817⟩,⟨Z900,(R Z1658 u128 128),Z2626,Z4016⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1106 85),(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨(R (R Z483 u12 12) u42 42),Z1294,(R u106 (R u76 Z2253 76) 106),Z3321⟩,⟨Z713,Z1542,Z2425,Z3904⟩,⟨Z936,(R u106 Z1756 106),(R u60 Z2662 60),Z4040⟩⟩,⟨⟨(R Z190 u100 100),(R u21 Z1144 21),Z2020,(R (R Z3050 u91 91) u124 124)⟩,⟨(R u106 Z505 106),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2329,Z3496⟩,⟨(R u15 Z781 15),Z1562,(R Z2485 u128 128),Z3951⟩,⟨Z989,(R Z1812 u100 100),(R u101 (R u85 Z2746 85) 101),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4086,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1011 u28 28) u148 148),(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z2777 u56 56)⟩,⟨Z287,(R u85 Z1166 85),(R u120 Z2045 120),(R u57 Z3117 57)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u76 Z1432 76),Z2344,Z3519⟩,⟨Z792,(R u27 (R u15 Z1570 15) 27),Z2511,Z3956⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4127,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,(R u101 Z1896 101),(R u120 Z2837 120)⟩,⟨Z363,(R Z1206 u56 56),(R u121 Z2106 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z603 76),Z1503,(R u106 Z2373 106),Z3665⟩,⟨(R u21 (R u1 Z849 1) 21),Z1635,(R Z2589 u122 122),Z4000⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4149,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),(R u101 Z1935 101),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u65 Z443 65),Z1229,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3255⟩,⟨(R Z669 u69 69),Z1524,(R u15 Z2398 15),Z3825⟩,⟨Z908,(R u37 (R u1 Z1678 1) 37),Z2644,Z4024⟩⟩,⟨⟨Z153,(R u85 Z1112 85),(R u101 Z1987 101),(R u121 Z2938 121)⟩,⟨(R u106 Z492 106),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3352⟩,⟨(R u15 Z727 15),Z1548,Z2444,Z3911⟩,⟨Z946,(R u36 Z1771 36),(R u120 Z2680 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2793 120)⟩,⟨(R Z297 u69 69),(R u85 Z1170 85),Z2052,(R u121 Z3137 121)⟩,⟨(R u76 Z542 76),Z1447,(R u106 Z2356 106),Z3525⟩,⟨(R u76 Z815 76),Z1588,Z2548,Z3982⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4133,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1040,Z1905,(R u120 Z2841 120)⟩,⟨Z401,Z1216,(R u106 Z2158 106),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u76 Z613 76),Z1510,Z2382,Z3701⟩,⟨(R u85 (R u65 Z875 65) 85),Z1644,Z2594,Z4004⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4159,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R (R u120 Z2910 120) u128 128)⟩,⟨(R u65 Z450 65),(R u57 Z1245 57),Z2217,(R Z3260 u128 128)⟩,⟨Z675,Z1532,(R u15 Z2402 15),Z3870⟩,⟨Z924,(R u101 (R u65 Z1704 65) 101),(R u60 Z2649 60),Z4028⟩⟩,⟨⟨(R Z162 u12 12),(R u21 Z1131 21),(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨(R u106 (R u76 Z498 76) 106),(R Z1336 u122 122),(R u101 Z2311 101),Z3412⟩,⟨(R u15 Z743 15),(R u27 Z1554 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3941⟩,⟨Z968,Z1782,(R u37 (R u21 Z2710 21) 37),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1020,(R u37 Z1882 37),Z2797⟩,⟨(R u15 Z309 15),Z1187,Z2064,(R u121 Z3150 121)⟩,⟨(R u76 Z593 76),(R Z1470 u157 157),(R u106 Z2362 106),Z3550⟩,⟨(R u76 Z820 76),Z1620,(R (R Z2563 u58 58) u178 178),Z3988⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4139,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u37 Z1910 37),Z2851⟩,⟨Z405,(R u120 Z1221 120),(R (R u106 Z2167 106) u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u76 Z617 76),Z1514,Z2387,Z3773⟩,⟨Z897,(R Z1655 u128 128),(R (R Z2616 u59 59) u179 179),Z4013⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1085 21),(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨Z476,(R u121 Z1271 121),Z2221,Z3317⟩,⟨Z699,Z1539,Z2414,Z3900⟩,⟨Z930,(R u36 Z1728 36),(R u60 Z2656 60),Z4035⟩⟩,⟨⟨Z179,(R u21 Z1141 21),Z2011,(R u121 Z3036 121)⟩,⟨Z502,(R Z1340 u122 122),(R u101 Z2320 101),Z3489⟩,⟨Z777,(R u27 (R u15 Z1559 15) 27),(R Z2482 u128 128),Z3946⟩,⟨(R Z983 u91 91),Z1809,(R u101 (R u85 Z2736 85) 101),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4102,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1028,(R u101 Z1891 101),Z2823⟩,⟨Z345,Z1194,(R u121 (R u106 Z2093 106) 121),Z3167⟩,⟨(R u76 Z598 76),(R u85 Z1487 85),Z2369,Z3641⟩,⟨Z830,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2580,Z3992⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4143,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1065 85),(R Z1931 u166 166),(R u120 Z2889 120)⟩,⟨(R u1 Z415 1),Z1225,Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z643 u5 5),Z1518,(R u15 Z2391 15),Z3820⟩,⟨Z901,Z1659,Z2627,Z4017⟩⟩,⟨⟨Z139,(R u85 Z1107 85),(R u37 Z1970 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z486 76),Z1305,(R u76 Z2256 76),Z3322⟩,⟨Z718,Z1543,(R Z2430 u79 79),Z3905⟩,⟨(R u27 Z941 27),(R u106 Z1758 106),(R u36 Z2663 36),Z4041⟩⟩,⟨⟨Z258,(R Z1154 u151 151),(R u36 Z2022 36),Z3105⟩,⟨Z512,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2332,Z3500⟩,⟨(R u15 Z785 15),(R u15 Z1563 15),(R Z2486 u128 128),Z3952⟩,⟨Z990,(R Z1813 u100 100),Z2753,Z4078⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
