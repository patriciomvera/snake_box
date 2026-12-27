import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2753174 : Store4 := (node (node (node (node (node (lf 57349) (lf 11658900734477227950124) (lf 132506789404841) (lf 125358687682646)) (node (lf 114361021612168) (lf 43985364631620) (lf 62129789829200) (lf 114361021612168)) (node (lf 55528894341157) (lf 1712329) (lf 1153060609606910172) (lf 55528894341157)) (node (lf 4228243495) (lf 1826911) (lf 3162439) (lf 4228243495))) (node (node (lf 13221601413) (lf 8523341871) (lf 9150666052579047833768) (lf 13221601413)) (node (lf 1220755) (lf 14631420108) (lf 2056439) (lf 1220755)) (node (lf 1324083581899038726) (lf 50583239802948) (lf 141304359002353) (lf 1324083581899038726)) (node (lf 7583703081) (lf 140752388325584) (lf 3277149) (lf 7583703081))) (node (node (lf 11208351879) (lf 117111478853765) (lf 139104396091597) (lf 11208351879)) (node (lf 1237015) (lf 15906611405) (lf 16577781975) (lf 1237015)) (node (lf 101716705222823) (lf 999917328870719638) (lf 3350935) (lf 101716705222823)) (node (lf 29140480991253) (lf 59380406698020) (lf 3187075) (lf 29140480991253))) (node (node (lf 11342520453) (lf 12027736546106405347334) (lf 13503584177088541343790) (lf 11342520453)) (node (lf 120956615032972) (lf 16040714439) (lf 16980599003) (lf 120956615032972)) (node (lf 7315267629) (lf 68725718605909) (lf 3309863) (lf 7315267629)) (node (lf 4094124083) (lf 60480052543526) (lf 1867876) (lf 4094124083)))) (node (node (node (lf 1106053) (lf 12685058221) (lf 136905372803301) (lf 139652339056726)) (node (lf 3422724115) (lf 114912455614661) (lf 9445818464107210014928) (lf 3422724115)) (node (lf 99517413531813) (lf 6107603027) (lf 1153060608667254972) (lf 99517413531813)) (node (lf 11879702695) (lf 69825364418639) (lf 3162443) (lf 11879702695))) (node (node (lf 7231862348606289805445) (lf 4161241136) (lf 62129722662989) (lf 7231862348606289805445)) (node (lf 14295408787) (lf 7315529805) (lf 2056419) (lf 14295408787)) (node (lf 127004935774343) (lf 120960574963908) (lf 141304224751857) (lf 127004935774343)) (node (lf 1080961229026328744) (lf 17181688016) (lf 3162467) (lf 1080961229026328744))) (node (node (lf 7305658333200028598407) (lf 125908377182341) (lf 1080994217999302828) (lf 7305658333200028598407)) (node (lf 14429642887) (lf 6376005711) (lf 140754200477880) (lf 14429642887)) (node (lf 8560081976655523119240) (lf 6376104027) (lf 3326217) (lf 8560081976655523119240)) (node (lf 29140413874196) (lf 128108474179749) (lf 109962437656616) (lf 29140413874196))) (node (node (lf 1646729) (lf 127008023060679) (lf 132507192058031) (lf 1646729)) (node (lf 221207) (lf 62127843434569) (lf 16846119099) (lf 221207)) (node (lf 3984766962290204639244) (lf 16980353243) (lf 3244331) (lf 3984766962290204639244)) (node (lf 12685107355) (lf 9076870068535266394310) (lf 2064508) (lf 12685107355)))) (node (node (node (lf 1409359877) (lf 1135011022429913260) (lf 136904835899561) (lf 139653412798566)) (node (lf 10403111059) (lf 1044949476249747592) (lf 9445818463007429755056) (lf 10403111059)) (node (lf 125905424130181) (lf 14430150867) (lf 69827176415294) (lf 125905424130181)) (node (lf 16040452263) (lf 14967070935) (lf 3293515) (lf 16040452263))) (node (node (lf 4764803079) (lf 46734143692805) (lf 68726792429645) (lf 4764803079)) (node (lf 1745045) (lf 7315628109) (lf 1859763) (lf 1745045)) (node (lf 1384489) (lf 120960574849172) (lf 1157564759124410608) (lf 1384489)) (node (lf 1378133375302656018) (lf 194620404039779) (lf 3195245) (lf 1378133375302656018))) (node (node (lf 1188972292462395396) (lf 1026937276964839556) (lf 69826572574823) (lf 1188972292462395396)) (node (lf 101165137297544) (lf 5302181903) (lf 8523849851) (lf 101165137297544)) (node (lf 483375) (lf 8255168603) (lf 3293461) (lf 483375)) (node (lf 828761849185206420) (lf 1044961022799544484) (lf 109963242962996) (lf 828761849185206420))) (node (node (lf 1679501) (lf 118211393151111) (lf 140203773452495) (lf 1679501)) (node (lf 778303) (lf 14027448521) (lf 68726792364093) (lf 778303)) (node (lf 11611185293) (lf 14832804045) (lf 3227955) (lf 11611185293)) (node (lf 1548349) (lf 9076870068535266164902) (lf 131954818023496) (lf 1548349)))) (node (node (node (lf 4630814725) (lf 516143) (lf 132506789159081) (lf 139654620758136)) (node (lf 1220629) (lf 181425459019852) (lf 811091) (lf 1220629)) (node (lf 1026915284316102788) (lf 14430134419) (lf 9445881521099733975230) (lf 1026915284316102788)) (node (lf 1450033) (lf 17114587343) (lf 3293521) (lf 1450033))) (node (node (lf 9597689991) (lf 11953940561512800755716) (lf 13429788191944442740780) (lf 9597689991)) (node (lf 12147925125) (lf 15906513101) (lf 16712130791) (lf 12147925125)) (node (lf 26391030841380) (lf 47834259308566) (lf 3227907) (lf 26391030841380)) (node (lf 102266662445202) (lf 59930162520101) (lf 3285391) (lf 102266662445202))) (node (node (lf 13490004103) (lf 56630687899719) (lf 69826438291535) (lf 13490004103)) (node (lf 12349259912) (lf 14027448519) (lf 8523833403) (lf 12349259912)) (node (lf 12483674284) (lf 14832853147) (lf 3309861) (lf 12483674284)) (node (lf 16711622837) (lf 61029808365639) (lf 139650057355316) (lf 16711622837))) (node (node (lf 113261375774854) (lf 1035945575865442438) (lf 1080995317645164718) (lf 113261375774854)) (node (lf 55528357437477) (lf 132505178579145) (lf 563017030879117372) (lf 55528357437477)) (node (lf 1433647) (lf 1810637) (lf 3178821) (lf 1433647)) (node (lf 4094074925) (lf 128108608659657) (lf 125358553464916) (lf 4094074925))))) (node (node (node (node (lf 155653) (lf 12685107381) (lf 136904835915977) (lf 131955757547606)) (node (lf 114361021595784) (lf 40136872591368) (lf 62129789829168) (lf 114361021595784)) (node (lf 55528894275589) (lf 1974481) (lf 1153060609606910140) (lf 55528894275589)) (node (lf 7449468967) (lf 69825364451415) (lf 3227975) (lf 7449468967))) (node (node (lf 11074183301) (lf 12819316910) (lf 9150666052578913616040) (lf 11074183301)) (node (lf 12147925139) (lf 1679437) (lf 2023651) (lf 12147925139)) (node (lf 1324114368627269638) (lf 50583239802900) (lf 17249067261) (lf 1324114368627269638)) (node (lf 11879702697) (lf 14899970256) (lf 3293533) (lf 11879702697))) (node (node (lf 11208417415) (lf 125907571875973) (lf 139104127590605) (lf 11208417415)) (node (lf 5838659603) (lf 15906480269) (lf 2039929) (lf 5838659603)) (node (lf 101716705222821) (lf 1108007568553951382) (lf 3178761) (lf 101716705222821)) (node (lf 33538661720085) (lf 55531914428452) (lf 3219847) (lf 33538661720085))) (node (node (lf 13490004101) (lf 118211393167559) (lf 13503584176538181550126) (lf 13490004101)) (node (lf 120958896783508) (lf 16040845519) (lf 16980598971) (lf 120958896783508)) (node (lf 4094009381) (lf 68725718556749) (lf 3326247) (lf 4094009381)) (node (lf 4228341811) (lf 56631426072614) (lf 1884262) (lf 4228341811)))) (node (node (node (lf 1204357) (lf 139100905971885) (lf 132506789388489) (lf 136354743648356)) (node (lf 3422740499) (lf 1044949476249747652) (lf 9445818464107210014896) (lf 3422740499)) (node (lf 125905692598437) (lf 5704933395) (lf 2089087) (lf 125905692598437)) (node (lf 12819243183) (lf 6376054863) (lf 3195211) (lf 12819243183))) (node (node (lf 1105927) (lf 1613893) (lf 62129722662957) (lf 1105927)) (node (lf 117110136283283) (lf 6241755205) (lf 2056403) (lf 117110136283283)) (node (lf 127005338427527) (lf 120960574963860) (lf 17249050873) (lf 127005338427527)) (node (lf 3959857203) (lf 17181671632) (lf 3309923) (lf 3959857203))) (node (node (lf 1122313) (lf 1026937276964864197) (lf 1135039063399170220) (lf 1122313)) (node (lf 117657878806662) (lf 7449747535) (lf 136905708339384) (lf 117657878806662)) (node (lf 8560118005452542083208) (lf 8255152219) (lf 3178773) (lf 8560118005452542083208)) (node (lf 32988905898004) (lf 130307497435301) (lf 131952670539816) (lf 32988905898004))) (node (node (lf 13490266249) (lf 118210990497927) (lf 140203907735759) (lf 13490266249)) (node (lf 778267) (lf 62127843418185) (lf 2072701) (lf 778267)) (node (lf 11879686309) (lf 1810651) (lf 3260715) (lf 11879686309)) (node (lf 16845873339) (lf 9076870068535266394278) (lf 2080894) (lf 16845873339)))) (node (node (node (lf 4630585349) (lf 1564735) (lf 128108474212521) (lf 136355548954736)) (node (lf 12013723795) (lf 1044949476249731208) (lf 1007715) (lf 12013723795)) (node (lf 125905692565637) (lf 14698586323) (lf 69826371108926) (lf 125905692565637)) (node (lf 12819226767) (lf 17114587355) (lf 3342667) (lf 12819226767))) (node (node (lf 2617434119) (lf 55530236715013) (lf 68726792429613) (lf 2617434119)) (node (lf 12147925125) (lf 6241755149) (lf 1728691) (lf 12147925125)) (node (lf 26940786663461) (lf 1761367) (lf 3162371) (lf 26940786663461)) (node (lf 12550840499) (lf 15504023779) (lf 3309933) (lf 12550840499))) (node (node (lf 1188989884648439812) (lf 1630279) (lf 62129856897103) (lf 1188989884648439812)) (node (lf 10067542152) (lf 7449862223) (lf 8389615707) (lf 10067542152)) (node (lf 163831125229612) (lf 4501428942933745877018) (lf 3178789) (lf 163831125229612)) (node (lf 846776247694688404) (lf 1062975421309026468) (lf 125356405981236) (lf 846776247694688404))) (node (node (lf 13758472325) (lf 127007486173319) (lf 140203773452463) (lf 13758472325)) (node (lf 4228079639) (lf 16174948559) (lf 68727664902236) (lf 4228079639)) (node (lf 15906218149) (lf 16980353237) (lf 3309875) (lf 15906218149)) (node (lf 4094124085) (lf 9076870067985174806694) (lf 136352864600136) (lf 4094124085)))) (node (node (node (lf 11074084997) (lf 8523341871) (lf 136904835670185) (lf 139654889193596)) (node (lf 46732801122323) (lf 1695949) (lf 811059) (lf 46732801122323)) (node (lf 25841275035655) (lf 14698569875) (lf 9445881521099197104318) (lf 25841275035655)) (node (lf 3288719401) (lf 140202699612375) (lf 3342673) (lf 3288719401))) (node (node (lf 10134560903) (lf 117111747322053) (lf 139104396091621) (lf 10134560903)) (node (lf 14295408773) (lf 14832738501) (lf 16712130775) (lf 14295408773)) (node (lf 22542538801160) (lf 51682885550102) (lf 3252619) (lf 22542538801160)) (node (lf 1482805) (lf 55531981545509) (lf 3309935) (lf 1482805))) (node (node (lf 110512261111943) (lf 47833655336967) (lf 69826438291503) (lf 110512261111943)) (node (lf 12349243528) (lf 14966989007) (lf 8255135803) (lf 12349243528)) (node (lf 1417261) (lf 16846151899) (lf 3326245) (lf 1417261)) (node (lf 16711622825) (lf 56631493189671) (lf 1638472) (lf 16711622825))) (node (node (lf 96766553849992) (lf 1646665) (lf 1144046262788145326) (lf 96766553849992)) (node (lf 29139809902597) (lf 16174948557) (lf 68726725247036) (lf 29139809902597)) (node (lf 3288719399) (lf 2072797) (lf 3227973) (lf 3288719399)) (node (lf 8389107765) (lf 128108608659625) (lf 136353669906516) (lf 8389107765))))) (node (node (node (node (lf 155655) (lf 139100906021045) (lf 136904835915945) (lf 136353804124246)) (node (lf 1543675923) (lf 43985364631560) (lf 62129789599792) (lf 1543675923)) (node (lf 10773348923201055662084) (lf 1728595) (lf 1153060609606779068) (lf 10773348923201055662084)) (node (lf 7449600047) (lf 6376087639) (lf 3293511) (lf 7449600047))) (node (node (lf 13221666949) (lf 4228358193) (lf 1941613) (lf 13221666949)) (node (lf 14295408787) (lf 5436448837) (lf 2023635) (lf 14295408787)) (node (lf 96218610196615) (lf 46734747664404) (lf 17249067257) (lf 96218610196615)) (node (lf 132503030849705) (lf 17181688028) (lf 3342685) (lf 132503030849705))) (node (node (lf 13355901063) (lf 125908377247941) (lf 139104127590573) (lf 13355901063)) (node (lf 5838659591) (lf 1695823) (lf 141303956185273) (lf 5838659591)) (node (lf 101716168319113) (lf 1108003719927611542) (lf 3211529) (lf 101716168319113)) (node (lf 32988906012708) (lf 59380406452260) (lf 3342715) (lf 32988906012708))) (node (node (lf 110512261111941) (lf 127007486189767) (lf 140203907735783) (lf 110512261111941)) (node (lf 990895282450497676) (lf 16040714383) (lf 17114816731) (lf 990895282450497676)) (node (lf 7315234853) (lf 1567320846287716428) (lf 3162411) (lf 7315234853)) (node (lf 4501284810151336230938) (lf 60480052314150) (lf 1966192) (lf 4501284810151336230938)))) (node (node (node (lf 1204359) (lf 16980091061) (lf 132506789388457) (lf 139653278580836)) (node (lf 10134659219) (lf 936859236700815496) (lf 8892402629997261095088) (lf 10134659219)) (node (lf 99517145063557) (lf 6107619411) (lf 69827176546398) (lf 99517145063557)) (node (lf 11879702671) (lf 8523604055) (lf 3244363) (lf 11879702671))) (node (node (lf 1543577607) (lf 46734412161093) (lf 68727060930637) (lf 1543577607)) (node (lf 1220741) (lf 7315497029) (lf 2056371) (lf 1220741)) (node (lf 95668787273862) (lf 117112082825364) (lf 17249050865) (lf 95668787273862)) (node (lf 3557187603) (lf 1859683) (lf 3342691) (lf 3557187603))) (node (node (lf 40134925950983) (lf 954875284611965060) (lf 1135037413527748780) (lf 40134925950983)) (node (lf 12416376981) (lf 6375989319) (lf 140754200363192) (lf 12416376981)) (node (lf 8560118009301034107016) (lf 6241869851) (lf 3227925) (lf 8560118009301034107016)) (node (lf 846777897163571364) (lf 1062977070778040516) (lf 139649252048936) (lf 846777897163571364))) (node (node (lf 1155205) (lf 127007083520135) (lf 140203907735727) (lf 1155205)) (node (lf 778263) (lf 1513254010252525640) (lf 68727732019293) (lf 778263)) (node (lf 15906250925) (lf 139103053766869) (lf 3309867) (lf 15906250925)) (node (lf 12819325083) (lf 8781695141208057757862) (lf 117661166649416) (lf 12819325083)))) (node (node (node (lf 2483200005) (lf 516155) (lf 136905372803273) (lf 138554572243056)) (node (lf 14161207443) (lf 647245) (lf 1007699) (lf 14161207443)) (node (lf 125906229436549) (lf 14295916691) (lf 9445881521099734106334) (lf 125906229436549)) (node (lf 16040583343) (lf 14967038159) (lf 3178833) (lf 16040583343))) (node (node (lf 4764917767) (lf 55531042086981) (lf 13429734148748914294828) (lf 4764917767)) (node (lf 14295408773) (lf 14027432133) (lf 1126035161941164210) (lf 14295408773)) (node (lf 22542605918217) (lf 51682885648454) (lf 3187075) (lf 22542605918217)) (node (lf 12148170899) (lf 1876069) (lf 3342701) (lf 12148170899))) (node (node (lf 1122439) (lf 47834058006599) (lf 69826572574799) (lf 1122439)) (node (lf 12349259924) (lf 7449731087) (lf 8389615675) (lf 12349259924)) (node (lf 1433773) (lf 14967087323) (lf 3227941) (lf 1433773)) (node (lf 846777897163456660) (lf 1062977070777794724) (lf 131953475846196) (lf 846777897163456660))) (node (node (lf 13892706439) (lf 127008023044231) (lf 131407143362735) (lf 13892706439)) (node (lf 1351717) (lf 1712335) (lf 68727664902204) (lf 1351717)) (node (lf 15906349229) (lf 1810645) (lf 3277117) (lf 15906349229)) (node (lf 8389107771) (lf 132506789404901) (lf 138551887888456) (lf 8389107771)))) (node (node (node (lf 13221568645) (lf 1040447) (lf 9150666052579048063144) (lf 13221568645)) (node (lf 46732801122309) (lf 1794253) (lf 679987) (lf 46732801122309)) (node (lf 56628003282983) (lf 1744981) (lf 9445881518900173848766) (lf 56628003282983)) (node (lf 3288703017) (lf 140202699579599) (lf 3178845) (lf 3288703017))) (node (node (lf 11208302727) (lf 125907840344261) (lf 132507057823949) (lf 11208302727)) (node (lf 14295670933) (lf 15906480325) (lf 17114783975) (lf 14295670933)) (node (lf 26391030841352) (lf 122609976533143) (lf 3293443) (lf 26391030841352)) (node (lf 33538661834789) (lf 59930162274341) (lf 3342703) (lf 33538661834789))) (node (node (lf 1122437) (lf 56630687948871) (lf 13503584177088541540430) (lf 1122437)) (node (lf 119859250946194) (lf 16040730831) (lf 13946306041455445753914) (lf 119859250946194)) (node (lf 3288703013) (lf 9224371956933029675162) (lf 3211559) (lf 3288703013)) (node (lf 136351858458792) (lf 61029808136231) (lf 1736788) (lf 136351858458792))) (node (node (lf 114358739894408) (lf 40136939708425) (lf 1974385) (lf 114358739894408)) (node (lf 55528894308389) (lf 1712333) (lf 141304224653501) (lf 55528894308389)) (node (lf 4228259887) (lf 16980353237) (lf 3260741) (lf 4228259887)) (node (lf 8389107757) (lf 136905372803303) (lf 138552693194836) (lf 8389107757))))) (node (node (node (node (lf 141838207991812) (lf 16980091067) (lf 128108608430249) (lf 138552827412566)) (node (lf 1812111379) (lf 43985364615176) (lf 62129655382064) (lf 1812111379)) (node (lf 10773348927599370608644) (lf 5839167571) (lf 1139548160517701820) (lf 10773348927599370608644)) (node (lf 4058562945784431820814) (lf 8523604059) (lf 3342663) (lf 4058562945784431820814))) (node (node (lf 13221798021) (lf 499761) (lf 68727060930661) (lf 13221798021)) (node (lf 12147925139) (lf 6241787981) (lf 2023603) (lf 12147925139)) (node (lf 127005338443943) (lf 50583239688212) (lf 17249067249) (lf 127005338443943)) (node (lf 132503030833321) (lf 140752388325584) (lf 3318163) (lf 132503030833321))) (node (node (lf 13356032135) (lf 117111747289221) (lf 130307497500845) (lf 13356032135)) (node (lf 14429642899) (lf 5436465223) (lf 140754200477928) (lf 14429642899)) (node (lf 8560118009301034123428) (lf 1108007568553853078) (lf 3227913) (lf 8560118009301034123428)) (node (lf 32988906012692) (lf 130307766132933) (lf 1376296) (lf 32988906012692))) (node (node (lf 1384585) (lf 113812943986823) (lf 132507192058063) (lf 1384585)) (node (lf 120958896734348) (lf 1712209) (lf 17114816699) (lf 120958896734348)) (node (lf 7315365933) (lf 14832853205) (lf 3195179) (lf 7315365933)) (node (lf 12819341499) (lf 128108608413863) (lf 2031736) (lf 12819341499)))) (node (node (node (lf 9798992004) (lf 16980091053) (lf 136904835899593) (lf 136354877866086)) (node (lf 12013707411) (lf 1044945627757707400) (lf 9445818464106941382832) (lf 12013707411)) (node (lf 125906229469349) (lf 5839151123) (lf 69827176546366) (lf 125906229469349)) (node (lf 11745419407) (lf 8523604047) (lf 3260747) (lf 11745419407))) (node (node (lf 2617319431) (lf 55531042054213) (lf 68727060930605) (lf 2617319431)) (node (lf 1482901) (lf 5167947789) (lf 1859795) (lf 1482901)) (node (lf 126455515504774) (lf 990909030104334484) (lf 17249018097) (lf 126455515504774)) (node (lf 3959840787) (lf 6913040483) (lf 3178861) (lf 3959840787))) (node (node (lf 40134925950981) (lf 1026932878649892996) (lf 1957999) (lf 40134925950981)) (node (lf 12416360585) (lf 7449731143) (lf 2056315) (lf 12416360585)) (node (lf 385069) (lf 6376087635) (lf 3277077) (lf 385069)) (node (lf 846777897163571348) (lf 1062977070778040484) (lf 1474612) (lf 846777897163571348))) (node (node (lf 1417357) (lf 127008023109831) (lf 132507191861423) (lf 1417357)) (node (lf 778255) (lf 1513271052884099148) (lf 68727731888189) (lf 778255)) (node (lf 12684992677) (lf 16980353243) (lf 3326251) (lf 12684992677)) (node (lf 12550824091) (lf 9076843046387410583718) (lf 125357748158536) (lf 12550824091)))) (node (node (node (lf 4630683653) (lf 8523341883) (lf 136905372803241) (lf 139654083887216)) (node (lf 12013756563) (lf 745551) (lf 1007667) (lf 12013756563)) (node (lf 810742502202318980) (lf 14698602707) (lf 9445881521099734106302) (lf 810742502202318980)) (node (lf 16040452239) (lf 17114587351) (lf 3211601) (lf 16040452239))) (node (node (lf 4765048839) (lf 55531042021381) (lf 13429788193594314162220) (lf 4765048839)) (node (lf 14295670933) (lf 14832771277) (lf 17114800375) (lf 14295670933)) (node (lf 26940786647049) (lf 51682885648406) (lf 3195139) (lf 26940786647049)) (node (lf 12550824083) (lf 59930162520133) (lf 3211631) (lf 12550824083))) (node (node (lf 11342520455) (lf 43435608825863) (lf 69826572574767) (lf 11342520455)) (node (lf 101165137297544) (lf 4058707078566841466894) (lf 8523833435) (lf 101165137297544)) (node (lf 1532077) (lf 16846135515) (lf 3260709) (lf 1532077)) (node (lf 12416622761) (lf 1892455) (lf 138550545711156) (lf 12416622761))) (node (node (lf 13892968591) (lf 1035941177416278150) (lf 1144046262788341966) (lf 13892968591)) (node (lf 29140078370853) (lf 14027432137) (lf 68727664771132) (lf 29140078370853)) (node (lf 15906218125) (lf 16980353229) (lf 3350935) (lf 15906218125)) (node (lf 68723570860085) (lf 136904835916005) (lf 139651399532616) (lf 68723570860085)))) (node (node (node (lf 11074117765) (lf 8523341883) (lf 8855486620552901755048) (lf 11074117765)) (node (lf 1243022085866012676) (lf 1794255) (lf 67076786634802) (lf 1243022085866012676)) (node (lf 56627600613383) (lf 51132995510293) (lf 9408965512754617893054) (lf 56627600613383)) (node (lf 7583703085) (lf 1144036915530088654) (lf 3244381) (lf 7583703085))) (node (node (lf 13355786375) (lf 125908377215173) (lf 132507057823917) (lf 13355786375)) (node (lf 117110136283269) (lf 13758931085) (lf 17114783959) (lf 117110136283269)) (node (lf 26391030824968) (lf 1108007568553951430) (lf 3326211) (lf 26391030824968)) (node (lf 33538661834773) (lf 59380406698052) (lf 3252619) (lf 33538661834773))) (node (node (lf 13490004101) (lf 56630687883271) (lf 13503521126143398363182) (lf 13490004101)) (node (lf 103364428988556) (lf 14966972615) (lf 17114833147) (lf 103364428988556)) (node (lf 4094042157) (lf 1810525) (lf 3227943) (lf 4094042157)) (node (lf 4228358203) (lf 60480052543558) (lf 1753174) (lf 4228358203))) (node (node (lf 114361021612172) (lf 44535120453641) (lf 62129856946225) (lf 114361021612172)) (node (lf 55528088969221) (lf 16174948553) (lf 139104127525053) (lf 55528088969221)) (node (lf 7449485359) (lf 16980353229) (lf 3293509) (lf 7449485359)) (node (lf 68723570810925) (lf 132506789404873) (lf 139652204838996) (lf 68723570810925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x144230ec2590669 0xc1c19b461f89a2 0x13cc24a83208c43 0x189624a85108c47) (w 0x189e25f839d067d 0x143a314c2590675 0x12ac28a462b88a2 0x94127462d894a)) (q (w 0x1404194832b0876 0x372317c31309c2 0x18c607080e703d2 0x18ce28084ab0655) (w 0xc8a31ac4df0a01 0x12fc1a14637860e 0x18ee26884f68c73 0xd061a084a5068d))) (q (q (w 0xcaa1a3c39504c6 0x10ec31a463d816e 0x19062e1858a8c7f 0x1412321c2ff0741) (w 0x9ac024464589be 0x191e24c83c28093 0xd12324c26907dd 0x1254286464b84d2)) (q (w 0x8ec194464d866a 0x194613583408c9f 0x1332329c5230c89 0x129c0e74655882a) (w 0x196617f83aa8caf 0x196e2e780b70bb9 0x17fa32ec43b0a11 0x164232fc5d9016e)))) (q (q (q (w 0x54c14c856d0b4e 0x198e23681588cc3 0x73a332c4bb0991 0xb543264667836a) (w 0x15042b742d185a2 0x126c1e142d582a6 0x193610685048adf 0x171a334c37d0655)) (q (w 0xa42335c5cf03ae 0x1422336c28f056a 0x1422337c37f0882 0xe443284671884a) (w 0x19ce26b85108ca3 0xc9233ac4e106b9 0x15b40a9449d893a 0x19de25b84c88adb))) (q (q (w 0x34a33cc37b0c99 0x7642e7467b80d2 0x19fe0fd863a8cfb 0x36a340c0fd0389) (w 0x13a425a4683815a 0xa6432085b689d3 0x1452320c45f0b6f 0x16fc29c468589be)) (q (w 0x1a2600385690d0f 0xf341e881730895 0x81410581588d17 0x1c343858c840b) (w 0x16fc2c646878532 0x1a3e24983c08d1b 0x562348c443079d 0x1e2349c207041e))))) (q (q (q (q (w 0x3f41e1418f831e 0x14fe2a0853e8d2b 0x15061908499077d 0x4e2333c0a70ccd) (w 0x1344279469781fa 0x1a6e27084b48d33 0x1a762f084270bc9 0x1a7e247816d0911)) (q (w 0x562226c489089a 0x10bc27a46a189ce 0x1a9611783208d47 0x14e629d8539000d) (w 0x176a29dc2d50b79 0x13ca353c5e1045e 0x49c0ac46a9855a 0x1a2634481528d57))) (q (q (w 0x54a356c497038d 0x124c1df45698ad2 0x16362c682988d5f 0x1ac6104820302b1) (w 0x1ace190849509ed 0x88a35ac4ad03a5 0x68434b46b782ae 0x73e0b781ce8d2f)) (q (w 0x39a04bc0970371 0x11141e741b980da 0x1ae624b8510888b 0x14ce29a8533000d) (w 0x61422f82170a75 0xf4229ac50d0a22 0x7ec27a453b8492 0x1af624b84f68d77)))) (q (q (q (w 0x144235fc05d00f9 0x1b435f46c1843a 0x7a60f482108d7f 0xce2108c06b01b5) (w 0x8403e46c38182 0x12e426346c5803a 0xcc21f3c3e70d8f 0x14942f546c98456)) (q (w 0xc4419643e787ce 0x1b061c686c08d97 0x1b360e4849b0781 0x1b3e19c849907bd) (w 0x140c256816b0399 0x1144286416d82da 0xfdc1d983ee8da3 0xe5419f46d38972))) (q (q (w 0xc5c1c8833e8dab 0x1b661d783e08daf 0x11ea36dc0f503a9 0x5c407346dd85c2) (w 0x116422d86608dbf 0x1b8e20184ca8dc3 0x2cc06d801b03a1 0x1b9624983de8167)) (q (w 0x1b9e1bb82f70755 0xea2374c4d10a19 0xe541d446eb85e6 0xde41d546ed85e6) (w 0x1a0e03186828ddf 0xf12378c42709e9 0xfdc26546f3884e 0x2bc0ea46f58972)))))) (q (q (q (q (q (w 0x1be622783e88def 0xce237dc43b0a05 0xfc1f746fd84b2 0x1c0605b832c8dff) (w 0x12f41f984a90a2d 0x1c0e25881cc8a2f 0xeaa258c4b103a1 0x14fc00347058572)) (q (w 0x1c1e1cb83408a7f 0x742384c3070df9 0x9b4148470b822a 0x73e0e781d08e1b) (w 0x32a31cc3970c71 0x120a387c00b0012 0x7c436d471188a2 0x1c4e00f80e68db7))) (q (q (w 0x141a38ac3af07c5 0x13443604717899e 0xbfc1ff82908e33 0x1c761c083a48e37) (w 0xfa237cc2530df1 0x74196471f8766 0x143a390c0b501b6 0x9b438d472389a2)) (q (w 0x146423686a08e4b 0x1a342bd446d8a3a 0xf4a346c2390532 0x128428e47278952) (w 0x5c408c451b8a36 0x1040c7451d803e 0x25e0f780968083 0x1b8a0c7c52f0ca9)))) (q (q (q (w 0x82c0b641ef8972 0x82e1c482d082db 0x1a168c53d000d 0x15940a940078a6e) (w 0x14f62b381528a6f 0x6c20a9c56b02a5 0x15cc0d845658ae2 0x159e2c482988363)) (q (w 0xa622b5c58b0531 0x164414c45718b1e 0xa662c982988ae7 0xec22c4c5ad0761) (w 0x16a41d8458b8b56 0x13762e284dc8763 0x14da2c0c5c10b01 0x17042b345378b82))) (q (q (w 0xec62e083b08acf 0x1a2c7c5c30b61 0x170c29e40078b86 0x15ae2e1856a8a7b) (w 0x15322a3c5bf0a8d 0x16fc2aa454d8b7e 0x157e2df855e8aab 0x160a2bdc5bf0af5)) (q (w 0x16fc2b245838b7e 0x155e2dc85568acb 0x54a2bec5b90af9 0x16e42b841538b72) (w 0x15462d385508ae3 0x16122bfc5a70afd 0x169c2cc45858b4e 0x164e2d385a28b23))))) (q (q (q (q (w 0x15ca168c5a705a1 0x15dc2ad45738b4e 0x158e2bb85628ab7 0x18ba2a4c5770a91) (w 0x3f43664577853a 0x18b423582a08b33 0x13ec21283d28b47 0x16a607e83c48b4f)) (q (w 0x15be07e856f0389 0x168c2d5c3990541 0xcac31983130882 0x16439245a386e6) (w 0x16c6120800e8b5b 0xdcc1958331062a 0x6b40d586888b73 0x72c0e380fb0b7f))) (q (q (w 0xbfc12182928b83 0xbec24445c38816 0xe4c2d5443d887a 0x11240ba85048b8b) (w 0xcc415e84ab0c5f 0x1b361b986330656 0x1b8e17f84190521 0x1ca61c583850ae5)) (q (w 0x1cae306822f0bed 0x742396c21d0bd5 0x18bc280472f821a 0x1cc617983a08c5f) (w 0xc5400747338732 0x1bc424b86808e6b 0x62c0c9807a8e6f 0xf0424984f28317)))) (q (q (q (w 0x1cee0b984488e73 0x1a2239ec49d038d 0x146239fc11d023e 0x16cc21c474189be) (w 0x12fc3a044398ae6 0x1d161af86708e87 0x15d23a3c2c10891 0xf7a0a9c20102a6)) (q (w 0x20a100c3af08a2 0x1bc202fc06d00be 0x84127457589a2 0x2f4073832f057e) (w 0x1d2e26a84f68e93 0x143a28fc4bf0a3d 0x144a3a6c17d02fe 0x10da0bec17d02fe))) (q (q (w 0x16523a7c5670b5e 0x58421b45958ace 0x1d4e1d7849e8ea3 0x150621882350a81) (w 0xf8a3a5c1f50e95 0x5ec36c43e3806a 0xebc1e0475582fe 0xf8e01983e28eaf)) (q (w 0xf12247c465091d 0x14123acc2ab0562 0x1442256c1d3095a 0xefa3adc21709b2) (w 0x9a41f4475d8562 0x1d8621285008ebf 0x127a3b1c3110c79 0x13d21dcc4ed0772))))))) (q (q (q (q (q (q (w 0x3d41e246af8d5e 0x1d9e26c850e8ecb 0x188e15282a90c45 0x1da62b985b30869) (w 0x15b23b5c5bd08bd 0xa823b6c19b033a 0x9a4148476f89c2 0xcb415d824e8ee3)) (q (w 0x2c05587738656 0x1dde23483f08eeb 0xa823bcc11b0279 0x2ac007477b84c6) (w 0x19b4128828e8efb 0xfa40c8812c8eff 0x74145478187de 0x2ac19647838522))) (q (q (w 0x11e60ca84788157 0x3a3a1c7430d0a 0x11ac22647858632 0x11ae03880e6889b) (w 0x93a3c3c2dd08f5 0xe6c19f4789857a 0xfa41f383ea8f17 0x9da1f3c4b70a16)) (q (w 0x14ac264478d85c2 0x19de29286768f1f 0xcc23c8c52d0a01 0x10ec280479386e6) (w 0x1bfe01e86fe8f2b 0x1e5e0fd842709f5 0x36a3ccc425077d 0x3a3cdc0ad00ba)))) (q (q (q (w 0xb7c13b479d80b2 0x12ec18c83450686 0x1e8602e800e8f3f 0x36a3d1c4510a25) (w 0x8e23d2c0d50076 0x4623d3c5330af2 0x2b400741cf839e 0xf3a3d5c0a10f53)) (q (w 0x115428647ad8766 0x95410582d68f5f 0x8ac194420b88aa 0x1ec611783c285af) (w 0xc8a3d9c2ff0751 0x1cda1a7c349069e 0x94195473783f6 0x90419847b58652))) (q (q (w 0xc0c1d340bb8176 0x1ee613283e88f6f 0x1eee0eb810f03a9 0x1ef625e84650a29) (w 0x18c23dfc2e70745 0x13041a2407380e6 0x1f0603580d68c63 0xcb2325c4c10c95)) (q (w 0xbd41d447c3847e 0x1f1e20186c68f8b 0x1f2619582bb0659 0xff625c83fd098d) (w 0xcc23e5c3f70d8d 0x1141a147cd86e2 0x9c41a047cf867e 0xb6c18b82a084e3))))) (q (q (q (q (w 0xa4433683450682 0x1f4601e80430976 0x1f4e25d852f098d 0x45a3eac43b079d) (w 0xf1c2634447888e 0x18ce3198793094a 0x11e628a84790a31 0xc4428ac0b10cd1)) (q (w 0x128425587ce8faf 0x1f6e1bd83a48fb3 0xa323eec7050a11 0xcc211ec2f7047a) (w 0x194415047df847e 0xe5c1d04347868e 0x1f8618a832a8ca3 0x170a138c0c904e1))) (q (q (w 0x8f41a345c380c6 0x8f602c80c904d6 0x1f0a135c1770895 0xe4433a47e3862a) (w 0xe4c272835c8ceb 0xca4255850086bb 0xa323f2c2b50572 0x7f435147e780c6)) (q (w 0x1fa60ec84c88d47 0x1f3a3f5c1750895 0x101426547ed862e 0x1fbe0d08484880b) (w 0x192a3f8c1fb09f5 0x1f441f7464b8632 0x100c13484bb0f02 0x83432e47d18766)))) (q (q (q (w 0x137c10686fa8fe7 0x11be237848a8feb 0xa4a3fbc277067d 0x2943f147f985fe) (w 0x1fee02c80d88fc7 0xca23fec0c101a9 0x148c31a47ff86e6 0x742400c3730c6b)) (q (w 0x9406b4803816e 0xe041d14805803a 0x20260b88116900f 0x164617785910ac1) (w 0x149c14d82f30899 0xd0c13a8784889b 0xfa23c2c4c10682 0xd2414c480b897a))) (q (q (w 0x9c08b480d8562 0x26c04e853e901f 0xda418b86749023 0xbc417b82a08ceb) (w 0x16fe2df81c685ef 0x1e2e25f83170f15 0x193a409c1ff09ed 0x59427d464f86e2)) (q (w 0x1cba40ac1ff038a 0x14ac332472f817e 0x205e25981d08ccb 0x9323afc3b30ebd) (w 0x129c4014819857a 0x10d427a481b8996 0x1dde0938776903b 0x9b6094826d07dd)))))) (q (q (q (q (q (w 0x19c2361c2530d85 0x5dc224467183e2 0x264364481f8586 0x208603580d28d93) (w 0x127a16dc2db0755 0xe5c1d2482389ae 0x1d160f88744904b 0x932325c0c70c95)) (q (w 0xbec2484827804e 0xddc3ee44418882 0x1f7618183a88923 0xddc414c2fb0755) (w 0x20b61ba832a9057 0x9aa02fc30100bd 0x149c399426b8586 0xade15b87e48587))) (q (q (w 0x206a290c5210fe9 0x10043bb473383b2 0xdb61b685768eef 0x1e7a2a0c3630a81) (w 0x149c2d1400d801a 0x168e25f87428aef 0xfc2105c3890415 0x1dd21f6c3ed0946)) (q (w 0xd8c31143f1862a 0x82e174820a8c47 0x1fca34ac3af0d29 0x1d142d4474386f6) (w 0x39a3bac56f0d4a 0x1f96284879f903e 0x7223f9c7550271 0x148c34241038206)))) (q (q (q (w 0x1ede29387b68feb 0x464072800b01b9 0xdbc32640e58a3a 0xaec413436f89c2) (w 0x9c1e4824e8577 0x206e12c83de8793 0xdec3f2481f875e 0x324063800e905f)) (q (w 0x2fe05f877c9063 0x1df61b186a90641 0x27a419c18308c5 0x41a41ac5330a96) (w 0x28c06a415d82ba 0x73c4014837818e 0x11cc1f641cf816e 0x1a3e34786f09007))) (q (q (w 0x141a16dc2db0749 0xde41d3483986f6 0x60c242483b85f6 0x12543d7483d82f6) (w 0xbc41cc83a68f5f 0x10c0238340907f 0xec01f83409083 0xab42158660807f)) (q (w 0x1b5a421c3c30782 0x1432422c4c104d2 0x982423c4d70706 0xe2433048498b0e) (w 0xbd415043838706 0x14a4263484b85fa 0xfe43af484d8976 0x150e29985428ebf))))) (q (q (q (q (w 0x213e2b4855f0241 0x39a428c3890a25 0x34a429c17702ea 0x12242ac0c9007e) (w 0xfe0648841007e 0x115428682c90901 0xe2412a83348093 0x96c40885888a1b)) (q (w 0x21441a484184b2 0x117e0bf845e90af 0xb0616082b90745 0x18aa42cc22d0d0d) (w 0x11c1f4485b89a2 0x160c130485d87d6 0x23406d485f8b1a 0xe1c370486181b2))) (q (q (w 0x1982370c50f0c3e 0x14fc424442f885e 0xf3c40783cc9093 0xdcc18887b4901f) (w 0x2196022827890c7 0x58e0b181670781 0x14a433c22f0d29 0xd8427945438a86)) (q (w 0x1cfc09c486989a6 0x21b626884f490d7 0x8a240fc451103d 0x8bc192486f8342) (w 0x21ce011811690e3 0x4ea43ac5370b5d 0x1654177487787ba 0x3fc11b83c28b2b)))) (q (q (q (w 0x47c12f871481ff 0xf0e10b8766823f 0x1d9e16387af0669 0x121a3d7c3010745) (w 0xd2427948798342 0x57c330487b89a6 0x21fe0cf822890fb 0x1202440c2a7090d)) (q (w 0x220e21684f3054e 0x15b2240c4270901 0x18aa442c21b042e 0xb3c14c46e58dca) (w 0x222624983e0910f 0x14e2323c22f0c8d 0xdc09e488b813a 0x1212446c2610062))) (q (q (w 0x215a447c2d30592 0xc1c3108335006a 0x224e29187409123 0x6c40f181e10451) (w 0x8d43ae83208363 0x1c54167846083c3 0x1d443ab81330db2 0x78e3aa85b50b7a)) (q (w 0x15c62b885a106c9 0x13da38ac29706c9 0x13d2269c36109a6 0x5ec09147518866) (w 0x4ea3aac13b027e 0x16741b2475d806e 0x1d0e2968742912b 0x17aa44bc60d0c2e)))))))) (q (q (q (q (q (q (q (w 0x14862f085e50a42 0x16bc40ec4d51039 0x22661b085670cc2 0x48a44dc4d509e9) (w 0x574083813d029e 0x226444a414f8eaa 0x7d440e48958ace 0x15742ac814e903b)) (q (w 0x186a44ec00705a2 0x57409e4897912e 0x9f43d3415d8276 0xf74289489f8026) (w 0x1ba4167866087bb 0x228e12e86609143 0x1444289834b110d 0x2282443c2d1110a))) (q (q (w 0x2286374861f030a 0x1d42452c34b0d81 0x874428475183fa 0xcd41558571059e) (w 0x1d4c1304851860e 0x163429f85830116 0x1ba426882cf0532 0xaac4528851006a)) (q (w 0x8dc31083350646 0x1d4e1838325045e 0x14fc0d881a103c5 0xebc24f808b05a2) (w 0xeec02987548363 0x161c24f85630a92 0x6c442482610116 0xd841558335006a)))) (q (q (q (w 0x188418382970696 0x1b620d8c22f046e 0x15c20f1c7570266 0xbfc14543bb8556) (w 0x30c29f454987fe 0x161e01a825d0532 0x1cac30885490c2d 0x19622a4c3b50456)) (q (w 0x15242ed85e50a4e 0x217c16382cf0fde 0x94c155835f0b0e 0xcd41178237006a) (w 0x1d4c0d88621060e 0x6c618383250646 0x211c13083d9093d 0xd94130c2970696))) (q (q (w 0x15e42bd85810b3e 0xaac3d382390116 0x53a14bc335006a 0x159c2c685530abe) (w 0x15262b1814e87b3 0x95413e825907b1 0x9f412c814e8b03 0xa642b1855b0d1a)) (q (w 0x6443b885e8ab7 0xb3c2ad82310026 0x15222adc3610dd2 0x15261d885890aa6) (w 0x1b041a58581052d 0x188419a80350556 0x9844514297860e 0x15742b485650246))))) (q (q (q (q (w 0x6743b685850a7a 0x4fc09d817b0eb6 0xc11880130032 0xcd401a82ab052e) (w 0xaac2ad8621060e 0x18841838335006a 0xaac06187a68007 0xd2c1ec4261806a)) (q (w 0x22740458549093e 0x98412a827d04b2 0xd4155830704c3 0xf6629085e8852f) (w 0x174c2ea85230c7d 0xf62290c5d70bb2 0x684290813f0342 0xa5c0098019027e))) (q (q (w 0xc1c19a835f0c42 0x7d444a40038006 0x226a14bc3610cc2 0x207429e43d983ea) (w 0x9743aa855d0b1e 0x5ec0ce81a1052e 0x4c00c813f0276 0xaac18382610556)) (q (w 0x954343417b806a 0x5ec00142618462 0xc1c19a8323064a 0x221a001c1b10c42) (w 0x474330417b8a7e 0x5409f41b184ba 0x8741ee45218022 0x6742b4855f0eaa)))) (q (q (q (w 0x54290813b0336 0x1d6c42b80350022 0xc1c19a80350006 0x148c33c413b8c42) (w 0x14f62f583dd89be 0x152612a8595050d 0x179429386590bb6 0x17a41b183610bd6)) (q (w 0x4429081a10a7a 0xcd418f835f1122 0x7e40e54553860e 0x89435c455b81ee) (w 0x640e481cb027e 0x60c2b445658026 0x144c0e181f90272 0xb443b6821d0452))) (q (q (w 0x60e04e809b0a72 0x156c155856502f5 0x57c0e5417b864a 0x5f42b4415f81ee) (w 0x135c14c415f82be 0x5f62898511059e 0x4fc24d8163113d 0x15a407b81c90396)) (q (w 0x1d6c0af817d0442 0x89416a817c82bf 0xb3c2b841638336 0x886288851309ae) (w 0x9f412c81230279 0x15a42bf855f0472 0x58c110821b110a 0x60e3ad818282c7)))))) (q (q (q (q (q (w 0x8b413088411045 0x89604d8307045e 0x126e00b822f1139 0xa2e17f840b0515) (w 0xc8c19282ab02bd 0xcd401a853f0a72 0x15ba0afc621060e 0x159619085a90e8a)) (q (w 0x160613e82590ea9 0xcd401a875b02c5 0xc8c19282ab0c42 0x22820b1c1c7060e) (w 0x71c0b1836103ee 0x3f407b815f035a 0xc94155833501f6 0x5ea0afc3070646))) (q (q (w 0xd40af81c9035a 0xc1c1918621066a 0x57c01a818282bf 0x4ec3108307066a) (w 0x13640ef85108277 0x58e31f85e482bf 0x15a43b682190451 0xd2c24f81ab037a)) (q (w 0x1e9c12c82610b16 0x3ec07e853905a2 0x5ee01a82ab060e 0x16040c1c543027d) (w 0x1c168855d0eda 0x89c09f41bd806a 0x72c0d581bd0026 0xc942ad817b0392)))) (q (q (q (w 0x188418383350646 0x15f412a823882f7 0xd942ce85a10ace 0x15cc2c542278556) (w 0xec226cc25504b2 0x8e4346857904ba 0x89c277849f09b2 0x30c0bd42278556)) (q (w 0x4f2001c0030c42 0x5ee168876d0a86 0xf6c0bd821503c9 0xd3424f88410b16) (w 0x26c16883070696 0x70c0e080fd013a 0x5ee39f817a8763 0x127c0f9834b09b9))) (q (q (w 0xd842c644d9838a 0x102c1ea44dd86c6 0x5a40bd45798876 0xb440d581bf0eda) (w 0x85410c856882d3 0x179414585e08afb 0x9f424d45858bb6 0x4dc143449b84b2)) (q (w 0x15f41b28229054e 0x169407b81c30762 0x48a2c3c31f1022 0x1db409c82290432) (w 0x13642c4c1ab037e 0x96440883070b0e 0x22240f244d99082 0x3a4424846188c2))))) (q (q (q (q (w 0xa54099819b0eda 0xec42be83650452 0x14e407b81c10386 0x16f4042809d05a2) (w 0xec601a88110b4a 0x7922c3c2950e29 0x1db42be81f30356 0xd2c1a68183033a)) (q (w 0x21aa1a5c2d10a72 0x7140fc81f30eda 0xd9415982b102d2 0x161c42482d10696) (w 0xec42be886e8567 0x136415980f70386 0x20442d282d10a72 0xd404e80070aba))) (q (q (w 0x226c3b6434b810a 0xd362be84350452 0xd3407b85890389 0xb1c167825d0fde) (w 0x7ec26983630532 0x16d416885390696 0x274003855d1022 0x1a5a12ec085006a)) (q (w 0x10dc2b4827f107a 0x7ec0fc81f30566 0x1a542b787590eaa 0xc7c12e80fd0b52) (w 0x20442da85a50a72 0xd404e80070aba 0x1db4114425d810a 0x127c130857d09b6)))) (q (q (q (w 0x160407b81c10386 0x14e41838841045a 0x274003855d05a2 0x68407484608567) (w 0x5ec11481510266 0x3dc0e081c30afa 0x6f2074c0850a72 0x5a40e2813383e6)) (q (w 0xab4157884901d2 0x27415987a7052a 0xd440885bd010a 0x6ac3b6818281d3) (w 0x3f43528133038a 0xc1c12e832101d2 0x21401a809d05a2 0xc1c19a80030276))) (q (q (w 0xa9c2c840e98c42 0x148414387550342 0xc844488011002a 0xc1c12a82590936) (w 0x154c33d85d08267 0x4cc44880170642 0x21406080990276 0xc1c19a80350006)) (q (w 0x48a001c0e90c42 0x95412c82990ac6 0xc9415587a681d3 0xe2c2b841238646) (w 0xc9419182ab069e 0x96c1304133860e 0x79c331413b845a 0x5bc251846d0d0a))))))) (q (q (q (q (q (q (w 0x10ec2058579079a 0xce20a8c4df0df6 0xc1c1c280ed0276 0xdec0b140ed8136) (w 0x1eda0b4c5230bc2 0x17d4076832106be 0xe0418385270f66 0x4cc0b4817b8c2a)) (q (w 0xbcc3b741698006 0x14b441d83a70f22 0x183430b843b06f6 0xc1c081690c36) (w 0x16cc2c9858682d3 0x156c3ac84370e9e 0xc1c1918599069e 0xdec32c418381fa))) (q (q (w 0xce4018875c837b 0xa6440881f3818a 0x976183838b070a 0x148c2b28235846a) (w 0x60c0bd80fd060e 0x6f4395417b8006 0x185c1da852d0aca 0xc1c0b4817b0c36)) (q (w 0x5a41c6800282d3 0x58e0b185e082d3 0xeea0bdc0f10451 0x223c1918325069e) (w 0xab424341838342 0x3b434681bd854a 0x9861c2809d111e 0xa562b882b11101)))) (q (q (q (w 0xc1c1c282610642 0x7c4044261911e 0x223c1a48294855f 0x60c0d08260852b) (w 0x5a60b48003060e 0x14fa0c1c0c50671 0x72411b880d035a 0x3f419183250b32)) (q (w 0x8d40e4c3070716 0x8d618380fd03e6 0xc843ac834906c9 0x72440885a5046a) (w 0xc1c0b480fd03e6 0x223c21a41698006 0x66c2d782358532 0x156c2e085330a7e))) (q (q (w 0x71c0d681cb01f6 0x1343b6877884c3 0xace34685730cc2 0x4f42d7819b0a6d) (w 0x1fbc0168033086a 0xb3416482d30672 0x13d413082b38566 0x71c07d84970356)) (q (w 0x3ee0fd855b0396 0x4de09b8135030d 0xc941a7836301f5 0x97207dc3070646) (w 0x125c18f84f9055a 0x9720c3c1c1037e 0x61c19081bf86c6 0x61e07d83070382))))) (q (q (q (q (w 0x205427d82ad0469 0x7ec3a5876d09a6 0x27440882d10b6a 0x3ec18f81870136) (w 0x13ec15682b2830f 0x706183874b09a6 0x3b604e80ed0d19 0x7cc07b81c30381)) (q (w 0x274183831f030e 0x61e001816901f6 0x706408838b0531 0xd8c0cd81a11131) (w 0x70c1c5823582f6 0x61c19081bf01ee 0xc1c0b4800301f6 0x7cc12e81c881f7))) (q (q (w 0xc1c07d80fd0a82 0x53a07dc1690006 0x53e19c86fd04fa 0x22e11c853f0116) (w 0x60a099c1330005 0x5a6000868d04b6 0x57411c857f0ab1 0xce40168033050a)) (q (w 0x60e00082cd0592 0x1340ae80330671 0x15cc346855904b6 0x58a0c1c0010306) (w 0xd7c0b1c8970a46 0x61c0d08294830f 0x60c34341878b9e 0x17a20dfc3850716)))) (q (q (q (w 0x15840a7416382c6 0x60c34680850ab2 0xe2c00b81bf0e52 0x5442f2414f870a) (w 0x54629185e10bb6 0xa2c15082e10911 0x10ec296840b05fe 0x183430b85f706d2)) (q (w 0x53c151822d02a2 0x17a41c0830702c6 0x6f40a741518456 0xc842e781510342) (w 0x54618385e9030e 0x17920b1c4a90799 0xe340a841878a5a 0x4ce09980fb0006))) (q (q (w 0x54625e84730fe9 0x6f61d983f50799 0xce4019802d02b9 0x153c2b38557059a) (w 0x14000809f0a96 0x70e29387b282bb 0x16120e4c0c510ad 0xce412988790456)) (q (w 0xa9411682ad0392 0x5c07d8003029e 0x5ea00bc3070642 0x162a0a7c235033a) (w 0x41c24f813907b6 0x7d40fe84ef0eda 0x13742b98555029e 0x215c0448339059a)))))) (q (q (q (q (q (w 0xd2407d8307106a 0xa5a083c3630006 0x66c0ce81a10716 0x574083852102f7) (w 0xc1c00b834906c6 0xce200bc0fb0006 0x30c2bd808b044e 0x163414c85590ac2)) (q (w 0x60c1c58729037e 0x22c1c5814e8117 0xc1a7832501f6 0xc1c00b832306c6) (w 0x4c0bd813e8117 0xc8c1b183250032 0x22c1838003002e 0xb419c40138266))) (q (q (w 0x1b6c27d4017827a 0x6c43f9408b8e72 0xb3442f8661020f 0x10cc0f988570672) (w 0x13dc27d84d5077a 0x150407d800309a6 0xc1c19082370d4a 0x22441a41338026)) (q (w 0xef41db81f3093e 0x121a0a7c35110f6 0x1d520aec13d04fe 0x4400a80ff075e) (w 0x15b2000c09f0002 0x10cc24f81af020e 0x561d783c109da 0x151c3b680530279)))) (q (q (q (w 0x217c0d8858d0ae6 0x21419c82cd00a7 0x46c00b40ff800a 0x159c29b876d059a) (w 0x27c41a854b0aa2 0x8dc0fe814f01fe 0x1a94190874b0266 0x3ec00183070c6e)) (q (w 0x14a00bc0130a82 0x5407c83bd07b2 0x15cc061833910be 0xc1c1c580050692) (w 0x8dc00b85410006 0x1db2029c013045e 0xce41de888d07b2 0x14e4062811f03e6))) (q (q (w 0xe2c2c685730b06 0xc1c11b822f00a6 0x5c1a480130a82 0xee41df40538006) (w 0x3a200ac3af002a 0x27e09c82290302 0x27c3b680f103c9 0x15cc1e284ed09e2)) (q (w 0x27e1a482cd10be 0x4d409b815d08b9 0x152441984828187 0x86407780c3027a) (w 0x1abc0fa86610eda 0x217c04f80f90772 0xb342b985bb002a 0x21404480870672))))) (q (q (q (q (w 0x2002c349000a 0x1372000c54d0abe 0xc9400280010716 0x150407d830700a6) (w 0xe3400180170026 0x173c29e85e90006 0x6001838d01f6 0x22a001c5230749)) (q (w 0x1b0c06b4005884e 0x169a009c06b0dc6 0xa1200ac4b103e2 0x540ea4017805a) (w 0x1b40144015821e 0x14e1de8104805b 0x2162e787f10bd1 0x562f480150bc1))) (q (q (w 0x1435380130bc9 0x42e38015076a 0xc8411586370132 0x19aa002c5e9060e) (w 0x1600281bb0002 0xf541ef83fb0bc5 0x3b42f082cd05a6 0x124c0e280f5077a)) (q (w 0x109427b84d3092e 0x171c2e7808503f6 0xc8411583230002 0x212009c307000a) (w 0x141908013055a 0x171a002c5e9060e 0x148c3ed40138002 0x162f580050702)))) (q (q (q (w 0x1d9200ac6930c89 0x1eec0ea85e10d3a 0x1782042c7bb0d4e 0x200c23183fb0902) (w 0x82435886ab02f2 0x17943df80850406 0x178c12980af0422 0x38c0f68222810b)) (q (w 0x1ddc23286b10a36 0x178c25e80850a4e 0x30419c86fd04a6 0x2bc10885db060e) (w 0x342042c0010b8e 0x2bc042808780ce 0x16ec00085c70cd6 0xd7c1c083630e52))) (q (q (w 0x17a2042c38b000a 0x52042c08507ba 0x2142e740158a46 0x2261de8168810b) (w 0x22e0d281a702b1 0x24404a835d0541 0xa44065866d05e2 0x178c0358821080e)) (q (w 0x94c12d825f0bb6 0x70401580c50672 0x25618383330132 0x6427a80890a7d) (w 0x71c0e58497035a 0xe2c14c8095064a 0xd7c183836303f6 0x171c00280850692))))))))) (q (q (q (q (q (q (q (q (w 0xc2f440858002 0x141af8381010a 0x21c2e340038bd6 0x304000866b0132) (w 0x11cc1fd83e8800b 0x178c25886b1097a 0x1a9c12c810f0f76 0x171c12987c10bb6)) (q (w 0x1419280af0002 0x30400083070cd6 0x173c3108307066a 0xef409140058006) (w 0x6b400c813b09ea 0x71c0e58325092e 0x52042c4d3060e 0x1374190408782a2))) (q (q (w 0x22618382550276 0x176a04ac67b0b91 0x30404a809f9042 0x27429c80890132) (w 0x7ec26980850136 0x1a4a042c0350002 0xecc32983ef024e 0x22625e837b07f6)) (q (w 0x68c28b81930101 0x1a4c10786ab08e6 0xbbc23e87e5040e 0x19c14382a705ce) (w 0x178435386a500a2 0x96412a85e30112 0x17a42ed852306f6 0x2641298001060e)))) (q (q (q (w 0x1c2a288110b36 0x171c410809b013a 0x26404280c10002 0xdec04340c3806a) (w 0xc1c0618334810f 0x30e00280030c42 0x1b9c062c3930541 0x176c291883f074a)) (q (w 0xc1c191835f0bd2 0x1a9c04485e281a3 0x34413d82590bd2 0x4c183832504a6) (w 0xc3108335010a 0x17ac00283070186 0x1611888588007 0xa1a044c38d0005))) (q (q (w 0x1ff431040c3854e 0x2bc00981d70112 0x117c11440138b9e 0x1d3411440d18a1e) (w 0x59400c805281c7 0x14e0fd84f50396 0x26c04e853909b9 0x14a074c3250642)) (q (w 0x134418f84dd0aaa 0xd437482cf01d2 0x1a22029c307066a 0x204c0af809b013a) (w 0x614029863b0646 0x188419a86e9006a 0x418384d10c3e 0x14e04480130006))))) (q (q (q (q (w 0x1460be80510185 0x151441085db043a 0x27401a80070a7e 0xc9419a80990136) (w 0x418386210182 0x30e04480130006 0x3a6155821d0441 0x1e54206843b02c5)) (q (w 0xcd4074800281db 0x14c077c089060e 0x3cc1a940538186 0x894002817d092e) (w 0x26c190822d0a1a 0xc8c19a80351022 0x26404f8005860e 0xc31086370182))) (q (q (w 0x14e00980530112 0x1c10e854500a1 0xc9404d809d1022 0x4c001808501de) (w 0x18841838335006a 0x252003c0890002 0x3a406083250132 0xcd40098003010a)) (q (w 0x1c0448621060e 0x252003c0530002 0x1c1918099000a 0xc1c06080130006) (w 0x22400080530c42 0xf5413580288003 0x1608584448007 0xa82003c46907d5)))) (q (q (q (w 0xc0c1d5401386f2 0x14611586b2806b 0x1e52029c20d0ded 0x14bc26640858a5a) (w 0x2bc35881d48113 0xb641288292812b 0xe8204fc77f0536 0xa6c14e82b9073e)) (q (w 0x1012061c62f0a02 0x9440c40e98972 0x10ba012c3d1079e 0xdac00940ef885a) (w 0x3ce249884281e3 0x3e624382cb0905 0x3ee25b8525098d 0x201207fc24d0d15))) (q (q (w 0x12f43fa41058e1e 0xddc150410788e2 0x86c071411b86d2 0x1fc418f81c681c7) (w 0x48e0ed86f4823f 0x4ba00cc0190e79 0xd84330412f8312 0x21d421a413386c6)) (q (w 0x4060808660826b 0x5209bc2e70501 0x8743d1401586f6 0x178c3e385da8273) (w 0x72c33885988277 0x53e28e86b4827b 0x144422b845501e5 0xfba079c75b0a26)))))) (q (q (q (q (q (w 0x119c3dc41518086 0x1834433861082bb 0x58e3cc848a82bf 0x18ba0b2c3f50f59) (w 0x14020b4c5010e0a 0xe920bdc44306fe 0x5f616d80c5818a 0x60628084a9101d)) (q (w 0x18ba0c1c2a90871 0x7120c2c5010572 0x2b40dc40f781ee 0x66e3d580d28327) (w 0x67642383c30361 0x11020d1c4c10ebd 0xffc0ae41ad8a5a 0x6be164876682bb))) (q (q (w 0x11220d8c20d0ccd 0x93c28281750caa 0xaf426683c70f6a 0xdcc28084a50652) (w 0x5d629584c90942 0x1f1a0dcc22f0ee9 0x6ec33e41bf8a56 0x71616c83e88383)) (q (w 0x3a2027c04f0d0d 0xe3409c40e983b6 0x13841b480c28393 0x16602c829083e7) (w 0x34a103c6f90a25 0x5cc072421180ba 0xdbc28484ad09c6 0x396106837b0c9a)))) (q (q (q (w 0x1e7c073814f1071 0x394296820d06f6 0x53e444862a81cb 0x1dfa106c52907f9) (w 0x93204fc09f10ca 0xcd2110c289056a 0x81e10e838d040e 0x131a09ec0fd0279)) (q (w 0x91415042258a56 0x14ac3e586cc844f 0xb9c43c4231841a 0x8d628083ab084a) (w 0x34a11cc06101a5 0xc5411c800f00ae 0x8e60ee80b10cd2 0x8e611c80b101a9))) (q (q (w 0x19a418a83330195 0xb7415040cb8162 0x201c19b4251856a 0x11402183f304a2) (w 0xc1425783130196 0x2c43348793094a 0x32e11c80c106e6 0xdb411cc2fb0541)) (q (w 0xdcc32c83ab05b6 0x1b240e5425b8a5a 0x1daa12ec0fd0ade 0x93c3ff425f85aa) (w 0x30c15b84ab04c3 0x6fc05a83f70756 0x8c411283730a56 0x4fa106c20d0972))))) (q (q (q (q (w 0x834065404b8096 0x42ee80cb8666 0x8c60aa86b6841b 0x14043da87890651) (w 0x89a13ec4a1094a 0x3b63ca80ed09c2 0x9fe1e98873065d 0x562144c3930f79)) (q (w 0x138c002808b08de 0x16206843b0952 0x1e4c259872f049d 0xdcc31e80b703ae) (w 0xdcc3da82608117 0x1600280ec84c3 0xfca076c3130a29 0x4ae23a812b04e6))) (q (q (w 0x3b607682db0541 0x982139c2dd07d1 0xdcc0c282b70956 0xdcc3198668830b) (w 0x41e1cc81068517 0x78a14ac3990751 0x1d820f1c71108a2 0x125430e4297899e)) (q (w 0xa82152c6d10547 0xa5c38842a78256 0x8fc13f42978da2 0x60425484ab0842) (w 0xf5c38884250a02 0x2c419841818986 0xc1416b828284ff 0x9fa141c61d04b2)))) (q (q (q (w 0xa4a13fc23f06fa 0xab611f806b0826 0xace15c82b50799 0xa8e360838d0545) (w 0x96c1b981850755 0xb1e05b86cc8573 0xdcc400844301d9 0x173438e82a48593)) (q (w 0xa961b985cb0592 0xb24166c2a30c2d 0xb3e26f82348593 0xeac11a82b70edd) (w 0x60a11ac37305b6 0x8d4164415b82b6 0xe240ad4183854a 0x60438887ef108e))) (q (q (w 0xb3c2fb8451052e 0x60c2e485f10342 0x96c1da837309d6 0xb6c113415b8572) (w 0x2dc31e87930626 0x56e15c815b06e6 0x6060ad85230bd5 0xb340c0881f0bc1)) (q (w 0x6060ad852304b6 0x10a4100819d07c1 0xebc22881e30856 0x17242f885ef0bee) (w 0x56c291825b0302 0x1214154856a8303 0x4840cf855d0e22 0x18ac10b821b109e))))))) (q (q (q (q (q (q (w 0xf9442384930066 0x82c228881b0d9e 0xce12c85cb0b9a 0x126417388070c39) (w 0x1ffa090c81b0fde 0x109411583cd095e 0x13a0c1c8790502 0x1264186830f07c6)) (q (w 0xe0430e86290506 0x60c17382eb0746 0x9641b9812108a6 0x148c01982a30c2e) (w 0x15ac2cb82ec8067 0x1c443f782a9035e 0x17dc22881a1108e 0x60401985c90be2))) (q (q (w 0x96c210815b0a46 0x5a2019c5e30986 0x13e1b984df0a46 0xbdc02c82670541) (w 0x1e4c2dc83130476 0x130c20e80b10cd2 0xcc13f825b0066 0x96c02785ea8067)) (q (w 0x56e0e485e48243 0x212090c25b0242 0x3b2002c373000a 0x200422183730a46) (w 0x3b609085eb010b 0x3b2002c52d0009 0xcc090800502b6 0x96c0b440058bc6)))) (q (q (q (w 0xdcc06584df0a46 0x101c1364033800a 0x17aa076c4af094a 0xb1c2118523040e) (w 0x129400284c304b6 0xdcc31e84af060a 0x15dc1cf41218066 0xdcc296864302ba)) (q (w 0x141c39d81d282b7 0x16e4153820482bb 0x48411d815b02ba 0x12ac25984af0626) (w 0x2dc31e8793094a 0xcc1b980050666 0x91c3d2800e8243 0x75c04583f10f26))) (q (q (w 0xcc05b81210066 0x19a407685b88117 0xcc090808b016e 0xf2c0e94033800a) (w 0x9241e9408b8a0e 0x1404280ca81db 0x4ac10240858066 0x924113808b001e)) (q (w 0x12ac25983150626 0x2dc31e8793094a 0x3b2045c3730766 0x22c04240ed822a) (w 0xe7a002c033000a 0xe8425582610536 0xdcc0c281f30186 0x186440f86128067))))) (q (q (q (q (w 0x13c019852b0c16 0xce12d80050666 0x9f4112825b083d 0xcc307804f8a56) (w 0x17ca019c373000a 0xdcc0028033009e 0x13e33980f28067 0x148c06580b701c9)) (q (w 0xcfa019c0330572 0x3f43d84085872e 0x30e188833e8117 0x4b2065c4670e3d) (w 0x11e1f583e9008e 0xe92072c5230b45 0x98c19f40f386d2 0x4ae444850e8243))) (q (q (w 0xfca090c3950241 0x56e260833f095e 0x1f120aec4bf0fe9 0xe440794169872a) (w 0x21625f80848303 0x60e238826f1015 0x61625f83971125 0xcfa07bc1ff01ed)) (q (w 0xff20cec4a70966 0x42ee41af8a5e 0xf420ebc5df0393 0x7ec11441e387ee) (w 0x22c24c887083e7 0x80621d81648117 0xe8a0aec39702b9 0xd7c27d420785fa)))) (q (q (q (w 0x8d611583bd0662 0x222a127c7c9049d 0xdd419842618136 0xfac07d86dc84c7) (w 0x9b625c83f70da6 0xe9213ec2fd0755 0x1d8a13fc39106ce 0x64423d428386ea)) (q (w 0x1b7a14bc3ef07d2 0xa8e42983d302de 0x3ca152c3910f9d 0x2d419640f38a46) (w 0x1f241e4832c854f 0xade35e86808553 0xc82145c28b0d99 0x93c38042b98c8e))) (q (q (w 0x32e13780ca849f 0x1bc2163c1a103e5 0x8c19642c9892e 0x89a013c311004e) (w 0x1e141a2835505be 0xcfa166c4c10622 0xb3e26083e905c6 0x1b520a8c1510f01)) (q (w 0xa82168c4c104de 0xb7e1b882d786ce 0x3a171c3670655 0xdc441442eb814a) (w 0x23404880de85db 0x3761ac80dc8123 0x39a055c3150155 0x1332070c0e103d2)))))) (q (q (q (q (q (w 0xe820f4c52f0812 0x78a177c2f30a5e 0x90415341e38766 0x98e05882628483) (w 0x2132153c3750745 0x7439a42f1882a 0x98c3d280db0656 0x149c247401d86ea)) (q (w 0xc7e12287cc860f 0x1ca190c21d10b5 0x34a039c29d06f2 0x65c03c4325815a) (w 0xca641482a0832f 0x12d2197c67d0991 0x234047834306b6 0xb3404984b4811b))) (q (q (w 0x234195832d06ae 0x2361d984c10622 0x9da047c4c10195 0x65a049c78b0fda) (w 0x18b431340cb85ca 0x1b920cbc2dd05b2 0x6441f742cd88a2 0x130413483b307f2)) (q (w 0x3920c8c47708f6 0x18c3ce40e5872e 0x23e1fa808e85b3 0x11e219cc2750c61) (w 0x2b4039434389ca 0xafc126400b8016 0x125c07b40218042 0xc6c27440738d46)))) (q (q (q (w 0xafe18b869a81ef 0x29e05380b9001d 0x78a18dc2270799 0xecc113831b088e) (w 0xd2432041e387ee 0x143c0bf847f05a6 0x1aec15882290a22 0x5fe0fd863b09a2)) (q (w 0xc6e05280b5001d 0xa4a1a2c1fb0d5d 0x80217cc23b05f2 0x80621d81bd0576) (w 0x13d406882b10b6d 0x13dc1a484d10c76 0x1c8c30f82d309a2 0x8a40b084f481a3))) (q (q (w 0x8cc140416183fa 0x15cc10582cb086a 0xb2c00b85388417 0xc3418786610416) (w 0x16d4374833b066a 0x15b416a85690706 0x3ce1c980f2802f 0xa2a105c3170549)) (q (w 0xe740cb42338a56 0xa2e13782ce832f 0x93a136c3b304d9 0x8bc15c40b7816e) (w 0x1f40c68078849f 0x5bc07340798106 0x38203ec2af01c2 0x11a0c6c26b10a6))))) (q (q (q (q (w 0x9ae24683eb0312 0xa2629384e50511 0x12a4350818907d5 0x14bc01a4189897a) (w 0xecc1fc8648806b 0x6c00742a58982 0x1f3a00dc7a501b6 0x1f8215cc4bf072e)) (q (w 0x88413540a98152 0x13041f48115021e 0xfd40de81650766 0x88620487d2837b) (w 0x9ae17a83950745 0xc9215dc1970751 0x15400742cb80c6 0xc3612486ca859f))) (q (q (w 0x1e0414d800901fd 0xb3a07fc3b3052e 0x12cc0e742cf80ba 0x2de0f786f5016e) (w 0x73e18983670c79 0x18e2187c0c90ff5 0x34a18bc0c70632 0x149c32142cf859e)) (q (w 0x91e1238330864b 0x16d414c843510d1 0x8460568210866b 0x1aa219dc29f0685) (w 0x218c17542ab8556 0x91a1a1c3110cd2 0x32419c424786e2 0x181c00085fc8693)))) (q (q (q (w 0xb2c3ce80d28697 0xd361c886428597 0x93415a80cf0105 0x45c0b58173079a) (w 0x1f440128023055e 0xf3a011c3f70766 0xdd4058818d00fa 0x4b402c80fe80fb)) (q (w 0x11c13686dd0f0e 0x14bc1fb83b30972 0xb02023c7cb0a4a 0x112c14d829d073e) (w 0x1f40238155101e 0xfdc1d9852f0a4a 0x1bd40e081230f96 0x9d40a88338808f))) (q (q (w 0x89c05581e280b3 0xa2c007808d0542 0xfdc091831100b2 0x14ea02cc4b90766) (w 0xfdc1d98059004e 0x1cb40f9867c804f 0xf9c29785e50342 0x1bd43e583f70766)) (q (w 0x16609185e90b8e 0x55440780f10319 0x12e407f826f0dba 0x1643e883f70766) (w 0x48c02380270046 0xfdc07d40238dea 0x9c0e08022804f 0x1792011c47d0dea)))))))) (q (q (q (q (q (q (q (w 0x8e3e580230a5e 0x8e011852b0f95 0x602013c0f70541 0x125c35d40478a56) (w 0x17a40df803280b3 0x3a42e385e50e6e 0x17a203ec0230bc2 0x17842f287370fae)) (q (w 0x8c33e807d0bbe 0x20ba03ec0e90b8e 0x1314066856f03e2 0x171c2f287370bd2) (w 0x1a9c2f0867d01d2 0x8c03e85dd0806 0x2ae1bd8508811b 0x22c04c804b01a5))) (q (q (w 0xf5c262813b011a 0x68407e807d0bba 0x19f407485c70bca 0x1b1a025c0230bc2) (w 0x171c39b85e90a56 0x12c01185e10cfa 0x1bba025c5e501d2 0x1e943d0407d85fa)) (q (w 0x22e057883701b6 0x17a42e387370b9e 0x177c2f285e10cca 0x8c074804b0002) (w 0x31c390800e811b 0x1774188804b0192 0xbac3b940cd811a 0x2d436540cf8622)))) (q (q (q (w 0x8c19c80cf100a 0x1774066831103de 0x1dca066c04b011a 0x196a067c32d020a) (w 0x2cc05b40f78e6e 0x33c25987370b9e 0x177c01985e901ee 0x171c01185e1019a)) (q (w 0x17740f785e501d2 0x72011c04b011a 0x7f416a401d8162 0x12e02c81c68067) (w 0x16612e835f056d 0x37a046c4270d1d 0x6bc01140b381ba 0x14d412a80168047))) (q (q (w 0x2de3118660802f 0xa3c1f682510521 0x1e14064800e819b 0x3a60fd8574819f) (w 0x33e06780c70f09 0x23207bc31305c5 0x23621386af046a 0x22a07fc6ff0e19)) (q (w 0x1e0a045c5cf03b2 0x10c066410585ee 0x6dc013403b8076 0x10e13e817c804f) (w 0x178a066c11f0d5d 0x1c642f4411f8046 0x2a61ba80a88247 0x33621382c90199))))) (q (q (q (q (w 0xa8209dc4bb0dad 0xe4c19d41518722 0x1a120aac023096e 0x12fc1ce862705c2) (w 0xeac1cc82de82d7 0xb7c06241738752 0x316176817305e6 0x173a0b9c2830b9d)) (q (w 0x14943f440bd817a 0x1bb441582a082fb 0x6de1ca82ee835f 0x24a057c0af0b9d) (w 0x173a049c29f0736 0x2d412341b5836a 0x70629380c4837f 0x71e22b874d0909))) (q (q (w 0x173a0ecc2090b9d 0x7342e741098212 0x7460e885ce839b 0x173a0e9c1d30b9d) (w 0x2e42e741d583aa 0x28e05185ce8173 0x173a086c10d0b9d 0x80c2e741b38366)) (q (w 0x43e08785ce83c7 0x77208ac1150b9d 0x6ec08b41dd8376 0x7be31e85ce822f) (w 0x25a101c6b10b9d 0x5b42e740978376 0x81610285ce82db 0x173a104c70b0b9d)))) (q (q (q (w 0x1d242e742278e06 0x91e3a185ce846b 0x173a126c7330b9d 0x2fc2e74251906e) (w 0x95632b85ce817f 0x173a04ac0950b9d 0x6c42e7405380a6 0x8360dd820c8363)) (q (w 0x382076c0ed0b9d 0x29c2e740e18376 0x6360dd818c814f 0x173a0ddc1cf0b9d) (w 0x205c2e741bd837a 0x5f60be85ce839f 0x40e11b849d0205 0x189402781e10201))) (q (q (w 0x115c22a85110926 0x640e5404f8a26 0x2b40164019813a 0x77c3a6887c8203) (w 0x21b4024848310f6 0x134444186e90e46 0x6cc0f181d28093 0xce0fa803283bf)) (q (w 0xd1a0f0c3110c9d 0x2ec052800f0192 0x296188832b03c2 0x29205dc4d10dc1) (w 0xddc3bd40a586ea 0x6440d141e186d2 0x8de25381d083c7 0x39a12ec3970575)))))) (q (q (q (q (q (w 0x46c1d540b38166 0x8dc197426d8dda 0x2ac30342378cfa 0xaa2055c1f103f6) (w 0x112a11bc237094a 0x2bc06d427d89fe 0xa2e05887c28507 0xa7638781dd01ad)) (q (w 0x44c1e981770051 0xc6c14e800e8053 0xa34149840f04ce 0x1f8c16c82ad047e) (w 0x9f40e941138622 0xa4089811501da 0x99c18d800f0fbe 0xa3425784b30536))) (q (q (w 0x1f8c16c82930816 0x2f40694029847e 0xc440148279008a 0x8fc146829307f2) (w 0x362069c7e305b2 0x34c13c804503ba 0xa3420783f90052 0xc4411f82ad0526)) (q (w 0xc4c17b87e305b2 0x8ec13140298516 0x34e17b83a0808b 0x213a076c0b10465) (w 0x59c1144037806e 0x6ba089c19f0906 0x9da08ac52d0302 0x4ee25d813b0416)))) (q (q (q (w 0x11440e3883d1111 0x4d416983c282cf 0xe3c14c41358ed2 0xa7c09d4177870e) (w 0x12ec112413b8046 0x103c07d419f881e 0x3c12187e681f7 0x27604e8102835f)) (q (w 0x36a043c397010d 0x34a081c0af0cd6 0x34e1cb852301e6 0x25e33a8097057d) (w 0x1412079c2dd0389 0x53a0e2c5030e8e 0x7ec066414f88a2 0x440188834838f))) (q (q (w 0x177a008c2870502 0x9a404240318002 0x5360a685c6810b 0x742087c10f0b8d) (w 0x171a0dac0a3036a 0x31c006405780ae 0x52c2e3400d8046 0x746325800e8297)) (q (w 0x2ca105c2d304bd 0x55c0ec806f0122 0x24605380e680df 0x75a053c52d0cdd) (w 0x1942059c5df000a 0x10642e341578a4e 0x556292815483b3 0x81a049c4bf0125))))) (q (q (q (q (w 0x174080420786f2 0x12e0fd804a8203 0x171a071c4d101c5 0x105c2e341db83b6) (w 0x69e0d385c6844b 0x171a084c1090b8d 0x106c2e342298822 0x8ee20685c68467)) (q (w 0x171a11fc3fb0b8d 0x10042e3425f8826 0x9de20385c684cf 0x171a0d2c1a50b8d) (w 0x19c2e341418282 0x1ae03585c680cf 0x171a030c0610b8d 0x4342e3405b80b6))) (q (q (w 0x49609285c6821b 0x171a093c1270b8d 0x42c2e341298252 0x44608885c68217) (w 0x171a032c0650b8d 0x5142e341438286 0x51e0a385c6828b 0x4b20a4c1490b8d)) (q (w 0x4c408c412d8262 0x45e09881168233 0x107a0d4c1310351 0x4c40ee42798262) (w 0x7760ed84ca8263 0x1ac147427d8976 0x1660fd8058850f 0x2260ed82250111)))) (q (q (q (w 0x562145c2ff0ee1 0xa0d3c1a7034a 0x542146c1110486 0xe403f428f872a) (w 0x2cc09140398106 0x48e10e817e80ff 0xe8a0fcc1f910fd 0x1e0c007427384e6)) (q (w 0xecc0c882dd01fe 0x9a426081a307f2 0x131c13c81da81ff 0x9f20c8c0230992) (w 0x16c00741a38452 0x12bc1e7405b80ca 0x2f2032c32b031a 0x23437880990d5a))) (q (q (w 0xa4e03080da8453 0x44429d4299801e 0x82214dc23f0766 0x8dc26642098172) (w 0x8de33e832f017a 0x43605c810d03a9 0x4be0a6812f0295 0xa7610d845b0e45)) (q (w 0xf40ac81090299 0x191c0dc403d824a 0x49c003410981fa 0x79c0e2400784ce) (w 0x6ba0dcc2230462 0x209a01fc319007e 0x69c1e687d5035a 0x19743ca81eb0952))))))) (q (q (q (q (q (q (w 0x1cc20d3c23b0876 0xeb40b141ad872a 0x99c2348007034a 0x137c01f81b882c7) (w 0xb940b58197032a 0x7841cb815d0236 0x6f201fc18501a6 0xb0c11c40d38876)) (q (w 0x1fda0abc09302ae 0x57625f83970572 0x5ae2e1823d001d 0x6220cbc3f50879) (w 0x62623283070d3e 0x2fc19587c905ad 0xf601e8146817f 0x9fc0a3c2ed0541))) (q (q (w 0x10fc0b241af8dda 0x184007410b8216 0xcfa0dcc05702cb 0x146c25587d90f1a) (w 0x5320dec4bf0a32 0x77c0d2803d02ca 0x6d411d80af012a 0x39201ec10f0cd6)) (q (w 0x17a404ac52304ba 0x14408040e583ae 0x9ac007835f0222 0x7ec10382a104e2) (w 0x14618b8093072e 0x3362f280cd0bc1 0x3940eb81fb00a2 0x2bc42a829880a3)))) (q (q (q (w 0xe5c02883170cd6 0x1c403a82a080a3 0xe642580390102 0x1462ee80510061) (w 0x24c0ab86eb0025 0x144009c3970a4e 0x148c01f405183ae 0x3c056828c807f)) (q (w 0x1ac066823d04be 0xc5c01f85e903f6 0x177402883970386 0x2dc243403f83ae) (w 0x40a03ac86901f2 0xfe01f805100d6 0xfac1f782750195 0x1b141ea40418082))) (q (q (w 0x121424182e7084a 0xfac0a4844f0332 0x146088823f0766 0xc0a0802100f5) (w 0x6e402880ad01b6 0x33c0888041062e 0x8fc1d98183072e 0x179401f8087097a)) (q (w 0x17a40e385e08007 0xfc00185e5010e 0x90c0e8400383ae 0x4a41348277050e) (w 0xec0074021854a 0x21438381050632 0x9dc0eb884504d2 0x8e2001c03f0006))))) (q (q (q (q (w 0x1ef425481890306 0xc41448527072e 0xe01f800304ce 0x9415e87eb03a9) (w 0x8fc08783cf07a2 0x6cc0e6403b8766 0x14600086028083 0x19ac06780b90525)) (q (w 0xc4001803f072e 0x65400a40038bba 0xe5c25f87f5030a 0x1ebc04940158bd2) (w 0x3bc16282a101e2 0x85410c8075040e 0x7ec03982c709a6 0xc00a83970342))) (q (q (w 0x109405540158bca 0x113c109848310de 0x148c0d087f50e82 0x5600a81d6807f) (w 0x3c43f882c501dd 0x86410a87af06be 0x9842df407b858e 0x13412b82848103)) (q (w 0x4c43cd404d85d2 0x33c00180858986 0x18d2043c397002a 0x26c2a140ab8886) (w 0x42409e813f005e 0x180407e809d0d2e 0x401f85c50156 0xc08d85230342)))) (q (q (q (w 0x1e2017c4bd020e 0x1ec03485c500e2 0xac02685ed0602 0x1d40778081058a) (w 0x134c10c82150afa 0x68400c807303e6 0x54017834b03f6 0x14404380030002)) (q (w 0x1c4c0e94015810e 0x1dc0d440198172 0x1b4041806f0057 0xbd402e82110d7e) (w 0x3c00580930542 0xc5c1cb80af10aa 0x1bc0158078805f 0xc0435f806d00be))) (q (q (w 0x3c01782cb00c6 0xc5c1cb80af10aa 0x147a001c0150006 0x37423884e703da) (w 0xe5c04880df01e2 0xa82004c06d0012 0xae25584e505a2 0x80c239818b0a3d)) (q (w 0xe5c02e806d0012 0x2c01580b9062e 0xe5c00180cf002a 0x2611380248007) (w 0x177400080030bbd 0x5603e85c48007 0x5400185270fb9 0xa8200ac0030a4e)))))) (q (q (q (q (q (w 0x11942938289032e 0xae0fd8228804b 0xc6c007830d0bc1 0xae42f28229062e) (w 0x17a400a81fb0622 0x5406182e10fea 0x54188815d097e 0xbc0b98014805f)) (q (w 0xbc0528014805f 0x1a741a285e0805f 0xd9c198822b0bd2 0x6fc05a829b0542) (w 0xb4415c8343019e 0xfe00a802f0622 0xc4415c82d1017d 0xbe00a802f007e))) (q (q (w 0x540178527035d 0xae41a185e8805f 0x178201fc0150622 0x3c05a830d00b2) (w 0x5418882b9062e 0x540b9802f007e 0x1ac17c402f872e 0x57c2fb403f83b2)) (q (w 0x14611981dc809b 0x45a02cc23f079d 0x14bc0d7405d841e 0x14bc1a6813a80bf) (w 0x6dc29783ab0472 0x1a6292882480c7 0x14a40db80470651 0x124402e872680db)))) (q (q (q (w 0x2c221817b056a 0xb6c17b82a10322 0x14ac02384bb0756 0x1b433281db008f) (w 0x89413e405d86be 0x178c19085e480db 0x18e1af80630046 0xd7c03180690bd5)) (q (w 0x3a02ec05d0bd2 0x1ac341830f10c2 0x36c06487a880c7 0x18c00681b901b2) (w 0xe9417d828e801b 0x1742f3406384da 0x1a6030883080bb 0x13cc184822d0ed1))) (q (q (w 0x6e2037c323064e 0x1c606c80d50142 0x1304137839504e5 0x1c40a2819a80e7) (w 0xa4442282f680e3 0x1d6134827700d6 0x7ec31d87970c19 0x1dc33f861680ef)) (q (w 0x76c3c785e90346 0x76c02e86770976 0xdec02340778bce 0x1e633f85e8808f) (w 0x1e8c1c0884b0751 0x1e409d852b043a 0x1742f3811f0bd6 0xb1c2f4407b8bca))))) (q (q (q (q (w 0x14940de8213012a 0x1ec2f28023072e 0x179a03bc0770bce 0x12ec0284047808e) (w 0x1f60cf85e880f7 0x179403e83210bd5 0x179c03b80fb023e 0x1cdc02385e880fb)) (q (w 0x1dc03e807b0bc2 0x1782023c5e50bce 0x47c2ed85dd10ce 0x17c03c884d0812) (w 0x884026407780da 0x1b402f80770bfe 0x8c009404d8046 0x12ec0288013809a))) (q (q (w 0x88415b85e0809b 0xbc42f481fb009a 0x1742f380470026 0xa8c00f80e08027) (w 0x3c0c6824907a6 0xecc02c401f8636 0x13600985de808f 0x42ee80ed0bd1)) (q (w 0x1462f380130bbe 0x13602887190099 0x10c425829501e1 0x1342f5852502aa) (w 0x96c2f440438bce 0xd7c01a404d8086 0x1340fd85eb0c76 0x14bc06285e70086)))) (q (q (q (w 0x42ee85e70086 0x178a009c0130bbe 0x3cc15040358982 0xecc11f80970566) (w 0x87c07581e48087 0x13440fb81ab0eb6 0x178c02385e0809b 0x72c212842701ea)) (q (w 0x13a025c1fb0096 0x8743ad851109ae 0x177c01785ea809f 0x14b410081a680a3) (w 0x7fc219886c80b3 0x17e05985e880bb 0xac42688383002d 0x21b431d80e3042e))) (q (q (w 0x86c095401781a2 0x17fa036c45b023a 0x113416f4077802a 0x1e60ec8029064a) (w 0x1a4c0d680a70541 0x1ee296818106f6 0x16c3fc87250b61 0xc64090405b83b2)) (q (w 0x1f626081e301fe 0x9a040c1890f79 0xd2418d800f063e 0xa6c085831102b2) (w 0x13041d98007011e 0x1c02c85e8800f 0x1c434840078bca 0x99c035828a804f)))))))))) (q (q (q (w 0xbc396817e80b3 0xc6c41640718026 0x1ea041c3110692 0x1774296822f02c6) (w 0x13042ed85e10bd2 0x144038808300b2 0x178c2ef85e50026 0x93c3ac857080b3)) (q (w 0x3d4125802c80f7 0x1ec030800b015a 0xe041c78387019e 0x1f5c2ee85db009e) (w 0x16409185e90bc2 0x2e2ef85e300ea 0x2c016c0510025 0xbcc1cc80808017))) (q (q (w 0x840388006809f 0x178c02885df0016 0xcf401340078026 0x1cc14b82a104ea) (w 0x10c04b837b0746 0x4c01781230bd2 0x2c1d984c1047e 0x178c2ef800708fa)) (w 0x7805a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,140203840405625),(2,139102516093015),(3,56080864813096),(4,4706086068665628226504392199807028),(6,136903627571240),(8,2951807851953211482130),(9,983093),(10,17114497145),(11,314474553042879634492673720364),(12,990895284060987444),(13,101166143930514),(14,1745080),(15,5111761500558420021534521681821749),(17,2040039),(18,1148550411634647246),(20,15369674953),(21,959335447690780725),(24,1753173),(25,224858516987950),(26,16577650790),(27,2619698892536864374823),(28,119858579701895),(29,5111761501162993575770337231405096),(30,132506519502888),(31,1085484621943611432),(32,846779546632224820),(34,14295867593),(35,1062976521021718568),(36,572025879736991852),(37,4612194981263930884116),(38,69827377455157),(39,9445881516150992199887),(40,8456708182),(41,139100570288180),(43,9195020328),(45,8892371092153404899368),(46,572025878931218477),(47,14362312825),(48,9195003944),(49,1153060609002799319),(50,5111761501465225066709937028235317),(51,1122344),(52,118207634546728),(53,13490004008),(54,69825900961833),(55,20771662165439751357913012605045538836),(59,116556689252436),(60,77078319244935329784340520),(62,9372026980363983839433),(63,117656267989079),(66,73125643853865),(68,16712081448),(69,16711868468),(70,7858979576872180686908),(79,4706088549381926692653258597531780),(81,10000425012),(84,1745043),(87,1220660),(93,38388006922695450907066412),(94,14295408692),(103,127008492937348),(104,4686036006255144190012),(105,626470506440724837014913581108),(116,572025879736918069),(120,1810638),(123,14698586260),(134,846777893941313576),(135,125905154768936),(137,62129789452333),(138,16980517079),(140,1026915284114505769),(145,69827377807413),(146,96218475716648),(147,127005338427432),(150,95668719894569),(151,70126183868674899044253736),(152,136351857418281),(153,37782363340203724858834988),(154,2576143351179480430227712962314284),(155,114903864623172),(156,69826572509278),(161,101716705189928),(163,1153054010389471438),(165,8560118003803140194344),(166,8560118009300698333224),(167,572019281995743270),(168,122609976590540),(169,4575067281746565644332),(173,8781690632659889864870),(176,68727664525357),(178,80273543839784),(179,572019281995890735),(180,17181630671),(181,1085493418707722386),(182,9445872477611964604468),(185,14430150708),(186,139104932765880),(187,224308895670348),(190,140204444663860),(195,17249050736),(199,136905372541112),(201,14765490309),(206,122060220711091),(209,136904567349288),(216,139100570148916),(218,101166076813364),(221,14698586164),(224,17114734805),(228,1736791),(231,950360687451996212),(233,846774597487591476),(234,846777896022474804),(235,1753300),(237,16711622696),(244,136905372770488),(247,120960574963764),(252,62126568153133),(256,76473450461726246140805320),(258,139100905914420),(259,1818829),(260,1031425481684066356),(261,33854018585813373099032620),(262,1144053409075879989),(276,959335447690780732),(281,136904835670056),(282,68916889244808477935108148),(283,1153058408100331572),(286,125908511432839),(287,128108608659496),(288,117112082866309),(291,139104396025908),(294,1121523864859607092),(296,118209849221172),(298,1112492474402766900),(303,128108474212392),(305,1745092),(307,132506789404712),(309,14765711567),(316,8855486620552901754921),(321,12349145140),(324,140203907670235),(334,69827377815599),(339,14899912912),(341,68727664648261),(358,572019281995808830),(359,10067542162),(362,224854020571180),(369,120410819149972),(379,14631444681),(397,14295408774),(410,1010196855121254340687550840876),(416,122060220711062),(421,138552828133500),(481,8523726907),(550,9408974517204690960591),(565,120960037912724),(617,68725584339004),(725,140202699604172),(726,132506654941319),(738,17114587340),(783,69827377741886),(785,68725181653069),(797,69827377725500),(815,1143996227424780340),(816,3320765255823988736044),(821,12415565864),(827,17114800312),(829,13490110612),(830,16711622708),(841,16980091054),(844,69827377856604),(846,131956697178221),(861,68727664902197),(889,563012082606833700),(900,463918596079820822),(903,14362534021),(907,1139540462862303355),(908,8523849815),(909,1085494517279801480),(913,69827377872958),(918,2080831),(933,8389361723),(936,68727664844845),(958,563017029335531597),(977,572019281996005438),(978,12349243527),(991,14899970129),(1003,16980304085),(1046,14295908500),(1061,1786065),(1066,122060220301447),(1069,572025879736934462),(1070,9076870068535266394247),(1078,69827377856572),(1079,62126568210473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753174,get4 s2753174 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753174 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x99418a82e30541 0x1c6c01f805b0636 0x5a005c06b0b5a 0x2c2f085db00ba) (w 0x142f4800703f6 0x75c2f28013000e 0xd2a005c0070666 0x48c2f44017841a)) (q (w 0x860098007000a 0x142c19980e9002d 0x2c01085f9000e 0x51a005c0070002) (w 0x17ac1448527089a 0x1794009807704ce 0x40058077000a 0x178200bc013000e))) (q (q (w 0x4c199805f0056 0x2c03b80170043 0x2e00380130002 0x4c199812300bd) (w 0x13c0124017800e 0x9611f85eb0a4e 0x19400f81430071 0x36c1ba80a901ee)) (q (w 0x1794025809900ce 0x141d9823f00be 0x2c00b80250026 0xccc0eb80070666) (w 0xeaa005c5e3000e 0x98c1ba822b026e 0x8a42f585e50a4e 0x1efa00bc25903f6)))) (q (q (q (w 0x8ac12282810b8a 0x17ac2f0826306ea 0x2c2ed801704b2 0x1e2005c01300be) (w 0x842f2803f0b8a 0xa400980050bd6 0x1638c85df0016 0x177c002805f0025)) (q (w 0x58416a400583ae 0x134410e8177009a 0x18ec158821d0c3e 0x134414e81fb0d76) (w 0x2e0028333000e 0x5e2f2818700c5 0xdc1d182e702cd 0x53c0fc83c30702))) (q (q (w 0x5c2288139059a 0xccc003821d06f6 0xccc02885e9000a 0x1440058013000a) (w 0x1600980050666 0x12003c0b11059 0x31c0078013010a 0x130c09880d50f4a)) (q (w 0x362005c013000a 0x324261813100aa 0x2b40098005001e 0x72005c00b0142) (w 0x4c00284c30262 0x1400581d6800b 0x140b985de800b 0x1405e82ce8017))))) (q (q (q (q (w 0xe0442583a28027 0xc1400980c1066e 0x6ec1ba80a903de 0x19aa009c00b000a) (w 0x1840974017800a 0x1040ac401f801e 0x52c0b68125040a 0x860028057029a)) (q (w 0x4340a581270409 0x84007801f00c2 0x6a010c005036a 0x6e0028053015e) (w 0x14009800903a9 0x9600281d28013 0x28a013c0050179 0x1433e4029800a))) (q (q (w 0xb600282348057 0x91a017c00502a5 0x141264037800a 0xfe00282508073) (w 0x6c2020c00504a9 0x1432f4043800a 0x13600281ce8097 0x22a027c0050375)) (q (w 0x140be4053800a 0x15e00280ae80ab 0x4202cc005021d 0x1411b4011800a) (w 0x17600281b480b7 0x34a01ec0050079 0x141414061800a 0x196002820880c7)))) (q (q (q (w 0x6201dc0050075 0x8f400f4005800a 0x16400b805d04be 0x7e25b80548033) (w 0x4d2035c02b03d1 0xcd4019886d09a6 0x143c34987168067 0x184100844f08d2)) (q (w 0x82a030c0130876 0x187c39181f503fa 0x5e4096407181a2 0x113c1f5885d00e2) (w 0x13f400440718e46 0x5c023823f0042 0x544067400980b2 0x9ac02b819308d6))) (q (q (w 0x4c00b803a8043 0xf601e85e48077 0x5ac06380290cf5 0xc2c00840298bca) (w 0x1df4155862300de 0x58422c803306c6 0x1cb426887230c3e 0xed401b85e9053a)) (q (w 0x177401485db0a16 0x17a2008c5e50026 0xfd410e807100c2 0x442f180350766) (w 0x462f2803d0052 0x75a014c06b0bcd 0xa2008c0130022 0x179400885eb002a)))))) (q (q (q (q (q (w 0x19400740118026 0x94c1a0819d0192 0x143c1c0849307be 0x17ea007c4510f46) (w 0x1f400c402980ee 0x181400a86088033 0x18c03480d48067 0x11f400c403580ae)) (q (w 0x68c2f380150022 0x2401d40198026 0x3a004c01108fa 0x6400485e30e5a) (w 0x1742f3801500a2 0x4402c81a3002e 0xba004c3330026 0x216c437811300da))) (q (q (w 0x11441e18451043a 0xdec2988168801f 0x3c2f1802101e2 0x87423e886f03e2) (w 0x44007c0530bd6 0x1542f340098012 0x4c0048003097e 0x4c0eb801108fa)) (q (w 0xac02084ca8007 0x5bc12081188013 0x132c01c8009094a 0x105400180270056) (w 0x4602f85e68013 0x6a00cc0030bc1 0x179200dc0170086 0x862f485df022a)))) (q (q (q (w 0x18c42a803f02c9 0x187c1c0801700ae 0x2c0eb8021043a 0x9bc096815a805f) (w 0x2ec33085e302f2 0x1a643a582a10862 0x21541d1835f06d6 0xe1c02b8303040e)) (q (w 0x187c227838105a6 0x13443a8821d0e46 0xbc01085e50032 0x352010c00b03ae) (w 0xccc03f402f80ae 0x84199805e806f 0x46201cc0210e32 0x39c002802502e2))) (q (q (w 0x179a002c003004e 0x12cc00240258072 0x2240124005805a 0xb40048024805b) (w 0x26012852f00b6 0xb6012802b031d 0xac38480c1005d 0xb42ed85dd0bc6)) (q (w 0x9401180210012 0x3c2ef40098bca 0x17a400d80090a16 0x7f409985dc801f) (w 0x2c22b845503ea 0x1a7434c804910da 0xc007800908fa 0x3e2f380370017))))) (q (q (q (q (w 0x13411580f50de5 0xdd401380070662 0xac0ba85e90012 0x2a003c019001e) (w 0xca003c0070392 0x1c00b801d006a 0x400e80288013 0x2600380170012)) (q (w 0x177a005c0070bd5 0x3600481db001a 0xc4003804b01ad 0x34199800903b6) (w 0x76c02580da801f 0x27a00bc0070012 0x1c242fb82330e1e 0x3c0608017063a))) (q (q (w 0xccc00480230c22 0x19c0038003001a 0x340ed8676801b 0x16ac15340098012) (w 0x36027804505ee 0x1600480030009 0x3e003801f0051 0x131a00bc00b0382)) (q (w 0x8c25b852504f2 0x1792001c0090006 0x340054009802e 0x3c2ff400d8bb6) (w 0x42006c007001a 0x12007c5e90fae 0x9c04681f106ea 0x2400c800f04f6)))) (q (w 0x160038029001a 0x2423e80030015 0xe002800d04f6 0x1c30c800100a1) (w 0x542f340018006 0x2a000c0130002 0x1003e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h52 h58 h59 h64 h76 h79 h91 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u15 := (R (R (R Z3965 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u72 := (R (R (R Z3902 u8 8) u27 27) u91 91)
  have u78 := (R (R (R Z3945 u14 14) u27 27) u91 91)
  have u112 := (R (R (R Z4056 u27 27) u48 48) u91 91)
  have good : Claims4 f s2753174 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1525 u14 14),Z2680,Z4125⟩,⟨(R (R u72 Z404 72) u80 80),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R u72 Z404 72) u80 80)⟩,⟨Z901,(R u112 (R u72 Z2055 72) 112),(R Z3205 u122 122),Z901⟩,⟨(R u21 Z1140 21),Z2382,Z3642,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u15 Z1573 15),Z2698,(R u65 Z68 65)⟩,⟨(R u78 (R u76 Z486 76) 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2935 121),(R u78 (R u76 Z486 76) 78)⟩,⟨(R (R Z957 u17 17) u27 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3292,(R (R Z957 u17 17) u27 27)⟩,⟨(R u32 Z1200 32),(R u112 (R Z2482 u108 108) 112),Z3746,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z126 65),Z1753,Z2793,(R u65 Z126 65)⟩,⟨Z512,(R u101 Z1939 101),(R u121 Z3039 121),Z512⟩,⟨Z1020,(R Z2218 u108 108),Z3328,Z1020⟩,⟨Z1296,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3866,Z1296⟩⟩,⟨⟨(R u76 Z181 76),(R Z1788 u33 33),(R Z2830 u53 53),(R u76 Z181 76)⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1996 101),(R u121 Z3137 121),(R (R u78 Z719 78) u80 80)⟩,⟨(R u21 Z1080 21),Z2335,Z3505,(R u21 Z1080 21)⟩,⟨(R u21 Z1452 21),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z4057 u27 27) u91 91),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u78 Z1543 78),Z2684,Z4132⟩,⟨(R u1 Z414 1),Z1845,Z2906,(R u1 Z414 1)⟩,⟨Z920,(R u57 Z2070 57),(R Z3210 u122 122),Z920⟩,⟨(R u85 Z1156 85),Z2399,Z3661,(R u85 Z1156 85)⟩⟩,⟨⟨Z87,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2765,Z87⟩,⟨(R u78 Z492 78),(R u37 Z1908 37),(R u121 Z2939 121),(R u78 Z492 78)⟩,⟨Z972,(R (R Z2164 u108 108) u122 122),Z3301,Z972⟩,⟨(R Z1230 u96 96),(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3765,(R Z1230 u96 96)⟩⟩,⟨⟨Z139,Z1758,(R Z2802 u117 117),Z139⟩,⟨(R u76 Z547 76),(R u37 Z1960 37),(R (R Z3101 u108 108) u122 122),(R u76 Z547 76)⟩,⟨Z1038,(R u37 Z2278 37),Z3359,Z1038⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2583,Z4022,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z1799,Z2839,(R u76 (R u72 Z185 72) 76)⟩,⟨(R u16 (R u15 Z725 15) 16),Z2017,(R u121 Z3150 121),(R u16 (R u15 Z725 15) 16)⟩,⟨(R Z1102 u150 150),(R u112 Z2358 112),Z3521,(R Z1102 u150 150)⟩,⟨(R u85 Z1481 85),Z2641,(R (R Z4063 u27 27) u91 91),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1548 u96 96),Z2688,Z4153⟩,⟨(R u65 Z443 65),(R Z1869 u108 108),Z2911,(R u65 Z443 65)⟩,⟨Z925,(R u121 Z2093 121),(R (R (R Z3234 u59 59) u64 64) u191 191),Z925⟩,⟨(R u85 Z1168 85),(R u112 Z2409 112),Z3668,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1727,Z2770,(R u1 Z92 1)⟩,⟨(R u78 (R u76 Z498 76) 78),(R u37 Z1913 37),(R u121 Z2943 121),(R u78 (R u76 Z498 76) 78)⟩,⟨Z989,(R (R Z2169 u108 108) u122 122),(R Z3312 u96 96),Z989⟩,⟨(R (R Z1256 u17 17) u27 27),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3811,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),(R Z1763 u97 97),Z2811,(R (R Z162 u8 8) u12 12)⟩,⟨(R (R u76 Z612 76) u80 80),(R u37 Z1971 37),(R u57 Z3106 57),(R (R u76 Z612 76) u80 80)⟩,⟨(R u21 Z1050 21),(R u37 Z2290 37),Z3418,(R u21 Z1050 21)⟩,⟨(R Z1338 u122 122),(R Z2591 u122 122),Z4038,(R Z1338 u122 122)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z1809,Z2849,(R u78 (R u72 Z288 72) 78)⟩,⟨(R u16 (R u15 Z734 15) 16),(R u112 Z2042 112),Z3178,(R u16 (R u15 Z734 15) 16)⟩,⟨(R u85 Z1108 85),(R u112 Z2366 112),Z3557,(R u85 Z1108 85)⟩,⟨Z1500,Z2645,Z4110,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 (R u15 Z1561 15) 32),Z2692,Z4166⟩,⟨Z459,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2926 57),Z459⟩,⟨(R Z932 u81 81),(R u121 Z2106 121),Z3260,(R Z932 u81 81)⟩,⟨Z1182,(R u112 Z2416 112),Z3694,Z1182⟩⟩,⟨⟨(R u65 Z115 65),(R Z1735 u33 33),(R Z2778 u53 53),(R u65 Z115 65)⟩,⟨(R u78 Z502 78),(R u101 Z1934 101),(R u121 Z3027 121),(R u78 Z502 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3321,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2548,Z3823,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u76 Z176 76),Z1773,Z2823,(R u76 Z176 76)⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R u101 Z1985 101),(R u57 Z3118 57),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2311 101),Z3495,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u76 Z1436 76),Z2606,Z4049,(R u76 Z1436 76)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z1817 u97 97),(R Z2855 u117 117),(R (R Z352 u69 69) u79 79)⟩,⟨Z896,Z2049,(R (R Z3183 u58 58) u190 190),Z896⟩,⟨Z1129,(R u112 (R u78 Z2370 78) 112),Z3632,Z1129⟩,⟨(R u32 Z1511 32),Z2676,Z4116,(R u32 Z1511 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u78 Z1532 78),Z2681,Z4129⟩,⟨(R (R u72 Z405 72) u80 80),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R u72 Z405 72) u80 80)⟩,⟨Z903,(R u112 (R u72 Z2057 72) 112),(R Z3206 u122 122),Z903⟩,⟨(R u21 Z1142 21),Z2394,Z3645,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2699,(R u65 Z69 65)⟩,⟨(R u76 Z488 76),Z1905,(R u121 Z2936 121),(R u76 Z488 76)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u112 Z3293 112),(R (R Z962 u17 17) u27 27)⟩,⟨(R u72 Z1214 72),(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3747,(R u72 Z1214 72)⟩⟩,⟨⟨(R u65 Z128 65),Z1754,Z2796,(R u65 Z128 65)⟩,⟨(R u15 Z525 15),(R u101 Z1941 101),Z3052,(R u15 Z525 15)⟩,⟨Z1026,(R Z2219 u108 108),Z3351,Z1026⟩,⟨Z1305,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3868,Z1305⟩⟩,⟨⟨(R u76 Z182 76),Z1796,(R Z2832 u53 53),(R u76 Z182 76)⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 Z1998 101),(R u121 Z3138 121),(R (R u78 Z720 78) u80 80)⟩,⟨(R u21 Z1081 21),Z2346,Z3506,(R u21 Z1081 21)⟩,⟨(R u21 Z1458 21),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z4058 u27 27) u91 91),(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1544,Z2685,Z4145⟩,⟨(R u1 Z420 1),(R Z1865 u108 108),Z2907,(R u1 Z420 1)⟩,⟨Z922,(R u57 Z2074 57),Z3211,Z922⟩,⟨(R u85 Z1157 85),(R u15 Z2400 15),Z3663,(R u85 Z1157 85)⟩⟩,⟨⟨Z88,Z1712,Z2766,Z88⟩,⟨Z495,(R u37 Z1910 37),(R u121 Z2940 121),Z495⟩,⟨Z981,(R (R Z2166 u108 108) u122 122),(R u112 Z3302 112),Z981⟩,⟨(R u57 Z1242 57),(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3773,(R u57 Z1242 57)⟩⟩,⟨⟨Z141,(R Z1759 u97 97),(R Z2803 u117 117),Z141⟩,⟨(R (R Z564 u79 79) u91 91),(R u37 Z1961 37),(R (R Z3102 u108 108) u122 122),(R (R Z564 u79 79) u91 91)⟩,⟨Z1039,(R u37 Z2284 37),Z3412,Z1039⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2586,Z4030,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z187 76),Z1800,Z2840,(R u76 Z187 76)⟩,⟨(R u16 (R u15 Z728 15) 16),Z2023,Z3158,(R u16 (R u15 Z728 15) 16)⟩,⟨(R u85 Z1103 85),(R u112 (R u78 Z2359 78) 112),Z3522,(R u85 Z1103 85)⟩,⟨(R u85 Z1482 85),Z2642,(R (R Z4064 u27 27) u91 91),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1553,Z2689,Z4162⟩,⟨(R u65 Z446 65),(R Z1870 u108 108),(R u57 Z2923 57),(R u65 Z446 65)⟩,⟨Z928,(R u121 Z2096 121),(R (R (R Z3236 u59 59) u64 64) u191 191),Z928⟩,⟨(R u85 Z1169 85),(R u112 Z2411 112),Z3670,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1728,Z2771,(R u1 Z102 1)⟩,⟨(R u76 Z499 76),(R u37 Z1914 37),(R u121 Z2944 121),(R u76 Z499 76)⟩,⟨Z990,Z2170,Z3317,Z990⟩,⟨(R u121 Z1268 121),(R u121 Z2516 121),Z3816,(R u121 Z1268 121)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z1765,Z2812,(R (R Z163 u8 8) u12 12)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u37 Z1972 37),(R u57 Z3111 57),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2299 u173 173),Z3488,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1339 u122 122),(R Z2592 u122 122),Z4042,(R Z1339 u122 122)⟩⟩,⟨⟨(R u78 Z291 78),Z1810,Z2850,(R u78 Z291 78)⟩,⟨(R u15 Z736 15),(R u112 Z2045 112),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u15 Z736 15)⟩,⟨(R u85 Z1109 85),(R u112 Z2367 112),Z3560,(R u85 Z1109 85)⟩,⟨(R u32 Z1501 32),Z2646,Z4111,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1562 32),Z2693,Z4167⟩,⟨Z469,(R u101 Z1889 101),(R u57 Z2927 57),Z469⟩,⟨Z942,(R u121 Z2109 121),Z3261,Z942⟩,⟨(R u32 Z1187 32),Z2420,Z3696,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z116 65),Z1749,Z2790,(R u65 Z116 65)⟩,⟨(R u78 Z503 78),(R u101 Z1936 101),(R u121 Z3028 121),(R u78 Z503 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3322,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1288,Z2551,Z3824,Z1288⟩⟩,⟨⟨Z177,Z1774,Z2824,Z177⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R u101 Z1986 101),(R u57 Z3124 57),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z1076,(R u101 Z2316 101),Z3496,Z1076⟩,⟨(R u76 Z1440 76),Z2610,(R (R Z4053 u27 27) u91 91),(R u76 Z1440 76)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z1818,(R Z2856 u117 117),(R (R u72 Z400 72) u80 80)⟩,⟨Z897,(R u112 Z2051 112),(R (R (R Z3184 u58 58) u64 64) u190 190),Z897⟩,⟨(R u21 Z1130 21),(R u112 (R u78 Z2371 78) 112),Z3635,(R u21 Z1130 21)⟩,⟨(R u32 Z1513 32),Z2677,Z4121,(R u32 Z1513 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1533,Z2682,Z4130⟩,⟨(R u1 Z408 1),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u1 Z408 1)⟩,⟨(R Z906 u17 17),Z2064,(R Z3207 u122 122),(R Z906 u17 17)⟩,⟨(R u21 Z1144 21),(R u15 Z2395 15),Z3649,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1608 32),Z2753,(R u65 Z70 65)⟩,⟨(R u76 Z489 76),(R u37 Z1906 37),(R u121 Z2937 121),(R u76 Z489 76)⟩,⟨Z968,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u112 Z3296 112),Z968⟩,⟨Z1215,(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3749,Z1215⟩⟩,⟨⟨(R u65 Z129 65),Z1755,Z2797,(R u65 Z129 65)⟩,⟨(R u15 Z530 15),Z1958,Z3096,(R u15 Z530 15)⟩,⟨Z1029,(R Z2220 u108 108),Z3352,Z1029⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3872,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z183,Z1797,Z2837,Z183⟩,⟨(R u78 Z722 78),(R u101 Z2000 101),(R u121 Z3143 121),(R u78 Z722 78)⟩,⟨(R u21 Z1083 21),(R (R Z2353 u14 14) u48 48),Z3517,(R u21 Z1083 21)⟩,⟨(R Z1470 u157 157),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z4061 u27 27) u91 91),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u78 Z1545 78),Z2686,Z4147⟩,⟨(R u65 Z434 65),(R Z1866 u108 108),Z2908,(R u65 Z434 65)⟩,⟨Z923,(R u57 Z2076 57),(R (R (R Z3232 u59 59) u64 64) u191 191),Z923⟩,⟨(R u85 Z1158 85),(R u15 Z2401 15),Z3665,(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1723,Z2767,(R u1 Z90 1)⟩,⟨(R u78 (R u76 Z496 76) 78),(R u37 Z1911 37),(R u121 Z2941 121),(R u78 (R u76 Z496 76) 78)⟩,⟨(R (R Z983 u81 81) u91 91),(R (R Z2167 u108 108) u122 122),(R u112 Z3304 112),(R (R Z983 u81 81) u91 91)⟩,⟨(R u57 Z1245 57),Z2488,Z3774,(R u57 Z1245 57)⟩⟩,⟨⟨Z151,(R Z1760 u97 97),(R Z2804 u117 117),Z151⟩,⟨(R u76 Z594 76),(R u37 Z1969 37),(R (R Z3104 u108 108) u122 122),(R u76 Z594 76)⟩,⟨Z1041,(R u37 Z2285 37),Z3415,Z1041⟩,⟨(R Z1336 u122 122),(R Z2588 u122 122),Z4033,(R Z1336 u122 122)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z1801,Z2841,(R u78 (R u72 Z284 72) 78)⟩,⟨(R u16 (R u15 Z731 15) 16),(R (R Z2033 u8 8) u48 48),Z3166,(R u16 (R u15 Z731 15) 16)⟩,⟨(R u85 Z1106 85),Z2361,Z3524,(R u85 Z1106 85)⟩,⟨(R u85 Z1487 85),Z2643,Z4104,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 (R u15 Z1556 15) 32),Z2690,Z4163⟩,⟨(R u65 Z447 65),(R u37 Z1873 37),(R u57 Z2924 57),(R u65 Z447 65)⟩,⟨Z929,(R u121 Z2100 121),Z3258,Z929⟩,⟨(R u85 Z1170 85),(R u112 Z2413 112),Z3689,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1729,(R Z2776 u53 53),(R u1 Z103 1)⟩,⟨(R u76 Z500 76),(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),(R u76 Z500 76)⟩,⟨Z992,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3318,Z992⟩,⟨(R u121 Z1271 121),Z2541,Z3817,(R u121 Z1271 121)⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),Z1770,Z2814,(R u76 (R u72 Z172 72) 76)⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R u37 Z1974 37),(R u57 Z3112 57),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u85 Z1060 85),(R u101 Z2304 101),Z3491,(R u85 Z1060 85)⟩,⟨(R Z1340 u122 122),(R Z2593 u122 122),Z4046,(R Z1340 u122 122)⟩⟩,⟨⟨(R u72 Z333 72),Z1811,Z2851,(R u72 Z333 72)⟩,⟨Z883,(R u112 (R u72 Z2046 72) 112),(R (R (R Z3180 u58 58) u64 64) u190 190),Z883⟩,⟨(R u85 Z1111 85),(R u112 (R u78 Z2368 78) 112),Z3602,(R u85 Z1111 85)⟩,⟨(R u32 Z1504 32),Z2674,Z4112,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 (R u15 Z1563 15) 32),Z2695,(R u65 Z65 65)⟩,⟨Z479,(R u101 Z1891 101),(R u57 Z2928 57),Z479⟩,⟨Z943,Z2117,Z3262,Z943⟩,⟨(R u32 Z1193 32),Z2425,Z3742,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z117 65),Z1750,Z2791,(R u65 Z117 65)⟩,⟨(R u78 Z504 78),(R u101 Z1937 101),(R u121 Z3036 121),(R u78 Z504 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2214,Z3325,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1293,Z2560,Z3825,Z1293⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z1782,(R Z2827 u53 53),(R u76 (R u72 Z178 72) 76)⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1987 101),(R Z3129 u53 53),(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1077 21),Z2325,Z3500,(R u21 Z1077 21)⟩,⟨(R (R Z1442 u91 91) u96 96),Z2613,(R (R Z4054 u27 27) u91 91),(R (R Z1442 u91 91) u96 96)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z1822,Z2859,(R (R u72 Z401 72) u80 80)⟩,⟨Z898,(R u112 (R u72 Z2052 72) 112),Z3199,Z898⟩,⟨(R u21 Z1131 21),(R u78 Z2374 78),Z3637,(R u21 Z1131 21)⟩,⟨(R u32 Z1515 32),Z2678,Z4122,(R u32 Z1515 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u78 Z1536 78),Z2683,Z4131⟩,⟨(R u1 Z411 1),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u1 Z411 1)⟩,⟨(R Z908 u17 17),(R u57 Z2067 57),(R Z3209 u122 122),(R Z908 u17 17)⟩,⟨(R Z1154 u151 151),(R u15 Z2398 15),Z3651,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 (R u16 Z1620 16) 32),Z2764,(R u65 Z71 65)⟩,⟨(R u78 Z491 78),(R u37 Z1907 37),(R u121 Z2938 121),(R u78 Z491 78)⟩,⟨Z969,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u112 Z3298 112),Z969⟩,⟨Z1221,(R u112 (R Z2485 u80 80) 112),Z3756,Z1221⟩⟩,⟨⟨(R u65 Z130 65),Z1756,Z2798,(R u65 Z130 65)⟩,⟨(R u76 Z542 76),(R u37 Z1959 37),(R (R Z3099 u108 108) u122 122),(R u76 Z542 76)⟩,⟨Z1037,(R Z2221 u108 108),Z3353,Z1037⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2579,(R (R Z4018 u27 27) u91 91),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z1798,Z2838,(R u76 (R u72 Z184 72) 76)⟩,⟨(R (R u78 Z723 78) u80 80),Z2011,(R u121 Z3144 121),(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 Z1085 21),(R u112 Z2356 112),Z3519,(R u21 Z1085 21)⟩,⟨(R u85 Z1475 85),Z2630,(R (R Z4062 u27 27) u91 91),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u78 Z1546 78),Z2687,Z4151⟩,⟨(R u65 Z440 65),(R Z1868 u108 108),Z2910,(R u65 Z440 65)⟩,⟨Z924,(R u57 Z2080 57),(R (R (R Z3233 u59 59) u64 64) u191 191),Z924⟩,⟨(R u85 Z1167 85),(R u15 Z2402 15),Z3666,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1726,Z2768,(R u1 Z91 1)⟩,⟨(R u78 (R u76 Z497 76) 78),(R u37 Z1912 37),(R u121 Z2942 121),(R u78 (R u76 Z497 76) 78)⟩,⟨(R (R Z988 u81 81) u91 91),(R Z2168 u122 122),(R u112 Z3307 112),(R (R Z988 u81 81) u91 91)⟩,⟨(R u57 Z1254 57),(R u57 Z2490 57),Z3810,(R u57 Z1254 57)⟩⟩,⟨⟨Z157,(R Z1761 u97 97),Z2806,Z157⟩,⟨(R u76 Z605 76),(R u37 Z1970 37),Z3105,(R u76 Z605 76)⟩,⟨(R u21 Z1044 21),(R u37 Z2287 37),Z3417,(R u21 Z1044 21)⟩,⟨(R Z1337 u122 122),(R Z2589 u122 122),(R (R Z4034 u27 27) u91 91),(R Z1337 u122 122)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z1808,Z2842,(R u78 (R u72 Z287 72) 78)⟩,⟨(R u16 (R u15 Z733 15) 16),(R (R Z2035 u8 8) u48 48),Z3168,(R u16 (R u15 Z733 15) 16)⟩,⟨(R u85 Z1107 85),(R u78 Z2365 78),Z3525,(R u85 Z1107 85)⟩,⟨(R u85 Z1490 85),Z2644,Z4106,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1557 32),Z2691,Z4164⟩,⟨(R u65 Z449 65),(R u37 Z1879 37),(R u57 Z2925 57),(R u65 Z449 65)⟩,⟨(R Z930 u81 81),(R u121 Z2102 121),Z3259,(R Z930 u81 81)⟩,⟨(R u85 Z1171 85),(R u112 Z2414 112),Z3690,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1732,(R Z2777 u53 53),(R u1 Z104 1)⟩,⟨(R u76 Z501 76),(R u101 Z1933 101),(R u121 Z3026 121),(R u76 Z501 76)⟩,⟨Z1001,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3319,Z1001⟩,⟨(R u121 Z1280 121),Z2547,Z3820,(R u121 Z1280 121)⟩⟩,⟨⟨(R u76 Z175 76),Z1772,Z2815,(R u76 Z175 76)⟩,⟨(R (R u76 Z615 76) u108 108),(R Z1983 u167 167),(R u57 Z3117 57),(R (R u76 Z615 76) u108 108)⟩,⟨(R u85 Z1062 85),(R u101 Z2310 101),Z3493,(R u85 Z1062 85)⟩,⟨(R u76 Z1434 76),Z2594,Z4048,(R u76 Z1434 76)⟩⟩,⟨⟨(R u72 Z336 72),(R Z1814 u97 97),(R Z2853 u117 117),(R u72 Z336 72)⟩,⟨Z894,(R u112 Z2048 112),(R (R (R Z3181 u58 58) u64 64) u190 190),Z894⟩,⟨(R u85 Z1112 85),(R u112 Z2369 112),Z3613,(R u85 Z1112 85)⟩,⟨Z1507,Z2675,Z4113,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u15 Z1569 15),Z2696,(R u65 Z67 65)⟩,⟨(R (R Z480 u12 12) u14 14),(R u101 Z1895 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z480 u12 12) u14 14)⟩,⟨Z946,Z2135,Z3263,Z946⟩,⟨(R u32 Z1197 32),(R Z2434 u79 79),Z3745,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z118 65),Z1752,Z2792,(R u65 Z118 65)⟩,⟨Z505,(R u101 Z1938 101),(R u121 Z3037 121),Z505⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2217 u108 108),Z3327,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1294,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3854,Z1294⟩⟩,⟨⟨(R u72 Z180 72),Z1785,(R Z2829 u53 53),(R u72 Z180 72)⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1995 101),(R u121 Z3132 121),(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1078 21),Z2329,Z3501,(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z4055 u27 27) u91 91),(R u21 Z1449 21)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z1825,Z2863,(R (R u72 Z403 72) u80 80)⟩,⟨Z899,(R u112 Z2054 112),Z3204,Z899⟩,⟨(R u21 Z1133 21),(R u78 Z2375 78),Z3639,(R u21 Z1133 21)⟩,⟨Z1518,Z2679,Z4123,Z1518⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
