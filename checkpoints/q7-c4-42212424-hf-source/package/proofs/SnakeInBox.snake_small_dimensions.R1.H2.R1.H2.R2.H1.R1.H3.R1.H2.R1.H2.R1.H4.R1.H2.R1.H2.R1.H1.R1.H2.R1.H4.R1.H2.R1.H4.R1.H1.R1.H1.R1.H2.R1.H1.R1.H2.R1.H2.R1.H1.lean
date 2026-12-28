import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2743080 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 4228259887) (lf 2039961) (lf 138548935098396)) (node (lf 7674566190327676371080) (lf 105015777091735) (lf 531485236082262086) (lf 7674566190327676371080)) (node (lf 18143619768329) (lf 35738356146207) (lf 16980549813) (lf 18143619768329)) (node (lf 123705863954589) (lf 15906480269) (lf 3244331) (lf 123705863954589))) (node (node (lf 11074183301) (lf 1450033) (lf 53332555702301) (lf 105565330604086)) (node (lf 29139004465171) (lf 1116998273120780440) (lf 15906472108) (lf 29139004465171)) (node (lf 33537319477269) (lf 35738289045536) (lf 9445854497302812360888) (lf 33537319477269)) (node (lf 3557072901) (lf 53331750412361) (lf 3342663) (lf 3557072901))) (node (node (lf 13745036271623) (lf 3691421747) (lf 1826911) (lf 126457259802696)) (node (lf 1237015) (lf 68723839311925) (lf 974931) (lf 1237015)) (node (lf 122606352326811) (lf 1630279) (lf 9445872513900345000124) (lf 122606352326811)) (node (lf 10847144912193109417990) (lf 123709085556881) (lf 3285391) (lf 10847144912193109417990))) (node (node (lf 95118293082253) (lf 522450545680875540) (lf 53332555735073) (lf 95118293082253)) (node (lf 87421443301523) (lf 106115557138605) (lf 2056419) (lf 87421443301523)) (node (lf 35736342749201) (lf 14027399365) (lf 3260675) (lf 35736342749201)) (node (lf 1532077) (lf 423386199232135190) (lf 98966247473176) (lf 1532077)))) (node (node (node (lf 1089541) (lf 4228243471) (lf 8255152219) (lf 105563719991326)) (node (lf 7674638256168252833928) (lf 9076626847213796245654) (lf 9076870068535266394278) (lf 7674638256168252833928)) (node (lf 13745371906056) (lf 106115691405495) (lf 7986798679) (lf 13745371906056)) (node (lf 123708011454623) (lf 6376005711) (lf 3178813) (lf 123708011454623))) (node (node (lf 4764803079) (lf 35737416622097) (lf 12839492372788972978204) (lf 126456051843126)) (node (lf 29139004465157) (lf 12819341499) (lf 1648378493358686254) (lf 29139004465157)) (node (lf 86322065875085) (lf 141300197695649) (lf 16980599003) (lf 86322065875085)) (node (lf 3557072901) (lf 53331750395977) (lf 3260747) (lf 3557072901))) (node (node (lf 40133852209157) (lf 3691405331) (lf 53332690001951) (lf 123159664394326)) (node (lf 17044108140551) (lf 33538661785629) (lf 1007667) (lf 17044108140551)) (node (lf 122606218076303) (lf 47833655336967) (lf 141304224751841) (lf 122606218076303)) (node (lf 127005875298439) (lf 6107619411) (lf 3187075) (lf 127005875298439))) (node (node (lf 87420906365063) (lf 9002857885867424759956) (lf 53332488618016) (lf 87420906365063)) (node (lf 100615985504407) (lf 139101174472877) (lf 1728691) (lf 100615985504407)) (node (lf 35736342732825) (lf 181425459019852) (lf 3178761) (lf 35736342732825)) (node (lf 7315267629) (lf 14967038103) (lf 117657945423896) (lf 7315267629)))) (node (node (node (lf 2483134469) (lf 12819243183) (lf 14698569883) (lf 1294366)) (node (lf 3025491222364862709779) (lf 101717107974297) (lf 1941613) (lf 3025491222364862709779)) (node (lf 6789122479188201341064) (lf 106115691307167) (lf 16712130775) (lf 6789122479188201341064)) (node (lf 106113677893777) (lf 7449862223) (lf 3277119) (lf 106113677893777))) (node (node (lf 9597689991) (lf 4362477585) (lf 139103053766813) (lf 109964048269376)) (node (lf 12147925139) (lf 35738222026805) (lf 7382859856) (lf 12147925139)) (node (lf 8117414157133615939732) (lf 9445602264933327044768) (lf 68726792364093) (lf 8117414157133615939732)) (node (lf 11544076420) (lf 6510223433) (lf 3211601) (lf 11544076420))) (node (node (lf 4899151881) (lf 12550856883) (lf 123710025195679) (lf 126458870415456)) (node (lf 47832447000599) (lf 95507501207548606221221916) (lf 4501537042519412064306) (lf 47832447000599)) (node (lf 8191210140627843104910) (lf 127007486173319) (lf 141304157634784) (lf 8191210140627843104910)) (node (lf 3288637449) (lf 1728659) (lf 98965710602256) (lf 3288637449))) (node (node (lf 113810124972175) (lf 1499191) (lf 843875) (lf 113810124972175)) (node (lf 118208171532435) (lf 139100905971869) (lf 8121131061) (lf 118208171532435)) (node (lf 35736342700049) (lf 7315529805) (lf 3211543) (lf 35736342700049)) (node (lf 15906250925) (lf 1761481) (lf 86871887822876) (lf 15906250925)))) (node (node (node (lf 2508919334607006007301) (lf 12819226767) (lf 68725987057755) (lf 117659824472116)) (node (lf 7748434236364146507923) (lf 136901614297241) (lf 8389501005) (lf 7748434236364146507923)) (node (lf 120407194837147) (lf 1581121) (lf 2039929) (lf 120407194837147)) (node (lf 123708011454609) (lf 14966972615) (lf 3227973) (lf 123708011454609))) (node (node (lf 11208351879) (lf 106114751783057) (lf 139103322218653) (lf 138551351017536)) (node (lf 99516339626117) (lf 68723570860085) (lf 7248412720) (lf 99516339626117)) (node (lf 1302559) (lf 4899512325) (lf 563017030879117372) (lf 1302559)) (node (lf 6912598055) (lf 101553310987325458780586000) (lf 3277149) (lf 6912598055))) (node (node (lf 110510650499205) (lf 270245118056103956) (lf 1008928926708973774) (lf 1884262)) (node (lf 47832447049751) (lf 139101174472891) (lf 2007219) (lf 47832447049751)) (node (lf 53328528793629) (lf 40136872591368) (lf 3187075) (lf 53328528793629)) (node (lf 3221520392) (lf 1810581) (lf 117657408552976) (lf 3221520392))) (node (node (lf 927837191354310790) (lf 531458844581576742) (lf 63778922971172) (lf 927837191354310790)) (node (lf 7895918115861830975622) (lf 35738356244535) (lf 16980582645) (lf 7895918115861830975622)) (node (lf 87046201075363972919820304) (lf 15906513101) (lf 3227943) (lf 87046201075363972919820304)) (node (lf 15906349229) (lf 2040033) (lf 109961632350236) (lf 15906349229))))) (node (node (node (node (lf 1106053) (lf 4228243495) (lf 16711950537) (lf 1277980)) (node (lf 7674638247921714299016) (lf 7010591510958326464662) (lf 531485236082262054) (lf 7674638247921714299016)) (node (lf 18143619751945) (lf 34638576148511) (lf 2007221) (lf 18143619751945)) (node (lf 88521357598865) (lf 8707854109071898083468) (lf 3260715) (lf 88521357598865))) (node (node (lf 13221798021) (lf 4362477615) (lf 68725987057693) (lf 109963377180726)) (node (lf 15944596496389) (lf 1116998273120764056) (lf 1957999) (lf 15944596496389)) (node (lf 51129505521685) (lf 35738154827808) (lf 2056315) (lf 51129505521685)) (node (lf 434213) (lf 5436465225) (lf 3162443) (lf 434213))) (node (node (lf 1677795335) (lf 3959857203) (lf 53332690034775) (lf 136352864600136)) (node (lf 17044108140563) (lf 35738221912093) (lf 974899) (lf 17044108140563)) (node (lf 122606352326807) (lf 47834058006599) (lf 9445872513899808129212) (lf 122606352326807)) (node (lf 100617059360903) (lf 123709085524113) (lf 3309935) (lf 100617059360903))) (node (node (lf 112710479126669) (lf 103916265447589) (lf 53332622934096) (lf 112710479126669)) (node (lf 100615582834835) (lf 106115557138589) (lf 2056403) (lf 100615582834835)) (node (lf 53328528793617) (lf 15638012101) (lf 3293443) (lf 53328528793617)) (node (lf 12483674284) (lf 531476438915366934) (lf 100065759117336) (lf 12483674284)))) (node (node (node (lf 1409359877) (lf 7449600047) (lf 4501428942933745877018) (lf 109961766567966)) (node (lf 1204243) (lf 9076653869361651826838) (lf 9076843046387410583718) (lf 1204243)) (node (lf 17593863946248) (lf 106115691405471) (lf 7986798647) (lf 17593863946248)) (node (lf 88521223381137) (lf 7449747535) (lf 3277117) (lf 88521223381137))) (node (node (lf 2617434119) (lf 4362477615) (lf 123709890977949) (lf 136351656640566)) (node (lf 10182728842672787832836) (lf 12685107355) (lf 131407143362735) (lf 10182728842672787832836)) (node (lf 121506572230797) (lf 7121298999747529801888) (lf 16980598971) (lf 121506572230797)) (node (lf 99517413499013) (lf 5436448841) (lf 3293515) (lf 99517413499013))) (node (node (lf 4899020805) (lf 12282405043) (lf 53332689936415) (lf 136353804124246)) (node (lf 47830836387863) (lf 68723570810925) (lf 811091) (lf 47830836387863)) (node (lf 7010483411371519295630) (lf 56630687948871) (lf 141304224751809) (lf 7010483411371519295630)) (node (lf 3288653861) (lf 5839151123) (lf 3219847) (lf 3288653861))) (node (node (lf 96216999387271) (lf 9002839869819446395028) (lf 17248821471) (lf 96216999387271)) (node (lf 100615582834823) (lf 139101174472861) (lf 9224480056518695862450) (lf 100615582834823)) (node (lf 53328528777241) (lf 14631420108) (lf 3178773) (lf 53328528777241)) (node (lf 4094009381) (lf 16577650839) (lf 126454038577176) (lf 4094009381)))) (node (node (node (lf 2483200005) (lf 16040468655) (lf 16846119067) (lf 100067638165556)) (node (lf 10134659219) (lf 136901614297269) (lf 1024109) (lf 10134659219)) (node (lf 1269787) (lf 105015911309471) (lf 16712130743) (lf 1269787)) (node (lf 123705863938193) (lf 14966989007) (lf 3350935) (lf 123705863938193))) (node (node (lf 11208302727) (lf 532529) (lf 16980386013) (lf 117660629778496)) (node (lf 99516339658901) (lf 35738222026781) (lf 7382859824) (lf 99516339658901)) (node (lf 8117414157133615939724) (lf 9445602263833815416992) (lf 563017031416119388) (lf 8117414157133615939724)) (node (lf 12080947332) (lf 53331750363153) (lf 3244369) (lf 12080947332))) (node (node (lf 79791760533807327459983364) (lf 12282388627) (lf 123710025097375) (lf 138553498501216)) (node (lf 30238650327059) (lf 95509714830349899919622172) (lf 2023669) (lf 30238650327059)) (node (lf 8191210140627843072142) (lf 963883583378350214) (lf 141304157634752) (lf 8191210140627843072142)) (node (lf 3221536804) (lf 14698602707) (lf 100065222246416) (lf 3221536804))) (node (node (lf 96217938911367) (lf 34638307680279) (lf 1884387) (lf 96217938911367)) (node (lf 100615985488007) (lf 139100905906333) (lf 1024117) (lf 100615985488007)) (node (lf 53328528744465) (lf 6241755205) (lf 3227927) (lf 53328528744465)) (node (lf 12684992677) (lf 2040023) (lf 98966515908636) (lf 12684992677)))) (node (node (node (lf 11074084997) (lf 16040583343) (lf 53332555816989) (lf 123157382692916)) (node (lf 1220629) (lf 106115288703129) (lf 8389500973) (lf 1220629)) (node (lf 981886983818403986) (lf 35738356260897) (lf 17249018089) (lf 981886983818403986)) (node (lf 1351717) (lf 13893165199) (lf 3342661) (lf 1351717))) (node (node (lf 11208417415) (lf 106114751766673) (lf 16980353229) (lf 1572928)) (node (lf 10537312389) (lf 68723570860061) (lf 1007733) (lf 10537312389)) (node (lf 52229017165847) (lf 1459208065542299652) (lf 563013732344234044) (lf 52229017165847)) (node (lf 3691307015) (lf 114912858284177) (lf 3211615) (lf 3691307015))) (node (node (lf 110511187435657) (lf 522450545680990244) (lf 1008928926708908190) (lf 2031736)) (node (lf 47832446984199) (lf 103916399665309) (lf 2056439) (lf 47832446984199)) (node (lf 18144022437905) (lf 43985364631560) (lf 3195139) (lf 18144022437905)) (node (lf 483375) (lf 1098999269451923604) (lf 123154966773776) (lf 483375))) (node (node (lf 2951695242168969035784) (lf 531458844581576726) (lf 63778251636772) (lf 2951695242168969035784)) (node (lf 7896026205551422750854) (lf 35738356244511) (lf 2040053) (lf 7896026205551422750854)) (node (lf 88521357631641) (lf 15906480325) (lf 3326247) (lf 88521357631641)) (node (lf 15906218125) (lf 1843353) (lf 117658213859356) (lf 15906218125))))) (node (node (node (node (lf 1204357) (lf 3154436111) (lf 1117015867253129368) (lf 98966650126366)) (node (lf 7674638256168252850316) (lf 9076653869361651925158) (lf 531481387455791142) (lf 7674638256168252850316)) (node (lf 144128933447761928) (lf 34638307647519) (lf 8121147479) (lf 144128933447761928)) (node (lf 106113677910169) (lf 1695823) (lf 3309867) (lf 106113677910169))) (node (node (lf 1543577607) (lf 3288719377) (lf 68725718491165) (lf 117659958689846)) (node (lf 29139004497941) (lf 4228358203) (lf 7449927759) (lf 29139004497941)) (node (lf 51129505521677) (lf 106115691421857) (lf 8389615707) (lf 51129505521677)) (node (lf 303109) (lf 6510223439) (lf 3195211) (lf 303109))) (node (node (lf 4899020807) (lf 3557187603) (lf 53332690034719) (lf 138551887888456)) (node (lf 30238247673875) (lf 68723839311917) (lf 1007715) (lf 30238247673875)) (node (lf 87421577519247) (lf 43435608825863) (lf 9335178535360133824700) (lf 87421577519247)) (node (lf 127005875364007) (lf 941365585509941392) (lf 3342703) (lf 127005875364007))) (node (node (lf 112711552966797) (lf 6936804533563976614036) (lf 53332622934048) (lf 112711552966797)) (node (lf 118207768879251) (lf 139101174472885) (lf 2056371) (lf 118207768879251)) (node (lf 53330676293663) (lf 13490495625) (lf 3326211) (lf 53330676293663)) (node (lf 3288703013) (lf 531472590289027094) (lf 105563317338136) (lf 3288703013)))) (node (node (node (lf 2483101701) (lf 4058562945784431820814) (lf 14832853147) (lf 123155906297886)) (node (lf 1543675923) (lf 9076653868811560468630) (lf 9076870067985174806694) (lf 1543675923)) (node (lf 17593863929864) (lf 106115691372719) (lf 7986667575) (lf 17593863929864)) (node (lf 106113677893785) (lf 6375989319) (lf 3326269) (lf 106113677893785))) (node (node (lf 4764917767) (lf 4362477613) (lf 16980353243) (lf 138550679928886)) (node (lf 10182836931262867980292) (lf 16845856923) (lf 16040706222) (lf 10182836931262867980292)) (node (lf 6936696433977169445004) (lf 9445602264933595545760) (lf 2072701) (lf 6936696433977169445004)) (node (lf 98967590576260) (lf 6510223437) (lf 3342667) (lf 98967590576260))) (node (node (lf 1677860873) (lf 12550840499) (lf 52232909938719) (lf 138552827412566)) (node (lf 30238247673863) (lf 68723570810909) (lf 811059) (lf 30238247673863)) (node (lf 8191075032088930599054) (lf 56630687883271) (lf 141304224555201) (lf 8191075032088930599054)) (node (lf 2617548809) (lf 1761491) (lf 85771570872336) (lf 2617548809))) (node (node (lf 113809185431687) (lf 9002857884217955877012) (lf 9445746397716005126304) (lf 113809185431687)) (node (lf 118207768879239) (lf 103915996946589) (lf 8389599349) (lf 118207768879239)) (node (lf 53328528777233) (lf 5436448837) (lf 3227925) (lf 53328528777233)) (node (lf 7315365933) (lf 9076798001593970114710) (lf 138548666662936) (lf 7315365933)))) (node (node (node (lf 4630683653) (lf 12819226791) (lf 9224371956933029675162) (lf 105565196386356)) (node (lf 10403111059) (lf 106115288719513) (lf 893005) (lf 10403111059)) (node (lf 87421711769747) (lf 105015642808479) (lf 16577781943) (lf 87421711769747)) (node (lf 123708011454621) (lf 16040730831) (lf 3178821) (lf 123708011454621))) (node (node (lf 13355786375) (lf 401425) (lf 15101304989) (lf 123158187999296)) (node (lf 10537345173) (lf 68723839311931) (lf 60480387940400) (lf 10537345173)) (node (lf 8117414155484147122316) (lf 1613893) (lf 563017031416119356) (lf 8117414155484147122316)) (node (lf 1368103) (lf 5436416017) (lf 3293521) (lf 1368103))) (node (node (lf 84122371432583) (lf 1482805) (lf 122610245099679) (lf 1835104)) (node (lf 47832446984211) (lf 106115557187765) (lf 2056437) (lf 47832446984211)) (node (lf 1318945) (lf 1646665) (lf 141303889002688) (lf 1318945)) (node (lf 2550431752) (lf 1728661) (lf 105562780467216) (lf 2550431752))) (node (node (lf 113810124955783) (lf 34638307581975) (lf 7315431461) (lf 113810124955783)) (node (lf 118208171532423) (lf 9298023808194401697964) (lf 8389566517) (lf 118208171532423)) (node (lf 53330676293657) (lf 7315497029) (lf 3326231) (lf 53330676293657)) (node (lf 11611185293) (lf 1761433) (lf 100066027552796) (lf 11611185293)))) (node (node (node (lf 11074117765) (lf 16040452239) (lf 68725718605853) (lf 136351522422836)) (node (lf 15944596496403) (lf 136902151184565) (lf 8389501005) (lf 15944596496403)) (node (lf 981886983952621714) (lf 35738289143856) (lf 17249018041) (lf 981886983952621714)) (node (lf 3557138469) (lf 14966972559) (lf 3227975) (lf 3557138469))) (node (node (lf 7305658333200028598407) (lf 105564995961004) (lf 14832738461) (lf 117661166649416)) (node (lf 12147990677) (lf 35738221977645) (lf 958547) (lf 12147990677)) (node (lf 52231030448159) (lf 13490495621) (lf 9445872513900345131228) (lf 52231030448159)) (node (lf 6912663591) (lf 123709085573265) (lf 3318163) (lf 6912663591))) (node (node (lf 900803497552822404) (lf 522450545680990228) (lf 1843297) (lf 2064508)) (node (lf 84022336846697872777953286) (lf 139100906021045) (lf 2023635) (lf 84022336846697872777953286)) (node (lf 35736342749209) (lf 43985364615176) (lf 3227907) (lf 35736342749209)) (node (lf 163831125229612) (lf 1761367) (lf 138548129792016) (lf 163831125229612))) (node (node (lf 97316511015053) (lf 531454995955236886) (lf 63778922725412) (lf 97316511015053)) (node (lf 1253401) (lf 35738356211759) (lf 16712114357) (lf 1253401)) (node (lf 88521357631633) (lf 13758931085) (lf 3162411) (lf 88521357631633)) (node (lf 1433647) (lf 2040009) (lf 123155772080156) (lf 1433647))))) (node (node (node (node (lf 9798992004) (lf 7449468967) (lf 6376104027) (lf 100066161770526)) (node (lf 7674638256168252850312) (lf 9076653869361651925142) (lf 9076870068535266394310) (lf 7674638256168252850312)) (node (lf 17593863946260) (lf 11732417495893935505438) (lf 8121147447) (lf 17593863946260)) (node (lf 106113677910161) (lf 5436465223) (lf 3326251) (lf 106113677910161))) (node (node (lf 2617319431) (lf 401455) (lf 12839366271999406604316) (lf 123157516910646)) (node (lf 29138736029701) (lf 8254890043) (lf 7449927727) (lf 29138736029701)) (node (lf 51131384602653) (lf 106115691389105) (lf 8389615675) (lf 51131384602653)) (node (lf 3557138469) (lf 53331750412305) (lf 3244363) (lf 3557138469))) (node (node (lf 1677795333) (lf 3959873587) (lf 53332690001999) (lf 1638472)) (node (lf 47830433718291) (lf 68723839311901) (lf 1007699) (lf 47830433718291)) (node (lf 122606218076311) (lf 56630687899719) (lf 9445872510601273245884) (lf 122606218076311)) (node (lf 127005338427527) (lf 1728595) (lf 3252619) (lf 127005338427527))) (node (node (lf 918828891648401540) (lf 9002857885867424759972) (lf 53332622835744) (lf 918828891648401540)) (node (lf 87421443301511) (lf 106115557073053) (lf 1859763) (lf 87421443301511)) (node (lf 18143888220177) (lf 745549) (lf 3350935) (lf 18143888220177)) (node (lf 4094042157) (lf 531476438915268630) (lf 109961363914776) (lf 4094042157)))) (node (node (node (lf 4630585349) (lf 11879702695) (lf 14967070875) (lf 138549069316126)) (node (lf 5570207763) (lf 106115288719541) (lf 16644907208) (lf 5570207763)) (node (lf 10268893321) (lf 106115691372703) (lf 16712130791) (lf 10268893321)) (node (lf 123705863938201) (lf 7449731143) (lf 3211583) (lf 123705863938201))) (node (node (lf 4765048839) (lf 401453) (lf 14832853149) (lf 1490998)) (node (lf 10537312403) (lf 1548349) (lf 7315529777) (lf 10537312403)) (node (lf 8117288054694580748428) (lf 9445602264933595480224) (lf 68727731888189) (lf 8117288054694580748428)) (node (lf 12081004709) (lf 53331750395921) (lf 3178833) (lf 12081004709))) (node (node (lf 4899086345) (lf 12148170899) (lf 12913153249393756454942) (lf 1753174)) (node (lf 47830433718279) (lf 68723570745373) (lf 679987) (lf 47830433718279)) (node (lf 8191210140627843104918) (lf 12027736546106405347334) (lf 141303956119745) (lf 8191210140627843104918)) (node (lf 3288653833) (lf 1794259) (lf 86871082516496) (lf 3288653833))) (node (node (lf 96217938927759) (lf 9002857885867424645268) (lf 1859683) (lf 96217938927759)) (node (lf 100615985488019) (lf 139100905971885) (lf 991349) (lf 100615985488019)) (node (lf 53330676293661) (lf 6241787981) (lf 3277077) (lf 53330676293661)) (node (lf 11879686309) (lf 1843415) (lf 1245208) (lf 11879686309)))) (node (node (node (lf 4630814725) (lf 11745419407) (lf 1810525) (lf 109963242962996)) (node (lf 12013756563) (lf 136902151184567) (lf 892973) (lf 12013756563)) (node (lf 102815008792731) (lf 864796144299262110) (lf 16577650871) (lf 102815008792731)) (node (lf 106113677861009) (lf 14027448463) (lf 3195205) (lf 106113677861009))) (node (node (lf 10134610055) (lf 4362477585) (lf 123709890863261) (lf 136352327729216)) (node (lf 12147957909) (lf 33539064504349) (lf 7382630448) (lf 12147957909)) (node (lf 8117414157133615890572) (lf 5167980613) (lf 563017031415988284) (lf 8117414157133615890572)) (node (lf 3691372583) (lf 6510223377) (lf 3178845) (lf 3691372583))) (node (node (lf 110510650499207) (lf 33538661720085) (lf 122609976598687) (lf 138553901154406)) (node (lf 30238650327047) (lf 106115557187741) (lf 2007267) (lf 30238650327047)) (node (lf 18144022470681) (lf 43985364631620) (lf 3162371) (lf 18144022470681)) (node (lf 3221536776) (lf 2007261) (lf 109960827043856) (lf 3221536776))) (node (node (lf 113811198828687) (lf 279253416822489110) (lf 63778922971204) (lf 113811198828687)) (node (lf 118209782210711) (lf 1564735) (lf 958517) (lf 118209782210711)) (node (lf 53330676293649) (lf 7315628109) (lf 3244321) (lf 53330676293649)) (node (lf 15906218149) (lf 1843401) (lf 105563585773596) (lf 15906218149)))) (node (node (node (lf 13221601413) (lf 8781505959783715618958) (lf 68725987057741) (lf 1474612)) (node (lf 29138736029715) (lf 1116994424628740248) (lf 8389500973) (lf 29138736029715)) (node (lf 33537319477275) (lf 35738289143840) (lf 16712016057) (lf 33537319477275)) (node (lf 368677) (lf 1712209) (lf 3293511) (lf 368677))) (node (node (lf 1122313) (lf 1466419) (lf 16980353181) (lf 123158724870216)) (node (lf 12147925125) (lf 35738221977629) (lf 958515) (lf 12147925125)) (node (lf 88521357615247) (lf 112163609419908) (lf 9445872513900345131196) (lf 88521357615247)) (node (lf 6912532487) (lf 114912724066449) (lf 3211631) (lf 6912532487))) (node (node (lf 86321394720901) (lf 522446697188851732) (lf 53332690051105) (lf 86321394720901)) (node (lf 84023517438318590189256710) (lf 139100906021021) (lf 2023603) (lf 84023517438318590189256710)) (node (lf 53328528793625) (lf 13490512069) (lf 3252619) (lf 53328528793625)) (node (lf 1433773) (lf 531476438915366982) (lf 1179664) (lf 1433773))) (node (node (lf 6493974569610265067656) (lf 531458844581478422) (lf 1892455) (lf 6493974569610265067656)) (node (lf 13745439023113) (lf 35738356211743) (lf 2072821) (lf 13745439023113)) (node (lf 106113677910173) (lf 15906611405) (lf 3195179) (lf 106113677910173)) (node (lf 3288719399) (lf 1646745) (lf 126454307012636) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7a32fc34707bd 0x137c1454661888e 0x136413742838506 0x92c143426584ca) (w 0x7cc0fa812c8517 0xf9c26083e08cc7 0x19e1be806687c3 0xf9e2a384d50a85)) (q (w 0x9a2260c44907c1 0x151e17185438536 0x199626f84e70911 0x4bc09b82ab0239) (w 0x130c26783e28ccf 0x19ae120827a8cd3 0x94408d466d81b2 0x32c260411b84a6))) (q (q (w 0x152c2a4863484a3 0x194c2a786388983 0xc440f144c18982 0x11c424045498616) (w 0x18dc1fe86308903 0x18de2a5863a8a9f 0x19be32d86538cba 0x17c2338c3ff0c45)) (q (w 0x15c406e4673831a 0x82410282788ae3 0x8260bd814c840b 0x151233ac24104bd) (w 0x96233bc4170922 0x193a12cc261097e 0x2dc30f42618a22 0x16142de85aa8a23)))) (q (q (q (w 0x9a233cc1dd06d2 0x150233dc0b1049e 0x19fe280867d85ca 0x161e0ee85670b0d) (w 0x1502340c4cd08f5 0x78a341c2f10a02 0x171c2b946858a56 0x19d627886748ae7)) (q (w 0x78a2bac5670ae9 0x12441f3468783de 0x16162c281dc8d13 0x18bc07580e3000d) (w 0x3ae119832281c7 0xc8a345c1a304b5 0x124c29a4237846e 0x1a3e20784588d1b))) (q (q (w 0x42c085c70ab9 0x1a4e17781e28d23 0x1a4a34ac41707b5 0x90412d469385ba) (w 0x1a6611984b88d2f 0x171c2d3469b8926 0x1a7e26284788d3b 0x9aa34dc3b10d35)) (q (w 0x10c420a46a18496 0x90413c44318232 0xb7c17981e28d47 0xbce0d1847a85bf) (w 0x2622b2c5670ac9 0x7cc0f14567849e 0xa2c13582690626 0x68c0e946a58496))))) (q (q (q (q (w 0x1aa61d884688d4f 0x5d411982c10645 0x19b6286866c8d57 0x9f2356c2330641) (w 0x126c29a46af8482 0xcc417385488d63 0x2359c17f0666 0xcba2aec55f0aba)) (q (w 0x42a2afc215041e 0x1441ac46b5809a 0x1ae612582668d6f 0x14435dc3b106b5) (w 0x1afe08b81328d7b 0x1a82348c69103b9 0x16040ee46a18526 0x1b0626284768b03))) (q (q (w 0x78a2d3c5a706d1 0xb6c0f142d585aa 0x139413642ed85da 0x1b1601082688d87) (w 0x9a202ec01b00b9 0xa4c35c46c783e6 0x1b2e149828a8d93 0x1b360ba816b0bed)) (q (w 0x155e2ac85570001 0x156628680d107c9 0x9da367c0cd0215 0x189213bc27f0986) (w 0x43213fc633052e 0xd0435e40498092 0x130e2f783fd0c8e 0xc8a368c3fd0c8d)))) (q (q (q (w 0x29c08646d382ea 0x1b5e0d181d48dab 0x14da36cc1150261 0x1b7612e86db8992) (w 0x96236fc0a5020d 0x14436b46e183a2 0x2bc08a80988dc7 0x130e20084c28133)) (q (w 0x1192372c1190261 0x124c29946e782b2 0x126c16585348dd3 0xb5617082d48dd7) (w 0x75a376c3f90ca9 0x133423c46ef80a2 0xb52379c25f0de3 0x1bd6198832d0472))) (q (q (w 0x14fc27281ef04cd 0xc07c46f783e2 0x1b1436440f9800a 0x1342eb46c58496) (w 0xb9c0f146f980a2 0x172c2cb42e785ae 0x6c413345978b62 0x9922d8c1e1049a)) (q (w 0x132c24246fb8336 0xccc18682e68dfb 0x30414446ff8662 0x83c1984701836a) (w 0x1c0e17082d50a92 0xcb4199823b0a91 0x87e037821e8e0b 0xb5438185490472)))))) (q (q (q (q (q (w 0xa12381c70505c2 0xc240f14707838a 0x1c2e19a847a8e13 0x1a1a386c1170261) (w 0xd424546878422 0x9bc1268686806b 0xd72137c33304d2 0x15940004687866a)) (q (w 0x1c3e027835c8acb 0xc5a388c2350bbd 0x85414442a98552 0x1c1a10ac24b0516) (w 0x85415443178a2a 0x1b1c135428b8516 0x1400180fa8553 0x1b1e15786fa81f7))) (q (q (w 0xc54141821702a5 0x1c4e00e81368df7 0x1c561a384710909 0xa2a11ec1ef0479) (w 0x92c13482150d4a 0x1c5628487148517 0x1fa38bc2350bb9 0x175a01cc0330072)) (q (w 0xec14245d7846a 0xba416c81e28077 0x1c6e282865a8e33 0x1a761b4869d0b31) (w 0x9be172826f0659 0x7438ec1f50361 0x19e00f80668e3f 0x1b2a364c4fd0d91)))) (q (q (q (w 0x13f435046cb8a26 0x2ce05985468d43 0x197a2a3c2930d89 0x13dc179465f8a12) (w 0xbbe17786f685e7 0x1b9a362c1870e09 0x61c38146e78846 0x85610a86a48def)) (q (w 0x22b1c5630001 0x1584000455b8ab6 0x15862be81dc8003 0x7722bec57f03b9) (w 0x168c1b441dd8b06 0x160e2d283688aff 0xda22d1c5a906d1 0x16b41b445a58b56))) (q (q (w 0x15862e4856086d3 0x156a2bfc5c90afd 0x172c2be455b8b96 0x160e2e585828afb) (w 0x15e22b6c5c70ad9 0x171c2cc45798b8e 0x16762e3859c8b33 0x772000c5c10001)) (q (w 0x17042d141dd8b82 0x167e2de859e8b47 0x158a2d4c5bd0b69 0x16f42d245638b7a) (w 0x15ee2c9857a8b4b 0x151a2c6c5930b19 0x1404177454789fa 0x164e27b868a85df))))) (q (q (q (q (w 0x11f22d5c1a30de5 0x1a0412d45ad8346 0x90c34845b58346 0x96412e81a1048a) (w 0xaa400d81b08b7b 0x13dc2da45c184d6 0x171e378825a8b6b 0x9ea2e4c4f50d19)) (q (w 0x1a3217fc2ff01b2 0x7e42a045cb89e6 0x90412e46818942 0x1a9615f83228d1b) (w 0xf841e583490ab9 0x1a0429e46f387c6 0x8d402681d88d03 0x8e411d87088e07))) (q (q (w 0xf6a382c333065a 0x13242c94709866a 0x86403f45c98b92 0x8413342198422) (w 0x16c62d8824d0e43 0xcb4177821103c6 0xcea137c26f0666 0x1c7c09b42ef8b2a)) (q (w 0x11e426285328e47 0xec41ae472589e6 0x1ca60fb84a08e4f 0xf9c2a081f10d09) (w 0x6e40df869083e3 0xb94280826e8373 0x9be0fb81b0837f 0x139413382690042)))) (q (q (q (w 0x9a2133c3e70a82 0x78a2d8c24d0b62 0x1572342c23b0472 0xeb41b4472b818a) (w 0x13942a2472d874a 0x184031826d0942 0x1404397c1370e3e 0x1cce051810c8e63)) (q (w 0x19de23486770971 0x75a222c44508c9 0x10c213ac10b04ea 0xf4e294845507a6) (w 0x1592218c6850ba5 0x1cd602385298086 0x159412380c504f5 0x67c0dd81b70b0e))) (q (q (w 0x1cde0ec81d7034a 0x31439cc24904f5 0x1cec39a87368e77 0x1cde18782868e6b) (w 0x145c125828f01ee 0x74c38081068e7b 0x12e420b86888e03 0xc3c308473f88d2)) (q (w 0xa3c35c47418c5e 0x14fc1bf84a08e87 0x1d16267827a86ff 0x19a3a3c52b0a81) (w 0x4dc1ed873103f6 0x140421f80bd0a8a 0x4dc38f826c8e93 0x1d2e280843f017a))))))) (q (q (q (q (q (q (w 0x1cc621f80bd0e61 0x5ac0b986030bbe 0x1cc42fd474d82aa 0x13943a447318bb2) (w 0x42b747498e96 0x4c05680cd0003 0x43408581d90e76 0xfc437c456f84ea)) (q (w 0x180c1e687490322 0x191a2b7c2550ade 0x9d4028874b87e2 0x1d3e1d8874a84eb) (w 0x10841c8873506d1 0x12dc23484670836 0x9d62b782750e9e 0x9d22b7c1870bbd))) (q (q (w 0x69419d42758a0e 0x1cd6277847708f2 0x9a40cd809b0e01 0x145c125828f0d72) (w 0x1c0413a862e8e03 0x17da13ac5010e9a 0x1d3c39f470182fa 0x1c042ea473f8e9a)) (q (w 0x11742aa873e8e03 0xfc42fc427584ea 0x1d361f886308e7f 0x9d632d82750c9d) (w 0x12e23a7c09d0ac5 0xec41ae81d908ea 0x18cc3a6875180a2 0xbc436682af0646)))) (q (q (q (w 0x9f213ac27505ca 0x16404447538376 0x5ac301405980be 0x1d5e147832a8eab) (w 0x5ac366873d0be9 0x1d5e18787568e7b 0x1caa3acc3ad08d1 0x422066c27d019a)) (q (w 0x3341398249015a 0x3362b681d5034a 0x1cc41e687490ea9 0x9d411a815502d6) (w 0x15b6028810a84e7 0x11a419a809b0d29 0x1441d8835d021a 0x14041e6874b0d2b))) (q (q (w 0x1a54119874c8e57 0x193a398c501079a 0x173a139c2730e56 0x1cc2395c19102fe) (w 0xb9417886330d9a 0x9ce13a823304e6 0x17c213ac49308ed 0x1cc60b5815f0e7a)) (q (w 0xa9c2b0858905a1 0xa9c2c3872c8e7b 0x14ec29984690a4a 0x1d262a88332854f) (w 0x1fc3a5c1450259 0x160406682788eb7 0x149c23c81d10396 0x1642066c4c9098a))))) (q (q (q (q (w 0xa942c8c30703ba 0x12dc1c884668ebb 0x1cd23afc72d06d2 0x1a7626285250d3a) (w 0x14ca3b0c3f10c89 0x9b239ec53b0e7a 0xd7415786230496 0x13140cd81d10b96)) (q (w 0xfc419a847708fa 0x140c39880bd07b6 0xcfa0e8c493079a 0xf6c1bec37d003e) (w 0x1cc628180bd026e 0x5541e683f10c06 0x141c06685cb055e 0x1cf420b846103a2))) (q (q (w 0x89c117849302d6 0x197412a84ef0466 0x1cd423884a8819b 0x15fc2c185950b7e) (w 0x89c23384b10722 0xf3428186950926 0x1cc40c885d683a3 0xabc39f83cd07e2)) (q (w 0xe94249869d0b96 0x1d3420c841f03a2 0x124c15384170846 0x13bc113822f0cba) (w 0xf3428180cd0d2a 0x12bc23440cd8466 0x9cc06641d1854e 0xa9e3a88760819b)))) (q (q (q (w 0x76423e80470675 0x82c19082d08723 0xe440cf84a903b6 0x16542df873508e2) (w 0x1d7c2bf85830b1a 0x14cc20c842308c2 0xe941d6869d0b96 0x124c3a884b90966)) (q (w 0xb46293853683b7 0x76c15343918576 0x9cc2778255019a 0x7440b5873c819b) (w 0xd94035808683a3 0xf6c0f1800706c2 0x13a4126824f0e62 0x1c7c02f806104da))) (q (q (w 0x2f41718191026e 0x105c21185fb0a06 0x8bc2ec863303a2 0x88411a8233044e) (w 0x19340ed849304aa 0x9cc12a84ef019a 0x92c150406b8cb6 0x752066c26504da)) (q (w 0x5423e41d1808e 0x9ce2bf85ae83b7 0x5419d85650b35 0x92c1478268854f) (w 0x87e18a821e86c3 0xd9610081ff04ed 0x14ea13cc20104f1 0xad4168446183ce)))))) (q (q (q (q (q (w 0xdb4360853285a3 0x4056449d893a 0x2b60cd80cc8003 0x11e2242c02d0909) (w 0x16be277858d88e2 0x16fe28082e506c1 0xcea242c02b0909 0x6940ed45d786da)) (q (w 0x140417286b883b7 0xddc23e45d9851e 0x274214469586e6 0x169c2d1855d0b72) (w 0x9b427285408d3b 0xf341ed46b98a02 0x1cfe028835a8e6b 0x1d3624f81e70a69))) (q (q (w 0xd6a360c6c10a69 0x8c00347518742 0x1d86028810c8ebf 0xbee15a82fb063d) (w 0x127e24f869f0e99 0x1182367c0430d9d 0x11c0ec41e983d2 0x73413e4461834a)) (q (w 0x1d8e0bf811c8e9b 0xc823b2c19b08f9 0x10fc2ee43018602 0x149429b47678b9a) (w 0x88c11685848ed3 0x2f417880cc8447 0x1dae2958544819b 0x140c17180bd06c1)))) (q (q (q (w 0x108c16385368edb 0x1ae1f9806a8edf 0x119a3b8c4930971 0x86c16a47738762) (w 0x61c36286f70dea 0xebe1d784688deb 0xfb237bc42308c9 0x9923bac0c10682)) (q (w 0x1494299477785c6 0x1c8639082688ef3 0x9a2383c3150e0d 0x193a3bdc0bd05da) (w 0x13a4136406b80d6 0xe54256477d8e3e 0x8a61148300872b 0x119a180c37b067d))) (q (q (w 0x131c29b437b8896 0x1dfe16085348897 0x119a3c0c16b0ded 0x1e23c1c1730766) (w 0x8c0d84037806e 0xce01980348f0b 0x12e201ac1c30505 0xedc2344787876e)) (q (w 0x1e2e19e81b08f13 0x1e3613582a90361 0x197a1e7c3cf07b5 0x143c290465f8dfa) (w 0x121e26184868dfb 0x594261c44908cd 0x144c01d86ca8f1f 0x1a14359403b8496))))) (q (q (q (q (w 0x33c2b242d785ae 0xda437986cb818e 0x13cc13a47918b4e 0xb5c362479388e2) (w 0x61c342832a85af 0x1e5e21983e68f2b 0x50e0a18147025d 0x51e20c844308c9)) (q (w 0xc8a3ccc41f0d51 0x17220f4c2c503d2 0x5ac234479b8582 0x9a4127875e8f3b) (w 0x5d4083479f84ca 0x1e7e3cf83da8f43 0x15023d1c2eb07cd 0x10fc2a247a585d6))) (q (q (w 0xa7413447a789fe 0x34408544fd89fa 0x90427a825c8f53 0x1eb62a4832a8f57) (w 0x12da33ec54d0cf9 0x112423247af8466 0x2dc281826a8f63 0x1ed62bc81c08f67)) (q (w 0x4ba3dbc1f50359 0x12b221bc43700c6 0x145414242138426 0x9d627782748f73) (w 0x1eee1ad810108cd 0x1dae0f182df0ed5 0x159e1e880b10acd 0x58e1d9816308cd)))) (q (q (q (w 0x158c3a9c0db0ea5 0xd0401e47bd8b0a 0x1f06026810c8f7f 0x118a2bac5750e59) (w 0x6143d647c3882e 0x128e25184b08f5b 0x1a223e2c15f0f61 0x7ec2504689855e)) (q (w 0xd1c35e43818702 0x1f2627183da8f8f 0xea3e5c0f302a5 0x143c243403b8526) (w 0x1c1e28a8706890f 0x10da33ec5010cf9 0x143417f41938326 0x10de27b85ac85ff))) (q (q (w 0x1dea114c1610451 0x12f422545ad8a06 0x99e28082668897 0x16aa3bdc5030f3d) (w 0x13cc36045ab89ee 0x1276279849c8d83 0x1a320f2c1e5093d 0xdbc24e449f89e2)) (q (w 0x79627981e4893b 0xbca346c1a30ce9 0x28c3a742f388e2 0x7dc3c283da8e9f) (w 0x1a0c35c83e709c6 0x13fc21f80bd05e2 0x1e161c081368d07 0x1214348479f87ce)))))))) (q (q (q (q (q (q (q (w 0x96c10082a5011a 0x1a8c13e81d304be 0x12160de850b0482 0x12140e981e704b5) (w 0x97a242c1bd0482 0x121612084850016 0xf923e6c1a904bd 0xd1c3e7c3cb018e)) (q (w 0xf1c38447d18a12 0x4221abc3df06ae 0x31c1f147d381a2 0x3b407280068fab) (w 0x160c2dd844e81cb 0xcdc24a847681db 0x9f2227c4cb097a 0x11a2124c0d50492))) (q (q (w 0x112432744778766 0x141c31244bd8c22 0x143432545838a0a 0x172a2c1c5830c56) (w 0x172e24985bb8d3e 0x12da315c4390a89 0x19e2325c1ff040e 0x11ec23c8375092e)) (q (w 0x32c22683e28faf 0x16862d0834e889b 0xdbe233836f08c9 0x15a22d1c5a30b71) (w 0x143c32c45698aae 0x1f662b283688b73 0xc7c19182f90445 0x1f760b786f68fb7)))) (q (q (q (w 0x120e13e84cd0905 0x50609a8141026d 0x4da3efc1a304bd 0x109a0fcc1fb03f2) (w 0x15c2213c57f0b6e 0x110c2d3455b8ab6 0x34413d4571888e 0x7622dbc2410a1a)) (q (w 0xec423147e18346 0x1f9602881088fc7 0x1f9e2d3859d069d 0x1a8a3f4c1bd0e29) (w 0x56c08547eb837a 0x9ce13983b88fdb 0x16823f7c49b0cf1 0x133c2ac45a18aca))) (q (q (w 0x44c0a747f184fa 0x3541f1414f8882 0x3443a285588fe7 0x1c2e38583da8ab3) (w 0x197a3a2c2fd0cf1 0x15a4029465f868e 0x15a60ba832080a7 0x17123fac05103b1)) (q (w 0x95c19145c58b0e 0x124c0d1858c8fef 0x1eec1f047f989ea 0x118a3ddc3b1068e) (w 0x90c12d47fb8832 0x7960f286908ffb 0x8b60cf822d03b1 0xf4412980ef0131))))) (q (q (q (q (w 0xd741b984688133 0x6ec2ae42538752 0x101c29943a98b02 0x106439643d18a4a) (w 0x14d2348c46508ce 0x1fc23ffc5270572 0x20060688029004e 0x16f21dac3b50c95)) (q (w 0x1e8a401c259033a 0x44221cc54d0872 0x5bc35245c18b82 0x36433482fe8d4b) (w 0x107c1d742ff8892 0x1a8c0e5825a875f 0xe9c33c4805863a 0x201e0f684b8874f))) (q (q (w 0x68c238848503a9 0x10c0678108890b 0xa401781d69013 0x32c083480b869e) (w 0x7640ff81c0901b 0xbc0ea480f83aa 0xb942a682669023 0x149e29385349027)) (q (w 0x162a40ac1170295 0x79c0eec2d303ba 0x205e11981d88b17 0x160240cc2b50a4d) (w 0xc340f147b58f6a 0x206e14383098612 0xf9c35c84910ec9 0x2c00981d88d73)))) (q (q (q (w 0xe1c1c784b08ecb 0x75c10384b4903b 0xbac31044b5844e 0x89c2c0481f8bea) (w 0xae43fe4821845e 0xda42bd81c08ffb 0x14ca0e0c343068e 0x16fc317457b8992)) (q (w 0xa6c13245bf8c3e 0x16fe2df865c9047 0x752408c0291021 0x20441f2802b004a) (w 0x1ede00e87b69023 0x209631d854d0ca9 0x209e0ce82c904b1 0xd3a39cc0d50e71))) (q (q (w 0x3a40884829837a 0x20ae2f7862f097a 0x20b6147829b0bc5 0x74a070c0e1000d) (w 0xb8c1b0482f8442 0xa0a418c62f0c06 0xbf42c2483381e6 0x1c94363853a906b)) (q (w 0x61c0bf85cc8d8f 0x124c36347018e02 0x20de17186028d8f 0x14ea339c1850ce5) (w 0x132412d48398582 0xac415e85849077 0x20f641d8536857b 0x20fe06d834907c9)))))) (q (q (q (q (q (w 0x1fa420c49308f9 0x45c0f1484380de 0xb7c09b813100c2 0x6040ca8608908b) (w 0x211e0c486068c13 0x21260658157020d 0xc4e18a831303c5 0xc82425c4a7096d)) (q (w 0x78a115c2fd0456 0x189a386c2df0e1a 0x3cc0034847908e 0x206c14540ef81de) (w 0x41a145c24b0552 0x15742b8481b81a2 0x1fbe24c87ee909b 0x12ca427c1730bbd))) (q (q (w 0x3821c5c4b90716 0xbe43a240e181ce 0x1d16101875c81cf 0x5cc3c4485184fa) (w 0x214e18a828c8f13 0xd361a6834b0fb1 0x12323dfc1b50f7d 0xbe441a47d986a6)) (q (w 0xa940f581dc906b 0x84610881f083bb 0x124421b4855865a 0x1bfa42cc3e710af) (w 0xecc387485590aa 0x1ad60b986b48e1f 0x8ec295837f03e1 0x8ee19786850472)))) (q (q (q (w 0x20821bfc1730f81 0x1f0640781d90af2 0x1c1419882d90d09 0x16f216cc30f030e) (w 0xb9427e4331904e 0x16aa27ec4e50c3e 0x1a722dec2590d12 0x1c40404689874a)) (q (w 0x52c228811a904f 0x32c423411b82a6 0x7f4198484781a2 0x20be0da882e90b7) (w 0x78c2568061104d 0x42a1cac17d072a 0x5d43b044ad8086 0x21761218678904f))) (q (q (w 0x1a0629e83790d01 0x96a429c1c510a5 0x1454429485f833a 0x218602281d690a7) (w 0x1dc039821d0fb1 0x8761b982a680e7 0x1ce2124c50d0491 0xf2422647398a1a)) (q (w 0x1f3627b87cc889b 0x1baa3ecc50b0fd5 0x13cc42046eb89ea 0x1dfe27a877e8fd7) (w 0x1ba241cc4f51071 0x143441f46e989e6 0x197e284865e907f 0x1ca2acc50d0ab1))))) (q (q (q (q (w 0x14141f14073842e 0x200628688009083 0x1b1a0e0c3490381 0x14343de46c789de) (w 0x1dec001826e8f7b 0x9a4272854509d2 0x2f41328501087e 0x5a43b0426f85e2)) (q (w 0x218e02887d28ef7 0x219626d84e50519 0x12a2433c169020d 0xbc439745c58b8a) (w 0x140416e85b08e5f 0x15742b8846485bb 0x21a60c0846c8b63 0x1702435c3bd08d9))) (q (q (w 0x1706148824b01d2 0xd4a250c4a10ed5 0x1d1c0f143538956 0x180a280c5010d26) (w 0x135c2a0469382d2 0xfe431f44d789c2 0x68c2de46438c86 0x1d1e1fe865a8b7b)) (q (w 0x5d43b5c7610c8d 0x100c32d486d8e8e 0x1fd4321486f8caa 0x190e43782330346) (w 0x190c30e83f90c35 0x18c230ec5ef10da 0x105c35446438ec2 0xa5c3b0862290db)))) (q (q (q (w 0x190e321854b0dfa 0x1b3421f86530b79 0x16f2437c6430a5a 0x21ce2fa8871887e) (w 0x21bc2a586fd052e 0x190e27f864302d6 0x185414b854b0a41 0x143c27f86430c26)) (q (w 0x10fc28d85bc8a1f 0xb642f845218d9a 0x16f4296843f0ece 0x152c439854b052e) (w 0x57c0b9816b0a42 0xb642e845218ed6 0x4340af81730c0a 0x185c14b854b00a2))) (q (q (w 0x143c29086130c2a 0x18d2287c61d07fa 0x1d8431f452187f2 0xb6430645d187f2) (w 0xb660b381570bb6 0x17f421f82eb10a9 0x55414b83f905b2 0xb641fc862685b3)) (q (w 0x14b426085210ba2 0x187427f850f07fa 0x130621f87a285b3 0xb6632d82d90bdd) (w 0x143e197823903e1 0x16c2290c6e10645 0x11c06385b1875a 0x2024086810708d2))))))) (q (q (q (q (q (q (w 0x176e2de86148ba3 0xf7c1e485650e59 0x17c623383a50b42 0x174420b85bd0c3d) (w 0x207c42d87188ba3 0x21c4366460d855e 0x180a30ec1750c2a 0x143c2ef4643887e)) (q (w 0x7f427888028dc3 0xabc17587190be6 0xc3c27f88090dc2 0x55430e86430c22) (w 0x17ce0b5817302be 0x181c2e9881f0d89 0x5ac2f98621053e 0x17440ba815f02e6))) (q (q (w 0x15522e8c2d90a32 0x187622e85f38a32 0x187a2d8c5b108d1 0x15c42f846438b56) (w 0x190c1bb85050aba 0x11c06385b108fe 0x1d84404810d020e 0x80c35345b185b2)) (q (w 0xac415e82230642 0x97a158c6130a42 0x11fc0d187c10486 0x190e30f85f189e2) (w 0x190a370c23f0519 0xb642d888090202 0x12542b886688c87 0x15740d185ab04be)))) (q (q (q (w 0x53c1f146fd89e2 0x1bf41e582450122 0x17c003414f8a0a 0x3cc08981330bbe) (w 0x22c1e582450122 0x10fc30f86fd029e 0xbac3218109008e 0xc3c404817302aa)) (q (w 0xb642e885b10c3a 0x16c40af87550c22 0x714370408b8c5e 0xba438c825d0612) (w 0x156a048c515055e 0x22c2f741139022 0x4ce1fb86468117 0xafc290414f8caa))) (q (q (w 0x10cc21f86350bfa 0xa1c17b86ac857f 0xabc28a854109ca 0x13fc15f85db0a42) (w 0x146408680c10546 0x14640998554850f 0xb6404582870ec2 0x158c15842878c3e)) (q (w 0x31c1438621008e 0x960868107004a 0x203a143c2330fc1 0xa1c31d42b18342) (w 0x187c0128101050f 0xafe1fb8630804b 0xba602f80bb026d 0x19a41f2838d0b41))))) (q (q (q (q (w 0x14863ef84cf048a 0x11c028880909e2 0x11fc28280250212 0xfdc30b455b85b2) (w 0x1442ad861b0b63 0x9604580250212 0x1254266833b08f5 0x166c0d185ab04be)) (q (w 0x4343b080470d96 0x21a23dc61b09e2 0x156e03881530726 0x21922cdc5f10c35) (w 0xcbc2a081f1038a 0x11ec080859a83e3 0x40616c808b1012 0x42402880470a41))) (q (q (w 0x404404847f08f7 0x22c282861b09e2 0x2440f8410185b2 0x1e5c24885aa8123) (w 0x304048830d0e32 0x13c42a6843309fe 0x141423f84f108f6 0xfdc03940919012)) (q (w 0x1c6442984e70236 0x181418781f105d6 0x14541ee80c10196 0x1ce2a6843309fe) (w 0x1cc08480510b61 0x1342e740738122 0x66408681070196 0x40403981550312)))) (q (q (q (w 0x1832039c02505b2 0x84419940918632 0x211c0834101865a 0x1534048810102aa) (w 0x202427884ff0866 0x1cc309829f0c4e 0x22c16c8519004a 0x7c3e440258bde)) (q (w 0x2ec3c281370a8a 0x161200fc4330302 0x1612039c2b30586 0x169a045c2b70592) (w 0xf8c37983c9089e 0x2ee121825c8123 0x1434120874d0ce9 0x943e9861f01a2))) (q (q (w 0x62605786d88237 0x18fa0f8c4f70fbd 0x1e84431821187fa 0x9432d83f901a2) (w 0x218c2a742b78236 0xade08d8025056e 0x191a08dc11b0cb5 0x100c01282c990c6)) (q (w 0x218c01242d98236 0x7ee0fd807e8667 0xc9c003854900d2 0x13040c4850f05d2) (w 0x182c175843f05ae 0x152c1fe86f90bf2 0x5540b5815f007e 0xccc1088109020e)))))) (q (q (q (q (q (w 0x46c01284ff01a2 0x7c208dc2d9056e 0x178401282118482 0xbc1f040258236) (w 0x36e28680db04fa 0x55407586090bed 0x150434082af08da 0xade42b87968237)) (q (w 0xadc16bc2af0b69 0x46c27183db066a 0x1f2208dc43309fe 0x4dc032862b067e) (w 0xb7c386801f0f0a 0x122a00fc18109fe 0x139c33280f306a6 0x14540e287070df6))) (q (q (w 0x11ac0c0848f003e 0x6061ee8404803f 0x143a15bc1950201 0x4dc0fc80670612) (w 0xd54202406785d6 0xb6606784ac83f3 0x1f2200fc3f7003d 0x65421c854100ce)) (q (w 0x19e21f82eb0a9a 0xada16fc19d0f79 0x211215bc2eb0a9a 0xbac21f832b0472) (w 0x1fdc0ec4333830e 0x1104334868a867f 0x13dc20282af0236 0x9404d83dd0f3e)))) (q (q (q (w 0x46e301843f06aa 0x60421f801f0c21 0x57430182a30236 0x29404d83dd02aa) (w 0x18bc2b68355004a 0x19c317401f8c76 0x19e27f86030caa 0x3fc012809b050e)) (q (w 0x29404d8067003e 0x90416f401f804a 0x29c18d825b01ff 0xbe412084f1013e) (w 0x18ec2b685b705fa 0x46e01280d10cb6 0x10fc32a829f056d 0x46c143c4ff0c06))) (q (q (w 0x94052801f04e2 0x46e1fb85f8803f 0x1f6a00fc01f029d 0x53e4008563057a) (w 0x19e0338271050d 0x7e622e83dd03f1 0x74c27281b50f71 0xabc12b82f70a82)) (q (w 0xa8c11983230ad2 0x18ec0ba845d0aaa 0x294301843f09fe 0x53a143c01f004a) (w 0x3442db810b05fa 0x18ec0ba82870c5e 0x7c012809f014e 0x714255821e829f))))) (q (q (q (q (w 0x18c422836b0d0a 0x18442ef8119022e 0x57c0b98131026e 0x1a098c2eb02aa) (w 0xd8c19e848b0392 0x138427183db06be 0x5fc0c487850f4e 0x1454175843f09fe)) (q (w 0xa41d287e6838b 0x944233836f0216 0x184425e80cb089a 0x11fc1ee8131038a) (w 0x177a098c647087e 0xbdc35a829f0666 0x71631785b701a2 0x36c23383a50b41))) (q (q (w 0x184425e815f04a2 0x4c43178241038a 0x1c6c30181f9029e 0x29404d847f07ba) (w 0x7c012809f014e 0x4c6119833e803f 0x119c1b780290d11 0x94422687c50216)) (q (w 0x32c0af8449029f 0x32c0af814e838b 0x53e1ee84bd0c22 0x4c602881750261) (w 0xbac0bf82970201 0x14b409886530c76 0xff432383f90caa 0x13e40528603087e)))) (q (q (q (w 0x119a080c025003e 0x18440af83dd097a 0xff432381010762 0x40600f83f90caa) (w 0x18ec175817f0f3d 0x7e621f852d0ca6 0x19540fc81310da1 0x180c04d801f07f2)) (q (w 0x14340a78025014a 0x14b432a81010c5e 0x9400f83f9014e 0x9615780ea803f) (w 0xf8a080c01f0c3d 0x15ac05541318792 0x4c12d40ab8aae 0xf2c3f9414f8156))) (q (q (w 0x40608085ee83f3 0x195210fc2330d49 0xfec080428787f6 0xade03480808547) (w 0x1c2215ec1a30b8d 0x16f42da82df8136 0x2a42b1431b89fe 0x1e7a045c08b0142)) (q (w 0x164a199c0b5087e 0x914153433d8482 0x6f413e435384b2 0x33c198435f8482) (w 0x13c40528107014a 0xcc60b5881a819f 0x33a1b1c0d907c1 0x1c6430181fd02d6))))))))) (q (q (q (q (q (q (q (q (w 0x10da067c2af05d6 0x132c38542df85be 0x1a3c0a943c7878e 0x1be037855b0296) (w 0x100e0c2829b037d 0x1e92180c0050601 0x14fa202c4ff087e 0xf6427e82650e52)) (q (w 0xa7412a82670876 0x6c21ecc4ff05ca 0x92c2ec828f0e42 0x2dc2a141b185ca) (w 0x13fc38486b88873 0x113e33f84e305ca 0x1fc2235c0a5093d 0x122e0de847b81a2))) (q (q (w 0x11ee0de834708f5 0x16f404d80a500cd 0x19e2f7843304aa 0x12ac0e383510919) (w 0xcbc1098488838f 0xd463b181348427 0x11ea244c5090915 0x6f4242447b8a1a)) (q (w 0x2ac2c58764890b 0xce402580188917 0xd242d3855d034a 0x494091841b0686) (w 0x6623183570842 0x11a2092c0730fb5 0x8ac09243578842 0x2dc0c185c0891b)))) (q (q (q (w 0xa9c20b8858816f 0xb5a0c1c36f08ca 0x20440468183054e 0x16f404d83c71082) (w 0x13fc1b78465082e 0x60e0d1850509de 0xc8a153c1650f61 0xaf2111c22300e6)) (q (w 0x13bc30f8491055e 0x138c18d861e85af 0xabc27f82d70a7a 0x41c051869c85af) (w 0x18ea18dc0d10d9e 0x12ae16b83c785ca 0x133412181fd0fad 0x187c0d185930e32))) (q (q (w 0x110c31d84ef055e 0x2a408944ad888e 0x133c12082450cd2 0x68c2c9815904b2) (w 0x187c06786030227 0x44a067c2af0a0a 0x33c30a85f70d9a 0xabc28284ad08ca)) (q (w 0x12ac20b843f078e 0x44e1938086819f 0x8ec362807100b6 0x13fc16f85bc80b7) (w 0xcc421c85ee85bf 0x180c04d828f0c5e 0x187c341844f04ce 0x138c27284ef05be))))) (q (q (q (q (w 0x13fc1f385410922 0x184402d85ee864f 0x5640b585df0c8e 0x180c1b583b70762) (w 0x11942318155073e 0xec42eb405b89fe 0x76c1b685710b32 0x44a1b6c5ab086e)) (q (w 0x61c0ec823b007e 0x177c25786c500e2 0x12f40d183b706da 0xf741cf836b0c3e) (w 0x4842c9411389de 0x8ec3a082410d1a 0x180c30f816d0bbe 0x1124089846902aa))) (q (q (w 0x10fc20b84ff00b6 0x16e193843b085a 0x6fc14d87550bdd 0x10fc20b846502aa) (w 0xcc4051855c8227 0x1d042b887390d9e 0x61c11d83ad05ee 0x1e240b585df08d2)) (q (w 0x180c25e84030bde 0x10fc20b84ff07ba 0xc9c02d81130892 0x11941b6846880b7) (w 0x13bc15e85ab0242 0x33c02d863a8227 0x180a067c02500b7 0x5bc16b81bf8d06)))) (q (q (q (w 0x180a067c05b019e 0x33c21f802502de 0x1694039402580b6 0x187c34186030836) (w 0x1244259820b0306 0x1dcc20b83a507ce 0xc8c232846706de 0x6fa039c2330642)) (q (w 0xb7c2d2861f0446 0x1a6425983ad0416 0xf9c2a0849109c6 0x219a067c23309fe) (w 0x9b42f7809b0d96 0x177c31784e5016e 0x694248853f097a 0x82c0e984b30336))) (q (q (w 0x169433c88350406 0x8cc27f83dd0e5a 0xeb410f861f076e 0xa9416184470886) (w 0x105c21f84690c06 0x1cc2238443019e 0x8cc1918321054a 0x180c19985ee80e7)) (q (w 0x1cc0aa817502de 0x16fa012c05b004a 0x177a02dc63b0a22 0x712039c7110f0e) (w 0x28e282880d0146 0x218a012c0250ca9 0xffc1be40b78136 0x4dc3d384e307b6)))))) (q (q (q (q (q (w 0x13fc05a818d0f0a 0x1e9a067c2eb087e 0x4dc3c2871f0d86 0x60e13780bd0652) (w 0x620d2c3ad06ad 0x1df409b40198f86 0x168c21441bf8e62 0x191a111c695038b)) (q (w 0xa963b9823b87fe 0xb0e093812304b1 0x68c2c983530b69 0x374205857485af) (w 0x132426782450cd2 0x48408f81f10d1a 0x1a9c0ec802705ae 0x44c1d683b1095e))) (q (q (w 0x5640d182c308c6 0x14440fc8018804f 0x141427f852d00b6 0x15140fb87ac8033) (w 0x9c00c823a81bb 0x8ea00cc0fd054a 0x1e5200cc0190762 0x125c42e402783c2)) (q (w 0x1c6415e859303fa 0x884353411f855e 0x3a4141832b036a 0x6143178741052a) (w 0x2a43a9855c81d3 0x141434682410142 0x12f408f80e8854b 0xf742d382a50aaa)))) (q (q (q (w 0x110c223845d0a32 0x372074c4ef0892 0x11a433b84170442 0x10e413283b109ca) (w 0x187c172829b0476 0x13fc1ee84bd0a22 0x14640d280e90aaa 0x125408940dd88ba)) (q (w 0x9406e845f01d2 0x15408840e988ba 0x9ec0d580c1000e 0x93c3ca82f70a92) (w 0x10e416e8265047e 0x16c2ef82e50536 0x14b425e85110c3e 0x3a42aa84ff07ba))) (q (q (w 0x146406e815502da 0x117401280190a0a 0x16e06786028033 0x1552067c7850f4d) (w 0x1174012851900b6 0x10fc06740198032 0x106c365872c80b7 0x119c083810d001e)) (q (w 0x5ac05282f308ca 0x1b2a007c5ef0cb2 0x40400740cf808e 0xa3c013400f84aa) (w 0x177c31787410362 0x106c1d283b70636 0xdbc23284670c22 0x187c0b580a305ca))))) (q (q (q (q (w 0x118a013c52d0bde 0x9a051c3ad0842 0x10c34e400f801e 0x9e36581070216) (w 0x9c06ec0470e65 0x119c20d83a50e5a 0x3c2f2816b08ca 0x14a2007c52d0146)) (q (w 0x1b2c083810b013a 0x5ac0d2836901ba 0x3c22384430bde 0x18411c84a0801f) (w 0x1a415b808700c6 0xba4323800700ae 0x177c1cf83b10312 0x1e24231861102aa))) (q (q (w 0x10fc27f87c508ca 0xd2c240402785d6 0x2f43974061894a 0x18432c81010147) (w 0x119c0aa81730bbe 0x10fc2f784ff074a 0x554051861e80c3 0x12541b781a300e6)) (q (w 0x13fc29681c50446 0x155a039c603087e 0x21942c481b503a2 0x125c12187a705a6) (w 0x16bc26882d70922 0x19640d184710f76 0x1d043b681010c3e 0x30406880c70c5e)))) (q (q (q (w 0x11341ef83e3005a 0x1cc1b383c90812 0x17bc175802700c2 0x64007852d0c06) (w 0x9e277850509fe 0xbac21f84ff0305 0x14640138554805b 0x1f2a013c45d004a)) (q (w 0x177c174800700d2 0x88c31787410f12 0x187c32c81a3090a 0xbac01681890202) (w 0x180c2f7817f087e 0x11041ee852d097a 0x15542248443088e 0x64007851909de))) (q (q (w 0x1174012802709fe 0x11742f98024801f 0x17e2007c00f0632 0xc642aa401987fe) (w 0x68c066861e804f 0xdaa016c4ff0336 0x1842030c3bf0776 0x1cb2039c60302b2)) (q (w 0x28e23384650836 0x1232066c14f093d 0xd0c04840e98b4a 0x90427880cc8123) (w 0x178c3f485ea819b 0xd1c35b41138bce 0x3c4128024823f 0x9628c8025004e))))))) (q (q (q (q (q (q (w 0x18ec1fd80670c3d 0x2094012800f0a32 0x11ec3234027801e 0x99c14781130c5e) (w 0x9421983fb05ca 0x2dc3144067804e 0x99c14784ef089e 0xfec2f5864105ca)) (q (w 0x9c03380250866 0x9e00788250c76 0x3aa033c3fb0bdd 0x8b419c81b90566) (w 0x47c30181690e2a 0x76205bc0510fa2 0x17bc02880b7005a 0x8cc18c851907f6))) (q (q (w 0x19643238025004e 0xb61fb8024804f 0x1a4c1914027804e 0x17ba05bc2af05e2) (w 0x3cc14641138a22 0x53e1e587d4823f 0x5a4433874f0249 0x32c0ab810a82b3)) (q (w 0x24604883e08307 0x6c601282a3004d 0x113a0dcc3fb0049 0x3c412863b09de) (w 0x3e01281b10866 0x74604d82c90225 0x157c0e383110425 0x6c412a81d0838f)))) (q (q (q (w 0x7ec28041d1801e 0x174c21881c700d2 0xcc0aa81670c0e 0x1c02887610306) (w 0xa3c41686230bea 0xf9c26b84db0a56 0x1534172867d1026 0x2f431d8519091e)) (q (w 0x3c04d80b1017e 0x6c4219802703a2 0x6e42f7400f804a 0x2dc05681d8804b) (w 0x13fc323823300a2 0xc640dc81b10a32 0x158a012c025001e 0x191a013c74f0092))) (q (q (w 0x2f42f786030ef6 0x6c400780250136 0x47a007c02d0372 0x23405540258392) (w 0x7c40458592805b 0x2b6200865a8093 0x3c32d40b7801e 0xd1c35e85ee823f)) (q (w 0x191c05b86550cb2 0x2dc1fc811e816f 0x1a6423a81d8816f 0x6c61d882330e4e) (w 0x6e60ba80510f51 0x17bc0e3c0510361 0x47c20086550c8e 0x74628e826e8393))))) (q (q (q (q (w 0x7ee0e48637023d 0x72408083d90c75 0x100405b811f03f6 0x47c1fc80b7823e) (w 0x72614b8736823f 0x2aa0fdc1b70751 0x84e2ae85a7083a 0x18ca111c4930965)) (q (w 0x1dd41ad422d801e 0x3242b2423b8216 0x762061c3690186 0x68c02886d703fe) (w 0x90e02687ec8193 0x1d72132c4bf0af5 0x14ea133c2c7059e 0x11aa151c5390976))) (q (q (w 0x2c08342a5859a 0x15541f342b38216 0xaf6165885e856f 0x1fba161c41906d1) (w 0x108c1c885370a4a 0x13b4160825a8593 0xb76160831c85a7 0x11a216fc2330445)) (q (w 0x112a179c463027a 0x1a1c39a4311855e 0x1de218dc09b0206 0x1bc43e643278832) (w 0xa320d4c1a909ee 0xca628b80f7061e 0x16aa195c4990a65 0x69c41d43318926)))) (q (q (q (w 0x69e27b86eb0596 0x2199c503079d 0x18ba1a9c7390b6e 0x144c13085b908f6) (w 0xd5e36d859284c3 0xc8a11bc177046d 0xdaa0b0c23102c2 0xd5a1b3c3bd0782)) (q (w 0xdb62788423059a 0x9e06280270249 0x18ec17184230c05 0x2dc32e80eb0d52) (w 0xfcc1fc864f0caa 0x196c1fe8647055e 0x5ac41b863a818b 0x196c06286ed02ea))) (q (q (w 0x30408240c58bde 0x193c25e865e820b 0x13cc291876e824b 0x2dc239865d09d6) (w 0x6d4092830f0c76 0xec0b581050512 0x2f41ea80070c06 0x151c134867b0136)) (q (w 0x1224317824b0526 0x13ec23f834704c2 0xfcc32783f90caa 0xee1fe864700a2) (w 0x2dc32e84230d51 0x2f430186470caa 0xfcc32783f907fa 0x4961a185a4820b)))))) (q (q (q (q (q (w 0x9a412587a90c5d 0x6c431d426180a2 0x195427d8261053a 0x1441f9864f07f2) (w 0x17bc08283fd0c8e 0x6c620f8468820b 0x86c1ca803300b9 0x139c12684870f2a)) (q (w 0x1b1405e82690a36 0x18ec30185df053a 0x4140ba816b02e6 0xfe432a83fd09f6) (w 0x17bc01d85b90cb2 0xec40af84668067 0xcc30884bd0caa 0xfe41f986470caa))) (q (q (w 0x1c8a019c5ef07fa 0x5a43018435017a 0x314019403b82aa 0xce32d861f0802) (w 0x31612a80210365 0x1972082c4930e49 0xfe431d80b70f36 0x86e1fe83f30c9e)) (q (w 0x644044839700fd 0x177c0b986a884c3 0x10bc21e836b04c2 0x105c1fe86470bde) (w 0x432134c01b03de 0xa2630180a502d6 0x1c7c0d781b304d2 0x1441fc865504aa)))) (q (q (q (w 0x86c2f783fd0c8e 0xdf60b586a884d3 0x8e417343958bde 0xe562118394872f) (w 0x4dc1ed84110ec5 0x7cc0028023026a 0x1c7c0d781b303c2 0x13ec32e83950c06)) (q (w 0x191c1fc865504aa 0x9a410d80c507fa 0xff41f9864f016e 0x6ca05bc65b07f2) (w 0x100405b40c584aa 0x124c2c640b78cb6 0x9a62cc833a8437 0x3c607880f5000d))) (q (q (w 0x1972019c0b70065 0x1d2c30840b78b96 0x5ac0af807f0c06 0xecc11d40f582aa) (w 0x8ee02883cd02e6 0x17ba1cac3ef0ca9 0xeee1fa83a980d6 0x3d42ef43bd87ba)) (q (w 0x191c028823b0216 0xfc41f583e90bde 0x6bc0f781f307ea 0x1c7c00d8021077a) (w 0x3d61f786550182 0x3d407283a90365 0x3961ee83ef0caa 0x3d61ee83bb0365))))) (q (q (q (q (w 0x50430182cd0b95 0x1bda0a0c4ef08b6 0x4d4308860302be 0x6ce220840f08aa) (w 0x5041ce83930105 0x11043c185df0366 0x4fc20a414188ba 0x2241cd836b00f2)) (q (w 0xecc1c185df0106 0xfb41a0873f073e 0xf5c27f865d0282 0x187c1e684d309aa) (w 0x1e61f88647077a 0xa22041c4170209 0x1cd4041865d087e 0xfc4323805100f2))) (q (q (w 0x7dc0f983f50bde 0x187c0d781df03de 0x6c0118021077a 0x1c7c0cd80f50006) (w 0xe1ca803301ca 0x1964277821b0cb9 0xc327800f0336 0xb5439040798066)) (q (w 0xa3c125870701de 0x212404d878c8107 0x1e4041861101f2 0xa3c125850301fa) (w 0xc327876d0c06 0x177c380875a80f3 0x42c36f804d0c06 0x40c19840838182)))) (q (q (q (w 0x1fc35a85de81cb 0x4b421a81450caa 0x4240528603026e 0x7bc041815501ca) (w 0x20e30f80c1035e 0x24e04980950259 0x25605282cd04b1 0x74010808301f1)) (q (w 0x3c32e803f01fa 0x39632780c10212 0x7d403f8261006d 0x177c0d681df03de) (w 0x394077861102b6 0x41c0848155007e 0x25430180c10632 0x193c007865d0c3e))) (q (q (w 0xe1c2d340378336 0xebc128855d08ce 0x19542ef8041097a 0x5540ca81910216) (w 0x193c2828611089a 0x4dc206811c8083 0x7d402086630126 0x30407781ad03c2)) (q (w 0x3c32e80950c06 0x27c04d819b0c9e 0x10630f8037014e 0x3e400e801b0105) (w 0x197401b809b0082 0xc6432780fd001e 0x1060f981ae806f 0xc0198079006e)))))))) (q (q (q (q (q (q (q (w 0x177c0658242806f 0x1e60bf81910c22 0xe4c2328081109d 0x78c03b81530882) (w 0xdac3e28611022e 0x105c21a843d0caa 0x840968137081a 0x1edc18481ad0036)) (q (w 0x1d042a8832e8107 0x105c21a86550f8a 0x180c03c8519026e 0x66c007865d012a) (w 0xd9c22c409383de 0x52c042840f0726 0x18443a0806902a6 0x2241e1864681cb))) (q (q (w 0x12f401f80510caa 0x4e406586690212 0x1c38185df01ca 0x26c01080af04be) (w 0x1e404181ef0126 0x25430187b70082 0x1974276819b0c3e 0x86138864f001e)) (q (w 0x10620b87c50ca9 0x13743c583db07ee 0x191c04d828b0552 0x60c0ab8051020e) (w 0xa3c12585030196 0x177a03cc76d0c06 0xb541fb804d00de 0xfc02887570c8e)))) (q (q (q (w 0x6d40e981d50442 0x66c30887410506 0x1e4010828f04e2 0x15ba037c0210c9e) (w 0x21240868611009a 0x104308407982aa 0x1e2c0c3819907b6 0x14402686470bbe)) (q (w 0xc9414181b503aa 0xa2c1b082a909ba 0x66c03780790136 0xa3c12585030c9e) (w 0xdc010876d0c06 0x7ea010c0030066 0xaf404f80a70572 0x13b413e86750d2e))) (q (q (w 0x14140cd861f0482 0xde068800f0cba 0x10609081230545 0x1c943018417037d) (w 0x2dc24982af0242 0x218c085809b02aa 0x13b40cd864700a2 0xdc28180d10cba)) (q (w 0x193c00780210c5e 0x1c8a037c0330006 0x1cf203cc2e302aa 0x180c03c84170926) (w 0x20e12a83190cba 0x1d3c09183910b09 0xd9411781bb0106 0x1f4c0ec81d50136))))) (q (q (q (q (w 0x34432e84ed0216 0x20e0cd8037001e 0x73c41082490ab9 0xb3c24d82a28127) (w 0x163c183873a815f 0x6dc057857d03f6 0x10c1c8809303a6 0x49c2e54093808e)) (q (w 0x13b428281570126 0x1e2057c00f0cba 0x1c7c0404079817a 0x19540af861100e2) (w 0x10d421e806106d6 0x2bc3018079085e 0x1c0c2ef831902aa 0x20c01f819b006e))) (q (q (w 0x12642b883b880f3 0x16cc25484b3096e 0x202c2cf859d0b86 0xf940de81cf071a) (w 0x53c1e582490406 0x10c068800106a6 0x1f140494043808e 0x10c1fb86550846)) (q (w 0xd540418079020e 0xdc12a870300de 0xc64010862f01a2 0x197427685050336) (w 0xcc001864f001e 0x195401d861e8043 0x15a419082af0582 0x80c2b04037863a)))) (q (q (q (w 0x11f419d80370b2a 0x118434a87f503a6 0xad416284ed0a66 0x18ec007865d0336) (w 0xcc001864f0042 0x19740cd84ed0d3e 0xcc001864f001e 0x13140cd8478806f)) (q (w 0x197427680370a6a 0xcc001864f001e 0x3c249865c806f 0xcc00180370c9e) (w 0x84119863a806f 0x108c23b4021806e 0x197416380ea806f 0xcc001864f001e))) (q (q (w 0xfc0cd88168077 0xfc11881d88087 0x38417f861080df 0x98c17a407981c6) (w 0x4bc09b82ab03e6 0x1e408883190e3e 0x20e05a864f0caa 0x19541ff864710da)) (q (w 0x10641d3409387f6 0x1e3c1b78229058a 0x177c0b082fb054e 0x62c32a8611097a) (w 0x2be327818f02f6 0xaac0f9833305e9 0x105c09781370cce 0x2de18c8139054e)))))) (q (q (q (q (q (w 0x78c11088430bbd 0xabc0f98323046e 0x39609781370556 0x19e404083af0bbd) (w 0xd5a03bc1fd00ee 0x3ae0d5861f0582 0xabc16d883d0c3d 0x3ac0f18117025a)) (q (w 0x110c223839f00ee 0x7a4168846906d6 0x105c21e842f08ca 0x66c05b861101ca) (w 0x14007865d09da 0x24c143801d0046 0x180c05a8043015e 0x842f7865d0076))) (q (q (w 0xcc001864f001e 0x4dc15785ca800b 0x55432e84ed0336 0x1fba011c01d016a) (w 0x118c34c864b0886 0x204119839f03a6 0xe142ef861100e2 0x19541b5817702ca)) (q (w 0x10d421e842f05a2 0x6c00e8023082e 0x197427681550336 0x8640a94023801e) (w 0x20403f8393047a 0x20bc043403b80e2 0x1c1cc8393007a 0x1edc09585670412)))) (q (q (q (w 0x18441b580710076 0x1e421e842f0bbe 0x1954041817702ca 0x55418c819b07f6) (w 0xee3278023001e 0x45433185670359 0xfec32a81650c22 0x177c02a8007021e)) (q (w 0x2d4011803b00de 0x193c01085ef0336 0x140aa80330006 0x180c0b782868047) (w 0x1401085ef0046 0x8e428827a800b 0x2cc01dc6e70c05 0x1540038567012e))) (q (q (w 0xffc32381630bbe 0x18ec062861f0a06 0xf6308800f0cba 0x44414d80c50c3d) (w 0x842f784bd007a 0x193c01980050c76 0x1efc0ea403d8006 0x177c1d9804f06b6)) (q (w 0x1c1b5807504c2 0x4dc08a8119087a 0x7bc0f98603025a 0x187c3db81ad06da) (w 0x4441ff829b0c8e 0x10e007865d0336 0xa6c30185510d65 0xde0b6803680ab))))) (q (q (q (q (w 0xdc2ef85510de9 0x191c0ec822100aa 0x31430f829b07fe 0x3c32e85190336) (w 0x18ec32a8043007e 0x1401085ef007a 0xc32780330caa 0x11240db875c806f)) (q (w 0x2ac0fc82490e72 0x90412d82bd0ea6 0x187c317836d0cea 0x6c088829b052a) (w 0x14140cd80370012 0x18ec01085ef09da 0x1954007865d000a 0xde001864f0066))) (q (q (w 0x44c05a836d0c05 0xc327800f0cba 0xf601085ef0066 0x9ec13e81390e89) (w 0x90434b80fb057a 0x2aa01fc0c104e2 0x191c12f83490796 0xffc33483e107c6)) (q (w 0xfc31782951056 0xdb406280090036 0x17bc27685050336 0xf4002863b0042) (w 0x193c007865d0182 0xf8a004c0330006 0x20ac1b084230622 0x193c282862f1062)))) (q (q (q (w 0x1b1a01fc5ef0536 0xcb2021c29b0846 0x180c02ac2e30aa2 0x9c407d85490086) (w 0x146400d81ab007e 0x193c32a800f0cba 0x17bc14d85030182 0xec14d80548037)) (q (w 0x12f4334827b05ee 0x6c07080e30c22 0x141428c80090c3e 0x1431d80210bde) (w 0x193c019800f0cba 0xf401b80c10006 0x12f437b40098caa 0x5540c681850c06))) (q (q (w 0x3c32e86550012 0x17bc01980030c9e 0xfec002863b0042 0x1da2001c0210bde) (w 0x12e2002c5a70426 0xe5c3824009845e 0x145c1f6401b8dfe 0x7ac23e402181ee)) (q (w 0xde03480848067 0x8e434282e70d7d 0xf61d0837a8077 0x5f4342830b1029) (w 0x17a405285fa807f 0x13cc19340438c32 0x9628a802480ab 0x14ec10083710cf1))))))) (q (q (q (q (q (q (w 0x7a41688323063e 0x37416c855c80df 0x1de267883e80eb 0x1ffa03cc50d03f1) (w 0x144c0e4408189ea 0x24e28687528107 0xea04bc4f50579 0x57c261403b8322)) (q (w 0x2ce2858482815f 0x21a205ac4f306ad 0xdaa05bc42b08a2 0x101c29b40c58232) (w 0xc2414240e18a4a 0x9e40e940e3851e 0x3ae1b9832a81cb 0x183a077c0790001))) (q (q (w 0x20e06080cb0106 0x41a060c3ff0c89 0x15c405140f582be 0x28e000855d0aca) (w 0x1a0c0e883f70aa9 0x41c067810c81f3 0xda439681b0819f 0x3ee34884470886)) (q (w 0xf7a081c57f05dd 0x12741ae410d903a 0xd0c3a8410f866e 0x44e1d084668223) (w 0x151208ac4230f39 0x1bc234411789b2 0x53c159834c80df 0x11240af82510196)))) (q (q (q (w 0x2624d8008823b 0x187a072c1b701c9 0xb9430f412185aa 0x2ce0de80b28247) (w 0x1b9203bc0770125 0xa443d94127885e 0x1124373412b8496 0x4e604e884c825b)) (q (w 0xe1c014811d0b41 0x51c128846706de 0xacc08585050892 0x115c010402982be) (w 0x4fe147861e823b 0x187a0a0c0810cf1 0xc041a841458eda 0x138c20982ad07b6))) (q (q (w 0x1d0a09ac13509aa 0x1a0a3c0030a06 0x6a20a9c2e90312 0x108c1be415b814e) (w 0xa6414b85e482c3 0x5de162858682cb 0xc5a0bdc04f0fc1 0x71c3224185861a)) (q (w 0x71c31e41878d56 0x61e30f81870202 0x147c23784a3090d 0x7c31c849308f2) (w 0x9fc27b81a30762 0xa5c14c81870c62 0x62e31782930c3e 0x17a43cd81010bd9))))) (q (q (q (q (w 0x187c14c818b02ca 0x3ea080c62f0526 0xff408040cf819e 0x1ac30f410187e6) (w 0x7fc01787b480d7 0x1441ad86e303b2 0xae416581a30762 0x6a017c47f0b92)) (q (w 0x5fc35a85dd0cde 0x183c31c80a50c02 0x7c08483b1015e 0x2be02880fd04aa) (w 0x13043cf83810269 0x4d6175843f080a 0x152c3f2809b0086 0x146405786330c9a))) (q (q (w 0x61c01781010c5e 0x2be12a83f301fa 0x1934021854b0269 0x1972021c09b0c66) (w 0x3f412a8043003e 0x20c11f81f08087 0x3f412a801f0c72 0x18bc05780430c9e)) (q (w 0xfcc07e8187005e 0x17ba00fc64704aa 0xc3c419402f8802 0xff400f802e8087) (w 0x61416a8146803f 0x71c32340838496 0x17bc1fe80830c76 0x40400f861f0802)))) (q (q (q (w 0x13cc2dd401f8c5e 0x7c32a40838926 0xfcc324401f87f2 0x4061768136815f) (w 0x4d612780b104d9 0x4c20a3c1b90bdd 0xa743bb41318886 0x7ec36b4165817a)) (q (w 0x218c16582b9013e 0x59430f815b0b92 0x14424981610c06 0x56c0a3863a82b7) (w 0x191c00f811f0cba 0xfcc327800307fa 0x10042f783f90caa 0x5063758140803f))) (q (q (w 0x1220a3c2411009 0x68c12080e50126 0x1a7c3bf40498a1a 0x108c055415b89e6) (w 0x3b61e880ec82c3 0x314097805f0789 0x31622187fa80bf 0x118a097c2e30c3d)) (q (w 0x19aa0b2c3a5088e 0xa209dc2f30276 0xa6282814f0196 0x10f4031803902a5) (w 0xa622480288073 0x1b720a7c0bd0c3d 0x111c089417f89ea 0x2f605e81008227)))))) (q (q (q (q (w 0xd72080c29b0c3d 0x8320c2c0eb0756 0x9ac30f4187840a 0x63e149861e8317) (w 0x187a0ccc2e10c3d 0x2e430f41a984da 0x2c6058861e8173 0x187a05fc0bf0c3d)) (q (w 0x92c30f41ab8a06 0x6be126861e835b 0xa7a0d8c2db0c3d 0xbc430f41b384aa) (w 0x6fe364861e8373 0x187a0e4c2150c3d 0x1d0c30f41df8d42 0x78e398861e83c3))) (q (q (w 0x187a0f4c5ad0c3d 0x1a0c30f41eb8dea 0x7c6363861e83df 0x187a0f9c26f0c3d) (w 0x208c30f41d183a2 0x38e071861e83eb 0x187a07cc0f90c3d 0x4d430f412b8256)) (q (w 0x2f605e861e826b 0xdaa0cec19d04b1 0x6a20fbc42f087a 0x5da0d7c1af0362) (w 0xb340bf4177856a 0x137c0c541b1814a 0x35c13e41f989a6 0x138c0f141fb8376)))) (q (q (q (w 0x53c21f80f900b6 0x82c351405b8372 0x12dc07cc507040e 0x89c42541b9844e) (w 0xb34211817e83fb 0x7fe224836e82ff 0x10fc175819105d1 0x23604680de8403)) (q (w 0x37e351802b0cd5 0x21aa019c1ed0065 0xfbc32741ed88a6 0xfdc08f864e840b) (w 0xc0c336411f87de 0xedc0b684688413 0x8361fa864e82db 0x5b20fac00303e9))) (q (q (w 0x594164416d8846 0x1972109c4230546 0x180c2ef812302da 0x7d41fd8655025e) (w 0x180c03986f682db 0x12f4091865d025e 0x8341ee810103d6 0xfec0fa816d0caa)) (w 0xfec200855080e7 0x1ce0fa812300e6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1918587496001439842308),(1,165),(2,539028040743153321078026078722739742490628),(4,8389263405),(7,16979533911),(12,85772175212572),(13,77378373727311666556936337),(15,2040039),(16,8191322758108935544991),(17,292173194335214081405803020310),(18,8523251546600273862791),(19,1480776849896106304670951333355526),(20,37783396411919996863897625),(22,1033125767164584837124),(23,2039832),(25,63776238313517),(26,7010591510958125006983),(27,62870636594538024132509831),(28,507612242114533903334986981521),(29,66498041319241612252029068),(30,436892599463444511),(31,58337201659966613343051918),(32,563009329264042005),(33,7121271975399778410631),(36,47832447229981),(41,21761550277852453192908804),(42,68726725288027),(44,62871559003799854209179781),(45,1139516269579706420),(46,900810645385060486),(47,36558009417785308485768611325489086597),(48,119860794826897),(51,1843224),(53,53332085735449),(55,2535588431865418743148354831089696),(57,106113140949044),(58,14647106625287097622546),(59,47833655205895),(60,51682885427219),(64,68726724976693),(65,8389099556),(69,2250741493063529701382),(70,84023517438318590189281286),(72,4353854987594081943556),(73,47832447205383),(74,562979092895604761),(75,68723033915437),(76,100615985537171),(81,1967609156092556865479070091100164),(85,1033125766064871882756),(86,1253496),(87,136904230830166),(88,10000425012),(89,60480052191254),(90,68725651243061),(91,9445746396065931976861),(92,86321663090740),(93,522450546083667988),(94,8117351106738832638004),(95,10000310324),(96,138548733771848),(97,27203708975695270909239300),(98,563003285842878544),(100,40135731568665),(102,299599625423736800246283517958),(103,4612122915422146338836),(109,423386197420032007),(110,17594132406277),(111,531458844581601287),(112,563013731471810620),(113,74356059173768746019110964),(114,531454995955310628),(115,27203708975713965157310508),(116,27203708975713964620251165),(117,563017031415865413),(118,309520072655043010688375685150),(119,232759023551604160548831281156),(120,118208171532420),(122,436866207963070484),(124,544996581498593327),(125,1837537373954170912),(127,215419098289421144135032782852),(129,3320765255824928448516),(130,8389361700),(134,4353918041838095843407),(135,68724644716552),(136,436896997912944648),(137,436896997912944672),(138,563003285104205849),(139,9335178530961013309619),(141,123705527697436),(142,7933045821429597528223),(143,2072801),(144,106115557081140),(146,14942268071505056833607),(147,8080520668986331078804),(149,100616321048628),(150,563003285573984285),(151,106115556941876),(152,531478088451285014),(153,1843272),(154,1098981674178469940),(156,1967628966458616865710637108477956),(157,2393564522313901250874321855062047),(159,106115288719412),(160,309521886043745401688390279214),(161,67405731727066671241920652),(162,106115154288692),(163,35667591616024725936332853),(167,10537312308),(169,66497856775239681491214470),(172,19647073917767359595200518),(173,563009331411722276),(176,309514329703673219129381273604),(177,436900845800644625),(178,53332488675407),(187,1842040971433844782),(189,40135731576849),(191,563003283292266516),(192,1117015866313211991),(193,391830211957825544),(194,4612235521358769496072),(195,292187097019033137788999819302),(196,8117414157133750182035),(197,9002839868169239298100),(199,136901614297140),(201,8301958157414907936913),(204,106115557072948),(206,32988905971732),(210,53331481591837),(211,8389042221),(212,9002857882567748780084),(213,2007092),(214,12282388532),(215,9002853371271070253108),(216,563000534513197081),(217,1116994424628510773),(220,544979539068362799),(223,1121499673590530100),(224,222855504012178968679329153063),(226,4575211414528572620828),(227,53331213426713),(228,609140250592629652908191940660),(232,1157564209166524468),(237,63778922340357),(238,37479061875055253954797596),(239,1121496923536261172),(240,9002880406064718970932),(241,66498668612138852926332980),(242,37781071905971383734157316),(244,828760199649271860),(246,77379554481075164693127313),(247,140754468184116),(248,6789068420597563490356),(249,139100570230836),(251,14832746653),(252,1112490274037334068),(253,531454995955179527),(254,6912868399),(255,436896997778391071),(256,1139516819134095493),(258,1843286),(260,391845606865674271),(264,3691421716),(265,37783211944479258963197981),(270,3431418694817707868166),(271,53330676457501),(273,8389509168),(277,35737819275296),(278,1139528366354800704),(292,47832447107091),(297,436891499951816712),(300,32988905898004),(306,68726725247027),(307,4611969778742104145949),(308,1787970838340345860),(313,29017540449518823783596048),(314,68727597711428),(315,34088551759894),(323,1253472),(337,68726725247036),(338,4612230984222426505241),(344,88859811120689798562496517),(345,17593863946245),(347,76473708738658527365038268),(351,123707943616576),(353,15053106167432971141196),(356,309520072691940993088365117469),(361,4612230989719984816164),(363,342313158125723654),(364,47830903496711),(366,562985691710398512),(367,8389509185),(371,106115557081245),(393,105015642783903),(397,604181238023804658555067506709),(404,7932969247040450379935),(408,8389042196),(414,4026982453),(415,2398315446752919068680),(422,31133160660864922755940356),(425,215420307215128157227577294852),(431,531481384569970710),(433,423386198426705951),(436,224306412503116),(447,53327991832593),(453,7248404528),(456,563013731270221853),(471,563003284902903825),(474,40135328849937),(489,1139531116677685405),(531,3542193746400837730332),(546,436899747496984607),(549,68725651431484),(550,531474789647507481),(573,463918595274367001),(580,463918595073040409),(581,20604332159927045651343516485548130310),(590,8389271629),(602,59378996994056),(648,10268876852),(659,563013732343971899),(684,391851654649405465),(686,218254266122244),(689,222652312633348),(692,436884902143983641),(694,40134322102294),(696,1783478785128718412),(697,3252503),(700,3252519),(704,217707194990636),(705,136353804632183),(706,222105241501740),(707,224854020571180),(712,2361467000100271521822),(713,4026966066),(715,2761029),(718,3252551),(719,3318087),(722,222657145061452),(724,3318097),(725,7248191508),(730,4563894325),(738,4095636594410358423596),(740,8389099573),(747,1459210814321369092),(805,5369094183),(816,4353868498393568501830),(822,391847256133115935),(824,100065826373686),(825,869283249036443676),(826,544965795038658580),(828,3320765255823988736044),(834,106115355779217),(838,66524144902164),(841,85766269313049),(843,522450545815232548),(844,7248412737),(845,68725986893889),(851,3557163046),(852,53332488560672),(855,531454996156563478),(856,563017031415726125),(857,9445602261634255151261),(858,53327991848977),(861,53331213467656),(862,53331213467673),(864,68726725050428),(869,1842020078028251140),(871,30238717452295),(872,2039880),(873,436884902009765913),(874,238708374114467845),(875,3557081096),(881,40135731494937),(884,8389607516),(887,40135395950617),(892,109960826658825),(897,2416123921),(903,53331213451281),(905,66497856797758229383905413),(907,138548129792049),(910,11074117764),(914,68726725247012),(915,53331213451272),(917,869283249304879120),(918,224306882363473),(922,1098999269787467924),(924,47832917008403),(927,43985364631577),(928,106115690315806),(930,2361467001749404704798),(931,1646712),(932,623996741465658408674394505376),(940,53332488593440),(942,2361467001749538963486),(943,108312969494662),(944,40134322102292),(946,3221397509),(952,8389263408),(953,53332622778400),(960,563003286043729945),(961,436900845800595473),(968,2393557093162323787637995855880196),(969,8389451844),(972,563003284903239712),(976,436884899660742676),(981,562982942461566996),(983,7382630465),(995,463924093772177433),(999,531472589483352083),(1001,391843405828882440),(1004,56629010030645),(1005,1819489987612565536),(1006,563003286044024861),(1008,3557163016),(1009,53332622934089),(1010,40133852315668),(1013,8389165092),(1015,4612176960270029504558),(1020,8389451829),(1022,563013729055580196),(1024,391843405828792327),(1027,43984559145005),(1028,47830433693703),(1029,12027736546106405347376),(1032,531472590288748551),(1036,563013732344012859),(1038,7248404551),(1040,26575585329),(1043,436889300391632916),(1044,98530332314965985953374214),(1050,1819489987813892140),(1052,563009333223759925),(1065,8523220018653901873302),(1072,40135395950599),(1073,391853303446839316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1ca080c0030255 0x108c15140738a22 0x58c2e64123859a 0x614092835882c7) (w 0x2ac2c2804b002a 0xae40d1867501ca 0x131c1e583c9019a 0x141c04b809309e2)) (q (w 0x68c0ad404b8482 0xb6009802c819b 0x574092c1010bdd 0x3cc01a415b8c22) (w 0xf6c0fc83150ebe 0x10d40a781e90132 0x56c26e84d3035a 0x1fc37c81d4806b))) (q (q (w 0x85c1078007003a 0xa141fb805d036a 0x72418a819b01e6 0x53c0f480990316) (w 0x5540d685ef0356 0x7601a815b0202 0x742f781750ca9 0x4042f786930202)) (q (w 0x40434985ee803b 0x55418c805a806b 0xa040a6405b806a 0x19405e405d82a2) (w 0x1962032c3150626 0xf6c19a865d0f26 0x214107828d09ba 0x2f40a1814910a6)))) (q (q (q (w 0xdac031819300ca 0x6ac0d6846d016e 0x55421a81ed029e 0xc6402d8553006a) (w 0x172032c01d031e 0x1c08c845100d2 0x1941e0805f06d6 0x53c04c83f703da)) (q (w 0x154c01a8155086a 0xc6402d801d031e 0x195409281710bbe 0x760ad812502ea) (w 0x1e4201ac00f0c49 0x32c224844d0566 0x6ac09a405b82be 0x17e27a87fc80bb))) (q (q (w 0x7ba032c5070d5d 0x64400d407f83a2 0x2de0d680e28037 0x54a05ec50701bd) (w 0x5f401c40df82fa 0x38e0af81fe8073 0x1112079c1a101fd 0x58422540ff8832)) (q (w 0xecc1ad408f811e 0x17c01581e48203 0x68c37180c90fc2 0x57c01e402b80a2) (w 0xa6282802900b6 0x96c16b84cf1021 0xe24070806e80b7 0x6ac0d4406f88d2))))) (q (q (q (q (w 0x46616087aa81c3 0x21201bc03b006d 0x1a018c0890062 0x1a9a042c099006e) (w 0x2261138223040e 0x5600b80150ce9 0x124c0d380810b21 0x1eac15c80f2802f)) (q (w 0xae405d40998cea 0xf941c683e28177 0x242e284b0824b 0x50e2788696826b) (w 0x52632b847b0c59 0x11a20a6c1e7100d 0x4ee23185070276 0x21c031806d06d5))) (q (q (w 0x2c33a40318062 0x2e00a8727001a 0x692006c1670215 0x89c0e9401582d6) (w 0xd6a036c7450eba 0x1161d18045068a 0x61a043c14d0eb9 0x6dc07c8227060a)) (q (w 0x6a207cc2410a0e 0x1d2205cc0b90e26 0xe3c3d7414d8442 0x54602883a306b6) (w 0x5020a9c41f0eb1 0x5060448493103a 0xec432580c50381 0x12d409a415b8dc6)))) (q (q (q (w 0xd1c0ad84990102 0xec402886bd0222 0x4ec298881c8103 0x16743968143069e) (w 0x16042c380f30096 0xd7c1b1807907c6 0x3e4104812d0262 0x25c04980d90892)) (q (w 0x262025c2410a0a 0x26612080930156 0xb7a029c1a100a5 0x1b4c07d81770416) (w 0x366119856902ea 0x1642014c0e30051 0x38e13b827d048e 0x11e02387650fa5))) (q (q (w 0x25a07cc49d0771 0x68c02d40978482 0x446160814680b7 0x15b401e87990185) (w 0x1b5401ec15f01fe 0x1ba061c15f00a2 0x5bc16387dd0846 0x9e013815880df)) (q (w 0x1aea07fc4f100dd 0x1142b1412d839e 0xe4416480a10b0a 0xb34211817f0246) (w 0x9740ee825e808b 0x45e27281168277 0x5d4119833f104d 0xb2c0ce414780a2)))))) (q (q (q (q (q (w 0x56e1f9865a82b3 0x57615c82cb0b01 0xea0b0c379022d 0xfc03e807103ee) (w 0x35c069855c8077 0x1c605287e4807f 0x1c436581a10129 0x1c620e842506d2)) (q (w 0x1f612d808b04bd 0x17bc32c87c70c8d 0x196c0ad864f003e 0x18a2045c0ad0caa) (w 0x2940bf40958f8e 0xfe43a3808a815b 0x95c151408b8cb6 0x4c407340d38e4a))) (q (q (w 0x10fc18d40d784f6 0xf3401040e789fe 0x136418d825c8043 0xabc1738853047e) (w 0x1f8c20b803b065e 0x13c407b80210882 0x22c35e83410762 0x71207bc30f02aa)) (q (w 0x94c0528407071a 0x1443b087730d52 0x39c34640a58d7a 0x2940b586030116) (w 0xec432e800f0c9e 0x1f820adc08b0c5e 0x180c30886b30442 0x14b4152803d0aa2)))) (q (q (q (w 0x18bc0d9800b02b6 0x18ec04580510a32 0x45c1bc8036807b 0x37c1b5802500c6) (w 0xbac1e98457087e 0x1d0430885df0042 0x57c0b9864f0c06 0x294007815502d6)) (q (w 0x22c35e83410cba 0x177a012c2710cb2 0x1104233878301ee 0x1af41a083b10042) (w 0x84040864e8043 0x30c2a886030c22 0x9c4012852d015a 0x146432c863b007a))) (q (q (w 0x1f62010c1470116 0x22c27882410276 0x2140b08328804b 0x52c1b581290072) (w 0x943178741023a 0x1c39a803b00d2 0x6241e680e701e2 0xf4c10084ff087e)) (q (w 0x180c30885df05d6 0x5cc31d864f0cba 0x5540ba816b02be 0xd041d881fd014a) (w 0x1c9c19a86bd068e 0x195401087f900a2 0x3c2fd40218bde 0xe8c39f40258c02))))) (q (q (q (q (w 0x1c40d840378686 0x8c0d186968073 0x6e4022809901aa 0x1414120804b0016) (w 0x22c27883b10012 0x193c1f780208013 0xf608f865c8077 0xac42ae40458042)) (q (w 0x3c32e40638af2 0x5e41da86ee80d3 0xdc01c85811042 0x80c16e40398aee) (w 0x160441080390dde 0x42406380cb00c6 0x1d840ac88631012 0x13c405d845d00a2))) (q (q (w 0x8402287f90116 0xe8c1ad40218076 0xe608784270686 0x19e4031c4070121) (w 0xac08782b90e4a 0x68c24980c9034e 0x141402880370b92 0x114045809f014e)) (q (w 0x862f780210076 0x18e2015c0350c59 0x843234035845a 0xedc03d403b87e2) (w 0x1160268173046a 0x22c007803b0c9d 0x1c6007863c8077 0x16400380570061)))) (q (q (q (w 0x1972018c0610d0a 0x107c161403b8076 0x29c1b9826880af 0xcc43f5815d01a6) (w 0x17240d180890926 0x16a010c03b0042 0x141406680b506ee 0xee160808b09e2)) (q (w 0x2aa010c0210bdd 0x8407e80db00f2 0x90412e825b0026 0x58a009c08b09e2) (w 0x19cc0c681970892 0xfd401040598042 0x16c01a808a80b7 0x1861ff8020806b))) (q (q (w 0x124415b82af0679 0x1c421f83b10d32 0x117410f80250cba 0x1464015803500c2) (w 0x8201ac08b00b6 0x122a01ac035050e 0x3cc0a1867500fa 0x824224830500f2)) (q (w 0x8407e84f10cda 0x7ec32782410116 0x1c618c824100b6 0x21c39c80ab0421) (w 0x904049802101fa 0x22c1d881b90016 0xc640308645067a 0x124038805b0c9a))))))) (q (q (q (q (q (q (w 0x160c01580350c9a 0x2e02d808b0a32 0x2c015c00f0c9d 0x84143808b00b6) (w 0x18cc160833c8017 0xdd41ae403580b6 0xf9441c83711016 0x15c06b81cb039a)) (q (w 0x111c1af8065011e 0xb40d085870b3e 0xbf417c88350026 0xb0408c82d301fe) (w 0x25c01080fd0222 0x22c27882410126 0x8407e804a8027 0x1840048630805b))) (q (q (w 0xd4009802101fa 0x22c28c85830016 0xec312401380b6 0x2044055403580b6) (w 0x96426782450672 0x3f40d185930b6a 0x3fc01a80498042 0x4c31286210582)) (q (w 0x2c02d85190b06 0x4e01082870116 0x5041c5812d00c9 0x3ac33c803f0c7a) (w 0x14bc1ff805503b6 0x1fac082805f02ba 0xcf410884930112 0x13c404b80210346)))) (q (q (q (w 0x23201ac05b0116 0x57401180bd0ae6 0x6e419e8211002e 0xd4030863d0762) (w 0xc6402d802101fa 0xd604580970482 0x14a016c02d0115 0x3940eb83b70492)) (q (w 0x3f411381b9036e 0x22c12080930042 0x13c41668212807f 0x1ce410e404b8116) (w 0x8443f58105002e 0xb4004803f0346 0x24c18c802101fa 0x12004c0350482))) (q (q (w 0x3f42ae808b09e2 0x2414340058042 0x16c28c85830042 0x26009800b0116) (w 0x50426586610cf1 0x15423c83370a5e 0x1fac082805f0ce2 0x68c2e484930112)) (q (w 0x2431280210caa 0x14642c1800b034e 0xfec04584f100b6 0x16c32740098042) (w 0x4e2a8801a8017 0x5e04580690015 0x2c28280490075 0x6e00b82c10116))))) (q (q (q (q (w 0x1b5c08082250381 0x13c19b80c50fc2 0x9c42ea870f0766 0x9a2016c00b0012) (w 0x16ac0ed815d083e 0x172404487eb020a 0x8406084930346 0x22c278800b001e)) (q (w 0xb60168638806b 0xee38b817b0bb9 0x17243b882af0299 0xb414a80590076) (w 0x22c00580090a32 0xb601086550762 0x146431c82950025 0x26010808b0012))) (q (q (w 0x4d426584470219 0x2243fc805f08f2 0x13c428281a30926 0x4e1d8808b0016) (w 0x3c01a802d0012 0x22c00586550036 0x2400c80208013 0x195400480250026)) (q (w 0x841fd808b00b6 0x4e01a86548013 0x192c11388610009 0xec402581650932) (w 0x5fc09180a90142 0x4c00b82cd0846 0xfec004800b0caa 0x5dc3ed40058042)))) (q (q (q (w 0xf2c09280fb0b4a 0x42c15988010002 0x1bc3d0822b02a6 0x141c09884ed02ea) (w 0x20a2000c00501a2 0xf2c12487cf024a 0x26068859d0aba 0x3d436782b301dd)) (q (w 0x14068815f0892 0xd3421282648017 0x55c22680dd0fde 0x1ac407140138696) (w 0x1324123801304ce 0x92413b827d094e 0x13b40de84890166 0x28a009c0d10a0e))) (q (q (w 0xebc16c80c70022 0x1ad4022870306fe 0x33a008c00502e6 0x5406e82d90272) (w 0x62a00ac16b0f02 0x1409f4017800a 0x6e00281988033 0x53a010c0050351)) (q (w 0x140584025800a 0xd600280be805b 0x6b201dc0050355 0x140df403f800a) (w 0x12600281de808b 0x782025c0050241 0x140f1404f800a 0x156002806a80a7)))))) (q (q (q (q (q (w 0x1fa02bc00503e1 0x1405b4059800a 0x17e002812a80b7 0x51202ec00500b9) (w 0x140f94061800a 0x1ae002812e80cb 0x1ca037c005035d 0x1400e4071800a)) (q (w 0x1ce00280e0803b 0x82002c0050171 0x89c2c240218336 0xd40034079845e) (w 0x49c0184007805a 0x1b3c1598008805b 0x1c74039400981a2 0x9401d8137000a))) (q (q (w 0x13a41fb8052800b 0x1ac21a8195000a 0x5bc08980e8800b 0x1ba2018c41b0842) (w 0x133401140358a4a 0x13bc36082750066 0x18c01c40238926 0xe615d85268067)) (q (w 0x15c201ac41d0069 0x1d43c08115093a 0x3c083865d013a 0x3e0b5805501a2) (w 0x17ba029c47b00a9 0x18ea02fc00300be 0x17ba031c5ef00e2 0x4034407187fe)))) (q (q (q (w 0x18bc3a3807100aa 0x602f86470caa 0xfdc00083fb0bcd 0x36403440018002) (w 0x19543a3807180aa 0x191c1fb80010c8e 0x196c1fa802a8003 0xc4234402b8bde)) (q (w 0xac32e40318762 0x1c432d402b805e 0x14c32c402f8caa 0x2ba029c6550c5e) (w 0xc42ff407180aa 0xc623d865102ea 0x16401880950c4d 0xbc00f80710292))) (q (q (w 0xae02f80010056 0x1952017c0550ca9 0xae000802b038e 0x4015869b0ca9) (w 0x9a018c0670057 0x180c0dd81b702d2 0x1974317806503ae 0x3f415080510466)) (q (w 0x171416f40278632 0x6f40db881902a2 0x18bc0ec81d7033e 0x13cc24980510466) (w 0x9e0008031004e 0xabc010403180be 0x1d8419181d90136 0xfc01d823300a2))))) (q (q (q (q (w 0x40138031003a 0x41fc802a8003 0x16a407c84b08003 0x89c11a80790b8a) (w 0x4031401d8926 0x84034802e8043 0xbc01040278cb6 0x1bc02e802c8057)) (q (w 0x177c012806b0e56 0xa400886030c22 0xc32a863b001e 0x84017803b0002) (w 0x11c1d68102801f 0x4624987710716 0x20c03681db06a5 0x6ec0e781cb0fa6))) (q (q (w 0x44117822701c6 0x4c424980010046 0x2e277800b01a2 0xe2c25c849d04e5) (w 0x13400640118926 0x244108010801b 0x124c01c8157006a 0x2627780d1001a)) (q (w 0x742c8881d0ab1 0x124c000822f044e 0xee42cb85d68023 0xe2c25c8047093a) (w 0x3400480230022 0x3600780268013 0x3431f80150015 0xbc1ee8583004e)))) (q (q (q (w 0x2e32d862f0042 0x180a006c0010c75 0x8400a800d00c2 0xac00580270caa) (w 0x3f40c0802e8017 0x2e00583550042 0x4cc005400f807a 0x56102800a8023)) (q (w 0x7631d80050c05 0x415f80050235 0x4c00440238016 0x1174000862f01a2) (w 0x8401180390016 0x124c00a850509da 0xcc02b4009801e 0x344431802503b6))) (q (q (w 0x3f431082a10bee 0x5428284ed08ba 0x124c010800900a2 0x4e00780010016) (w 0xd4c048813d01d9 0x1dc431810b03b6 0x4c00285f501a2 0x2c22e8493021e)) (q (w 0x84004803700a2 0x54282800f09da 0x218c020810a800b 0x124c317805101a2) (w 0x3c00a8009000a 0x70c02140058042 0x5c308804b000e 0x740054009809e)))))))) (q (q (w 0xc004400b8002 0x3400c803f0076 0x14400a800b0306 0x196c01080050022) (w 0x18c02986d0800b 0x6002801f0002 0x12c00381c300b5 0x144c02280490036)) (w 0x3400280030002 0x507f2 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h42 h52 h56 h63 h64 h106 h108 h114 h127 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u50 := (R (R (R Z4147 u63 63) u114 114) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1131 21),(R u108 (R u106 Z2265 106) 108),Z3959⟩,⟨Z401,Z1373,(R (R Z2615 u52 52) u179 179),Z401⟩,⟨Z570,Z1561,(R u121 Z2979 121),Z570⟩,⟨Z807,(R u101 Z1941 101),Z3521,Z807⟩⟩,⟨⟨(R u65 Z69 65),Z1182,Z2344,Z4050⟩,⟨Z465,(R Z1445 u84 84),(R (R (R Z2802 u114 114) u117 117) u120 120),Z465⟩,⟨Z683,(R (R (R Z1631 u28 28) u64 64) u160 160),Z3100,Z683⟩,⟨(R u20 Z897 20),Z2016,Z3651,(R u20 Z897 20)⟩⟩,⟨⟨Z146,(R u57 Z1239 57),Z2382,Z4107⟩,⟨Z512,Z1513,(R u57 Z2921 57),Z512⟩,⟨Z754,Z1765,Z3207,Z754⟩,⟨(R Z962 u17 17),Z2052,Z3823,(R Z962 u17 17)⟩⟩,⟨⟨Z287,(R (R Z1314 u28 28) u154 154),Z2450,Z287⟩,⟨Z539,Z1537,(R u121 Z2939 121),Z539⟩,⟨Z785,(R u108 Z1855 108),Z3323,Z785⟩,⟨(R u85 Z1062 85),(R (R Z2192 u44 44) u171 171),Z3923,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1143 21),(R u37 Z2284 37),Z3966⟩,⟨Z405,Z1391,Z2642,Z405⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1580,(R u57 Z3013 57),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z813,(R u37 Z1960 37),Z3598,Z813⟩⟩,⟨⟨(R u1 Z92 1),Z1190,(R Z2354 u42 42),Z4058⟩,⟨Z476,(R u85 Z1475 85),(R (R Z2832 u53 53) u63 63),Z476⟩,⟨Z702,Z1651,(R u121 Z3137 121),Z702⟩,⟨(R u50 Z903 50),Z2022,Z3666,(R u50 Z903 50)⟩⟩,⟨⟨Z156,(R u57 Z1251 57),Z2389,Z4124⟩,⟨Z517,Z1517,(R u57 Z2925 57),Z517⟩,⟨Z765,Z1774,Z3302,Z765⟩,⟨Z982,(R u57 Z2076 57),Z3866,Z982⟩⟩,⟨⟨Z331,Z1337,(R (R (R Z2461 u44 44) u64 64) u176 176),Z331⟩,⟨Z544,Z1541,(R u121 Z2944 121),Z544⟩,⟨Z789,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3351,Z789⟩,⟨(R u21 Z1080 21),(R u108 Z2203 108),Z3930,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1157 85),(R u101 Z2320 101),(R (R Z3980 u63 63) u127 127)⟩,⟨(R Z429 u137 137),Z1423,Z2753,(R Z429 u137 137)⟩,⟨Z612,Z1587,(R u121 Z3028 121),Z612⟩,⟨Z817,(R u37 Z1972 37),Z3610,Z817⟩⟩,⟨⟨(R u65 Z115 65),(R u20 Z1199 20),Z2365,Z4067⟩,⟨(R u106 Z495 106),Z1501,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R u106 Z495 106)⟩,⟨Z720,Z1657,Z3178,Z720⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u56 Z2028 56),Z3690,(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩,⟨⟨(R u20 Z161 20),(R u121 Z1274 121),Z2412,Z4134⟩,⟨Z522,Z1521,(R (R u57 Z2929 57) u185 185),Z522⟩,⟨Z774,Z1810,(R (R Z3311 u120 120) u127 127),Z774⟩,⟨(R u20 Z1001 20),(R u121 (R u106 Z2100 106) 121),Z3901,(R u20 Z1001 20)⟩⟩,⟨⟨Z335,Z1341,(R u57 (R u50 Z2490 50) 57),Z335⟩,⟨Z551,Z1545,(R u57 Z2950 57),Z551⟩,⟨Z794,(R u37 Z1908 37),Z3424,Z794⟩,⟨(R u85 Z1106 85),(R u108 (R u106 Z2251 106) 108),Z3940,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u85 Z1169 85),Z2332,Z4040⟩,⟨Z455,Z1430,(R u56 Z2767 56),Z455⟩,⟨Z648,Z1606,Z3052,Z648⟩,⟨Z823,(R u101 Z1995 101),Z3635,Z823⟩⟩,⟨⟨(R u65 Z126 65),Z1216,Z2371,Z4077⟩,⟨Z502,Z1507,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z502⟩,⟨Z724,(R u50 Z1728 50),(R (R Z3182 u64 64) u190 190),Z724⟩,⟨(R u20 Z943 20),Z2033,Z3746,(R u20 Z943 20)⟩⟩,⟨⟨Z180,(R (R Z1309 u28 28) u154 154),(R Z2429 u127 127),(R (R Z4153 u63 63) u127 127)⟩,⟨Z531,Z1530,(R u121 Z2934 121),Z531⟩,⟨Z781,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3318,Z781⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),(R u108 (R u106 Z2156 106) 108),Z3908,(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z352 u69 69),(R (R Z1363 u28 28) u155 155),(R (R (R u50 Z2563 50) u52 52) u178 178),(R Z352 u69 69)⟩,⟨Z560,Z1554,(R u121 Z2973 121),Z560⟩,⟨Z801,(R u101 Z1934 101),Z3501,Z801⟩,⟨(R u85 Z1111 85),(R u108 (R u106 Z2261 106) 108),Z3949,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1140 21),(R u108 Z2266 108),(R (R Z3960 u63 63) u127 127)⟩,⟨Z402,Z1388,(R (R Z2616 u52 52) u179 179),Z402⟩,⟨Z576,Z1565,(R u121 (R u106 Z2982 106) 121),Z576⟩,⟨Z808,Z1957,Z3522,Z808⟩⟩,⟨⟨(R u65 Z71 65),(R u20 Z1187 20),Z2345,Z4053⟩,⟨Z470,(R Z1446 u84 84),Z2806,Z470⟩,⟨Z684,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3105,Z684⟩,⟨(R u50 (R u20 Z898 20) 50),(R u56 Z2017 56),Z3661,(R u50 (R u20 Z898 20) 50)⟩⟩,⟨⟨(R u20 Z149 20),(R u57 Z1242 57),Z2383,Z4111⟩,⟨Z513,Z1514,(R u57 Z2922 57),Z513⟩,⟨Z757,Z1770,Z3208,Z757⟩,⟨Z979,Z2055,Z3824,Z979⟩⟩,⟨⟨Z288,Z1325,(R (R (R Z2456 u44 44) u64 64) u176 176),Z288⟩,⟨Z541,Z1538,(R u121 Z2940 121),Z541⟩,⟨Z786,(R u108 Z1858 108),Z3325,Z786⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2193 u44 44) u171 171),Z3924,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1144 21),(R Z2299 u173 173),Z3969⟩,⟨Z406,Z1392,Z2644,Z406⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1582,(R u57 Z3014 57),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z814,(R u37 Z1961 37),Z3602,Z814⟩⟩,⟨⟨(R u1 Z102 1),(R u56 Z1191 56),Z2359,Z4062⟩,⟨(R Z481 u42 42),(R u85 Z1481 85),Z2851,(R Z481 u42 42)⟩,⟨Z706,Z1653,(R u121 Z3138 121),Z706⟩,⟨Z926,(R u56 Z2023 56),Z3668,Z926⟩⟩,⟨⟨(R u20 Z157 20),(R u121 Z1265 121),Z2391,Z4130⟩,⟨Z519,Z1518,(R u57 Z2926 57),Z519⟩,⟨Z771,Z1782,Z3303,Z771⟩,⟨(R u20 Z990 20),(R u57 Z2080 57),Z3868,(R u20 Z990 20)⟩⟩,⟨⟨Z332,Z1338,(R u108 Z2467 108),Z332⟩,⟨Z546,Z1542,(R u121 Z2945 121),Z546⟩,⟨Z790,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3412,Z790⟩,⟨(R u21 Z1081 21),(R u108 Z2206 108),Z3933,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1159 85),(R u101 Z2322 101),Z4034⟩,⟨(R u65 Z434 65),Z1424,(R u56 (R u50 Z2764 50) 56),(R u65 Z434 65)⟩,⟨Z618,Z1591,(R u121 Z3029 121),Z618⟩,⟨Z818,(R u101 Z1986 101),Z3613,Z818⟩⟩,⟨⟨(R u65 Z117 65),(R u56 (R u20 Z1200 20) 56),(R u106 Z2367 106),Z4069⟩,⟨Z497,Z1503,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z497⟩,⟨Z721,Z1658,(R (R Z3179 u64 64) u190 190),Z721⟩,⟨(R (R (R Z933 u81 81) u84 84) u114 114),Z2029,Z3691,(R (R (R Z933 u81 81) u84 84) u114 114)⟩⟩,⟨⟨Z163,(R u121 Z1277 121),Z2417,Z4139⟩,⟨Z524,Z1524,(R u121 Z2930 121),Z524⟩,⟨Z775,(R Z1813 u97 97),(R (R Z3312 u120 120) u127 127),Z775⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u121 Z2102 121),Z3902,(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z343,Z1353,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z343⟩,⟨Z555,Z1546,(R u57 (R u50 Z2951 50) 57),Z555⟩,⟨Z795,(R u37 Z1910 37),Z3425,Z795⟩,⟨(R u85 Z1107 85),(R u108 (R u106 Z2252 106) 108),Z3944,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1170 85),Z2333,Z4041⟩,⟨Z459,Z1432,(R u56 Z2768 56),Z459⟩,⟨(R Z669 u69 69),Z1609,(R u108 Z3095 108),(R Z669 u69 69)⟩,⟨Z883,(R u101 Z1997 101),Z3641,Z883⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R u106 Z2372 106),(R (R Z4078 u63 63) u127 127)⟩,⟨(R u106 Z503 106),Z1510,(R u57 Z2915 57),(R u106 Z503 106)⟩,⟨Z731,(R (R Z1734 u33 33) u42 42),(R (R Z3184 u64 64) u190 190),Z731⟩,⟨(R u20 Z944 20),Z2044,Z3752,(R u20 Z944 20)⟩⟩,⟨⟨Z185,(R (R Z1310 u28 28) u154 154),(R Z2432 u127 127),(R (R Z4166 u63 63) u127 127)⟩,⟨Z532,Z1532,(R u121 Z2935 121),Z532⟩,⟨Z782,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3319,Z782⟩,⟨(R u21 Z1050 21),(R u106 Z2168 106),Z3909,(R u21 Z1050 21)⟩⟩,⟨⟨(R Z379 u136 136),(R (R Z1364 u28 28) u155 155),(R (R (R u50 Z2565 50) u52 52) u178 178),(R Z379 u136 136)⟩,⟨Z564,Z1556,(R u121 (R u106 Z2975 106) 121),Z564⟩,⟨Z804,(R u101 Z1937 101),Z3506,Z804⟩,⟨(R u85 Z1112 85),(R u108 (R u106 Z2262 106) 108),Z3951,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1141 21),(R u108 Z2274 108),Z3964⟩,⟨Z403,Z1389,(R (R Z2618 u52 52) u179 179),Z403⟩,⟨(R (R Z587 u44 44) u140 140),Z1570,(R u57 Z3002 57),(R (R Z587 u44 44) u140 140)⟩,⟨Z809,Z1958,Z3524,Z809⟩⟩,⟨⟨(R u1 Z90 1),(R u20 Z1188 20),Z2349,Z4055⟩,⟨Z471,(R u21 Z1449 21),(R u56 Z2812 56),Z471⟩,⟨Z686,Z1635,(R u57 Z3111 57),Z686⟩,⟨(R u50 (R u20 Z899 20) 50),(R u56 Z2019 56),Z3663,(R u50 (R u20 Z899 20) 50)⟩⟩,⟨⟨(R u20 Z151 20),(R u57 Z1245 57),Z2386,Z4112⟩,⟨Z515,Z1515,(R u57 Z2923 57),Z515⟩,⟨Z761,Z1772,Z3209,Z761⟩,⟨Z980,(R Z2060 u120 120),Z3825,Z980⟩⟩,⟨⟨Z293,Z1335,(R (R (R Z2458 u44 44) u64 64) u176 176),Z293⟩,⟨Z542,Z1539,(R u121 Z2941 121),Z542⟩,⟨Z787,(R u108 Z1859 108),Z3327,Z787⟩,⟨(R u21 Z1077 21),(R (R Z2194 u44 44) u171 171),Z3925,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1154 u151 151),(R u101 Z2311 101),Z3972⟩,⟨(R u1 Z408 1),Z1393,Z2646,(R u1 Z408 1)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1584,(R u57 Z3015 57),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z815,(R u37 Z1969 37),Z3604,Z815⟩⟩,⟨⟨(R u1 Z103 1),(R u20 Z1193 20),(R u106 Z2361 106),Z4063⟩,⟨(R Z484 u42 42),(R u85 Z1493 85),(R (R (R Z2856 u117 117) u120 120) u127 127),(R Z484 u42 42)⟩,⟨Z718,Z1655,Z3158,Z718⟩,⟨(R (R Z930 u81 81) u84 84),(R u56 Z2025 56),Z3670,(R (R Z930 u81 81) u84 84)⟩⟩,⟨⟨(R u20 Z158 20),(R u121 Z1268 121),Z2395,Z4131⟩,⟨Z520,Z1519,(R u57 Z2927 57),Z520⟩,⟨Z772,Z1785,Z3306,Z772⟩,⟨(R u20 Z992 20),(R u121 (R u106 Z2093 106) 121),Z3896,(R u20 Z992 20)⟩⟩,⟨⟨Z333,Z1339,Z2485,Z333⟩,⟨Z547,Z1543,(R u57 Z2947 57),Z547⟩,⟨Z792,(R u37 Z1906 37),Z3415,Z792⟩,⟨(R u21 Z1085 21),Z2222,Z3938,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1166 85),Z2325,Z4035⟩,⟨(R u65 Z443 65),Z1426,(R u56 (R u50 Z2765 50) 56),(R u65 Z443 65)⟩,⟨Z645,Z1596,(R u121 Z3040 121),Z645⟩,⟨Z819,(R u101 Z1987 101),Z3632,Z819⟩⟩,⟨⟨(R u65 Z118 65),(R u56 (R u20 Z1201 20) 56),(R u106 Z2368 106),Z4070⟩,⟨(R u106 Z498 106),Z1504,(R (R u56 (R Z2882 u52 52) 56) u184 184),(R u106 Z498 106)⟩,⟨Z722,Z1712,(R (R Z3180 u64 64) u190 190),Z722⟩,⟨Z936,(R u56 Z2030 56),Z3694,Z936⟩⟩,⟨⟨Z172,Z1288,Z2421,(R (R Z4140 u63 63) u127 127)⟩,⟨Z528,Z1527,(R u121 Z2931 121),Z528⟩,⟨Z777,Z1818,(R (R Z3315 u120 120) u127 127),Z777⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u108 (R u106 Z2147 106) 108),Z3903,(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z344,Z1358,(R u50 Z2560 50),Z344⟩,⟨Z556,Z1548,(R u57 Z2953 57),Z556⟩,⟨Z796,(R u37 Z1911 37),Z3430,Z796⟩,⟨(R u85 Z1108 85),(R u108 (R u106 Z2253 106) 108),Z3945,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1171 85),Z2339,Z4047⟩,⟨Z460,Z1433,(R u50 Z2770 50),Z460⟩,⟨(R Z670 u69 69),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u108 Z3097 108),(R Z670 u69 69)⟩,⟨(R u20 Z894 20),(R u101 Z1999 101),Z3645,(R u20 Z894 20)⟩⟩,⟨⟨Z139,(R (R Z1230 u84 84) u120 120),(R u106 Z2373 106),Z4104⟩,⟨(R u106 Z504 106),Z1511,(R u57 Z2917 57),(R u106 Z504 106)⟩,⟨Z734,(R u106 Z1753 106),Z3205,Z734⟩,⟨(R u20 Z945 20),Z2046,Z3756,(R u20 Z945 20)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z1311 u28 28) u154 154),Z2435,(R (R Z4167 u63 63) u127 127)⟩,⟨Z533,Z1533,(R u121 Z2937 121),Z533⟩,⟨Z783,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3321,Z783⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,Z3916,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z382,(R (R Z1365 u28 28) u155 155),(R (R (R u50 Z2567 50) u52 52) u178 178),Z382⟩,⟨Z565,Z1558,(R u121 Z2976 121),Z565⟩,⟨Z805,(R u101 Z1938 101),Z3517,Z805⟩,⟨Z1129,(R u108 (R u106 Z2263 106) 108),Z3952,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1142 21),(R u37 Z2278 37),Z3965⟩,⟨Z404,Z1390,Z2641,Z404⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1577 u63 63),(R u57 Z3003 57),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z811,(R u37 Z1959 37),Z3525,Z811⟩⟩,⟨⟨(R u1 Z91 1),(R u56 (R u20 Z1189 20) 56),(R Z2351 u42 42),Z4056⟩,⟨Z473,(R u21 Z1456 21),(R u56 Z2813 56),Z473⟩,⟨Z687,Z1637,(R u57 Z3112 57),Z687⟩,⟨(R u50 Z901 50),Z2020,Z3665,(R u50 Z901 50)⟩⟩,⟨⟨(R u20 Z155 20),(R u57 Z1248 57),Z2387,(R (R Z4113 u63 63) u127 127)⟩,⟨Z516,Z1516,(R u57 Z2924 57),Z516⟩,⟨Z763,Z1773,Z3210,Z763⟩,⟨Z981,Z2064,Z3854,Z981⟩⟩,⟨⟨(R Z296 u69 69),Z1336,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z296 u69 69)⟩,⟨Z543,Z1540,(R u121 Z2943 121),Z543⟩,⟨Z788,(R u37 Z1875 37),Z3328,Z788⟩,⟨(R u21 Z1078 21),(R (R Z2195 u44 44) u171 171),Z3928,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1156 85),(R u101 Z2317 101),Z3979⟩,⟨(R u1 Z415 1),Z1421,(R (R (R Z2699 u84 84) u114 114) u120 120),(R u1 Z415 1)⟩,⟨(R u108 Z600 108),Z1585,(R u121 Z3027 121),(R u108 Z600 108)⟩,⟨Z816,(R u37 Z1970 37),Z3608,Z816⟩⟩,⟨⟨(R u1 Z104 1),(R u56 (R u20 Z1195 20) 56),(R u106 Z2362 106),(R (R Z4064 u63 63) u127 127)⟩,⟨(R u106 Z492 106),Z1500,(R u56 Z2875 56),(R u106 Z492 106)⟩,⟨Z719,Z1656,Z3168,Z719⟩,⟨(R (R (R Z931 u81 81) u84 84) u114 114),Z2026,Z3689,(R (R (R Z931 u81 81) u84 84) u114 114)⟩⟩,⟨⟨(R u20 Z160 20),(R u121 Z1271 121),(R Z2406 u63 63),(R (R Z4132 u63 63) u127 127)⟩,⟨Z521,Z1520,(R u57 Z2928 57),Z521⟩,⟨Z773,(R Z1788 u33 33),Z3309,Z773⟩,⟨(R u20 Z995 20),(R u121 (R u106 Z2096 106) 121),Z3897,(R u20 Z995 20)⟩⟩,⟨⟨Z334,Z1340,Z2488,Z334⟩,⟨Z550,Z1544,(R u57 (R u50 Z2948 50) 57),Z550⟩,⟨Z793,(R u37 Z1907 37),Z3417,Z793⟩,⟨(R u85 Z1103 85),(R u108 (R u106 Z2250 106) 108),(R (R Z3939 u63 63) u127 127),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1167 85),Z2329,Z4038⟩,⟨(R u65 Z449 65),Z1427,(R u56 (R u50 Z2766 50) 56),(R u65 Z449 65)⟩,⟨Z647,(R Z1603 u127 127),(R u121 Z3041 121),Z647⟩,⟨Z820,(R u101 Z1988 101),Z3633,Z820⟩⟩,⟨⟨(R u65 Z125 65),(R u56 Z1202 56),Z2370,Z4076⟩,⟨(R u106 Z501 106),Z1506,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u106 Z501 106)⟩,⟨Z723,(R u50 Z1724 50),(R (R Z3181 u64 64) u190 190),Z723⟩,⟨(R u20 Z941 20),(R u56 Z2031 56),Z3742,(R u20 Z941 20)⟩⟩,⟨⟨Z174,Z1305,Z2426,Z4152⟩,⟨Z529,Z1529,(R u121 Z2932 121),Z529⟩,⟨Z778,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3317,Z778⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u108 (R u106 Z2155 106) 108),Z3906,(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z346,(R (R Z1362 u28 28) u155 155),(R (R (R u50 Z2562 50) u52 52) u178 178),Z346⟩,⟨Z557,Z1553,(R u57 (R u50 Z2955 50) 57),Z557⟩,⟨Z797,(R u37 Z1913 37),Z3471,Z797⟩,⟨(R u85 Z1109 85),(R u108 (R u106 Z2260 106) 108),Z3946,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1180,Z2343,(R (R Z4049 u63 63) u127 127)⟩,⟨Z462,(R Z1444 u84 84),(R u50 Z2771 50),Z462⟩,⟨Z674,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u108 Z3098 108),Z674⟩,⟨(R u50 (R u20 Z896 20) 50),Z2011,Z3649,(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨Z141,Z1235,(R u106 Z2374 106),Z4105⟩,⟨(R u106 Z505 106),Z1512,(R u57 Z2918 57),(R u106 Z505 106)⟩,⟨Z752,(R (R Z1761 u97 97) u114 114),Z3206,Z752⟩,⟨(R u20 Z946 20),Z2050,Z3820,(R u20 Z946 20)⟩⟩,⟨⟨Z284,(R (R Z1312 u28 28) u154 154),Z2439,Z284⟩,⟨Z534,Z1536,(R u121 Z2938 121),Z534⟩,⟨Z784,(R u108 Z1846 108),Z3322,Z784⟩,⟨(R u85 Z1060 85),(R (R Z2191 u44 44) u171 171),(R (R Z3917 u63 63) u127 127),(R u85 Z1060 85)⟩⟩,⟨⟨Z400,(R (R Z1366 u28 28) u155 155),Z2594,Z400⟩,⟨Z567,Z1559,(R u121 (R u106 Z2978 106) 121),Z567⟩,⟨Z806,(R u101 Z1939 101),Z3519,Z806⟩,⟨(R u21 Z1130 21),(R u108 (R u106 Z2264 106) 108),Z3954,(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
