import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1969571 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342685) (lf 286725) (lf 286725)) (lf 53330676293661) (lf 139100906021021) (lf 6510338129)) (node (node (lf 92919001325701) (lf 92369446043676) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 55530236715013) (lf 132506789404873)) (node (node (lf 29139004465157) (lf 125356405981236) (lf 29139004465157) (lf 29139004465157)) (lf 3288719399) (lf 1794255) (lf 132507191877809)) (node (node (lf 7969822190145161576584) (lf 131956428636256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9002857885867424759956) (lf 8855446076609906966672) (lf 1729450434148171840))) (node (node (node (lf 4630814725) (lf 3260783) (lf 4630814725) (lf 4630814725)) (lf 106113677893785) (lf 35738356211759) (lf 1876069)) (node (node (lf 95118293049477) (lf 98966650126366) (lf 95118293049477) (lf 95118293049477)) (lf 26940786647049) (lf 56630151028807) (lf 1925347)) (node (node (lf 30238247673875) (lf 138550679928886) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715618958) (lf 13758931085) (lf 2056419)) (node (lf 1286173) (lf 7010591510958326464662) (lf 123709622509769) (lf 3244303))) (node (node (node (lf 2617434119) (lf 105562780467216) (lf 2617434119) (lf 2617434119)) (lf 29139809902597) (lf 12819325111) (lf 495453140528185382)) (node (node (lf 927837190414786694) (lf 12885426211) (lf 927837190414786694) (lf 927837190414786694)) (lf 8560118009301034107016) (lf 7896134315035445444742) (lf 130307497500845)) (node (node (lf 118207768879239) (lf 15302418532) (lf 118207768879239) (lf 118207768879239)) (lf 132503030833321) (lf 16040730831) (lf 2056411)) (node (lf 52231030431767) (lf 864792845495992472) (lf 53332555817045) (lf 3244331))) (node (node (node (lf 22541666164743) (lf 98966247473176) (lf 22541666164743) (lf 22541666164743)) (lf 125905692565637) (lf 106115557105825) (lf 7584161895)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 7315267629) (lf 8560262142083443769540) (lf 16040911023)) (node (node (lf 17593863946260) (lf 15435874388) (lf 17593863946260) (lf 17593863946260)) (lf 12550824083) (lf 101553901350691461298487312) (lf 16846282943)) (node (lf 1318945) (lf 1548349) (lf 139103322218701) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (lf 53330676293649) (lf 106115557073053) (lf 436900847076114464)) (node (node (lf 110511187435657) (lf 13087506460) (lf 110511187435657) (lf 110511187435657)) (lf 100617059360903) (lf 11953868503918762827780) (lf 132506789388457)) (node (node (lf 83418980840616371454885892) (lf 138550545711156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243495) (lf 1679437) (lf 1085498367919587504)) (node (node (lf 87421711769747) (lf 15772450916) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 745559) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 123708011454621) (lf 11732417495893935570990) (lf 57181383196708)) (node (node (lf 774704907479523460) (lf 109961766567966) (lf 774704907479523460) (lf 774704907479523460)) (lf 468400752277356552) (lf 56630687883271) (lf 62129722662989)) (node (node (lf 30238247673863) (lf 117660629778496) (lf 30238247673863) (lf 30238247673863)) (lf 35737416572945) (lf 8707854109071898083468) (lf 16980549861)) (node (lf 103914654638235) (lf 9076653869361651826838) (lf 123159866687640) (lf 3277077))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (lf 55528894275589) (lf 12819292319) (lf 128108608413863)) (node (node (lf 2951623176328392572936) (lf 14362001443) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 483375) (lf 1646665) (lf 9298240007368015970476)) (node (node (lf 118209782145171) (lf 16913031292) (lf 118209782145171) (lf 118209782145171)) (lf 106114751733905) (lf 16040714383) (lf 8389501021)) (node (lf 88521357615255) (lf 1531963) (lf 53332555767885) (lf 3178801))) (node (node (node (lf 22541666230281) (lf 109961363914776) (lf 22541666230281) (lf 22541666230281)) (lf 1026919682362613892) (lf 869299194305118368) (lf 7584161893)) (node (node (lf 1220629) (lf 125355600674856) (lf 1220629) (lf 1220629)) (lf 11879686309) (lf 8560262142083443769480) (lf 1974385)) (node (node (lf 88520954929301) (lf 16912449620) (lf 88520954929301) (lf 88520954929301)) (lf 4026966052) (lf 123709085573265) (lf 16779231422)) (node (lf 53328528793629) (lf 35738221977629) (lf 1135030266232520908) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (lf 106113677910173) (lf 139100905971885) (lf 123709622460577)) (node (node (lf 42333143965709) (lf 123155772080156) (lf 42333143965709) (lf 42333143965709)) (lf 819750800968704134) (lf 112713432342661) (lf 1080992019110461608)) (node (node (lf 99516071190661) (lf 12214501430) (lf 99516071190661) (lf 99516071190661)) (lf 12819243183) (lf 7315497029) (lf 1085497268139327664)) (node (node (lf 120409073885339) (lf 131956831289446) (lf 120409073885339) (lf 120409073885339)) (lf 3691298838) (lf 1761367) (lf 3293443))) (node (node (node (lf 11074183301) (lf 3211649) (lf 11074183301) (lf 11074183301)) (lf 123708011454609) (lf 12953575611) (lf 8707908163813707907236)) (node (node (lf 9961593105863934074886) (lf 125354929586206) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 128105521160357) (lf 127007486189767) (lf 139104396091621)) (node (node (lf 47832447049751) (lf 12885778496) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 5436465167) (lf 2023639)) (node (lf 8117288054694580748428) (lf 101717107974297) (lf 6376104027) (lf 3277079))) (node (node (node (lf 11208351879) (lf 9664552976) (lf 11208351879) (lf 11208351879)) (lf 99517413531813) (lf 35738356260913) (lf 9076843046387410583718)) (node (node (lf 7674638256168252850316) (lf 876579) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433773) (lf 468418346611163144) (lf 13503521126143666798638)) (node (node (lf 118209782145159) (lf 125357748158536) (lf 118209782145159) (lf 118209782145159)) (lf 7084346957107568115856) (lf 62127843434569) (lf 139105067180221)) (node (lf 105014032031895) (lf 12685107355) (lf 68725987057693) (lf 3326257))) (node (node (node (lf 79791760533807327459983364) (lf 125354526933016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30239321546759) (lf 1614019) (lf 57731139051561)) (node (node (lf 29139004465171) (lf 138549740404776) (lf 29139004465171) (lf 29139004465171)) (lf 12684992677) (lf 745551) (lf 7584194641)) (node (node (lf 119309428007063) (lf 14362173526) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447589) (lf 123709085556881) (lf 1024113)) (node (lf 35736342749201) (lf 68723570810909) (lf 1135030266232406172) (lf 3244363)))) (node (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (lf 106113677910161) (lf 9298023808194401632412) (lf 123709555343520)) (node (node (lf 95117487743109) (lf 131951865233436) (lf 95117487743109) (lf 95117487743109)) (lf 1384489) (lf 918844288368394372) (lf 893035)) (node (node (lf 810731505810817156) (lf 126456051843126) (lf 810731505810817156) (lf 810731505810817156)) (lf 11745419407) (lf 14832771277) (lf 2007219)) (node (node (lf 981871590655615122) (lf 16912449643) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107859607) (lf 118761685827734) (lf 3195149))) (node (node (node (lf 1105927) (lf 9663963152) (lf 1105927) (lf 1105927)) (lf 319523) (lf 106115691307167) (lf 1892455)) (node (node (lf 96217938927759) (lf 138549069316126) (lf 96217938927759) (lf 96217938927759)) (lf 8560118009301034123428) (lf 127008023109831) (lf 139104396091565)) (node (node (lf 118207768879251) (lf 13423370312) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607919) (lf 7449862223) (lf 16577650871)) (node (lf 8117414157133615890572) (lf 106115288703145) (lf 14832853147) (lf 3227941))) (node (node (node (lf 13356032135) (lf 85772107743256) (lf 13356032135) (lf 13356032135)) (lf 125906229469349) (lf 106115691421857) (lf 62129454243941)) (node (node (lf 1543675923) (lf 98967321215016) (lf 1543675923) (lf 1543675923)) (lf 128655344124076) (lf 128107132035271) (lf 16175194319)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 44535388905489) (lf 1139548161054703804)) (node (lf 720663361889681550) (lf 16845889723) (lf 105181121517887267174711324) (lf 3277119))) (node (node (node (lf 110512261111943) (lf 131951596797976) (lf 110512261111943) (lf 110512261111943)) (lf 56628540137479) (lf 46734412161093) (lf 7047028777)) (node (node (lf 46731190542357) (lf 109963242962996) (lf 46731190542357) (lf 46731190542357)) (lf 15906349229) (lf 1679555) (lf 132507192107217)) (node (node (lf 119309428007049) (lf 125359358771296) (lf 119309428007049) (lf 119309428007049)) (lf 103915996881045) (lf 132505178546321) (lf 8389402689)) (node (lf 35736342732825) (lf 106115557187741) (lf 12913148743045081579550) (lf 3178833))))) (node (node (node (node (node (lf 286727) (lf 3162463) (lf 286727) (lf 286727)) (lf 35736342700049) (lf 106115557138605) (lf 6510338081)) (node (node (lf 110511187370117) (lf 98966515908636) (lf 110511187370117) (lf 110511187370117)) (lf 100616656707719) (lf 55531042086981) (lf 132506789404841)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 1925327) (lf 132507057856721)) (node (node (lf 7969822190145161560200) (lf 138553498501216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9002839869819446395028) (lf 712789) (lf 3162371))) (node (node (node (lf 2508919334607006007301) (lf 3285391) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 123705863938201) (lf 35738356211743) (lf 59930162274341)) (node (node (lf 112710479093893) (lf 100066161770526) (lf 112710479093893) (lf 112710479093893)) (lf 468400752277372964) (lf 56630687899719) (lf 2056427)) (node (node (lf 17044108140551) (lf 13087801408) (lf 17044108140551) (lf 17044108140551)) (lf 1450033) (lf 15906611405) (lf 2056371)) (node (lf 33537050976269) (lf 9076653869361651925158) (lf 123709622509721) (lf 3260687))) (node (node (node (lf 4764917767) (lf 13087408144) (lf 4764917767) (lf 4764917767)) (lf 55528894308389) (lf 12819325087) (lf 60480052314150)) (node (node (lf 927837191354318991) (lf 1597475) (lf 927837191354318991) (lf 927837191354318991)) (lf 385069) (lf 8486430125394151096454) (lf 139104127393965)) (node (node (lf 118209782161559) (lf 15436636262) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766673) (lf 14027448463) (lf 2056379)) (node (lf 2287540397372235497486) (lf 833265998702641304) (lf 53332555816989) (lf 3260715))) (node (node (node (lf 40133852209159) (lf 100065759117336) (lf 40133852209159) (lf 40133852209159)) (lf 125906229436549) (lf 106115288670369) (lf 7047274569)) (node (node (lf 10403111059) (lf 11274977320) (lf 10403111059) (lf 10403111059)) (lf 4094009381) (lf 7969930299079227113608) (lf 131407143362735)) (node (node (lf 13745371906056) (lf 876628) (lf 13745371906056) (lf 13745371906056)) (lf 837769598330101906) (lf 123709085573321) (lf 16577847487)) (node (lf 18144022470681) (lf 33539064504349) (lf 123709890863261) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (lf 87046201075363972919820304) (lf 139101174472877) (lf 123709890961617)) (node (node (lf 110512261243017) (lf 109961632350236) (lf 110512261243017) (lf 110512261243017)) (lf 127005875364007) (lf 11953940561512800755716) (lf 128108474212521)) (node (node (lf 99516071190675) (lf 105565330604086) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 5436448837) (lf 8892402629997261095088)) (node (node (lf 102815008792731) (lf 131956697071716) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 712723) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 106113677861009) (lf 11732417495893935505438) (lf 486445941139210276)) (node (node (lf 918820095555379332) (lf 10603888670) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104447402149) (lf 12027664488512367419398) (lf 68726792429645)) (node (node (lf 47832447000599) (lf 123158187999296) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446953) (lf 1695823) (lf 16980549813)) (node (lf 103914386186389) (lf 9076653868811560468630) (lf 119311374549144) (lf 3162391))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 88253503491431971867082756) (lf 12819226783) (lf 131407143297191)) (node (node (lf 6493974569610265067656) (lf 15033172003) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 876591) (lf 40136939708425) (lf 9298226494919463764140)) (node (node (lf 100615985488007) (lf 13422461000) (lf 100615985488007) (lf 100615985488007)) (lf 132504104607913) (lf 1071971074416623758) (lf 8389369917)) (node (lf 88521357615247) (lf 4228358203) (lf 68725987057749) (lf 3211569))) (node (node (node (lf 40133852274697) (lf 10201235480) (lf 40133852274697) (lf 40133852274697)) (lf 1368103) (lf 869299194305052832) (lf 62129454227529)) (node (node (lf 15944596496403) (lf 126455112319016) (lf 15944596496403) (lf 15944596496403)) (lf 12685025453) (lf 8560262142083443753096) (lf 7584211053)) (node (node (lf 88520954929289) (lf 123159664394326) (lf 88520954929289) (lf 88520954929289)) (lf 4026966036) (lf 123709085556937) (lf 16779165886)) (node (lf 18144022437905) (lf 68723839311925) (lf 1008927827197264028) (lf 3342663)))) (node (node (node (node (lf 106662426886276) (lf 3244397) (lf 106662426886276) (lf 106662426886276)) (lf 123705863954589) (lf 139100905971869) (lf 123709823844560)) (node (node (lf 9887797121271134814221) (lf 125354795368476) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1035927981531660455) (lf 125907571875973) (lf 1049465172316979368)) (node (node (lf 99516339626117) (lf 117659958689846) (lf 99516339626117) (lf 99516339626117)) (lf 11879702671) (lf 7315628109) (lf 2023669)) (node (node (lf 120407194820755) (lf 138553901154406) (lf 120407194820755) (lf 120407194820755)) (lf 34088551759894) (lf 51682885550102) (lf 3326211))) (node (node (node (lf 13221666949) (lf 83572547584016) (lf 13221666949) (lf 13221666949)) (lf 7084274890716363292816) (lf 106115691372719) (lf 9003056068993060733092)) (node (node (lf 9961593105864873598982) (lf 126454441230366) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 128105521225897) (lf 127008023060679) (lf 132507057823949)) (node (node (lf 84023517438318590189256710) (lf 15772155968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318524493969) (lf 6375989319) (lf 2023607)) (node (lf 8117414157133615939732) (lf 106115288719529) (lf 6241869851) (lf 3244315))) (node (node (node (lf 13355835527) (lf 15771762704) (lf 13355835527) (lf 13355835527)) (lf 95119098552453) (lf 4362575905) (lf 9076870068535266164902)) (node (node (lf 7674638256168252850312) (lf 1925155) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532077) (lf 468418346611146760) (lf 16175194343)) (node (node (lf 6715326495144419672198) (lf 126457259802696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8855301943827497320616) (lf 44535523123217) (lf 139104664527069)) (node (lf 105014032031887) (lf 16845873339) (lf 68725718556749) (lf 3277117))) (node (node (node (lf 92918464454791) (lf 126454038577176) (lf 92918464454791) (lf 92918464454791)) (lf 56628540153895) (lf 1630403) (lf 7584161865)) (node (node (lf 46732801122323) (lf 100067638165556) (lf 46732801122323) (lf 46732801122323)) (lf 11611185293) (lf 876635) (lf 7584194609)) (node (node (lf 101715631349909) (lf 15772336214) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447573) (lf 132505178579089) (lf 1024097)) (node (lf 53328528793617) (lf 95509714830349899919622172) (lf 53332690034719) (lf 3260747)))) (node (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (lf 123705863954577) (lf 9298010295745849426076) (lf 1013430876934635680)) (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663461) (lf 1026930679425286276) (lf 909419)) (node (node (lf 810733705035423876) (lf 12214689846) (lf 810733705035423876) (lf 810733705035423876)) (lf 16040452263) (lf 15906513101) (lf 2056439)) (node (node (lf 981886983952629915) (lf 16913358972) (lf 981886983952629915) (lf 981886983952629915)) (lf 135802102669479) (lf 135254427492502) (lf 3244301))) (node (node (node (lf 1543577607) (lf 92368640737296) (lf 1543577607) (lf 1543577607)) (lf 1351717) (lf 12953575599) (lf 60480119693382)) (node (node (lf 113810124972175) (lf 11274616867) (lf 113810124972175) (lf 113810124972175)) (lf 8560081976655523119240) (lf 118211393151111) (lf 132507057627309)) (node (node (lf 100615985504407) (lf 1597524) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849681) (lf 6375989263) (lf 2072827)) (node (lf 1302559) (lf 106115288703129) (lf 16846119067) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 86871619387416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905424130181) (lf 106115691389089) (lf 7047274597)) (node (node (lf 1812111379) (lf 100066832859176) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 114912455614601) (lf 16175194287)) (node (node (lf 18143619768341) (lf 14362001492) (lf 18143619768341) (lf 18143619768341)) (lf 12148170899) (lf 53331750363153) (lf 1139548161054572732)) (node (lf 855771900802187414) (lf 12550824091) (lf 139103322218715) (lf 3326271))) (node (node (node (lf 84122371432581) (lf 138548666662936) (lf 84122371432581) (lf 84122371432581)) (lf 88858040197222780681601030) (lf 55530505183301) (lf 132506789404901)) (node (node (lf 29138736029701) (lf 12080283700) (lf 29138736029701) (lf 29138736029701)) (lf 15906218125) (lf 1794253) (lf 132507192107185)) (node (node (lf 6789122479188201341064) (lf 126458870415456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 134702322458773) (lf 132506252353681) (lf 925793)) (node (lf 53328528777241) (lf 139101174472891) (lf 1843297) (lf 3244369))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3211615) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 53328528744465) (lf 106115557138589) (lf 53332555735073)) (node (node (lf 110512261111941) (lf 100066027552796) (lf 110512261111941) (lf 110512261111941)) (lf 127005875314855) (lf 55530505150469) (lf 128108608430249)) (node (node (lf 46732801122309) (lf 12080472116) (lf 46732801122309) (lf 46732801122309)) (lf 3288719375) (lf 1794243) (lf 132507057660081)) (node (node (lf 50029859676187) (lf 126459138850916) (lf 50029859676187) (lf 50029859676187)) (lf 9002857884217955877012) (lf 745557) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (lf 106113677893777) (lf 34638576148511) (lf 59380608049220)) (node (node (lf 112711552835717) (lf 105563719991326) (lf 112711552835717) (lf 112711552835717)) (lf 468396903785332744) (lf 56629748359175) (lf 1941613)) (node (node (lf 30238650343447) (lf 109964048269376) (lf 30238650343447) (lf 30238650343447)) (lf 26941189333009) (lf 14832738445) (lf 1859763)) (node (lf 51129237020685) (lf 9076653869361651925142) (lf 119311441666201) (lf 3326223))) (node (node (node (lf 4765048839) (lf 109960827043856) (lf 4765048839) (lf 4765048839)) (lf 55528088969221) (lf 105015642808479) (lf 131407277777095)) (node (node (lf 927837191354310790) (lf 13422362659) (lf 927837191354310790) (lf 927837191354310790)) (lf 483373) (lf 8486466154191170060422) (lf 9298240007368016167084)) (node (node (lf 100615985488019) (lf 1597547) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607917) (lf 16040714439) (lf 16846119099)) (node (lf 3468267126628559306766) (lf 864792845495894168) (lf 68725718605909) (lf 3309867))) (node (node (node (lf 22541666164741) (lf 105563317338136) (lf 22541666164741) (lf 22541666164741)) (lf 810742502202318980) (lf 7121298999747529801888) (lf 7047274537)) (node (node (lf 12013756563) (lf 117659019165736) (lf 12013756563) (lf 12013756563)) (lf 7315234853) (lf 8560226109437932765320) (lf 16040714415)) (node (node (lf 17593863946248) (lf 1925204) (lf 17593863946248) (lf 17593863946248)) (lf 1482805) (lf 132505178595529) (lf 16779231470)) (node (lf 18144022470673) (lf 68723570860085) (lf 139103322218653) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (lf 88521357631641) (lf 139101174472861) (lf 123709890961569)) (node (node (lf 7379382255801213173892) (lf 10469670940) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005338427527) (lf 11953940565911115702276) (lf 132506789159081)) (node (node (lf 99516339626131) (lf 13087719478) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 7315529805) (lf 1085498367919390896)) (node (node (lf 120407194837147) (lf 138553766936676) (lf 120407194837147) (lf 120407194837147)) (lf 4161200166) (lf 51132995510293) (lf 3260675))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (lf 123705863905425) (lf 106115691405495) (lf 9003074085041039229124)) (node (node (lf 918828891648401540) (lf 117658348077086) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289447) (lf 12027736550504451858438) (lf 110016382146554406048989228)) (node (node (lf 30238650327059) (lf 125357211287616) (lf 30238650327059) (lf 30238650327059)) (lf 62125695639569) (lf 5436465223) (lf 16443547829)) (node (lf 121506840682645) (lf 106115288719541) (lf 123159866572952) (lf 3211543))) (node (node (node (lf 13355786375) (lf 125353990062096) (lf 13355786375) (lf 13355786375)) (lf 88255274378863047984037892) (lf 7084410014100092207262) (lf 9076870068535266394310)) (node (node (lf 7674566190327676371080) (lf 15301640227) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 483363) (lf 468418346611163204) (lf 1957999)) (node (node (lf 118208171532423) (lf 117661166649416) (lf 118208171532423) (lf 118208171532423)) (lf 132503030800529) (lf 1712209) (lf 68726792364093)) (node (lf 105014166282395) (lf 34088887476250) (lf 53332555767837) (lf 3244337))) (node (node (node (lf 40134926016521) (lf 117657945423896) (lf 40134926016521) (lf 40134926016521)) (lf 30239724216359) (lf 869299194036617376) (lf 7047258185)) (node (node (lf 29138736029715) (lf 11275165736) (lf 29138736029715) (lf 29138736029715)) (lf 11879686285) (lf 647245) (lf 7584211025)) (node (node (lf 101715631349911) (lf 125358687682646) (lf 101715631349911) (lf 101715631349911)) (lf 3557064724) (lf 132505178579145) (lf 16510730430)) (node (lf 35736342749209) (lf 33538661785629) (lf 1135030266232520860) (lf 3162443)))) (node (node (node (node (lf 1089541) (lf 3260781) (lf 1089541) (lf 1089541)) (lf 106113677910169) (lf 139100905906333) (lf 123709823844512)) (node (node (lf 9887797121271134789636) (lf 126454307012636) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1035923583082487942) (lf 125907840311429) (lf 1080992019110232232)) (node (node (lf 702645114753925252) (lf 123157516910646) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040468655) (lf 7315496973) (lf 2056437)) (node (node (lf 120409073901723) (lf 16107044971) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091751) (lf 119311441649815) (lf 3350935))) (node (node (node (lf 13221798021) (lf 85771570872336) (lf 13221798021) (lf 13221798021)) (lf 8264866511433774596240) (lf 106115691372703) (lf 9003074083391570215076)) (node (node (lf 87420906365063) (lf 10604077086) (lf 87420906365063) (lf 87420906365063)) (lf 128105521160329) (lf 118210990497927) (lf 132507057823917)) (node (node (lf 84023517546408279781031942) (lf 131954281152576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132503030849705) (lf 7449731143) (lf 16577781975)) (node (lf 8117414157133615939724) (lf 106115288719513) (lf 6376087579) (lf 3244321))) (node (node (node (lf 11208417415) (lf 131951059927056) (lf 11208417415) (lf 11208417415)) (lf 125905692598437) (lf 292768064666468384) (lf 9076870067985174806694)) (node (node (lf 7674638256168252833928) (lf 16107044899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1925293) (lf 114912455614661) (lf 132507192058063)) (node (node (lf 7895918115861830975622) (lf 13422649416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8855301943827497320592) (lf 53331750395977) (lf 139104127525053)) (node (lf 105014031999119) (lf 12819325107) (lf 68725718556701) (lf 3326269))) (node (node (node (lf 92919001325703) (lf 10201423896) (lf 92919001325703) (lf 92919001325703)) (lf 56627600613383) (lf 1859779) (lf 7584161833)) (node (node (lf 15944596496389) (lf 105565196386356) (lf 15944596496389) (lf 15944596496389)) (lf 15906218149) (lf 1486246157188972620) (lf 4169459615997977296944)) (node (node (lf 119307817394325) (lf 131955757547606) (lf 119307817394325) (lf 119307817394325)) (lf 134702591025317) (lf 132506252353737) (lf 1024065)) (node (lf 53330676293663) (lf 95509714830349899516968988) (lf 53332690001951) (lf 3293515)))) (node (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 123708011454623) (lf 1564735) (lf 15504023779)) (node (node (lf 112710479126669) (lf 10603487262) (lf 112710479126669) (lf 112710479126669)) (lf 26940786663433) (lf 1026932878448541828) (lf 1941739)) (node (node (lf 1237015) (lf 15772074038) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 14832738501) (lf 2023651)) (node (node (lf 981886983818403986) (lf 138554572243056) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642841239) (lf 1108004270018969750) (lf 3326221))) (node (node (node (lf 2617319431) (lf 98965710602256) (lf 2617319431) (lf 2617319431)) (lf 29140078370853) (lf 12953575583) (lf 60480119693350)) (node (node (lf 113811198713999) (lf 12080021539) (lf 113811198713999) (lf 113811198713999)) (lf 8560118005452542083208) (lf 127007486173319) (lf 139104127590605)) (node (node (lf 118208171548823) (lf 14362894422) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 4058707078566841466894) (lf 16980599003)) (node (lf 34636831121431) (lf 101716973658265) (lf 137453719216282) (lf 3309863))) (node (node (node (lf 1122313) (lf 10200834072) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 106115557171377) (lf 57731273498697)) (node (node (lf 172051) (lf 105564391079976) (lf 172051) (lf 172051)) (lf 3288703013) (lf 119311039013061) (lf 132507191861423)) (node (node (lf 13745439023113) (lf 15033172052) (lf 13745439023113) (lf 13745439023113)) (lf 12550856883) (lf 62127843385361) (lf 1139548160517701820)) (node (lf 855771900802187406) (lf 16845856923) (lf 123709890977949) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 86871887822876) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 55531042054213) (lf 128108608659657)) (node (node (lf 46730922074117) (lf 117659824472116) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488437388) (lf 1925325) (lf 132507192074449)) (node (node (lf 7969822190145161576596) (lf 15033262176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 6936804533563976614036) (lf 8265082710607389065360) (lf 925761)) (node (lf 35736342732817) (lf 103916399665309) (lf 53332690051153) (lf 3244381))))) (node (node (node (node (node (lf 1106053) (lf 3244383) (lf 1106053) (lf 1106053)) (lf 53330676293657) (lf 139101174472885) (lf 6510321697)) (node (node (lf 92919001391241) (lf 105563585773596) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774343) (lf 55531042021381) (lf 132506789388489)) (node (node (lf 83418980732527781374738436) (lf 131953475846196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 1053962173398220994) (lf 1085498367919587536)) (node (node (lf 10404369013426366930962) (lf 15301697636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9002857885867424645268) (lf 696339) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 123705863938193) (lf 34638307647519) (lf 59380608049188)) (node (node (lf 112711552966797) (lf 13087522846) (lf 112711552966797) (lf 112711552966797)) (lf 468400752277372936) (lf 56630687948871) (lf 68727060930661)) (node (node (lf 47830836387863) (lf 12885590080) (lf 47830836387863) (lf 47830836387863)) (lf 26941055115281) (lf 15906480269) (lf 1126035163149254834)) (node (lf 88521223397525) (lf 9076626847213796245654) (lf 123709622395033) (lf 3178773))) (node (node (node (lf 9597689991) (lf 9664364560) (lf 9597689991) (lf 9597689991)) (lf 55528894341157) (lf 12819292335) (lf 131407277777063)) (node (node (lf 44533509529617) (lf 688163) (lf 44533509529617) (lf 44533509529617)) (lf 385059) (lf 8486466157489704943750) (lf 8855504637150434525356)) (node (node (lf 118208171532435) (lf 16107724912) (lf 118208171532435) (lf 118208171532435)) (lf 132503030833297) (lf 13893165199) (lf 2072701)) (node (lf 3468267126628559273998) (lf 864792845361676440) (lf 51133398294557) (lf 3326251))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 1026915284316102788) (lf 869299194305118384) (lf 57731273269289)) (node (node (lf 801725406134829203) (lf 123156577386536) (lf 801725406134829203) (lf 801725406134829203)) (lf 7315365933) (lf 8560262138234951729288) (lf 8855513644349823500462)) (node (node (lf 17593863929864) (lf 16107044948) (lf 17593863929864) (lf 17593863929864)) (lf 33538661720085) (lf 132506252353743) (lf 137455464202430)) (node (lf 35736342749213) (lf 35738221977645) (lf 139103053652125) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (lf 88521357631633) (lf 103915996946589) (lf 123709890896033)) (node (node (lf 7379454317793297612932) (lf 117658213859356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 127005875298439) (lf 125907840344261) (lf 1080992019110461640)) (node (node (lf 99516339658901) (lf 109963377180726) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 6241755205) (lf 1085498367650955440)) (node (node (lf 120407060603027) (lf 15435915366) (lf 120407060603027) (lf 120407060603027)) (lf 4161200150) (lf 50583239688212) (lf 3285391))) (node (node (node (lf 13221601413) (lf 3178881) (lf 13221601413) (lf 13221601413)) (lf 123708011454617) (lf 106115691405471) (lf 9003074085041039229092)) (node (node (lf 918828892453707908) (lf 123155906297886) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716168319113) (lf 118211393167559) (lf 110016824881924623630434348)) (node (node (lf 30238650327047) (lf 126456722931776) (lf 30238650327047) (lf 30238650327047)) (lf 91882494649641645491191824) (lf 7449747535) (lf 2023655)) (node (lf 6936696433977169445004) (lf 101717107974313) (lf 1794139) (lf 3227927))) (node (node (node (lf 10134610055) (lf 126453501706256) (lf 10134610055) (lf 10134610055)) (lf 88255274414894044026257412) (lf 1581121) (lf 9076870068535266394278)) (node (node (lf 7674638247921714299016) (lf 15435874339) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 10994736881380318609442) (lf 468414498119122952) (lf 62129856897071)) (node (node (lf 118209782210711) (lf 123158724870216) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607889) (lf 53331750412361) (lf 139105067180253)) (node (lf 105014166282391) (lf 12819341499) (lf 53332555702301) (lf 3260721))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 56628003282983) (lf 869298094524989600) (lf 7047258153)) (node (node (lf 46730922074131) (lf 131952670539816) (lf 46730922074131) (lf 46730922074131)) (lf 15906250925) (lf 745549) (lf 7584210993)) (node (node (lf 119307817394327) (lf 126458199326806) (lf 119307817394327) (lf 119307817394327)) (lf 32988905898004) (lf 132506252353741) (lf 137455464202430)) (node (lf 53328528793625) (lf 68723570810925) (lf 1135028616763637916) (lf 3195211)))) (node (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (lf 123705863954585) (lf 7084401006900703232156) (lf 123709823778976)) (node (node (lf 86321394720901) (lf 10469859356) (lf 86321394720901) (lf 86321394720901)) (lf 1035927981531652230) (lf 1026932878649893058) (lf 1080992018976014504)) (node (node (lf 810733705035423890) (lf 125356540198966) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819226791) (lf 14027432133) (lf 2007267)) (node (node (lf 837756402579759250) (lf 16108052592) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091735) (lf 135254427492550) (lf 3326217))) (node (node (node (lf 7231862348606289805445) (lf 86871082516496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 303139) (lf 12953575607) (lf 9003074085041038983332)) (node (node (lf 113809185431687) (lf 131951999451166) (lf 113809185431687) (lf 113809185431687)) (lf 6789194545579406164104) (lf 127007083520135) (lf 139104396091597)) (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783057) (lf 5302181903) (lf 16577781943)) (node (lf 8117414155484147122316) (lf 101717107875993) (lf 16846135515) (lf 3178789))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (lf 99517145063557) (lf 106115691421873) (lf 1908841)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 1532079) (lf 119311039013063) (lf 132507192058031)) (node (node (lf 7896026205551422750854) (lf 131954818023496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282405043) (lf 62127843418185) (lf 1139548161054703836)) (node (lf 7010483411371519295630) (lf 12819325083) (lf 105181121531399715726917660) (lf 3244351))) (node (node (node (lf 110511187370119) (lf 15771828248) (lf 110511187370119) (lf 110511187370119)) (lf 56628540203047) (lf 1613893) (lf 62129453998121)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (lf 12684992653) (lf 1695949) (lf 132507192107241)) (node (node (lf 119307817394313) (lf 138552827412566) (lf 119307817394313) (lf 119307817394313)) (lf 134702591025301) (lf 123709085524113) (lf 8389533761)) (node (lf 18143888220177) (lf 106115557187765) (lf 53332689936415) (lf 3342667)))) (node (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (lf 88521223381137) (lf 35738356244535) (lf 1053968771944571074)) (node (node (lf 112711552868493) (lf 92369580261406) (lf 112711552868493) (lf 112711552868493)) (lf 57727112241161) (lf 1630279) (lf 1958123)) (node (node (lf 17044108140563) (lf 131953610063926) (lf 17044108140563) (lf 17044108140563)) (lf 16040452239) (lf 15906480325) (lf 2023603)) (node (lf 981886983952621714) (lf 105015642742935) (lf 135254360244374) (lf 3162383))) (node (node (node (lf 4764803079) (lf 100065222246416) (lf 4764803079) (lf 4764803079)) (lf 55528357437477) (lf 105015911309471) (lf 57181517430822)) (node (node (lf 113811198828687) (lf 12214255651) (lf 113811198828687) (lf 113811198828687)) (lf 8560118009301034123400) (lf 127008023044231) (lf 139104127590573)) (node (node (lf 100615582834823) (lf 15033983072) (lf 100615582834823) (lf 100615582834823)) (lf 97318390276241) (lf 14027448519) (lf 16980598971)) (node (lf 52228882882575) (lf 106115288604825) (lf 1810525) (lf 3162411))) (node (node (node (lf 40133315338247) (lf 92369177608216) (lf 40133315338247) (lf 40133315338247)) (lf 125906229502117) (lf 106115557171361) (lf 57731273498665)) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (lf 4094042157) (lf 119311039013001) (lf 16040911055)) (node (node (lf 18143619768329) (lf 15301640276) (lf 18143619768329) (lf 18143619768329)) (lf 12282388627) (lf 101553901283135817486237712) (lf 1139544861982818492)) (node (lf 855771900802154638) (lf 9224227824150620029082) (lf 139103053766813) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 10469269532) (lf 110510650499205) (lf 110510650499205)) (lf 96218610196615) (lf 46734143692805) (lf 128108608659625)) (node (node (lf 46732801155093) (lf 123157382692916) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 1695939) (lf 132507192074417)) (node (node (lf 7969822186296669536392) (lf 15772418144) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9002857885867424759972) (lf 8855378520966094717072) (lf 794689)) (node (lf 53328528777233) (lf 139100906021045) (lf 53332690051105) (lf 3277149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe861d0871f0751 0xdf61be8719070d 0xea6089825d081e 0xdf24cfc3570749) (w 0x6ba4d0c11304ae 0xb624d1c2f105e6 0x1d724d2c4310876 0xdaa3aec75f0e2a)) (q (w 0x1cc42cb475f81fe 0x26a607f8160934f 0x111c3b3831b0755 0x1d74200841505b2) (w 0x18c438b86369357 0x69c07081968c63 0x6e41e8819e8c6f 0x4c41c749ad8362))) (q (q (w 0x26c639d8756935f 0x4f44d9c7310b35 0x62408681ae936b 0x26e62578598936f) (w 0xa5a4ddc0f706d5 0x24021cac317072a 0x26f648389090d62 0x259c4b486b112bd)) (q (w 0x270638d8756937f 0x260c49b821d1171 0x271610b81809387 0x271e1de83bb11b9) (w 0x2726217843905b1 0x1d6a4e5c2150301 0x20b43f749cd8e76 0x1ffc4118814939f)))) (q (q (q (w 0x274639589cc902b 0x87430a49d3880e 0x25742d3894a93ab 0x253c2d2896a93af) (w 0x168c2d3894c93b3 0x12d402d49d993b2 0x277621e876893b7 0x1cec21b86d30ecd)) (q (w 0x22cc45c88b70e6e 0x11241d249df9146 0x1ac431649e18e66 0x1cd4142865093c7) (w 0x12cc2ce49e58966 0x217c1dc886493cf 0x1cec3ac49e9938e 0x27b625a859893d7))) (q (q (w 0x25e23c7c78f0f45 0x1c7c1c047a38cb6 0x27c619e82d893df 0x11ba4f9c9651349) (w 0x15d430d49f58696 0x27e6358875c93ef 0x27ee38c87230eb1 0x271c47a83bf11b1)) (q (w 0x27f639588fa938f 0x13d43e2880b0fe9 0x1b6c16c49ff859e 0xfec205869f1403) (w 0xe9a501c7590e12 0xd2c2334a058506 0x282625a8012940f 0x1d6a505c25106f9))))) (q (q (q (q (w 0x11b2506c72b080e 0x1f1a507c215087a 0xe923e3c2cf0f2a 0x10f40ef4a118e66) (w 0x9444d284669427 0x1cac3ad4a15880e 0x1ae416c4a178826 0xb6250cc441088e)) (q (w 0xef447e4a1b8e7e 0x20a43d74a1d91ca 0x139c28b84e88f5f 0x288617482d8943f) (w 0x288e2f386b70eb9 0x289614287370ca5 0xb62513c4130701 0x8bc47a4a298882))) (q (q (w 0x11cc5044a2b91fe 0x257411789269413 0x25ac1178928945b 0x88c110892a945f) (w 0x28ce352875c9463 0x16f251ac6b10e0d 0x3840eb4a378e7a 0x28e62f0861281c3)) (q (w 0xb3a51dc733074d 0x85c30c47c58f8a 0x28fe2f28a16947b 0x26ac520c7190ead) (w 0x63e0c785bc9357 0x11b2521c77d10f1 0xd043884a458696 0x8745094a478d72)))) (q (q (q (w 0x229e45380129427 0x289e1ab872b144d 0x2926346834b057d 0x292e110840d08dd) (w 0x1c9a526c24306dd 0x7d442d47458e8a 0x13d44e7881c949f 0x294e39d876494a3)) (q (w 0x1e2252ac06d1065 0x143e08a579052 0xbbc17a82c094b3 0x104416c4a5b8d92) (w 0x295c3f84a5d87fe 0x1dba52bc4f5000a 0x177c2de4a5f8e46 0xd6416c4a61831a))) (q (q (w 0xd8439f872694c7 0x299e04e80cc94cb 0x1006200841505b1 0x1c9a3c9c7950f25) (w 0xd7439347958e82 0x29ae12182a294d3 0x1c9a536c35d05b1 0x19c43144a6f8e7a)) (q (w 0x10b42344a718486 0x24b423e892494e7 0x29de1f0846a94eb 0x1c2429f86bb0a0d) (w 0x1c1a53cc4730e1e 0x1b2c53dc70f05de 0x1d0c16c4a7d8e0e 0x11b420489c894ff)))))) (q (q (q (q (q (w 0x592540c21108de 0x3e44414a83823a 0x1e2c3c48004950b 0xc5c18784668f13) (w 0xc5c187846a8f17 0x1c3c28d86ca950f 0x19c42674a898e12 0x2a360c581da9517)) (q (w 0x2a2a547c06902c9 0x11f44804a8b80de 0x4740b04a9191f2 0x245c23e890e9527) (w 0xa2c53683a4952b 0x2a6601a849a952f 0xdfa54dc0e90b1d 0xf643934a9d86ae))) (q (q (w 0x2a7e14082d887b3 0xb3a550c0ff06d9 0x97c54e4a5994b2 0x1f063e082ce9547) (w 0xb623f8c7f109e9 0xff416c4aa587ee 0x24cc4438aa7881e 0x11f433584cc9553)) (q (w 0x2ab60c685bc9557 0x3e44454aaf8e82 0x2ace17883809563 0xd8a542c0ff1509) (w 0x1ac41d40e581ca 0x1afc317436380de 0x81c0fd8886956b 0x1e143c18004956f)))) (q (q (q (w 0x1e160c481da8f07 0x29fa55cc4370ecd 0x8dc5504a7f8d46 0x90c319892c9577) (w 0x3a40b04abd8476 0x2b062118392957f 0x228a561c73b0ecd 0x8445434ac5824e)) (q (w 0xf4c20c4a87881a 0x3ec0b34ac785f2 0x2b2e04d80d09593 0x2b36485828511b9) (w 0xdaa567c18d0365 0x2b4e1f88ad18206 0x17e427a89cf1009 0x2b5618c80ca939f))) (q (q (w 0x2a92060c3190181 0x146c3844aa58806 0xc640624ad78e1e 0x1bc33b82a695b3) (w 0x11a419b8aa48cef 0x3e44424adb88da 0x2b7e06f811495bb 0x11a423783431349)) (q (w 0x1c8c174837e95c3 0xbf2571c2ef0eb2 0x1942572c3450dee 0x1c0aa4ae78c3a) (w 0x1b8416c4ae98012 0x1ce40a4859c95d7 0x2bbe23e862895db 0x2bc623782e906f9))))) (q (q (q (q (w 0x1ce4579c4370ed1 0x1bc034884495eb 0x101c4cd8aa495ef 0x2bee09388aa95f3) (w 0x2bf61fc840905b1 0xb4c1ac826706fd 0x2c06114846e95ff 0x2c0e02b8059074d)) (q (w 0xa52582c61d0c9d 0x9ac31e4b07862e 0xe945818b069613 0x2c1e0a1859d074e) (w 0x2bf2585c33908d9 0x2c36236846f0866 0xce416c8afd14e5 0x186a587cb0d068a))) (q (q (w 0x2c4e2f08b118ad6 0x272258ac6a50eb1 0x2c5e234846f068a 0x185258cc5670c31) (w 0x4fc14a4b1b8bba 0x2c761d183a5061e 0x10dc3b386470745 0x604013817c8c8f)) (q (w 0x2c862ae84d2963f 0x2a944e4830f08d9 0xd0c4e44b238806 0xc82592c46908de) (w 0x2c8c4e483370172 0x2c8e5928403154a 0x11ba593c7230701 0x148c30686c705de)))) (q (q (q (w 0xb62594c7590eb6 0x11bc2168433068a 0x127c31f4b2b88d2 0x2cbe21682d8965b) (w 0xe8a598c18b07bd 0xdf2599c733086e 0x267a59ac0270052 0x19944a94b378e66)) (q (w 0x1541484b398cf2 0x2cf618b839f1677 0x60259fc6b10eb1 0x3a41be4b418b46) (w 0x28861888a209687 0x28825a2c04d0ca1 0x11bc1c0838706b2 0x2d1e24f84d0870f))) (q (q (w 0x1d9a5a4c02b0c65 0x2d2e39786550e42 0x2d3638b872506fd 0x2d3e38b87250705) (w 0x1c3a5a8c51b0c35 0x2ba5a9c6870aea 0x1e4c00240af8a4e 0x19ec39a86508f27)) (q (w 0xbbc31a4b558c3a 0x2d6603684d296af 0x2d6e1f0841d08d1 0x2ae25aec3391549) (w 0x262a55cc7150e26 0xe9a5afc6750cde 0x10cc5524b61851e 0x77a5b1c46f08da))))))) (q (q (q (q (q (q (w 0x111c5144b658172 0x2d9e16b84189453 0x2da639682630705 0x1d9c5b5c31b0745) (w 0x2db6399873b088e 0xd5c4cf8317074d 0x2dc639b899e96df 0x55a559cab30705)) (q (w 0x1c9a0abc009000e 0xc3c1d04b7387a6 0x2dde514899e96eb 0x2dda5bcc4a30c7d) (w 0x10dc59b4b778e66 0xd5c5b68a5c966f 0x2df653f876696f7 0x2dfe42b832d1339))) (q (q (w 0x2e062ba868109d1 0x2e0e02580510195 0x2e1610e89c908d9 0x2e1e00680070229) (w 0x29fa5c4c7331585 0xfec16c4b8b862a 0xb5c20d4b8d8816 0xc54561441b85a2)) (q (w 0x18743264b8f971a 0x10cc5ba846c9723 0x2e4e177862e96eb 0x29fa5cac4b71701) (w 0x2e5e3b687690db6 0x26725ccc41d0ed1 0x255a5cdc7750efa 0x27825cec6790cea)))) (q (q (q (w 0x2caa5cfc3570276 0x11ba595cb6316ba 0x18d25aec403068a 0x110c3b44b638e42) (w 0x1d625d0ca7f05b2 0xe041c387230d3a 0x1db21c3c40708d2 0x26323b5c76b0e36)) (q (w 0x99a3b6c95908fa 0x2b625d1c02d05e6 0x1440604ad980a2 0x131e23984c68183) (w 0x130a373c69f0dcd 0x11d430f44c388e6 0x130623984c08c3f 0x127224bc471092d))) (q (q (w 0x11c424c449d88e2 0x126e238849a8933 0x13124dcc5a11371 0x1a7436344c588e6) (w 0x1b2634e86c88d8f 0x1b2a362c69d0d89 0x11c454c46cb8d3a 0x3961ed80e49533)) (q (w 0x2cda1edc751158d 0xec45cf4ac7875a 0x1abe34c86ae966f 0x9ea356c6990d59) (w 0x8dc125427b8472 0x1b4634d86d08497 0x93a126c2370499 0x16844f6424f846e))))) (q (q (q (q (w 0x2ad63948ab4973f 0x2b025d2c65d16f1 0x10445714ba78262 0x2a5e39b8a9695c7) (w 0x296a16ac2d514f1 0x8645924a5b8d3a 0x191e399864694f3 0x26aa591c2191645)) (q (w 0x1e4400249ab8e76 0x1e1e3c380048f23 0xb3a002c78d0009 0x1f0c167478d8f7e) (w 0x1efe3f684f4859f 0x13d23e1c7ef09e9 0x1fd427a47ed8fe6 0x13d63fb84f48fdf))) (q (q (w 0x1eaa3cfc82b0f3d 0x20ac3f247ab9056 0x1fce41588028fcb 0x1e323fac82b1035) (w 0x20ac3df478d9056 0x1e6641687988f7f 0x1e1a3fbc82d1021 0x20b43e14787905a)) (q (w 0x1ee641487b88f87 0x1fa23f0c8290fc1 0x208c41047e99052 0x1f3e41187ce9007) (w 0xb3a002c8230009 0x208c3f642cf9046 0x1e4640587908fdb 0x1f6a3f7c80b0fdd)))) (q (q (q (w 0x1f743d247db8fba 0x1e5e3ee87968f4b 0x1e723eac7dd0fa9 0x1f743e8479d8fba) (w 0x13fe27f80128fa3 0x4a238c4710025 0x251400947dd9186 0x11ce23980129017)) (q (w 0x4a23ac4750025 0x141400944f989f2 0x204646f80128a0b 0x4a40dc9410025) (w 0x24ec00948219272 0x20a649180129047 0x4a415c9490025 0x24f4009482d928e))) (q (q (w 0x237e48680129187 0x4a486c9430025 0x24fc009486790ce 0x23de47b80129247) (w 0x4a421c8430025 0x4428340139112 0x2e00585068023 0x2b8a007c00f0a0d)) (q (w 0x2a5c1d045078e56 0x24e622b8b8e9113 0x2c1a49dc3b91429 0x1ccc4d5493d8e72) (w 0x2506121836c927f 0x18aa4a1c423135d 0x90c1b449458486 0x252603b8b94928f)))))) (q (q (q (q (q (w 0x26ae33c866f12a1 0x1a1c2ba849309d5 0x2a5e39b8650942b 0x1ad420c4ae3850a) (w 0xdf41c1862f06b2 0x1a2412c872d169e 0x1acc2b78706960f 0x1b1c17c875a964b)) (q (w 0x2acc20c8380971f 0xe0a5cac7230e86 0x28425d4c25906b6 0x1a342744a119452) (w 0x14444ff4bab8aea 0x189c314869905c2 0x1a0c369870893ff 0x1da418e844c975b))) (q (q (w 0xe0a5d7c73b14a6 0x1cac1ab8bb184ae 0x241c33489009767 0x22c433688a8976b) (w 0x19a43398950976f 0x257c336894a9773 0x2e5638a8b949777 0x2ef64af866912cd)) (q (w 0x184a5c7cb8f0ead 0x19b44ac4bbf8ace 0xa0453f4bc1931a 0x2eb43b3864f0d6a) (w 0x1a2430e872f0da6 0x1b4c142864e9787 0x1ccc344861d178b 0x2f2603482a8978f)))) (q (q (q (w 0x1da43b582eb1715 0x1cc421e846d08d2 0x2f2e21d846c9717 0x2cba49ccb8d1272) (w 0x11bc23483370686 0x2f36219846c965f 0x2cbe5978b8d066e 0xdfa49cc93908d1)) (q (w 0x2bfc1ac8bcf8062 0x141c18882d915ff 0xe1e1c3846f08d2 0x2f461be8ba30371) (w 0x2f4e2c3858514ad 0x59a5eac0f90b1d 0x8ec3144bd781f2 0x2f662c780e906fa))) (q (q (w 0x2f6e29182f50d8d 0x1c7c3ac875b06fe 0xbbc50d4bdd8e36 0x296250dc75d0eb6) (w 0x1da2137c26f04ea 0x1cac1c342758e76 0x4941c74387880e 0xd6457f838097bf)) (q (w 0xd0c19b82d895ff 0x2f860908788866f 0x12725f1c2730c79 0xd645984be58a3a) (w 0x2fa6366876497cf 0x2fae11c82370545 0x39a530c73d14c1 0x6241ad8bed828e))))) (q (q (q (q (w 0x8644264bef821a 0x143d84bf19162 0x1aa452b4bf3826a 0x4a43c94bf5848a) (w 0x59c0b280fd01de 0x484077816097ef 0x194030879297f3 0xe3a5fbcbf917ee)) (q (w 0x10d41d24bfb8242 0x1ce41ab83ad029e 0x2ffe0f08a9297fb 0x27aa600c73104e9) (w 0x10f44514c038d4a 0x47c0b04c05886e 0x2a72604c0ef180f 0x148c3634c0b875a))) (q (q (w 0x303e0cf81ae981b 0x1d6a608c12502c1 0x10f46004c138e7e 0x305e00287a8982b) (w 0x221a60cc12502c9 0x18fa60dc841041e 0x148c3ad4c1d84e6 0x308625789a6983f)) (q (w 0x2c00780111051 0x57e0af82a49847 0x309611c82370722 0x1bc613c47d09a5) (w 0x25c03f80d49853 0x30b621e846a9857 0x2212617c3ad0749 0x30c60fd8ab717fa)))) (q (q (q (w 0xc6414a864b0b3d 0xeac0ef876f016a 0x30ce398814f0892 0x19407e84870045) (w 0x48c0b24023848a 0x189c4664c3580c2 0x4a45f04c37846e 0xa94122839117c3)) (q (w 0x30ee03781649873 0x20da61ec14f1149 0x27b261fc2250422 0x1a9c3124c41829a) (w 0x7bc618887c9887 0x2a4c5b74c3183f6 0x101444d8af901f2 0x3bc3c44c45875a))) (q (q (w 0xb3c3ec4c4781fa 0x11aa3ecc3cb0856 0x48c52b4c49883a 0x1ae44d28c009897) (w 0x1041524c4d93d6 0x2692627c06102ca 0x11246004c518d72 0x31565fe88b898a7)) (q (w 0x1f2a62bc2111859 0x316619786af0fee 0x22a262dc2e10a1a 0x203c3574c5d982a) (w 0x1941524c5f8f7e 0x317e34c8c5e98c3 0x8ec1524c6385c2 0x26c19782fd0602)))))))) (q (q (q (q (q (q (q (w 0x1f22632c32305b6 0x18aa633c32f0f1a 0x1efc3fc4c69803e 0x31ae17086ae8ff3) (w 0x7c24487930fc5 0xd5c1d6838098db 0x31c63698a5298df 0x247c48c8c738e6a)) (q (w 0x31de224827498eb 0x59463cc29d0721 0x31f600f816698f7 0x1e1c12280650c56) (w 0xcba63fc1210252 0x247a640c7830f92 0x24ba48ec91d189a 0x294c36686d317c6))) (q (q (w 0x2e5a641c9350e62 0xeb421b84670806 0x312e62589ce990b 0x11941d68c2d1145) (w 0x20a2451cc05080a 0x77c2bc8c2b016a 0x242c0a7844917de 0x24d449288a51082)) (q (w 0x81c0f08c311146 0xe4a5f7c20503de 0x249a615c3030602 0x81c0f08c311146) (w 0xc0c1c64c8783de 0x8e411b82a49913 0x1aac24186249917 0x305e60b8108991b)))) (q (q (q (w 0x323e4558c571119 0x277a63acc751241 0xd5c61949df97fa 0x22944208c1b0e76) (w 0x30ce63a89df126e 0x2fcc648c0430c7d 0xa6c0b3816501de 0x30cc01186270542)) (q (w 0x4d2011c2990126 0x5840b3858700c2 0x1eac3cc802301f2 0x1f2c3fb8c6b0f92) (w 0x24dc62988a48047 0x17e2049cc7513be 0x1fcc01184ed09de 0xc0431e40238f92))) (q (q (w 0x8c1978799860e 0x4a463d40238126 0x1eae19787cb0f0e 0x1dac4ce86d31325) (w 0x24da619cc0113bf 0x3f40b34c839906 0xc041c64c9380ca 0x324c3d58c958606)) (q (w 0x189a011c02317f2 0x325e1708bf985ba 0x235c4608c151139 0x1e1a011cc970046) (w 0x326619787cb0b0e 0x326e2c7848317a5 0xeb45ec84071889 0x30046328a28988b))))) (q (q (q (q (w 0x3e44438aa90542 0x18a449b89331082 0x120c31286a5188a 0x1e4c3c384f50f96) (w 0x31d439c8c9b01de 0xbfc18383010c7a 0x311661a8c931932 0x265448d87311909)) (q (w 0xc8c6228c659262 0x326657c837c988b 0x49463d4c9d875a 0xb0c16e89fe993f) (w 0x27fe64f8c45058a 0x311639584071899 0x234c46b88d51182 0x31ac14d8626989b))) (q (q (w 0x17e436884ef0c7a 0x14e431d4ca18f32 0x328e65085398a66 0x1f243fb87f30fea) (w 0x32963cc832f0f96 0xcba653cc6b0c49 0x17e440487cf192a 0x31ec6358c7e8f9f)) (q (w 0x13bc19787cb0fee 0x31b23e7c7cf192a 0x194315816709a2 0x4a40908787048a) (w 0x1f2c3fb8c7b18d6 0x13b42998c95065e 0x313465280930f9e 0x31fe03784888f9f)))) (q (q (q (w 0x1f3a63ec06518f9 0x1e4a011c023192e 0x9140b3816501b2 0x31f463f47cf8542) (w 0xc043e7862b054a 0x13d43f087d1065e 0x31d263ecc5f0fe2 0xcbc17f8799193a)) (q (w 0x3a406c87890f9a 0xa84122816702ca 0x101444d4c7f8476 0xeb42338ca9880e) (w 0x70c320841d18ea 0x3ac05884ab0da2 0x1e7c3f287f501b6 0xcbc3e587c90f0e))) (q (q (w 0x31ba058cc4d0646 0x267206dc72b080e 0x31d439c80db190a 0x19414e80b10f32) (w 0x5840b280e900de 0x18a2058cc350646 0xcbc3e58787090a 0x1e645638c748387)) (q (w 0x2c408e811f0386 0x313461a8c7d18fe 0x119a058c32318ca 0x325c05841c3886e) (w 0x17dc4ff8c9f124e 0x180430180230be6 0x1dec3bf8773189a 0x2c60208c908047)))))) (q (q (q (q (q (w 0x1fdc40188071945 0x4d43d687b10f5e 0x5940b380d90162 0x25406441358126) (w 0x17e405984ef090b 0x13b429d84848f3f 0x20343cd87a10f3e 0x324c07c8bf70f12)) (q (w 0x594090812902ce 0x2cc064448580d2 0x20243c3878f0036 0x1074619478f900a) (w 0x328406481a3079a 0x204c40f87c10166 0xc9c3c48c170f42 0x1e3c2fc85b509e6))) (q (q (w 0x1e9440c41a3864a 0x18ac06486af0166 0x68c122801f0036 0xc9c3c785f909de) (w 0x204c65340b3864a 0x324636801b0f12 0x13b4299853b09a2 0x4a409084850166)) (q (w 0xd9409a816502ce 0xc941938069189a 0x32428a86248167 0x6fc08f8c4b0906) (w 0x4d603481651926 0x6c60b80911895 0x59c0df811f0192 0x319409a8c3502ca)))) (q (q (q (w 0x1a4626832306ca 0x17cc2fb8c190166 0x180401180690166 0x1dcc3bf877b0c06) (w 0x24639887688047 0x24dc4528c531215 0x7844518c308167 0x31fc6488164826b)) (q (w 0x189c16e82a10536 0x24c3cc860918b6 0xc8c0598135189a 0x91400f86288347) (w 0x59c05880d917e6 0x7e626809302ca 0x2cc09a81a300d2 0x3bc64041358646))) (q (q (w 0x323a0d1cc9701fa 0x31e40b141bf9952 0xb14215838e864f 0x30ac3eb87cd065e) (w 0xc9e6238326890b 0x6fe0fd81bf124d 0xc9c277c2710721 0x32241974327890a)) (q (w 0x189c16e829b090b 0x1e243e6881318d6 0x4842c784870906 0x6fc193815b0252) (w 0x56e1918205184a 0x142c0dfcc6b0c4d 0xc9e0b3858f0542 0x20641938c950345))))) (q (q (q (q (w 0x68e63d812917ee 0x31aa241c50b0911 0x120c31584f38a1a 0x1e243c988130fc6) (w 0x120e03780650542 0x121228ac77312d1 0xa6c12287890f9a 0x316c313448585ba)) (q (w 0x4a424282a50602 0x1dfc3b98c7b0242 0x48409481a30906 0x1dfc3b9815b18f6) (w 0xb1c62d8c368347 0x1dcc3bf81a3090b 0x22e462b889a8347 0x1a7462888b68b6b))) (q (q (w 0x1cac60089eb087a 0x320c65485b50be7 0x1b4c38745b58646 0x16d2301c6810c03) (w 0x17ca2dac16701f2 0x320c28a85f3880e 0x1a42da87730efe 0x4d40ad86090346)) (q (w 0x204a09ac7730efe 0x584193811f0f12 0x7120adcc93186a 0x13c42988429030e) (w 0x11f4197855f058a 0x68e62d86250a16 0xc140e28585030d 0x1fec0d182c90606)))) (q (q (q (w 0x1e243eb87b30f9a 0x30d40ad80ef01f2 0x47c241415b9926 0x61e61a816102ce) (w 0xcba0d1c06f0549 0x316c3c487cd17f2 0xb261228c68858b 0xb2461a80dd0589)) (q (w 0x3182162cc5b030e 0x203c40c87830f9e 0x2464301890e864f 0x29741c24429923e) (w 0x327449b89330e56 0x153c3f8448386ae 0x8ec24184290aaa 0x305c3c482a5030a))) (q (q (w 0x61c07482c902ba 0x71408f832709e6 0xc041828799038e 0xb1417f82cb0606) (w 0x18242a6848502b6 0x7bc1918365186a 0x1cac20389ea82b7 0x1cac2038a9c82bb)) (q (w 0x3a42414185875a 0x2b1c493418782ce 0x1b6c2238ac2838b 0x120c5638937126a) (w 0x1cac203891c858b 0x27aa214c9211216 0x24dc49a89331432 0xe9c1d6837106ea))))))) (q (q (q (q (q (q (w 0xa921bac3570756 0xb1411d837504d6 0x5940b3811d01d2 0x1a40f784290e72) (w 0x4d40f78c9f02b6 0x1dec3bf87730046 0x143c289862a8047 0x3bc07585d8826b)) (q (w 0x1fc43f687890ffe 0x120e1708c5882b7 0xe8c0a783ad1149 0x12161ab87390756) (w 0x13ce09481210f0d 0x14c609a8c630c4d 0x1d6a04ac1a50129 0x101c0d2c3850e46))) (q (q (w 0x144c63145558e56 0x31ac3e388188abf 0x170c08445b58d32 0x25406445c38b82) (w 0x120c40c853b0f3a 0x16c42898c6b18c6 0x26644e989308c07 0x3243cd80948d3b)) (q (w 0x36409487ab0f12 0x7c04ac16502ce 0x14ec150824505ba 0x16fc34e8c4b0bee) (w 0x36412285b10bfa 0x17fc150816502ce 0x1e9c3f985f8803f 0x173c60b81090246)))) (q (q (q (w 0x3642d884ed0b92 0x5940b3801f0213 0xd9412285ff0542 0x61e0c38c74803f) (w 0x32940c3829b0719 0x7c17f83250606 0x3640848c4b0bee 0xa84122816502ce)) (q (w 0x1a741b2823b05ba 0x7e2d885ff0b7e 0x16c42af82c91895 0x6c064410981b2) (w 0x31b200dc6030906 0xb8400d40c98b1a 0x14ec26880c90c56 0x59c06c81090a66))) (q (q (w 0x1e4a00dc13502ca 0x273c27a815b180e 0x120c31341098b62 0x1a7400d8069030f) (w 0x17fc62785fd0b7e 0x24a00dc01f026a 0x4242fb8ca5071a 0xc0c18082a500ca)) (q (w 0x4d400d82c3064a 0x16fc34e801f189e 0x321a00dcc4d0bfe 0x1f343e185c11872) (w 0x1a74191832f0f96 0xa8416e82050b7e 0x30a4643401f8536 0x325400f410997de))))) (q (q (q (q (w 0x7e19186050212 0xcbc3e584f30721 0x12b461485d88587 0x7ec00f84f10a7a) (w 0x1fac3cc8305060e 0xc0c5fd87931002 0xa6c1618c2b0252 0x1814084820505ba)) (q (w 0x189200fc2450646 0x7c287829b8a26 0x61e09a8186803f 0x61c180815f1855) (w 0x8143028109003e 0x1dec011801b0646 0x1d6c1b98b7a803f 0x24dc499872b0e76))) (q (q (w 0x10a439c82c5158e 0xc0c18281c68213 0x16fc541810882bf 0x17242e78c16830f) (w 0x143d485c309ea 0x59c09081290f26 0x1cac0d241c782ca 0xb0e369876a834b)) (q (w 0x277c3b586cd17c5 0x1554162c8b9087a 0x59c09280e91906 0x8ec150818702ca) (w 0x36c4b441878b7e 0xbfe2e082a1924e 0xbfc0ad85c90541 0x584032806101d2)))) (q (q (q (w 0x36c62a415b82ca 0x1ff42ec42a18166 0x32424480eb0fc2 0x120c31542ff8b1a) (w 0x13c415082ff02be 0x18403480e909da 0x5840ad806f00ca 0x10a42df869d02ca)) (q (w 0x2cc6028c2e80c3 0x7120adc3570e72 0x17240e2415f8b82 0x1943c9815f09ea) (w 0x47c2df869d054a 0x19608e815b186a 0x21044928579019d 0x1bc0348ac7126a))) (q (q (w 0x14ac56c82a500ba 0xdd4135832300ca 0x6ec39c85bf0212 0x2e8c214811d02b6) (w 0xa64030811d0212 0x6e00d81870b7e 0x20641e687d507e9 0x16cc1708c6b0b6a)) (q (w 0x71c29882c901ea 0xe2c1808167026a 0x277a030cc7b054a 0xb6c4e9899b134a) (w 0x153c2688537012a 0x204c635862b0192 0x4d462785bf0f12 0xc040b38c7b0242)))))) (q (q (q (q (q (w 0x1762032c2a504e6 0xb2407a8c6b102a 0x18427880651926 0x16fc34e836502ce) (w 0x6fa030cc83026a 0x484030829d064e 0x6c627813518f6 0x1dec011801f030e)) (q (w 0x235c4e988c08037 0x6e01185bf0036 0x1a0400fc4b30c99 0x1dfc00d40238da6) (w 0x18603784d08037 0x30ba032c6990c4d 0xd4238409586ae 0x42603781668193))) (q (q (w 0x6a09ac55b09a5 0x1ae4133401b8ee6 0x61e00e82a482bf 0x2c008800f1035) (w 0x1dcc622898c837f 0x1dfc49681c59312 0x6e3bd801b1316 0x2520e3c72b12d1)) (q (w 0x1b4c329429d8e72 0x8440cf42a18e62 0xbfe3bf89268593 0x308a180c14f0755) (w 0x143431243059266 0x1dcc49b43258a16 0x26c4d243278efe 0x226c11280d508d6)))) (q (q (q (w 0x22e21b9c99b1952 0x2b1c214437593ba 0xe2e227811d024a 0x215c2bc834f06e5) (w 0x58402e806901f2 0x11452b437382ca 0x16142c383250a9e 0x1bc1538c29099e)) (q (w 0x11f4312869908fa 0xfd634c8624879b 0xe42241c40712d1 0x17cc4b44489824a) (w 0x70a256c77305fe 0x31bc018826705d2 0x10a41d684831816 0x10741c741c7838e))) (q (q (w 0x1cc4278c2750907 0x71c092896909e7 0x1dfc14c84ad05fe 0x1b6452941c78ee6) (w 0x5445b68294895b 0x2ff40ad84851172 0x301431c8357075a 0x592049c0930852)) (q (w 0x1dec0e3415b8716 0xe2e64180b2838f 0x1044242c6b913d5 0x148c4f5450f8e56) (w 0x143c3988b968a63 0x28a45ef890a8a67 0xe2c2878533083a 0x1dcc19389351266))))) (q (q (q (q (w 0x3212299c77b0efe 0x14de4ce8857069e 0xc413382f513d5 0x1cac203818501b6) (w 0x1ce40ad80690a6e 0x113c14c84290126 0x56e2f982c48063 0x13cc4ac83731339)) (q (w 0x2fac1e6815b024a 0x14cc3b980311926 0x6e00d877b038e 0xe2a018caff05b1) (w 0x7bc103877b0ee6 0x56c04941c78036 0x81c3bd82990ee6 0x6e0e3801b03de))) (q (q (w 0x24b2049c01108e5 0x11aa0adc01b0efe 0x10f41088b97068a 0x1fbc40b86ac838f) (w 0x56c0e2898a858b 0x167a00dc77b0036 0x1c840adc76f167a 0x1cd415086d30c9a)) (q (w 0xdce14c81c58966 0xdca1c5c7210ec9 0x19944c28b5f0cae 0x6e00d89ab0cde) (w 0xdce36b828b0c9d 0x244c1e6cbe312dd 0x294c51486cd0da6 0x10a6337897304ea)))) (q (q (q (w 0x14ce00d877f1251 0x10dc6428345172d 0x1b341e645378e66 0x19bc214876b0e5e) (w 0x2c00788c2879b 0x244a214c9730022 0x143c4d28537079a 0x25d43b9897712e6)) (q (w 0x6c3bd853312da 0x143c51487688037 0x297401843cd8e76 0x14ce4d28b968063) (w 0xd1419c89a516f9 0x14f624084ce8a77 0x7122a7c2730549 0x86423541c58d02))) (q (q (w 0x14d431f4555869e 0x157e139865f17c6 0x14ec34086d315ad 0x1cfc3ac458d8da6) (w 0x294c18e8ba08b63 0x194a2d9c50f1802 0x1ae43ac45b58dae 0x54a2e0c2d914ba)) (q (w 0x3222e1c59700ae 0x112c5cb45c9801e 0x1766596859e8b9f 0x30422f9c14f13c1) (w 0xc7455245f981f2 0x86453c8b2315b6 0xd1419c82d88bfb 0x180e28789a48bff))))))))) (q (q (q (q (q (q (q (q (w 0x119a302c7230705 0x1b843b5469d8bfe 0x100c55289a50d5b 0x1e6e24f859e8f1f) (w 0xd3c237479d823a 0x12bc25a80928f3f 0xe145d181ae8127 0x1e9619d80d08f43)) (q (w 0x265c008800f1059 0x1eae24884ea8f53 0x1eb650f849d09cd 0x1944326831b0521) (w 0x187e350861e8f5f 0x1a86274802b09c1 0xe023d9c49d09c1 0xc7437347c7979e))) (q (q (w 0x1f2e6008a530f93 0x2c522e1c5c31365 0x5442cc47cd87c2 0xd5c2f947cf896a) (w 0x1f5e36c8a7c8be7 0x223a3f0c6db0ecd 0x49445647e381f2 0x1a7657f869c8fcb)) (q (w 0x1d643e3815f06fd 0x4d23f9c71b0e3e 0x8e41c8413580d6 0x11ec35586248fef) (w 0x494211838e8ff7 0x200602284aa8ffb 0x2f84401c2790721 0x20163e287c10f22)))) (q (q (q (w 0x14be297852d0c75 0x201e039807d1051 0x1b42404c49f0999 0x111c1d1480d903a) (w 0x34c01280d0901f 0x205613e83a2804b 0x172e2e585d11119 0x1a3425982850541)) (q (w 0x1746172824a8543 0x2f12011c7310045 0x49456048178d06 0x121c07e858e903b) (w 0x2476366863c9147 0x24ce32285450985 0x17b24cdc0e3033d 0x18622f6c5f109f6))) (q (q (w 0x4440c145f18ac6 0x100c57849cf8106 0x1ac43ab49df934a 0x10dc399893893ff) (w 0x286639b8b609273 0x287e39786d30a75 0x166a52bc47d099d 0x2d1253ec5a3027a)) (q (w 0x1acc3884a838096 0x2bc635286249583 0x27aa58ac1430b35 0x1b6c5c684670df6) (w 0x192c14a4b239586 0x60a5a2c0590636 0x50c2ce4b6180f6 0x2f1632286e696fb))))) (q (q (q (q (w 0x2f3e5ae89a508d1 0x2fbe470866311d5 0x122a3f9c7f317b9 0xe92245c7830fbe) (w 0x16fc5ec4bdd886e 0x18ba5f9cbd108fa 0x23ba5fbc6b504be 0x18743174bf98ce6)) (q (w 0x2dae18e8b6a980f 0x305e1d1826b1749 0x1ccc611c43704e9 0x30be3018b22984b) (w 0x2cca5eac47d17a9 0x30c614586e114be 0x317a619c0550529 0x1ee43f84c3585ca))) (q (q (w 0x1da45b58a7e9873 0x1192622ca290ed6 0x2c82623c219066e 0x10b45104b2180d6) (w 0x313618782949897 0x1c42625cc4b1539 0x8c45974c4f8aea 0x2a8e2078aa2965f)) (q (w 0x163a628c11316d1 0x15d430c4c5388fa 0xe3262cc5a118ab 0xee44fa4c5b8472) (w 0x2f5e0fd8bd693eb 0xdf41c0835b0191 0x318e07b816098c3 0x3e4632c5cd0b1d)))) (q (q (q (w 0x31ae36d876a98d3 0x31d63b5831f03bd 0x184a63cc1e31821 0x185a63dc5750b42) (w 0x168c2cd4c7d8af6 0x1932640c11d18ff 0x12c639786df0962 0xdf205fc0bf03bd)) (q (w 0x1d92641c3bd04b2 0x26b2642c72f0da6 0x1cd400f49ad8146 0x323e36c876a990f) (w 0x324608183e906d5 0x1d72649c679099d 0x22c0bf4c95881a 0x327636f8654992f))) (q (q (w 0xdf24f3c73513cd 0x58264fc2590772 0x1a843d94ca181f2 0x1cec20587588f67) (w 0x4942414ca38e52 0x328e35f8ca2994b 0x2732653c73b147d 0x32b62098cab8bca)) (q (w 0x1da2657c5690c31 0x185a1eec3dd07ae 0x15c2cd4cb18452 0x12ec2cc4cb38b2e) (w 0x32de1f5875e996b 0x5920a6c14d0b3d 0x1f243b44cb980d6 0x1ca44ff47c98eca)))))) (q (q (q (q (q (w 0x32ee38d8cb293ff 0x18525a8cb510eb9 0x1ac44d84cbd845e 0x1a40b349b18e52) (w 0x39a660c0f9197f 0x330e09c810b06b6 0x1c322d8c6b10b61 0x50465a4cc58622)) (q (w 0x28560418a14996b 0x18ca4f6c14113d9 0x1ca459f4cc78c3a 0x33262f1861a967f) (w 0x1daa665c7410b79 0x12cc3294ccd8a82 0xbe43644ccf8e6a 0x334e1f5836899a3))) (q (q (w 0x1a4a66ac5650e1d 0x1b643834cd78532 0x336e261859699b3 0xe4266ec2870579) (w 0x1cec57a4cdf823a 0x338e2ba84ea99c3 0x4fc672c0770301 0x33a639c83aa99cf)) (q (w 0xe9a675c30b0da1 0xcc0bf4ced850a 0xf3c3ae4cef8056 0x1ce40268b7c99e3) (w 0x33d6045818099e7 0x18ea179c2f304c9 0x11241d54cf78cc6 0x159c3eb4cf98e66)))) (q (q (q (w 0xce45c647d789ee 0x33ee3588b3f0e12 0x3c00580111045 0x110c5f34cfd92ca) (w 0x33fe39a859a97cf 0x34062f1809d0361 0x340e12c835906fd 0xafa4f8c33113e1)) (q (w 0xe8a682c281066a 0x1342634d078e6e 0x342627084eb0a8a 0x29a2685c72f0c99) (w 0x1cbc3294a698e6e 0x992687c6d31a1b 0xc3c15e4d11806a 0xde652e83790582))) (q (q (w 0x18ec31f830b04f5 0x2b8e30e8ae29a27 0x345610481f5106d 0x30b2527c207149d) (w 0x444334c2d843a 0x345e43b800b001e 0x264268cc5db146d 0x2e2268dc6630ce6)) (q (w 0xf3c16c4b899452 0x34763ad875705f2 0x11ba68fc0ff12cd 0x1ea20d6c37d035a) (w 0x318a3d4c9970016 0x12cc573499783c6 0x2e745af86651322 0x168c2cc4ae78cae))))) (q (q (q (q (w 0x1b0431a4b5f8286 0x29fc3d48261092a 0x2b8a690c7150e82 0x15243734ae38cfe) (w 0xd6c3ee4d23863e 0x334e11b8cd29a4b 0x1d40408ba90fb9 0xe0406f87dc9a4f)) (q (w 0x1f740888b689a53 0x34ae1ab813f026e 0x2de240ac4331029 0x11f44634d2d8472) (w 0x2312697c2370c52 0x8e40d14d318b4a 0x54450241a3846e 0x18f4366870c940b))) (q (q (w 0x15e461b88cf0d4a 0x235441c86870d02 0x2fac191832b0652 0x230442e81a3118a) (w 0xebc1d683b11176 0x2faa699c6570472 0x34de46a8d358656 0x1f7269cc6a7186d)) (q (w 0x8dc5774d3b8506 0xaac552837e9a7b 0x230459988d304fa 0xaae1ab8d330eea) (w 0x1a1c69fc77111a9 0xaac45d81a3118a 0x195c3968d2b10ba 0x1dd44608ac71a66)))) (q (q (q (w 0x34a63e38d288557 0x34ae11787731195 0x2cac0f08ca110ba 0x2a9443f828b0d22) (w 0x2ccc46388d3080a 0x2b1c08e83571a66 0xaae15587751182 0x2ccc3c586470529)) (q (w 0x1541558d290e2a 0x2b1c1ab8d331666 0x119a155c7751182 0xaac13e82ad154a) (w 0x1dd446084371666 0xaae1ab88d31a66 0x2db42878b3f0061 0x1cac1ab88d316f6))) (q (q (w 0xcb45f540318e76 0xaac61288d6855b 0xaac01888d68c8f 0x230432b8d370532) (w 0x1b345c44d298c8e 0x1a04467863d0a1e 0x68c19588c511aa 0x34a41d8885d17d6)) (q (w 0x235c32b88d30472 0x191e32388c10556 0x234c12c8b7b06fd 0xaac46b872b06ae) (w 0x2dec4f54d29875e 0xaac46b872b11a6 0x34a446686270d4a 0x22ec1d78657046e))))))) (q (q (q (q (q (q (w 0x4445d942ab8c8e 0x4dc3ee4647875e 0x1dd44604d29827e 0x235c13e8aa51a67) (w 0x204323837d057a 0x234c694811104ae 0x235a323c3af0556 0x1cac5528d299a66)) (q (w 0x2dbc469838306fa 0xebc39983570c8e 0x34cc1288b769a67 0x34ce1d7864711a6) (w 0x34de08581110fb9 0x191c1d382831a66 0x191e1d783570e66 0x96416c861f07b1))) (q (q (w 0xdee469837b04a2 0x235c3ba8ac71181 0x1740b343d98e56 0xbac46082c103f2) (w 0xb641ec837f154a 0x43443f837b0882 0x191c42e82ab11a6 0xa144cf8b6f01d2)) (q (w 0xdee1d78357074e 0xb6417583d90f8d 0x95c01382c10882 0x267c141837b0fba) (w 0xd5c46983a716de 0xaf21bdc3af0556 0x28a21ecc257004e 0x1f7402482bd04a2)))) (q (q (q (w 0xaac469839f07b2 0x235a699c0df075e 0x7e40b04d418eea 0xd2c69f88d69a87) (w 0xb046a188c1030a 0x95c089802710fe 0x34cc1d180550fba 0xd5c1bd811d01be)) (q (w 0x191c42e83af0556 0x231a0c2c73301d2 0x38c0aa437b8b06 0x95c15c4d338506) (w 0xe8c0a483110fba 0x2814155827d16de 0x34fe1ab8739075e 0x2a9c0b080f910fd))) (q (q (w 0x7b412b88c706fa 0x53c0a4889d0fba 0x191c42e88d3023a 0xd5c39c83af140a) (w 0x6141bd88c91a7e 0x6145d98d408c8f 0x1cac6a04d43875e 0x39c1eb82d91566)) (q (w 0x191c4cf8d430fba 0x232439c8a051a7e 0xebc1ab88d306f6 0x38c69d4647830a) (w 0x10b41ef899f0746 0x1c5412b825105b2 0x2a941c0837d0e26 0x6141d7835711a6))))) (q (q (q (q (w 0x2cca0c2c6471182 0x191c460818504fa 0x1daa0c2c357075e 0x1ccc1ab844716d6) (w 0x28160d188c48c8f 0x203a582c28b1609 0x2d52407c7370516 0x2b9c46288cd0966)) (q (w 0x2b9e33a86790cde 0xaac32984b31409 0x2b9c32383b110ba 0x22ec46487390516) (w 0x2302155c6e1030a 0x22ec33283ad1a6a 0x1fa440f4653830a 0x18f429a86d10956))) (q (q (w 0xc11c81a30c7e 0x19941d8885d058e 0x233c32981851176 0xaae323837b0556) (w 0x2322323c61d0045 0x8b4069465386f6 0x29fc39347e98af6 0x12cc31f88ce903f)) (q (w 0x34a2502c239093e 0xaac4698aa514ba 0x1dec01888d48557 0x2b7c5bb4031830a) (w 0x27ac39d82f5147e 0x1f1c1bf838111a6 0x232c1ab82ab0e56 0x1ccc1e641858062)))) (q (q (q (w 0x1df446b88d50557 0x23521e6c8d30eea 0xf3446087710a6e 0x168c679818095bf) (w 0x232c0a1822f1a6e 0x235c018818501b6 0xeb41bd88c915be 0x32ca018c3cd1182)) (q (w 0x150400540db8e62 0x4e40b687dd0c32 0x34742f085db1366 0x1cec5298275063a) (w 0x34d20c2c8d30e62 0x1cd43d743cd8cea 0x36c395818495bf 0x9643588c06830b))) (q (q (w 0x19b433188cd119e 0x3002573c6570e56 0x33ce62d8c07883a 0xdf41c082f514c5) (w 0x9d418e8a5d13d6 0x1cc439588d314a6 0x6160c280db1a6e 0x233a531cd2f1199)) (q (w 0x298c33f8d299a5a 0x34be0c288c90cae 0x230402e89cb1139 0xf34645811d0262) (w 0x232411c88bb0722 0x272e01888bf030a 0x47409889c51139 0x23140458391138b)))))) (q (q (q (q (q (w 0x8e446a89cb1a5e 0xc445f81851192 0x34a446249cb8cae 0x34a632b868d0d06) (w 0x2714697c05d1915 0x34a469ac8bb0fee 0x61446486571396 0x23224e5c031117e)) (q (w 0xc445f81851a6a 0x85c69b817c9a53 0x4c44e2889d00ea 0x271601888bf023a) (w 0xc469ac7f7117d 0x6144648d29138a 0x17843638758830b 0x297469b8c60938b))) (q (q (w 0x34144a484eb1a53 0x233c46a85750116 0x19b432d8669118a 0x6144e5872b11a6) (w 0x2d3404583789a77 0x2b9c31788c5169e 0x96439588d30d62 0xa041438d2886f3)) (q (w 0x22c30e82bd0c66 0x19cc33088c5119e 0x233412c837911aa 0x272c39588d31a76) (w 0x29746304379830a 0x1c1c69b862d0dae 0x15d430e89490d62 0x231446788cd11aa)))) (q (q (q (w 0x19e4332866f0cea 0x272c0c283791176 0x18620c2c72b11a6 0x20e41bcc22d0af6) (w 0xf345f588d50652 0x1b5c2d882d89293 0x18bc383837104be 0x23342ba861d0d62)) (q (w 0x19bc46a88c5119e 0x195c33a86790cca 0xeec45d88c11292 0x1cac4698185077a) (w 0x25263978768830b 0x231c2d185831191 0x4ac4644185830a 0x217411c8cf30722))) (q (q (w 0x61601888bf030a 0x22fc4e5ccf31191 0x4ac1c84ae78062 0x22fc42e8ae718c3) (w 0x2b0a573c2390062 0x34a63698cf38e5e 0xca4413879700e1 0x129c1528beb0da2)) (q (w 0x1994696863d0c7e 0xf3446a8d29119e 0x316c20e8c011192 0xef41dd88bb1182) (w 0x411c8ae702b2 0x22fc16382370006 0x1dfc46540018062 0xd2c34e4071830a))))) (q (q (q (q (w 0x234c2038467167e 0x2302000c0010e56 0x1cec20e800100e2 0x601888bf18b6) (w 0x2352038c41d18b5 0x61446580010ef6 0x61609587f68003 0x233a00fc61d003d)) (q (w 0x1b343b544a78cca 0x1e5e28f84988d3b 0x3502413c22f08d9 0x24743b54ae78002) (w 0x5ec11588389a5b 0x322c08e805d00da 0x23041dd82390722 0x34ee01888bf15ce))) (q (q (w 0x23543c7822f179d 0x234c3b987711196 0x23041dd800111ae 0x34dc693478f95ce) (w 0x2a9468182d89a4f 0x18bc14086b51a7f 0x18741dc82590572 0x233445d834b0e5a)) (q (w 0x19cc336867911aa 0x2b9c46088d30cae 0xae41408d3e9a83 0xee4469834b0d6a) (w 0x9643178ae71182 0x34fe33f861d0e5a 0x2a0c0158c470119 0x1b2452d82d30806)))) (q (q (q (w 0x18bc319851f1a7e 0x1cb430e867f04b2 0x2274264873511a6 0x316c20e87f7024a) (w 0x40d188bb0772 0x1e3c42e8031117e 0x296e57388c11a82 0x2a941bf8b351a49)) (q (w 0xae416082870502 0x2b9c46083b911a6 0x350452d8a629507 0x16d614085b494b7) (w 0x2a22531c11d0b3d 0x1b4c3268b4d04a2 0xd2c69f85b5154a 0x12cc39a800111a6))) (q (q (w 0x1a1457388c10772 0x34e22daca5b118a 0x446b88cd0cd2 0x123c19e86c8988f) (w 0x96431786331506 0x2354623872d0c3a 0x230400086850b6a 0x16d652d88c515ce)) (q (w 0x107441c821903bd 0x122462d82ad113a 0x19443d7805500a2 0x19d4623861d0cfa) (w 0x2b9c460823911aa 0x22fc3c7885d0e6a 0x296c46284b30062 0x8c156c5b51176)))))))) (q (q (q (q (q (q (q (w 0x2e023d7ca5b118a 0x19bc46585a11a5e 0x1ebc30e88cd0036 0x12cc2da88bb055a) (w 0x1e3c42e8a5b118a 0x61445f42ad8b22 0xab432941858062 0x1cb41fb8d02855b)) (q (w 0x7dc0b345b58772 0x43b888d68f1f 0x1cb403a8d268f5f 0x296e57388c10772) (w 0x59c3ee81e101c1 0x38602e80e9004e 0x2ea45a78b490fb9 0xae4160804b0e5a))) (q (q (w 0x27c43d788d50d12 0x23041dc88d30b6a 0x2272541c25915ce 0x22fc3fb812501c2) (w 0x9c3ee80df0062 0x217418b83191506 0xae40258a5b052e 0x1ebc46a86890582)) (q (w 0xee412c85b513e2 0x2b9c460803111a6 0x86441c40e1855a 0x322c191806908ca) (w 0x1fdc092889d17d6 0xc445f8ae71182 0x119615688cf0cca 0x1a441c821916c9)))) (q (q (q (w 0x494552889d1916 0x234c3fb8465023a 0xc445f8ae71182 0x22ec15688cf0cca) (w 0x34ec698446581c2 0x1994645805d02fe 0x27b23d7c2ad119e 0x132c46287dd8b4a)) (q (w 0x231c43f85d50b1e 0x1ebc0748d37021e 0x322c31f837b1192 0x235c11c87f7023a) (w 0x199401888bf0002 0xab446780e11176 0x217403884648997 0x1c601888bf0996))) (q (q (w 0x12ac3f587db0855 0x316c31e863f0a6a 0xb1c00182390912 0xeec42e8185059a) (w 0x22fc57388c100e2 0x38445d86650062 0x21740d182ad119e 0x22ec33280710776)) (q (w 0x233c57388c101c2 0x26945854031855a 0x1c65e78b5d154a 0x12ac3f385850f85) (w 0xc2c888c708fa 0x18a461b86ab11a2 0x14d400088d7046e 0x233432d863f0c7a))))) (q (q (q (q (w 0x8e415688cf0062 0xe52886d08003 0x2912000c0010ca5 0x334c45e4031886e) (w 0x1b6466a40e18002 0x68e5f588ba830b 0xe8a156c2530581 0x2aec42e42c786ba)) (q (w 0x10ae53989f0859b 0x34f2232c5a713ed 0xbec36344898cda 0x8dc1b644cb8a4e) (w 0x1d6a29ac001117a 0x40c1f0887f0bca 0x22f411b836d06d2 0x1b6c5c646538002))) (q (q (w 0x1cec67d8b3f0d57 0x1ebe469877b11aa 0x235439984371645 0x1dfc460877b076a) (w 0x1cdc58247db91a6 0x1fde17786c68fd7 0x20e645f823919bd 0x196c46289e7119d)) (q (w 0x20e42cd489d8cda 0x231241cc37b1192 0xdec4648d3d140a 0x20e40a1859d113a) (w 0x2334389837b1192 0x34d241cc8c70e52 0x279244ec11d0286 0x4e44f348d18c3a)))) (q (q (q (w 0xdec44e88c893cb 0x1cec32988c6913b 0x166a4f3c77b1196 0x232446386530e36) (w 0x279c46a465386f6 0x1f6c32988ca93db 0x301c41c8c5b117e 0x194e44e837b1192)) (q (w 0x23043d784891199 0x231c2d188cb0efe 0x232432985a5118a 0x88423547af86f6) (w 0xf8419184511182 0x3fc4634451883a 0x22f4465c5350fb7 0x1ebc42e89f78002))) (q (q (w 0x281635c875c8f5f 0x291635b856f0e21 0x23144668489118d 0x29463d786850cfe) (w 0x21fc46083231495 0x231c08183cd0546 0x445e82370472 0x22ec3d785350cae)) (q (w 0x230252dc8d514a2 0x22ec52d83b5079a 0x279a1e6c8d514a2 0x11440d149e79072) (w 0x21fc4668c5b0cfe 0x231c46281030912 0x22fc1b489e70b4a 0xdec4648237079a)))))) (q (q (q (q (q (w 0x14d432b8001117a 0x21720d1c7af11aa 0x22f429a81a30fb6 0x169441c41a38002) (w 0x23244f687290d1e 0x21740d187af06f6 0x17845a841a393ee 0x14d61bd89ca879b)) (q (w 0x1f6e1bd87311191 0x233433d85d9119d 0x14d445f81430912 0x68c3d786570472) (w 0x231c2d288c50fb6 0x68e329837b1192 0x68c244c8cb10b9 0x288a0d1c001117a))) (q (q (w 0x68c46b4535881a 0x316a070c0e10347 0x316c45f445188a2 0x11ac237841d0766) (w 0x176607088c10696 0x287c45d84a717d5 0xf8423585d90646 0x234c62d8369083a)) (q (w 0x230400088bd046e 0xd742ff44a781c2 0x10dc0a1846d074a 0x234c25388bf076a) (w 0x232439880e11182 0x23040d18d2b06f6 0x445e848901c2 0x2c3457e842a86f7)))) (q (q (q (w 0xda2215c8d316ea 0x10ac45f8c5b16b6 0x10ae00088bd046e 0xda419183e108dd) (w 0x8dc11c86750546 0xdec46a8001117a 0x122421588ba8913 0xa8a215c89d0442)) (q (w 0x22ec45f867508a2 0xda421583bf076a 0x2b4c43f82370472 0x445e837b11aa) (w 0xb340d180e11182 0x64638001117a 0x2792070c5a11881 0xebc5d941a38b4a))) (q (q (w 0x8e632d863e846f 0x2c2166c65b0c79 0x1cbc40b437b8cb6 0x11463968aa28857) (w 0x2852244c7290b61 0x1a0c68244a78b4e 0x17661138d008b63 0x2342329c72d1a05)) (q (w 0x1cec5ca47af8cfe 0x205e32d86268fb7 0x2caa281c5030fad 0x19c461447d7875a) (w 0x1636397858c9073 0x1fca3e5c7310f95 0x1cdc61847f38e26 0x21fe3908d2090bb))))) (q (q (q (q (w 0x6b244ec6691885 0x1cac2e041ad880a 0x56e398815a8b83 0x46a45dc7331889) (w 0x2f8a08bc1170012 0x13f42c6411b8cbe 0x1636223885c89fb 0x30ba2d9c7310b65)) (q (w 0xcc3d6485d8e56 0x19bc4c248bd89ce 0x90c31448bf8cca 0x172600885c89183) (w 0x21a2462cb3917dd 0x242a463caf714aa 0x196c46048c9987a 0x1d7426581b89183))) (q (q (w 0x1c4c36f87649197 0x2c452c48cd8e2a 0xda418183cb01b2 0xe341c882a306da) (w 0xda2181c00104e6 0x9cc18182a305be 0xb7c00b836c85bf 0xa9408d869b05bf)) (q (w 0xdb2181c2730cbe 0x424548cf8492 0x24109819e8917 0x2e8c13381b70372) (w 0x1cf42ef8a1691a3 0x185c2ba85aa91a7 0x1ccc63b48d58c2a 0xc1e183863c91af)))) (q (q (q (w 0x6fa4e5c4a30c75 0x1ccc39341bf9312 0x10443ae49898e76 0xf413d44118d72) (w 0x11ec354862493cb 0x1aa6398859e88f7 0x2d82127c2dd049d 0x42c0be49e78222)) (q (w 0xc6c15b49ed8272 0x262c336895693ef 0x1b846864a159772 0x1dcc3bd899c94a3) (w 0x20dc0ff887c94ab 0x7a40f9883483ff 0x1a7c57541ff83fe 0x210a52cc72f0caa))) (q (q (w 0x214c007800b0022 0x15bc2f1861690a7 0x29ce2b1861694b7 0x2a0e1d982851665) (w 0xe3c1c680410265 0x15402c85989547 0x12402685989577 0x1cd4259859695cf)) (q (w 0x76610d81d895d7 0x2bde2b885690015 0x2c165c786bf0ead 0x9ba585c1ed02c9) (w 0x45fa426f8002 0x1e0e0008782961b 0x1e1a002c0010009 0x45e947878002))))))) (q (q (q (q (q (q (w 0x1e4e00087929657 0x1e423c4c0010f11 0x43e247918002 0x1f0600087c08f8b) (w 0xb3a3c6c0010f19 0x464d42cf8002 0x2d6e0008c6696a3 0x1f625b0c00118d9)) (q (w 0x45f047d98002 0x600088049703 0x201648b865b1231 0x9ea00fc67d003d) (w 0x36405887910f7a 0x25b412188e481b3 0x25642ad885684f7 0x9343c887ba972b))) (q (q (w 0x2c00789229753 0x13d24bfc97f0022 0x2bf45804bb38f26 0x217c4f48a069603) (w 0x21dc2994bb9889e 0x2d444354bcf8a1e 0x3a42af863f0952 0x205c11d8245070a)) (q (w 0x1cc4431886d04e6 0x197c5e7871f0e66 0x180c6948bb910e6 0x274c2df887510ee) (w 0x101c39589eb0d4a 0x1dec43c4bb990e2 0x1cec59f8bb8979f 0x2f3c4374bb9880e)))) (q (q (q (w 0x8942354bcf8bb6 0x2f862c1886a97a7 0x9d43988beb90da 0x2fd63988a5297df) (w 0x1dec4374c0797d6 0xdfc1ad85c31652 0x1d8c5f0886d0e76 0x1cac4f582f5180e)) (q (w 0x21e421b843d080e 0x2fbc4d28ca31772 0x46c43945c390ee 0x27a45e78d170dbe) (w 0x21c460386cd0b86 0x10dc4d288631946 0x27ac2918bb917de 0x21dc395840713a6))) (q (q (w 0x40c43545c3889e 0x5242cd487790b2 0x2b0a594c73913d3 0xa415c46ab8d56) (w 0x1c8c5204bb9857e 0x7ac0fb887c9483 0x2f8607b888c979f 0xec45b74bef81fe)) (q (w 0x2aec57389da980f 0x130c2cc4abb8282 0x2640654c2999fe 0x11aa617c07b066e) (w 0x273a618c2f905de 0x12fc3284c378776 0x29b261ec735050e 0x29b61d08a1104fa))))) (q (q (q (q (w 0x310608883b116d1 0x24da622ca290edd 0x2eca623c77d0ee2 0x1cdc6764bb388f2) (w 0x319e095838e98b7 0x25ca636c1030b1d 0x16fc30a49738b06 0x322e33d864e98ef)) (q (w 0xe9a0a6c4bf0299 0x1dcc4bf4c9b8286 0x259266ac5a319a7 0x9cc153496592e6) (w 0x337e139838c92e7 0x33b613981250725 0x59267dc1eb1821 0x3fc0b14d0183d6))) (q (q (w 0x341623b858e9a07 0xe92690c27318c1 0xe8a692c3a31866 0x2561ab80951866) (w 0x18b2619c72f0ecd 0x163a688c62f1a22 0xd5c1d1436786ce 0x34ae39887649a4f)) (q (w 0xaf234fc69f0d46 0x336a351c08104ae 0x12a431f4cdb9966 0x34c620e876a9a5f) (w 0xe8234fc69f12c9 0x53c2cf49658286 0x1c4c38f837e9a6b 0x34e603782a89a6f)))) (q (q (q (w 0xda269dc0590985 0x1e443de4d3d8476 0x33fa689cd130f7b 0x4840b04d3f827a) (w 0x18a42e886249a83 0x350e3dd824a8ba3 0x18a22b0c7f90ac1 0x1152243c245090e)) (q (w 0x1bc269445587c2 0x1f0413887888ff3 0x351e1d7899e9a8b 0x1d9a44ec47d1139) (w 0xecc2364d498e62 0x4ac01e83909a97 0x18542bb85aa9a9b 0x10d46a54d4f8c2e))) (q (q (w 0x32562f28c949a97 0x34a6a8c26b0725 0x1c4c3ac40898112 0x34be13c8d2e9aa7) (w 0x3556184830d0c79 0x2a8e55180050f61 0x29c264bc5a5192d 0xb7c1524a7188fa)) (q (w 0x169467a42df8486 0x355e082878899eb 0x27326acc23b06d9 0xc6414a4d5b87c2) (w 0x112418cc1df00a2 0x21f26aec21319f2 0x31f26afc88519f2 0x1ffc2eb4d618436)))))) (q (q (q (q (q (w 0x1cbc52945d78fda 0x235c45b47ed8da6 0x1ffe3be8b9b123e 0x358e36984490ed5) (w 0x35962ee85e30609 0x2cca6b3c0551665 0x23544654d69875a 0x22ba6b5c2290bca)) (q (w 0xaaa6b6c2110452 0x9cc5d342ab8d3e 0xa9412782a6974f 0x35be3b988f0849f) (w 0x24226b8c77511e9 0x35ce47988a111ae 0x35d612183e906dd 0xb3e1f982cf0fa5))) (q (q (w 0xeaa3e9c01111ed 0x10346b54d778e66 0x71c2048b969ad7 0x35e63b88906838f) (w 0x158c2bb800b0159 0xbec35e873d0b56 0x1d6c30b81b90c2a 0x179464a840d0e52)) (q (w 0x1f4a056c69f0452 0x27323e9c00b001e 0x1dcc4844d7b881a 0x2164653887a9afb) (w 0x22ba653c86110de 0x2dda6bfc915166e 0x2f426c0c69f0762 0x170c43d4d83881e)))) (q (q (q (w 0x1a1c3884d8590c2 0xec45134d878d62 0xec451d4a27821e 0x24044d889069477) (w 0x101c2374d899212 0x36363bf88f49b17 0x19425eec3b517b9 0x10cc16c4d8f851e)) (q (w 0x364634f83a5085a 0x28ea00bc017030d 0x89c63e418786ae 0xeec1178d8a9b27) (w 0x1b4c30e8d0a9b2b 0x1ccc5ee4d978cf6 0x2e2634f8b8897bb 0x1fc2514c69f1451))) (q (q (w 0x35da2e2c5d30b8a 0x1a1c31845d39452 0x28a413a4d998d62 0xf941b44d9b8e66) (w 0x414120836c9b3b 0x36861dd837c9b3f 0xa5264cc3bb1931 0x179444b4da380a2)) (q (w 0xf3c5004da592fa 0xbc438e8b9714a6 0x1ca43438d990c5a 0x1a7c39d8b3f0d62) (w 0x77c2a4876e9403 0x31562d38c549b33 0x24b2179c02d05e5 0x1a726d3c917184a))))) (q (q (q (q (w 0x17944bd469d883a 0x1c4c397875b112a 0x322a6d4c73b0ed2 0x322e397861d0da6) (w 0x1902579c73315e5 0xaac4ca4dab84e6 0x12b43e94dad9236 0x362448385db0bc2)) (q (w 0x21ba3e9c69f11fe 0x309447a4d7f9afe 0x85c62a4daf91e6 0x36ce64589949b63) (w 0x36d64c789870efa 0x36de39786e114a5 0x19ec3164db994ba 0x27346dc892e9b77))) (q (q (w 0x36e634f872b13a6 0x36ce4c38db3131d 0x294c36986df0f51 0x18746dd4dbd8e5e) (w 0x26f448387291b77 0x26924dec9011206 0x1a7c16c49a58d3e 0x24fe34f893e85b3)) (q (w 0x24ea4e4c69f1391 0x1a7c444493b8d3e 0x2a0634f8a809113 0x1002544c69f1511) (w 0x1a7c55344018d3e 0x2a9634f8aa4954f 0x2c5a57ec69f15f9 0x1a7c3eb4b178d3e)))) (q (q (q (w 0x288634f8a208faf 0x2e1253cc69f14f1 0x1a7c5c64b858d3e 0x297634f8a5c971b) (w 0x2dea5d0c69f1741 0x1a7c5bb4b7b8d3e 0x2b6e34f8ada96ef 0x2a508c69f1421)) (q (w 0x1a7c1c3400b8d3e 0x2b8634f8ae0870f 0xcda50dc69f1435 0x1a7c00743378d3e) (w 0x4634f8010801f 0x14ea2d9c69f0b65 0x1a7c2e0453b8d3e 0x14ce34f85328b83))) (q (q (w 0x21724efc69f13bd 0x1a7c591485d8d3e 0x17f634f85fc9647 0x1c22ffc69f0bfd) (w 0x1a7c30140718d3e 0x287e34f8a1e8c07 0x2c3a49cc69f1271 0x1a7c0494b0f8d3e)) (q (w 0x22ee34f88ba8127 0x312a597c69f165d 0x1a7c68e4c4b8d3e 0x27c634f89f09a3b) (w 0x172257bc69f15ed 0x1a7c58045c98d3e 0x311634f8c449603 0x2a7a617c69f185d)))))))))) (q (q (q (q (q (w 0x1a7c3554a9f8d3e 0x1a7e34f8a6c8d57 0x2be2536c7731331 0x10f43b584690dc2) (w 0x37062028c6e9b7f 0x370e110822f1121 0x23da6bfcd7f11fd 0x2cdc43e4dc58016)) (q (w 0x36bc4844dc7910a 0x2c00888de9b93 0x373651487689b97 0x444154dcf8e66) (w 0x374e36f8a529ba3 0x3c4864dd58e5e 0x36f46ebc00b0022 0x20d26ecc5db0bc2))) (q (q (w 0x86660d82190422 0x343a60dc77110f1 0xcc457e4d0f8d06 0xecc21b846d08d2) (w 0x100c4d24ddb8452 0x377e236846f1bbb 0xcf455289a508d1 0x338a6efcddf0662)) (q (w 0x26926f0c08b0d1a 0x3c6e24de38d6a 0xcf44d24dc58022 0x18ba6f2c46908de) (w 0x379e34482550d6a 0x370a02fc05f09a1 0x1dc44844de98206 0x37b635a86309bd7)))) (q (q (q (w 0x2e5a6f7c68904aa 0x37ce3998df19452 0xe0449d835913e1 0x24ee395840706fa) (w 0x37946fac3fb13e1 0x281a6fbc215141e 0x444084df98c06 0x27c423648118016)) (q (w 0x102c1fd8dfb934a 0x101c6fc4dfd9bca 0x37fe1178dfc9bf3 0x3806394840d1955) (w 0x286c2da873f1389 0x27d4198850713e2 0x271639584071b16 0x11bc234842d13e1))) (q (q (w 0x2e344f88bcc93eb 0x31aa5e6c9f507f6 0x380e52e8d8b8896 0x381638f8359175d) (w 0x1ca452986f91195 0x1cec3ad875d0e26 0x1c4c4f74e078c2e 0x382607f886293df)) (q (w 0xf7c1d181c91a65 0x1ccc34f82d906ba 0x331e33f8cc69a67 0x3746005800f1ba1) (w 0x382e225844305b1 0x383643780ff11fd 0x383e2d3808b1755 0x3782708c2031069))))) (q (q (q (w 0x348c0ef4de18b4e 0xb6439784430ed6 0x112c63a4e139742 0x21e407f890698eb) (w 0x216408188609c2b 0x31d47094e17950a 0x384e3be88ee98eb 0x313a70cc4010eb9)) (q (w 0x177c4bf4e1b8d1a 0x100435c8a230eba 0x26044488a290db2 0x10047034e1d888e) (w 0x380e70189d09c3f 0x38861dc82291bbd 0x331a711c77510c9 0x360a712c72d04b2))) (w 0x2a9c505445188a2 0x505c4471452 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150190451166623586725042732548100),(1,33854018603825024171868206),(2,220453289377796),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,468396903785209861),(13,8412530502476195242009),(15,9076870067985376272585),(17,1085494518957662409),(18,7674638256168252850309),(24,8892199939423438446752),(47,3837283095438648549383),(48,3837283095438648746009),(50,58830852235300),(56,1085473625417883808),(68,62871559003799853940744334),(72,16778977470),(73,8043748802220925706372),(74,4990042273254063587134293620932776),(86,626466879183574066222173716628),(87,1067447680156934276),(88,57181517045767),(89,7932964710997578661918),(95,7637807826662960914582),(96,113260906021007),(100,108312969494662),(108,2109625630750062357844845605855236),(109,14497276039),(112,1013428127148531847),(114,100067639189659),(132,328785314934104084),(139,98966516727957),(141,495452590638030889),(154,3837359656632179695633),(166,1108012516355858567),(171,963870386419851397),(173,9224444011776878903463),(174,139104060186805),(175,76473450488747290592059524),(194,1085495067438293168),(195,824258248752439446),(199,1126020867819806867),(209,1040449724912705683),(210,9335043396581295685780),(214,66800272805682562840428701),(223,1026940575633997924),(225,869298094525046960),(226,1085494518219350184),(227,9076883557890919751837),(236,8301750990182512992398),(255,711654512695975969),(268,725166955476254736),(283,9334876759545986842757),(284,56631627399206),(293,10773132750418941878276),(294,10773348923201055662084),(295,722988418703555085364703068164),(311,262474420308376188456381071364),(314,16980558014),(317,8412679160296561352741),(333,468429892825489476),(334,7932969250889076744342),(336,8892371093252916830377),(341,139104395649205),(342,70124486732196270763475077),(353,16175128766),(354,277331515939669833294834925612),(355,9076653871010986516646),(356,65893578449967793822720146),(358,60480052568102),(359,307041168638452088749129302044),(362,72846562326915467196104877),(364,12483674284),(367,262474724200294771623815618598),(377,98967322140813),(383,12885696596),(384,74356870862035935812698271),(385,3800484172986658922532),(386,981897982156210240),(387,468430989384081446),(396,69520245147285744533102742),(402,57181383303245),(403,16913006689),(411,106115355779217),(433,756683907134595081),(435,3394583752918373408805),(441,74357830281905344559374511),(442,9298285048309339881502),(444,1085491219751182481),(445,56631627014151),(446,846777897163456660),(451,76472970675218802156044448),(453,16510730467),(458,1035932930072174726),(464,855785096552431766),(468,828761848849604741),(486,9335065929974206136480),(492,70124486754712069675851909),(493,1130533811484336284),(494,16510312603),(506,58830852235332),(512,139100905914525),(520,1139543211641315501),(525,1135011022027219100),(532,981902380337037398),(533,1085494518957400233),(552,4462585730052859261148631011664020),(554,851216067862069280),(562,8892344074403931488409),(568,108311694327940),(569,109411205955716),(570,124804368744580),(573,508963939276136521),(577,12818243606),(578,1139544862318100653),(579,468429892288323589),(580,1139543212245352635),(581,30225949719762040749342724),(587,125358017413317),(588,112163609419908),(589,125357748953220),(590,125358017388676),(595,8892362091551219982469),(598,139104731668687),(600,1044962122311262409),(608,963883583378350214),(609,1035941177416278150),(610,1035945575462789254),(611,1035945575865442438),(613,131957302001805),(631,30239321407495),(632,139104730144790),(633,139102649770006),(634,1837526928123871308),(636,112709740839044),(638,1085494517548261569),(639,113809252466820),(641,9298244508218461790415),(642,120406322233476),(643,1139511872942645421),(647,139104395632813),(650,16912228436),(663,57181517520975),(664,1139544860976062652),(665,135256105033900),(666,1139543210634780829),(667,132504104657077),(668,57181517635663),(669,1108018015457779889),(670,3837377671030823256069),(679,3837386668332527419400),(682,8892199942722308792465),(687,463926292258414633),(688,277330608876325199904686833680),(710,1040437629144195247),(728,8892371076208741654664),(729,1139543211305771167),(730,1031430430090764457),(736,9335178533707510620334),(737,1139516820744765464),(738,14610384314611744284750),(740,981897982156251301),(741,85770296369245),(743,1108018011229749407),(744,88255422209536210590040068),(745,824256599887757462),(747,307041169819187842248950251548),(748,8301958157414907936913),(758,138553499295900),(760,1013428677307343008),(761,968375087236817055),(764,3136194208104395808793),(766,869295895300268177),(767,132504104681649),(768,1085495069048963248),(769,1139543209829458101),(770,9261364504478491115668),(783,15436906723),(792,1062977070777794724),(795,837758051981418645),(803,1085494519158989001),(809,8449455565305607004329),(827,4169292949822187552793),(846,909375),(847,7010591510957923836054),(848,8560262142083443769477),(849,70124486754712069675884677),(852,14430027926),(853,9335160519309470974141),(854,15503704239),(855,13429788193594314162220),(866,1135039063399366828),(867,1080994217999302828),(868,1135039063399170220),(869,1135037413527748780),(872,1648379043718479918),(883,1080995317645164718),(930,9076897086833690108082),(942,139104060407996),(943,46733271146521),(949,1949886),(950,9298185943824139460677),(961,213856219611140),(962,7010483411371720622227),(963,216055242866692),(964,218254266122244),(965,869298094524981415),(966,1751958533056086060),(967,130618134431408136),(968,222652312633348),(969,224851335888900),(970,1108019663920128178),(971,130305551278212),(972,57181517258799),(973,135254359851079),(974,135254359203863),(975,8892199941622528737425),(976,40546078726349731936860903593536077972),(977,1026943867390058592),(978,72845455265533976401526924),(980,1080983771162443888),(981,70125667467949770584162437),(982,70126110225834137407783044),(983,8523427204579471057065),(985,70126110225837986101665990),(988,3252517),(990,162179173105668),(991,1751958535203831884),(992,1783483730447679532),(993,1769972933713313868),(994,1819512527466643500),(995,9002857885867424759941),(996,1126035162880852174),(997,1139542662556868814),(998,1139548161053663293),(999,972895730502393991),(1000,3350833),(1001,626472015457695093261796638772),(1002,3350845),(1003,1085473625350774944),(1004,32038895686789422668677150),(1005,9261130317297867784340),(1006,118210990121095),(1008,1126035162947633327),(1009,7895909072374262341653),(1010,7895918079571503816727),(1012,72846082459332233862955144),(1013,8781695141208258961583),(1014,16980517095),(1015,1824016129241759820),(1016,1783483732595425356),(1017,76473671809121789301661864),(1018,3187055),(1019,1080994217999302833),(1020,3837283095438514528281),(1021,563007134804582473),(1022,35737819144217),(1023,131945757851678),(1024,12027664488512367419431),(1025,56628539998215),(1026,1035953270835454006),(1027,7084310912915574169664),(1028,896273505820680260),(1029,80273342496875),(1030,1765472634030112814),(1031,1040432681274720431),(1032,8043708269822064246824),(1034,74356059178275094828277929),(1035,59380540940324),(1037,1026900988382969956),(1038,292764214899236889),(1039,9076897086830938538156),(1040,900800198816596040),(1041,80273342496852),(1043,8301904132363334844569),(1044,864771401797632064),(1045,1134987379439861884),(1046,1080944183911415920),(1052,3726625152843020312601),(1057,657604719426961424),(1065,981897982155816976),(1070,9335160519309470924981),(1075,684627416702812184),(1083,702645108310474773),(1087,75868950649410937341124720),(1092,8523251547150365327510),(1102,563012082606973001),(1105,454914145603756037),(1107,711649014467035166),(1117,101167352135852),(1118,70126110225834137407889544),(1119,126459138875433),(1120,463926291520200745),(1121,963850593599782998),(1122,126457260343401),(1123,900803498021822473),(1124,7932964725840985636894),(1125,626470203840285489743847989396),(1126,16443564239),(1127,55528894136325),(1128,310374907631947240924395466014091417723028),(1129,139102919237789),(1130,8892344074404803903640),(1131,16980041887),(1135,819735405523927094),(1147,810728206269186100),(1158,1035908187637710950),(1166,131398619684902),(1169,1008886589873487968),(1177,1076488417469587590),(1180,1139516820946346144),(1181,9334921797192333467796),(1182,569517707998462831072835338393),(1183,9335115471767653818518),(1184,55528894308372),(1185,47833118335007),(1186,3984965149812410720297),(1187,55529364168745),(1188,16779108542),(1202,7932955736791659626649),(1209,3837386668332997222408),(1215,1008926177124515936),(1220,1139544861311426738),(1227,238707824627228694),(1229,981886983952621719),(1231,9076653869361651949718),(1232,6936804533563372576901),(1233,6383316631413488566420),(1234,12953575596),(1235,14497276102),(1236,382835107532316694),(1237,125357748199465),(1238,4462669916623847844076646281920645),(1239,47832917008415),(1240,139104396026076),(1241,14497276054),(1242,118761685508249),(1243,56826191963905616159858828),(1244,1013428127551529110),(1245,32988905840665),(1246,626456903884949910397247062068),(1247,1067421288924741716),(1248,1139546511787262172),(1249,9297884160865784561694),(1250,76472859994754359898742944),(1251,833250047998459944),(1252,106115691282591),(1253,495453140528324681),(1254,139104597278908),(1255,65289410679069454651039877),(1256,139102986404021),(1257,139102986444981),(1258,1013430876934512799),(1259,977365238222061640),(1260,977365238222078024),(1261,64987179143083960426365063),(1262,137455463833759),(1263,7121303501147932459156),(1264,828762948696793238),(1265,76473561187228334476247236),(1266,10846928735012546469897),(1267,65288783476248604302254213),(1268,1108004270018846867),(1269,139104597409980),(1270,65289927187903518518485139),(1271,1112492474403037332),(1272,106115355779241),(1273,106115691282516),(1274,7121289990349184639136),(1275,72240106916522971331068040),(1276,1139543212245614780),(1277,139104060145843),(1278,139104663273524),(1279,1139548160853319900),(1280,1139543212245459140),(1281,626473226745224938660776386736),(1282,1139543211641372845),(1283,8892199942722308997289),(1284,968384434159108228),(1285,57732997112675917161013396),(1286,1139548159443738805),(1287,869295894964723865),(1288,828762948696899734),(1289,1013416029701980302),(1290,131956697792617),(1291,1139548159443640477),(1292,8523224525002509566087),(1293,9335151500565008490670),(1294,7896039713597162946600),(1295,132506654875825),(1296,105015844151461),(1297,1139543210634739869),(1298,8781695141206178586793),(1299,1139511323186667673),(1300,12819292332),(1301,6641553030194527731764),(1302,725163659089313856),(1303,7895931627206777421888),(1304,725165861937872960),(1305,139102986403949),(1306,9335137999664684245200),(1307,139102986657946),(1308,1139534415280079053),(1309,6752323580377926148246),(1310,1013428677374107801),(1311,1139548159779184797),(1312,139104060407987),(1313,131951596412952),(1314,9335137996365679403184),(1315,9335137996364538290345),(1316,72845197092194933510815880),(1317,9334921797191997825177),(1318,454896551270359060),(1319,711652310518341665),(1320,1044962120431952038),(1321,16980558062),(1322,16913399905),(1323,3837377677628094857224),(1324,8523413684433733386406),(1325,1085491219013042333),(1326,139100905971886),(1327,135255903682739),(1328,139102919057565),(1329,135254360244247),(1330,9335160520960952983699),(1331,62871706505693199774892168),(1332,9224471042172615352503),(1333,3837377660034230853670),(1334,16912310369),(1335,9335160520960953245874),(1336,454910296507981865),(1337,1013430876330598560),(1338,8412616123095850721344),(1339,869299193499615293),(1340,869298094524850321),(1341,1085498367650955437),(1342,1108009217820975257),(1343,16845750444),(1344,869295894964723869),(1345,1040437629077045417),(1346,810733700538114069),(1347,9334921792243591536797),(1348,76171219038349435975631020),(1349,3726571104149598183449),(1350,7010605009111549714582),(1351,184665178586136593),(1352,8412616116498780954676),(1353,83015275585556),(1354,8412616117598292582454),(1355,8560329705973257527462),(1356,125357748953253),(1357,81919790981188),(1358,9002857885867559002276),(1359,1040433780048076967),(1360,46732801245209),(1361,212944427136566403327076646916),(1362,106115557138606),(1363,103915996954781),(1364,7084401004151520624668),(1365,4169419070955336572998),(1366,1126020867819823261),(1367,120960977199261),(1368,7379400237759766667285),(1369,9002839869819446468756),(1370,9335097462319832473764),(1371,864776896871931929),(1372,134706147893431),(1373,7969961824273598365831),(1374,4949482415780776796520441406890021),(1375,81915763957782),(1376,8892375604549595537584),(1377,139104731644094),(1378,6715326459403781218327),(1379,106115154485398),(1380,238708374114467845),(1381,62870636653085369849487502),(1382,8523260544995784310824),(1383,66499000599473590939918484),(1384,46733271146525),(1385,68725181423645),(1386,53199193175658590463164552),(1387,1085498367650930864),(1388,113260906135695),(1389,7121298997548305088657),(1390,6715317451105014849557),(1391,574474002033395896488501248134),(1392,869298094524858513),(1393,1040457421293019305),(1394,596759340850327303037004316812),(1395,118761685328007),(1396,963857191877664901),(1397,127008090284233),(1398,972895730301067411),(1399,468429892288585764),(1400,130299108040772),(1401,16778797239),(1402,137453383458999),(1403,1013429776952729733),(1404,869298644079460476),(1405,711616575517696023),(1406,106115557081245),(1407,73752887558569537844977832),(1408,8301904129064263073949),(1409,9076694401758298259591),(1410,76473782561672415315329197),(1411,5111763976437244051550882002862228),(1412,91816603746407),(1413,292751019887214600),(1414,18777556485582551763053609223251443718),(1415,8892199939423438373021),(1416,8302025743848334500000),(1417,9335065929974206242976),(1418,1108004270018846873),(1419,8892199941622528737439),(1420,1085491219751624864),(1421,1013430327178428573),(1422,4990042272347147856988088550359193),(1423,7969822190145161576581),(1424,4169432575156343218193),(1425,76473634987720373582676152),(1426,8892402627798036652237),(1427,9261364506677715837076),(1428,118761685704851),(1429,3911092592480805240836),(1430,109408387129382),(1431,9335065917328413089937),(1432,75564874335441879278280861),(1433,869295895434641574),(1434,846777897163235461),(1435,100617461948569),(1436,126457259827241),(1437,819750800968704151),(1438,105014636109975),(1439,1139548160853319868),(1440,68010010282024888819695752),(1441,846777897163456533),(1442,131404995559591),(1443,896273505820680200),(1444,73753035317191151377784965),(1445,1071983718196297894),(1446,1022420481855627428),(1447,1022418282630906004),(1448,262473817100029646078455365636),(1449,8892402626148500578480),(1450,8892371100950437871782),(1451,73752924623199418436657316),(1452,3837283095438514528273),(1453,277330607695589446404865884176),(1454,8892199939423304261792),(1455,1013428126947401881),(1456,25390246441303524251942918),(1457,9261364533069014925476),(1458,7010550965916021211281),(1459,9298023808193663434908),(1460,8449437547608159715461),(1461,9076874545743393079471),(1462,1139511873076871343),(1463,9076626847213997645974),(1464,8523251547150365401238),(1465,9076897086831676842162),(1466,7121271975400382398614),(1467,828762948898226326),(1468,468430991934431270),(1469,1139514621923090613),(1470,9076770979995400462489),(1471,9298239956233342033961),(1472,1787959290313760772),(1473,6494006103054195196039),(1474,8301904129064263057567),(1475,85772108734599),(1476,139104194322604),(1477,968380035106078879),(1478,139101174472878),(1479,76473782561672415852331212),(1480,9076870068535266418886),(1481,73753035317191152250495140),(1482,9298059812248247607377),(1483,135256105009324),(1484,16779231295),(1485,16913399873),(1486,131954817966121),(1487,1013428127148458119),(1488,135251608567967),(1489,125355601207437),(1490,463926292795432998),(1491,3800421128089568092191),(1492,30224768984008543076139012),(1493,72846082639502610793832584),(1494,1085497268071956649),(1495,9335160492370966266014),(1496,73751264213560905203613829),(1497,2150158272886700121074966288449540),(1498,1080989266974941236),(1499,1026930676807311390),(1500,8560118009301034123397),(1501,125357748199508),(1502,131956697014356),(1503,1085491220020134095),(1504,1135032463845720169),(1505,8892371100948759969961),(1506,8855513643798457016494),(1507,1085494519158726825),(1508,3837138962656105013265),(1509,869295894964854944),(1510,9334921797192467685536),(1511,711654505246302225),(1512,4624934140076169162931527503552660),(1513,7121298999746992775313),(1514,3726656680789190877209),(1515,436895895045480456),(1516,465521072037195040879723323460),(1517,1080994217999442085),(1518,869295345343078550),(1519,34088551702553),(1520,702607724915138581),(1521,495453140528062505),(1522,125359158239364),(1523,9224218816401206665373),(1524,16779231343),(1525,14362542104),(1526,7932901679850289528979),(1527,85765463941141),(1528,8412584580857035210768),(1529,2542540875548331019047138395537585344434839625),(1530,16980492503),(1531,73753367372096930460377261),(1532,1080956276592681000),(1533,34088551653395),(1534,968380035039142047),(1535,88520819679252),(1536,16980304062),(1537,139104597016685),(1538,106115690315806),(1539,9076622342514455814294),(1540,382823562593116179),(1541,9002880406064719110308),(1542,1080994217999442092),(1543,4422030815271789737242769252040844),(1544,247715573772001300),(1545,1139544860908814523),(1546,139102650900639),(1547,4989943235330579381096770515427401),(1548,247715573772001288),(1549,131951596904472),(1550,468430990793433129),(1551,9335178535360200810684),(1552,118761685901513),(1553,139104731275447),(1554,16980123831),(1555,3837377677628564643848),(1556,7969961827025531617414),(1557,30239858483222),(1558,1013416031648350367),(1559,477901076598062975933941399685),(1560,1067459227310989472),(1561,137454927274174),(1562,37480832969667857997201445),(1563,65289410719601851297374341),(1564,1319612970976264268),(1565,328785314934104086),(1566,8560329705974398263431),(1567,869283249304879120),(1568,8449433044008532385925),(1569,563012082808430660),(1570,1126035162746249388),(1571,16913006705),(1572,869298093987987519),(1573,604173076889564994062798725297),(1574,1035925232349929606),(1575,8892393620598513279152),(1576,8449437547608159789189),(1577,454914145604149268),(1578,1085491218744606873),(1579,869298093987979421),(1580,1085491219684466848),(1581,8523224525002509721750),(1582,9335020885181033152542),(1583,37480832969667857997201452),(1584,47832447107097),(1585,238708374383042582),(1586,436895897662758932),(1587,47832917008409),(1588,436895897662758937),(1589,16174792879),(1590,414377899526103069),(1591,9002880406064719110292),(1592,139104731668711),(1593,139104396042455),(1594,1080958479307628694),(1595,123709554950237),(1596,247715023881969684),(1597,1085491220020125897),(1598,1085491220019675281),(1599,1108009217820926102),(1600,1108009217820925975),(1601,8449455562006065258644),(1602,16779190503),(1603,8781695141208057897161),(1604,30239858483238),(1605,132506655170726),(1606,563007134804648013),(1607,16174932158),(1608,46733606690845),(1609,328801260268757000),(1610,1139540463197888669),(1611,64987179224159199817810068),(1612,58337349301477045922070652),(1613,74356870835014338048475289),(1614,9076838540037729075366),(1615,8449478083853298245780),(1616,382823562458898454),(1617,139103590424749),(1618,105007051694105),(1619,5608368697541545656344),(1620,869298644079050780),(1621,1139544861244358813),(1622,1139544861244301469),(1623,1013428677307007121),(1624,1013430876397641885),(1625,135254427492487),(1626,972895730904801415),(1627,562996687028002841),(1628,328780366661992465),(1629,138003206561927),(1630,1013430876934512793),(1631,184665178586120209),(1632,3136131157709478371345),(1633,968373436022988947),(1634,8892402629995650343087),(1635,9003051565391419875492),(1636,8302007725051778171037),(1637,14765744282),(1638,14027448510),(1639,8781695141207319584934),(1640,1135039063399170237),(1641,1008926177124515965),(1642,65894464024312463240667261),(1643,1049465172316979241),(1644,1085497268139327695),(1645,9076834030941080502472),(1646,70126220762165797121491079),(1647,56629010030633),(1648,139102650900663),(1649,72846340934460285912645768),(1650,65289410679057909309161607),(1651,65289410679070554162667655),(1652,7932955736241568268438),(1653,1648379043718479911),(1654,3800308532600386084889),(1655,7969880750134456926341),(1656,1139540462862327995),(1657,139104194715838),(1658,64987179224159200287596694),(1659,60480052338758),(1660,824256599485046934),(1661,247715023613493265),(1662,119860593524820),(1663,127008090284182),(1664,139625333820366856),(1665,382835107062530056),(1666,108308070047764),(1667,8523251547150365376678),(1668,591805464962424588981524570308),(1669,1071984270166999238),(1670,1071984270166769830),(1671,1085494517078237350),(1672,604186074354943536044875022504),(1673,257522660594001560570922319876),(1674,711647912471830561),(1675,981897982155882520),(1676,139103322202266),(1677,131956831232073),(1678,9335178535359059845294),(1679,1080925486777049109),(1680,463918594066292761),(1681,131957436235919),(1682,609136019573626447386241253544),(1683,9076653869361651949734),(1684,139104396042430),(1685,16779165911),(1686,104460584804390),(1687,468430991934283783),(1688,1949759),(1689,340317927623949055728903462128794763272344),(1690,1108003719122182303),(1691,1112492474403037348),(1692,3837251556495415607321),(1693,1035941177416278183),(1694,11073454133),(1695,1040450275608092825),(1696,247715573369307155),(1697,14905203422929881440260),(1698,2150079035656061487387155575750660),(1699,9076653868811761819798),(1700,137454927143102),(1701,7121267467952061677727),(1702,391843405828792327),(1703,8302025742745802571921),(1704,91813382119446),(1705,1139548161256030396),(1706,57181517373487),(1707,14647097629632178044934),(1708,11073396756),(1709,139104597278781),(1710,569520426900938313425690534038),(1711,53803323994527478711566364),(1712,1085491220019667089),(1713,132506654793887),(1714,8302030241949530955840),(1715,7121271975400583651463),(1716,869295345544609958),(1717,626466576952119162564880040084),(1718,869283249305419806),(1719,138549740183592),(1720,105565196886068),(1721,810716106271916062),(1722,3726535066004918345748),(1723,855784546461073558),(1724,131953475952692),(1725,1139544860908855453),(1726,138550545489972),(1727,8264573720276410548248),(1728,824258249155092630),(1730,869278299288141848),(1731,9335137994715271078064),(1732,8117378108542367334452),(1733,16174669983),(1734,105565196656692),(1735,74357498236005667501957255),(1736,74356059178275094828253334),(1737,1085491220019650705),(1738,9335065917328211706009),(1739,132506655170758),(1740,75566940456348175727583382),(1741,16980041900),(1742,68723436593188),(1743,46732801286149),(1744,7121289988698641997972),(1745,1035923583082487951),(1746,1139532208941039644),(1747,1139536056761712694),(1748,9334908288587172413468),(1749,4058752127206894788649),(1750,1139510219044118582),(1751,1139509666066645044),(1752,1085491218744598681),(1753,747659117976141924),(1754,747656368861511745),(1755,16980435119),(1756,1139531664151330880),(1757,9003096605238333579460),(1758,1139537713949147248),(1759,69822587354719134703411324),(1760,9002880403315805626516),(1761,869283249036984348),(1762,981897982156111924),(1763,6678424000340991131676),(1764,810716106943021108),(1765,8043708269823003770934),(1766,137455463751852),(1767,16778715308),(1768,1135026966690889852),(1769,139104731586767),(1770,16980435151),(1771,1035947774888738918),(1772,9335065932723051692134),(1773,1013416031312748701),(1774,106115691421877),(1775,869295895300350112),(1776,8892344063958235553945),(1777,1085497817693692095),(1778,869298094524932256),(1779,9003096601389706879145),(1780,58336611337101117405700117),(1781,138550545621044),(1782,8892375604548789969060),(1783,1085493417432424617),(1784,135256104951980),(1785,16174735532),(1786,1139516821281841321),(1787,9334921797191528079513),(1788,9335137974922451001513),(1789,7121280983149191700640),(1790,1139516820946231456),(1791,9335065917328412975257),(1792,1139536614907191453),(1793,1139543211641315487),(1794,9334917292493194551454),(1795,76472860116353747451617428),(1796,6715299436706505596949),(1797,12819202207),(1798,8264952076524132671509),(1799,8892344063958369771673),(1800,5756032705080064180249),(1801,131952670154792),(1802,8855247886883912065045),(1803,810733705034899477),(1804,1139540462862188701),(1805,8892393616748611764393),(1806,626469901461126026355683360796),(1807,76472860116346050870222996),(1808,1013416031178530973),(1809,105563317837848),(1810,1040457421158785193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969571,get4 s1969571 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969571 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37ea51dc2831475 0xfe66f283f90812 0x360e19a834105b1 0xb626fdc127132d) (w 0xefc6fe4e278316 0x84c11488a49bfb 0x38ae0f181609c53 0x88c4434e2d824e)) (q (w 0x2b8c4974e2f845e 0x111421f82d895c7 0x352e6fa8d4a887f 0x119c198833d1a65) (w 0x15143b24d33886e 0x1a7e514869e9beb 0x139a718c5df0609 0x1b6c70c4e338d1a))) (q (q (w 0x1b3431d4e198df2 0x360c36d870c9c6b 0x1d6428c83ff14ba 0x1cac39d86b70eae) (w 0x4400780129c6f 0x2b744314e398016 0x1cac52e875a95bb 0x43408988669c77)) (q (w 0xd5c51d4e3d90b2 0x15d4346870e9477 0x138c34685809c7f 0x91c1b444e789ce) (w 0x36dc70f458187ce 0x10dc19e846c9b6f 0xb3437586249c83 0x1b4c1a087089c87)))) (q (q (q (w 0x17946db4e458d06 0x204600788109b6f 0x2ea26e5c00f1b95 0xb621f3c02107ce) (w 0xd5c62d4e47885a 0x392623f84ce98b7 0x28326a5cd4b13e9 0x2c9e3958407164e)) (q (w 0x27226a5c21d1a95 0x27c45c24e4b867a 0x391a1fdc40b07f6 0x1d415b4e478866) (w 0x1a24384427f84fe 0x393e39b8c069c9b 0x1e4a5d9c47f1765 0x185a728c0ef01fa))) (q (q (w 0x2a3416c4e538ace 0x2e342344a8d887e 0x395e171824c9cab 0x2662056c0ad1ad5) (w 0xbac5144d6b9b5a 0x1ccc6d6c3a3056e 0x224407c886e9cb3 0x15ac24884e29cb7)) (q (w 0x1ef63de89e49cbb 0x279643e80f910b5 0x397e1ab88151549 0x1392730cd2303b9) (w 0x95455a4e63898e 0x399e36b864e9ccb 0x2f9e16c8a7f17cd 0x185a734c57b0c35))))) (q (q (q (q (w 0x1afc16c4e6b8a36 0x2ad655a82d89cdb 0x271266ec68519b9 0x38dc24e4e6f845e) (w 0x17843634e719bc2 0x194c5a68ab49ce7 0xaf4160830f14ba 0x194e12c808b0d16)) (q (w 0x2ad604080751055 0xdf273ac7970c5d 0x13d273bc10f154e 0xcc3cb4e799ca2) (w 0xe0c3cbc6330c5e 0x337273dc71d0e3e 0x94416c4cdd80f2 0x39f61c0837d06b2))) (q (q (w 0x1b3c73fc2770c79 0x17742f180108d9f 0xad415980d29d03 0x3a0e18e84008567) (w 0x33ba2e7c5cf1741 0xcd45a9415782ae 0x123c3184b538db6 0x110c6c14cef8d66)) (q (w 0x327c5a687969d0b 0x34de12c8d36993f 0x2bf420486db1511 0x3a26035883c9d0f) (w 0x3a2e2ed85e11b89 0x1d6423486bf1391 0x3a3e03181629d1b 0x1a2c12d84930c61)))) (q (q (q (w 0x9545c982ba8d17 0x1c4c38e86329727 0x3a4e58184729d23 0xaf474ac30f052d) (w 0x11141d54e978582 0x3a662b7861a888b 0xe9a74dc56d0e21 0x7b44d44e9d826e)) (q (w 0x3a8635a87109d3f 0x37921fcc22907f1 0x2bf42374ea395fa 0x8847514ea58442) (w 0x10ec198846c9d47 0xb62751c2211d46 0x2a82753c33f0666 0xf9e07f836b07ce))) (q (q (w 0x3aa62f284011399 0xb3a755c6bf13d5 0x1cec69942cf85c6 0x175a171c3b3179a) (w 0x179c71845d78aae 0x3ab64e484689c63 0xfec2378e4b08d1 0xc4450d43fb843a)) (q (w 0x392e5ba8e549437 0x189a2adc55b16b1 0x328c4d24e558486 0x32fa758c7691d5f) (w 0x176c4084eb3840a 0x10d410e8e4a9d6b 0x1e2c6924e4b9152 0x3aac5d04eb78746)))))) (q (q (q (q (q (w 0x2e8613a844b14ba 0x27ac23482ef1349 0x292e20682211496 0x3ab2755c31b0dcd) (w 0x12742724ead843a 0x3aee35c89a49d73 0x27aa75ec21d113d 0x17fa75fcd291d76)) (q (w 0x1c22760c46b1662 0x287c3698d291d76 0x124c13186329d87 0x3b1e36687089d8b) (w 0x3b2665189a504e9 0x123c2e485650e21 0x18bc316873d0bfe 0x239c3378978891f))) (q (q (w 0x3b2e5ce88e08b93 0xafa766c35d1a0d 0x1c842474ecf93e2 0x1ac43948b3f0912) (w 0x3b4632b8ec2891f 0x25e2679c6e119e5 0x193a769c9810cd2 0x19bc4384ed58dc2)) (q (w 0x241c33a88d89daf 0x391c09b88889db3 0x124c12d8cc69113 0x3b6e18a86e6998f) (w 0x4ee10a813b16e9 0x33ca5bac6811d85 0x33ce5c6840b134a 0x252247c687091d)))) (q (q (q (w 0xd5c399843716da 0xecc6a54095875a 0x352e2ba8d8696db 0x20826c3c1e108d5) (w 0x3b76008800b001e 0x37e2624c1e11891 0x395c3af4df98772 0x12242ff4e579542)) (q (w 0xee412c8c9e9dbf 0x3b861f0875e993f 0x3b8e2ed85e10609 0x3b52722c6b91c89) (w 0x3b5639782d9153e 0x1c22772c6b905b1 0x6442de4ee785d6 0x1b6c5c44ee98e2a))) (q (q (w 0x189a20ac401082a 0x7e44484eeb8cbe 0x3444174862e9ddb 0x3bc61f0836e9ddf) (w 0x1d5a736c73f1cd9 0x2e3a779c6bd0bce 0x89c0694ef58a36 0x1d6c736875c9def)) (q (w 0xf3c20b4e6d8802 0x3bd677a87569df3 0x18d2222c28b0889 0x17947364efb85e2) (w 0x3bfe37087ea9dfb 0x111211ec23d06d1 0x168457544458e6e 0x7e39a801e9e03))))) (q (q (q (q (w 0x316a620c3571881 0x1a1c6774c5b875e 0x11ee335847a99df 0x1a8a335c5a51575) (w 0xee449d46a3877a 0x2aee3968ec49277 0x3bca1b9c73706e5 0x115c6254ec58e52)) (q (w 0x25ce332897288af 0x167a625c7331889 0x1ce469a4ef38e6a 0x3c0e39c859a9a6b) (w 0x397a4dec7471379 0x2a9c5f34e5f8772 0x27d61d989f497cf 0x27126efc3b91bbd))) (q (q (w 0x8a458749c58772 0x39061d98e40961f 0x194a737c3bf1cdd 0xefc7514653877a) (w 0x37de1df8df69d47 0x39b25e6c3b31799 0x1ca477e4e6d8e52 0x1f4e3e989089dfb)) (q (w 0x282a702c3571c09 0x1c4c73d4a0b875e 0x3a7e0928e9e9cf7 0xc1a64fc72d193d) (w 0x197c535430784ee 0x71e21e81c694d7 0x387a6dfc21d1b7d 0x17947034e1f8bca)))) (q (q (q (w 0x395632f8e549c0f 0xc0a586c6991619 0x1ca474643038486 0x27d669989f49d1b) (w 0x272a22bc3ad08ad 0xecc01849cb8cba 0x34ce1da89388063 0x30ba444c3b51111)) (q (w 0x168c69f4c2f8456 0x390e3348e429a7f 0x27d2743c40d1d0d 0x1cfc77249f58766) (w 0x1004782c75b0eba 0x159436e870e9e0f 0x3c2603581668dbb 0x107466f4f0b8406))) (q (q (w 0x1d643fb846e9e1b 0x1c6c39183aa8fef 0x614742876a9e1f 0x1a1c4f14e858db2) (w 0x10fc5b28a8c93c7 0x3c4640c86ae96cb 0x378260fcc1f13d5 0x76a0abce7102ae)) (q (w 0x194c0ab4de1831a 0x81c42c4157877a 0x1b3408d46538402 0x1c24188876a9ce3) (w 0x297436d86b10d0e 0x2342789c73b167e 0x1d740d2873f05ea 0x2ac443441a591a6))))))) (q (q (q (q (q (q (w 0x217c07c888091a3 0x3c5610986169563 0x23e278bc1031109 0x225278cc88b0206) (w 0x40c4494f1b8206 0x17940d28a169e3b 0xeec1c341a58826 0x3e444a4387845e)) (q (w 0x26ac4704f1f90e6 0x227c33788b09e43 0x23a432d88ea9e47 0x3b5c42f48bf917e) (w 0x3c8433688e89daf 0x2fe476549ab9356 0x19d44ca4b9d973a 0x39145144bf991da))) (q (q (w 0xb5476a4e459a52 0x1c846424ecb9b06 0x240432d89029e43 0x1e8e3d1897a9e4b) (w 0x1cac52e8c1305b1 0x19b432d89529827 0x254433189849e4f 0x4445349519e4e)) (q (w 0x169c6d881569e4f 0x44005847482af 0x1c5c3ad4db1801e 0xd7476a4f298e42) (w 0x1dfc4c04ed58e4a 0x19844814f2b8efa 0x22c4ab4f2d920e 0x19844a94f2f90f2)))) (q (q (q (w 0x1cf45c74f3192ae 0x3cd639e87569e67 0xb6279bccf31399 0x178467e4f398516) (w 0x1a441b4f3b8bb6 0x11a450d846e9e7b 0x3cfe18882d89437 0x1f127a0c5e51119)) (q (w 0x20da7a1c3e307da 0x4740938e4b00d6 0x2f340f0816102ce 0x49e1d983fb165e) (w 0x772171ccf305c5 0x7762a083211c4e 0xaa2597ce29110d 0x8a450d42a98652))) (q (q (w 0x2b6056888c9437 0x20f250dc40d1435 0x80c65c4bcd83ee 0x389e20a8a229973) (w 0x17a562c12b1589 0x152402d405f8aba 0x1e42714c4bd0caa 0x3c67a180f10202)) (q (w 0x1ccc1da84371645 0x2c8e1f687d88203 0xe42725ccf31d7d 0x31ac5c64ebf84e6) (w 0x26bc20e84671e87 0x119a7a2c3bf0696 0x292275dc9eb1d76 0x119a7a3c3bf0116))))) (q (q (q (q (w 0x25027a4c34b077e 0x7406c4f4b81d2 0x164c098836906d6 0x205a06cc4a316f2) (w 0xee423345938476 0x12043c34b798696 0xee4128837e9e9b 0x3d462218c8e9e9f)) (q (w 0x3d4e20589a50d55 0x3d5635c82eb0e19 0x3d5e16882d30899 0x112e39d844b1a39) (w 0x1f3672a87cd128d 0x27fa7acc06b107d 0x1bcc5354f5b8e7a 0x2e92379c2731caa))) (q (q (w 0x12043144f5d84e6 0x3c12122c671048a 0x10f46474481971a 0x319c62481609e0b) (w 0x10ec3b54c498256 0x3ec6a687909ebf 0x108420f87c501da 0x319c2c0816102ca)) (q (w 0xee469b441f8256 0x1b947af4421880e 0x346e68d8f309a6f 0x283412c872306fd) (w 0x21926a6c4070772 0x1a7431d4a439486 0x158c309469d98ce 0x3d7e373876a9e63)))) (q (q (q (w 0x1f320dbc2c9036d 0x2442164c8e30e76 0xb2447d80951eba 0x160c4718e4b12c2) (w 0x24443668ab8812b 0x22aa164cf5d1396 0x10f448887cd935e 0x1b4c6948ab9083a)) (q (w 0x238c04a82c912c2 0x17d406c40958b06 0x37dc75d88ab07c2 0x23ec1a58299077e) (w 0x160c72589611bf2 0xb2634e886a81b3 0x272c5d2830b01b2 0x258425180950cda))) (q (q (w 0x249c3bd89671c96 0x27d206cc5830efe 0x244439981011ea6 0x25439d859101b2) (w 0x1dfc493877b12ce 0x1b3452940d98b06 0xecc0e141019396 0x25843418ec28387)) (q (w 0x36438981010beb 0x1dec4938967012a 0x252c4ae85830efe 0x258204ac58312be) (w 0x238c7ae80d9990a 0x37c24fac73b0b06 0x1cec3ad875705f2 0x2ae639984ad1e76)))))) (q (q (q (q (q (w 0x1a945c48ee70eb9 0x1a4c4e58eeb0d9a 0x1ccc2568f3b12c2 0x244455c89fd0486) (w 0x238c04a894b13ea 0x1cec642858312be 0x22ac5cc89ae93eb 0x26be4b0872f13ba)) (q (w 0x2e6639d85831eba 0x2e646f8cc251221 0x27d44b3877d124e 0x160c4af894b11c6) (w 0x162c7a684cc93eb 0x34bc18586d10a5e 0x17d425189cb174a 0x1e04418882f0fea))) (q (q (w 0x19b42c18747089e 0x1ae438645f58dd2 0x3cec6c182d90ace 0x1dac389844b0886) (w 0x22aa221cd8b14a6 0x1b34221844b9286 0x249c06c85831396 0x17ec2c1873b0bea)) (q (w 0xd2c7a981c281b3 0x4044b044438e66 0x36448887331c8a 0x39cc4f540d98b06) (w 0xaf422e833d139a 0x205c02e823b0576 0x1bb4375826b09a2 0x40438989cb174a)))) (q (q (q (w 0x259c3be89270cda 0x128c2c1895f01b2 0x3a471688aa8203 0x24ec44683fb10d6) (w 0x160c71083b91cde 0x18e4347810087f7 0x257c4a589f501b2 0x249c4d78583012a)) (q (w 0x3644b3873b0efa 0x252c4af809513ea 0x1df44938df10b06 0x252c4fa80d912ce) (w 0x25604a858312be 0x3666ea8f3b1e6d 0x2cfa080c4111825 0x259c39d8eaf1e86))) (q (q (w 0x2543bf877b124e 0x10462c1895d0b06 0xd2c39d86891405 0x1dec4938967137e) (w 0x1ca431087470efe 0x3cec69b8b8c8beb 0x1ac439489b113d6 0x1bae2c180950822)) (q (w 0x4740988c751155 0x3484435822f0722 0x25846f888e304e6 0x1ca43758ca301b2) (w 0x4c62c18411012a 0xf3c18885c11df1 0x1b643b5870d1eaa 0x27ac2f28f3b0ace))))) (q (q (q (q (w 0x259c4df873b1362 0x1d1c09889270efa 0x25439486210b06 0x3cd467e41318822) (w 0x291438885671e76 0x1ca435886890696 0x1bb61df8dfe8dd7 0x1086757842104e9)) (q (w 0x24440938ddb17c1 0x21ac21088fb0d3a 0x3644b084a30dda 0x252c37589670ce6) (w 0x104404a87290b06 0x159c66c41278262 0x26fc4d886891e76 0x49c493877d12ce))) (q (q (w 0x25431085830e8e 0xb7a04ac1310822 0x180c3b5412784e6 0x46c366812711f6) (w 0x238c4af866f12c6 0x160c04a8b7512c2 0x1dec4b381319be2 0x1aaa16fc58312ba)) (q (w 0x3c4c2478d110e3a 0x26fc6518eaf0d0e 0x25743a3877b12ce 0x25416f87290c42) (w 0x3dc1b742df8b06 0x160c1f08415111a 0xb7c17f44118486 0x22aa16fc58312ba)))) (q (q (q (w 0x110c4888df71e8a 0xdaa375c58305be 0xf84206894397c2 0x139c01a87ac935f) (w 0x14d4112805d0576 0x3dc0f0888d02ca 0x9ac4d78c4908d6 0x319c1c8849f083a)) (q (w 0x21ac2d4812b0d3a 0x6144b0865b0dd6 0xd2c5ba88fb1222 0x259c6fc84430d1a) (w 0x257404a85910ef6 0x17d42c1895f05be 0xbfc16f858312ba 0x4c201ac58312ba))) (q (q (w 0xce45c641318b06 0x4c416fc48f1a96 0x32f2098c035012a 0x3cec2fd84c913ae) (w 0x37ec7a580ac85ff 0x277445582ff10d6 0x1bcc4b0872f1baa 0x238c01a80950b22)) (q (w 0x160c09889670e76 0x21ac6908960815b 0x23ec4fe838701b2 0x238c4af8035015a) (w 0x2b62c18df10b06 0x275c11785f105fd 0x21aa098c5fb0992 0x2584139813118c2)))))))) (q (q (q (q (q (q (q (w 0xd4471809501b2 0x37c405687290b06 0x28f422540ad8b06 0x15d42fd84c913ae) (w 0x2b4493877d12ce 0x36601a80950b06 0x21ac20f8453128d 0x2b4493896301b2)) (q (w 0x170206cc58311c6 0x380c6c58f3b1ea2 0x1fb44b08ba71156 0x259c39d80d911f6) (w 0x249c01a88e30efa 0x3662c1895f015a 0x17ec26489d70c25 0x12b479d81318aea))) (q (q (w 0x104451942ff8e66 0x25417f886b102e 0x90c39984ad1e76 0x1df44b38ab913fa) (w 0x36448880ad124e 0x160c4af88e3006a 0x1b4c53d8a2885ff 0xbfc4b086811a52)) (q (w 0x2543be89670aea 0x24440568927006a 0x3cea06cc58301b2 0x15d434387070db2) (w 0x1df44b389bf1362 0x36417fc6210e8e 0x2542c180ad124e 0x1c4c3b440ad806a)))) (q (q (q (w 0x61436d8f3b0902 0x1cec1a589f31c7e 0x3663468575148e 0x21ac20f81e111a9) (w 0x257c4b185910262 0xd405680d9124e 0x112a098c583012a 0x1a340988f3b1d0a)) (q (w 0xd405680d9124e 0x2442098c583012a 0x291c2c181311b36 0x25434680350aea) (w 0x11dc2e84131815a 0x5943db805d09ca 0x3ac24f84a90f06 0x7e40b0869d01ea))) (q (q (w 0x24440ab886b0256 0x27f451f8ab9111a 0x258432d813111f6 0x1a3406c89270fda) (w 0xd404a85910aea 0x160c4af80ad0532 0x1c4c13a40d98e76 0x319c20e89cd01d7)) (q (w 0xd405686ed10d6 0x2c8c1b540f58b06 0x3d0407b8dfb0263 0x319c36789af01ea) (w 0x249c376886b12c6 0x160c01a80ad0efa 0x22ac6fd888c81eb 0x55e4888b6d1bb6))))) (q (q (q (q (w 0x249c376886b01ea 0x160c01a80ad0efa 0xd41fd80ac81eb 0x37ec20e8da8870f) (w 0x277448888ab18ce 0x25843978cf305c6 0x21ac1c388fb01ea 0x2ef43be89270dda)) (q (w 0x164439d80d912ce 0x160c05680350bf6 0x3dc4cb813081b3 0xe441848cab111a) (w 0x258c0958c67135e 0x21ac21088fb0e52 0x36417f89270dda 0x160c01a80ad012a))) (q (q (w 0x108443588fb02ae 0x36417f89270dda 0x160c04a8035015a 0x22540fd8872806b) (w 0x2b603682a8812b 0x3663ae86a5102d 0x1b1a07ac33b05b1 0xed409d41319862)) (q (w 0x55e1478d068277 0x1a52154c28b14a1 0xb8e31a86310c3a 0x263a19dcae31215) (w 0x20321c3c69b1396 0x272c5d287c30616 0x128c34e4387870e 0x24c4612891a87f7)))) (q (q (q (w 0x22d446b891a8823 0x146c28b862c8843 0x24bc32d892c8897 0x240c33188f88903) (w 0x3b3c2168ecc8953 0x17d675e88dc89cf 0x14f2367c14b0755 0x162c689453d80ce)) (q (w 0x19c267458b8946 0x1b3e14786ce8dd7 0xa141d787371a4d 0x192c2a286e68f5b) (w 0x1dac787859f0636 0xada406c7330ed2 0x95c73b833315aa 0xef4043821f012e))) (q (q (w 0x25541508970843f 0x23b448d898f132a 0xcce2d085968543 0x26be3b88ce11331) (w 0xdcc32682d505b1 0x30cc39087410e86 0x26fe21b86d3143e 0x19a44aa87af130d)) (q (w 0x1ebe4ca8bf90ce6 0x26524e5c7390665 0x26be48d8971135e 0x7c476867912a9) (w 0x7e3d786d3178e 0x1dd44ca8c711331 0x2a9423347af8efa 0x26bc1d68a1f0b1a)))))) (q (q (q (q (q (w 0x163648d898f086e 0x1ebe4c787390f5d 0x95c1d78e5906f9 0x24c24fac357050a) (w 0x25c456387af8f5e 0x29463d789709407 0x19ec4c3824300c9 0x1ce452889af137e)) (q (w 0x19648d8971131e 0x294625986850ca1 0x225a55cc1ef02c1 0x2da408980e91c56) (w 0x5240a888751016 0x2b561ab811d0286 0xeb41cc8db51261 0x280c0a788b515aa))) (q (q (w 0x24c2501c971130e 0x10ac6d989af0efa 0x241403288ed050a 0x261c30e801f1406) (w 0x7e48d8971131e 0x1ce44d78683137d 0x1ebc4c7891b12e2 0x246c4b8806511da)) (q (w 0x19bc33682a080cb 0x1eba00fc01f0cd2 0x7c03289050b1a 0x28a200fc9711236) (w 0x23b45dc89950682 0xa7c32b86610746 0x594321863b04d6 0x1da41ce80658d36)))) (q (q (q (w 0x2bd449881ed023a 0x32cc4058597093e 0x53c45a8b290e72 0x7b4032429f9366) (w 0x1a3415640658e46 0x2d1419e86e7010a 0x2ccc3b588bb16d6 0x19449842a1886e)) (q (w 0x12bc14f87230542 0x165c24f811d0c72 0x2ca439c8cb31016 0x1964d9814f116a) (w 0x127c0328cf712a9 0x246c39c869b0b2e 0x3f403787bc80cb 0x167c08e816102ca))) (q (q (w 0x34d445a81ed1812 0x18ec31e849f094a 0x246c39c869b0596 0x2a94482429f8cc6) (w 0x225c0e181e118c6 0x34941fc89f11c82 0x22ec1d282d1023a 0x10dc57a87230e86)) (q (w 0x258c4aa829f1262 0x246c39c80650b42 0x104453640658c72 0x25f43bf806512fa) (w 0x1964b8801f00ca 0xa7e3bf8c251261 0x3c00580111015 0x2cfc72a89868543))))) (q (q (q (q (w 0xecc7a9890511da 0x1dec4988995075a 0x1a64536873b0efe 0x7c48d89710e72) (w 0x258a1cec87500ca 0x255408e806f1a06 0x18ec24f83330d52 0xecc48288ed0cca)) (q (w 0xfe639c869b075a 0x1dd43be8d6b078d 0x1ef2208c2991262 0x47c0b3863d00ce) (w 0x255433181610246 0x258c07f89b30b42 0x108460081ed072e 0xebc48287751332))) (q (q (w 0x1a6c165841111da 0x246c43a83f91262 0x21d4032839d12fa 0x246a00fc01f12e2) (w 0x168c4d94065853e 0x50c032897d053f 0x168c78140659236 0x29b44be42cb8286)) (q (w 0x246c00f80650596 0x11f41fa401f92e2 0xe7636a8b9080cb 0xa862ed85e10541) (w 0x35121fcc5ad0b31 0x2e041c8441184da 0x108607680fb0822 0x193c32680590521)))) (q (q (q (w 0x1c6c38f8b308b1b 0x2e141fb85fe8c87 0x65a334cb5d162e 0x72407183d10352) (w 0xbd431b80368d37 0x136c23982d305f6 0x165c65986c709aa 0x1d6c3ae87130e52)) (q (w 0xde07181c90d36 0x34640e48b470b31 0x211c4ad806b1776 0x15fc4a589ff10d6) (w 0x153439e84fb0a02 0x185410b821b006a 0x259a3d7c5db0c26 0x87449387bd8efa))) (q (q (w 0x184c3d785750c2a 0x1df44ba47af8bb6 0x3a441318504912f 0x166426a84d90b36) (w 0x225c49440e181c2 0x15d477a80e11177 0x7240c98613006a 0x8741098195082e)) (q (w 0x1d6c3ab82f90c2a 0x3c22070c73d0bb6 0x223c436894d01f2 0x34ec19082d891db) (w 0x14042cd85990e6a 0xc8447688488643 0x3842bf87050df2 0x6540e481cd0396))))))) (q (q (q (q (q (q (w 0x85c01a84fb0a02 0x86c3d781e10426 0x1d6c17c86130c2a 0x16f439e85db0eae) (w 0x225a070c5db0e7a 0x24a442488ed0aea 0x1c4c2de81c90b36 0x86c01a87af01c2)) (q (w 0x1cf4109821d042e 0x176c30a81e10c26 0x225c01b859a81c3 0x13ec5c787130b7a) (w 0x34620e4c73d0b06 0x724394875b0352 0x15dc11985750e7a 0x176c30a844f0c26))) (q (q (w 0xdc40bf41c981c2 0xf443198637082e 0x136c3ad8ef5160a 0x1c4c38e84d509b2) (w 0x346401b859b0b32 0x15d4070873d09f6 0x176c30a82230c26 0x113c0e48897006f)) (q (w 0x176c30985750b06 0x32f401b8a2e8393 0xde2ed86150bf6 0x22b45798c111225) (w 0x28341148a850e7a 0x78439e892910da 0x160c07085db0c2a 0x72c78087ca8397)))) (q (q (q (w 0x160c28081c9006e 0xde2ed86130aea 0x65c2cc800d0985 0x130a0e4c3d10d36) (w 0x1c4c66d41cb9966 0x7260e4875b039b 0x88c0708d19190a 0x184c30a822d0afe)) (q (w 0x13ec2ed873d0a02 0x18944b6421b806e 0x1cac3ab86a513fe 0x19b423e8c9111fa) (w 0x24a44a6888f12da 0x8b42bf89ff0436 0x13ec2808cbd0446 0x176c30a86130e7a))) (q (q (w 0xb6210dc0370b06 0x32cc0a984c306e6 0x1ae4381859b0b2e 0x3ca43ad875d0e26) (w 0x140468c81910352 0x63c07086130c2a 0x2122190c5db0e7a 0x23f407f894d1e12)) (q (w 0x285c190858310da 0x38430a81e10466 0x15ec39e821b006e 0x165a1b9c5db0c26) (w 0x11f40e487351012 0x21b44388d190cda 0x184c2a6850110d2 0x27fc01b858301c2))))) (q (q (q (q (w 0x18541b982290e7a 0x193a1e8c21b0bb6 0x1c0c37c84670732 0x3ca43ae842d0e0a) (w 0x38c34d8153032e 0x72439a859b1966 0x184c39e85011a32 0x176c30a822901c2)) (q (w 0x1ac3368c268733 0xe64424896d129a 0x27fc2bd837307a2 0x176c309854d0e7a) (w 0x86e01b821b0b06 0x1b1a1b9c5831175 0x1d7416983d18e52 0x38c34d81970eb6))) (q (q (w 0x34640e487350b36 0x15fc118822706e6 0x13ec28080370436 0x176c30a86130e7a) (w 0xe64119403781c2 0xb4c39486c70af6 0x1a6c0cb875b0eba 0x72439a859b01c6)) (q (w 0x185439e84fb0a02 0x346407085db0c26 0x89c190857e8437 0x185427d85010436) (w 0x15fa10dc5db0c26 0x88c11681c9190a 0x13ec2808d190436 0x176c30a86130e7a)))) (q (q (q (w 0xd44ad41c981c2 0x7260e480370437 0x23ea190c2ff124d 0x283465e886b1376) (w 0x16f40d4888d0642 0x15d477a80370c2a 0x1d6c1f086130392 0x86a190c73d0bb6)) (q (w 0x1c4c30a869b0b36 0x176c190873d0b7a 0x1df45164373806e 0x15d44b386150bf6) (w 0xdc2ed86130392 0x38c2cd895a8733 0x22ac44681971bf6 0x8a43be8926882f))) (q (q (w 0xb4c1cc886b082e 0x16f41b9875d0d8e 0xc84389872913fa 0xdc0e4857512ce) (w 0x13ec30a861301c2 0x86a01bc5db0e7a 0x13ec280857f0b42 0x1e7426840e1806e)) (q (w 0x252c03581c982ca 0x1844070857511aa 0x7ac2ed80370a9a 0x1e4a070c86b108e) (w 0x2b2427a811f0246 0x7242a9855902ca 0x258c2d5894b00d6 0x244208fc86b03d6)))))) (q (q (q (q (q (w 0x16844ad841f1b9a 0x21ac0f58963023e 0x47c35c87bc823f 0x8a40d489270eba) (w 0x16bc4af80e10c2e 0x176c50b88fb006e 0x15fa070c8470e7a 0x103430b892705fe)) (q (w 0x27fc394875b0352 0x176c27d850101c2 0x86a070cd190e7a 0x1f2a070c0e10e62) (w 0x32a08fc1ab1b6e 0x4640038027018a 0x232c16882ef05f6 0x1d6c3ae87290d8e))) (q (q (w 0x353c6c98d19023e 0x140445580e1044e 0x176c50b818f09f6 0x1cf42ed8aad0e7a) (w 0x19cc4ff896681c3 0x256c2d0894b1776 0x176c01b80e1006a 0x26ec4fe40e18e7a)) (q (w 0x3004529831d1a3a 0x27f43ad411f8e62 0x47e08f83e107d2 0x2444455812518c5) (w 0x1d6c3898af513ba 0x26ea0d4ca0d11f6 0x283447d81a907c2 0x277208fc11f124e)))) (q (q (q (w 0x22ac49381a98e62 0x223408f81e303f2 0x1cf4070821b10d6 0x168c10d40e18bb6) (w 0x1d7a070c03701c2 0x7b441b411f87d2 0x1641d541ab8406 0xc86205875c85ff)) (q (w 0x160c47e43738d72 0x1ac4a5439991f6 0x160c41143e9908e 0x107e2578596882f) (w 0x1c32216c47d0c49 0x2f544b644d98a8a 0x154e4a0896c89b7 0x1ce420fc5a1083d))) (q (q (w 0x20d44cb88368ab3 0x195231bc161179e 0x238234dc61d1e72 0x1b1e0b38363118e) (w 0x3402381c5a10be1 0x19bc4b6471d80d2 0x1ce45be479d91ca 0x10a42c18cfc8f5f)) (q (w 0x202639a85968f7b 0x130a44bc54117e9 0x269c46ac53f001e 0x17842d1822f0c32) (w 0x11cc2cb48ed8bb6 0x3c008800b1237 0x176c2f085a3131f 0x23b46ea88ed0e6a))))) (q (q (q (q (w 0x23b62d1822f0c2a 0x18624d7c473134d 0x2702501c5a3045e 0x1c4c2cb49c18e26) (w 0xcce3988332942f 0x2c4c381800b0126 0x8bc2d1803711da 0x28b638d859c91db)) (q (w 0x29b63818bff1371 0x17a2556c00702a5 0x342a564c7410e76 0x26ea56ac6df0972) (w 0x1dec48349bb87e2 0x59c01d8b5095c7 0x34a01dc8a302c2 0x1646454b058462))) (q (q (w 0xfbc11e4b239b2e 0xf401f863e847b 0x165a01fc37b02ca 0x160c4884b318e3e) (w 0xd742ff4b459226 0x2db612982b6968f 0x25725bacbe90c75 0x2a9473e4b7d8b06)) (q (w 0x16d43474b858772 0xadc15e834b13e2 0xb841514b8f8772 0xe4211fc23f1dd6) (w 0xe32170cb2b0162 0x18625c8c2731aaa 0x1dd44144b998b46 0x14bc25084cc974b)))) (q (q (q (w 0x2ee639d8b3e974f 0x2a8a588c5e31621 0x167a551c0f3020a 0x355a2a3c7310a8e) (w 0x12943204bbb81e6 0x130c2cf427984f2 0x1cc43b586d9177b 0x2f3e29f84c2978f)) (q (w 0x18ea5f4c1ef1875 0x186231ec63d1002 0x54c5e78801843a 0x18525fcc59b0b2e) (w 0x15445954bff8a32 0x309e1018cbe9813 0x2fe42a284370ed5 0x18925fcc7310986))) (q (q (w 0x163c2df8a339466 0x2d92630c3e11893 0x4f42cc4b65829e 0x1cac4c44c678b46) (w 0x3f43c84c7186ae 0x1bc6814cd981de 0x3054612815299ef 0x25fc41585a31a23)) (q (w 0x165c2cf877b0ee2 0x14143be83050e62 0x344e27c84ff08e6 0x13fc68984170851) (w 0x2d5a693c50509f2 0x3b2c6854b5785d2 0x1a0c39087410e86 0x18d2685cc850da6))))))))) (q (q (q (q (q (q (q (q (w 0xa0c15b43db87b6 0x359c5634d2f875e 0x28ea69dc357075a 0x4fc4614a3b827e) (w 0x11f44ad4d45826e 0x1e1a6a5c5fb13b2 0x18c2c54d5581da 0x12e41ce458b80ce)) (q (w 0x36441ae82d8873b 0x359e07b836c9aaf 0x153a6b5c5450b31 0x12e42cb4d8b80de) (w 0xef464b4d918e6a 0x37c07181ae9b53 0x36d62dc819e9b67 0x12326dbc6791a71))) (q (q (w 0xf84519448d8a16 0x15442eb4a338ebe 0xee41a582b88baf 0x376e35d8e9a9b9b) (w 0x2a6fbc1390b39 0x2a7a049c093095e 0x399452888f714ca 0x18746638c3d0e6a)) (q (w 0x2ed476c8f2d0e52 0x1ba41cc8a518cae 0x13ec2f189ac94cb 0x2ed618f80c4935b) (w 0xb625ebc06f17ad 0x8943cf4c3d863a 0x3a2c74c8dc48f3f 0x3712663c0371632)))) (q (q (q (w 0x2f326ffc5670ade 0x17947458883195e 0x2f360f0861503c2 0x15fa710c49f0c75) (w 0x33b44504e2d8a32 0x30f2720c41d087a 0xf3c388870f05f2 0x39160368972987b)) (q (w 0x218441e8e17197d 0x78411782310452 0x1b6402380c49c97 0xbdc38680d101aa) (w 0x11b44d2843b05f2 0xd3c1158a0f08de 0xbde32c8624808f 0x19663b38edb08cd))) (q (q (w 0x126a507cafd08d5 0x2d1c233449b8066 0x8845e58ea49cdf 0x36ae24f8daa9797) (w 0x2bf420486d71511 0x39ce57e88829513 0x2bf273ec6a51d8d 0x2a041088b170672)) (q (w 0x120e241846a9503 0x2e624dfc737137d 0x2c5e22788ff1456 0x165a170c55f05c1) (w 0x9cc3988239093e 0x1b346d589a69733 0x240434386b50e12 0x240c33288f31732))))) (q (q (q (q (w 0x1cc42998299038a 0x14ca5ccc58311fa 0x1cc45cc8dab868a 0x23f42d2858311fa) (w 0x391441e4b998b06 0xc8c50f834f1206 0x35404f85329c8b 0x1b441e822b0ae6)) (q (w 0x160c47e873100ba 0x10944da88a0813f 0x11fc12749b5871a 0x2d6c3dc855b08fa) (w 0xc1c16e89b50f82 0x24141398973054a 0x1c323dcc679089e 0x2a44269854d15e2))) (q (q (w 0x1b4c56b867b1202 0x23f437487b91206 0x19e4722809f0b06 0x15bc58b409f91f2) (w 0x1dcc6c447b991fe 0x15cc41e855b08fa 0x26d633c86e90a32 0x1b343698be31205)) (q (w 0x19e448086b30e1a 0x1c44369869296b7 0x5e406a85270e1a 0x156c41e822b008e) (w 0x26d45ad862108fa 0x23f414c87b9013e 0x23e433c8e450b06 0x10b2023c8f31732)))) (q (q (q (w 0x240c349811b1cfa 0x27e31088f90532 0x27c3698a531af9 0x1c220bcc8f90cf2) (w 0xe4a3dcc6d30cf6 0x10743a088d514c6 0x1cc43b587650e1a 0x298e24f86a8936b)) (q (w 0xe443208b5b823a 0x240c13989b50d9a 0x23e433c86b50f72 0x2c5c3a08dfe8c83) (w 0x27c0bc8c8511fe 0x11c29986411202 0x2e6447c86791c8a 0x160c47e873111e6))) (q (q (w 0x27e6be88fe808f 0x50c1d2872315e9 0x1cc402383b5086e 0x1822023c58311fa) (w 0x3bec34941798a5e 0x11ac1d2c7110a3a 0x392c2b7861718b2 0x371435d877311fe)) (q (w 0x1c5439087410db2 0x37cc5798dc90ed6 0x23f42278389086e 0x23fa320c2990b06) (w 0x392c04f47b98ee6 0x3904233846d0d56 0x1cc432088f30786 0x11c430858311fa)))))) (q (q (q (q (q (w 0x1cc46d589030532 0x11ba04fc58311fa 0x5940f081e31ce6 0x23cc1e188a1024a) (w 0x1dac1688437087a 0x71447c806f0a66 0x218404f8a1f0da6 0x23f414c8731008e)) (q (w 0x15b456040478b06 0xce45c68ede813f 0xe7639a839c8c83 0x2ed2355c7390b3d) (w 0x18c3c445498a92 0x160c47d49b580ce 0x2c5e2d183989583 0x2e663b98bf51211))) (q (q (w 0x3d1a5dac8970731 0x15f4061866b052e 0x23644e3846f0456 0x3d4c5798c15008e) (w 0x1c0436d87310da6 0x1dfc5cc890711ea 0x37142db83990ef6 0x3a2c47f88fb0a32)) (q (w 0x1ce458a457d976a 0x2c5660888a08cd7 0x1dfc6d788f5182a 0x385c0fd8b998732) (w 0x23fc441857d10c2 0x371474585df11f6 0x19aa2bec519176a 0x1dd44844bb58b4a)))) (q (q (q (w 0x362639985329afb 0x36ae483857d1bd5 0x32126d7c5010bd1 0x1ee46d58dff0b6e) (w 0x1ee22dbc57d1212 0x15f44848d790aea 0x36ae730876e8f73 0x2f3e4d38cb3179d)) (q (w 0x1dcc47f860b0e62 0x1ee42db857d1212 0x14fc4d3457d8732 0x1ee605888028b6f) (w 0x2942247cb8d091d 0x200e79283990fda 0x15f46e4cf5b1b89 0x123c04f87110dba))) (q (q (w 0x200c35886570c82 0x372236ec39914a2 0x27c388857d0aca 0x294440186b10cae) (w 0x19944de4dc98732 0x2994345849311b2 0x294440186b10c42 0x1874481468b8732)) (q (w 0x195c46c8eef0cca 0x23fc2d08036937b 0x51c47b4a658732 0x383c4dc823315ce) (w 0x15d40498dc509d2 0x27fc66385e10b42 0x23fc53285a11dfa 0xd3434586dd0cae))))) (q (q (q (q (w 0x26f46c1873f066a 0x294440187290d62 0x23d43bf8dc90732 0x1dec47f468b8dba) (w 0x200e3988ec88dbb 0x371247bc7311d61 0x17941148f311626 0x26f61cc85a1006e)) (q (w 0x23ec4008e171629 0x23cc2d08bcd0ad6 0xe644768861184a 0x30846e249bd937a) (w 0xe642d08037137a 0x1b7636e877d11ea 0x26f624880a30a51 0x15d42d08e8b0c25))) (q (q (w 0x1b74483839911fe 0x1a2c71a8bf494a3 0xe642598903093e 0x1cc42568a508d17) (w 0x294636e89070732 0xe64398868b0b2d 0x218470b8b988d17 0x294447d868b0b4a)) (q (w 0x294444181e90732 0x1d747748ee48d17 0x288c6e285df1e0e 0x30546c64a658802) (w 0xc74532868b1142 0xe645288c0117ea 0x2f4a345c6dd120e 0x1b645fa4a51869e)))) (q (q (q (w 0x241c34583991733 0x19ec1ce468b8dba 0xdc6ff8612873b 0x363236ecb171d16) (w 0x1ae458bc75d1ea6 0x1cc451b83dd05b2 0x28de1cc8bf50db6 0x28dc6e286b7162d)) (q (w 0x165a51bc3990e62 0x388458bc59f02de 0x3d4c46c89c71bca 0x1cc433688f5008e) (w 0x2fd4366868b11f2 0x1cec64289030732 0x1b7447f88fb0efe 0x31a444149c79202))) (q (q (w 0xe645fa86db14ca 0x23fc47d8a9110c2 0x28dc34589c71d16 0x83e1078b64946f) (w 0x2d9630c857d0c29 0x14ca5e6c0fd1655 0x3d4c2424bd38e62 0xe9a610c73117a6)) (q (w 0x31a639c835f0292 0x331e3bd8b99120d 0x1f22385c6890e15 0xc745294d838e82) (w 0x372639d87691a3a 0x21aa4dac9b50fe1 0x168c1f084011286 0x15bc35b86130eba))))))) (q (q (q (q (q (q (w 0x3846e48cfd13fa 0x2fd43988f3b063a 0xd44ad8c011732 0x1df44b4895d12ce) (w 0x39924a1c7750efe 0x12624fec61d0cfe 0x310a290c02f0a42 0x3ec6aa4e0f88fa)) (q (w 0x4fc09b88229aab 0xf3c1758f3e9c83 0xeac06081d69c8b 0x223a060c35d0316) (w 0x62e47e886d01ee 0x14fc15383230e1d 0x322c36984c104d6 0x75e33d8d971646))) (q (q (w 0x363a1c3c639070d 0xeaa25bc737096e 0x1cdc14587eb063a 0x18741ab881e9c97) (w 0xb5c40fc72d0e6e 0x1d040084e6185a6 0xe143cb87270962 0x18cc317851f05f2)) (q (w 0x1cdc14582d904be 0x398439683570c3a 0xeac3b087268963 0x193c396835701be) (w 0x12c639b861d0962 0x97c31782f90709 0x3bfc16c4e658e5a 0x187473084b11cca)))) (q (q (q (w 0x2dcc16c44b186ae 0x18bc3cb86b5070a 0x2dce39682631576 0xe1436483ff05b1) (w 0x18bc3cb84951cca 0x98c55d8b730c66 0x19343f5828f08e6 0xd5c30e87370c9e)) (q (w 0x11c23f5c4b10e5a 0x18cc0198797096e 0xd5c30e825f1cca 0x207c25bc4b10e5a) (w 0x11cc55d84c0903f 0x1b8c7258a9700ae 0xd5c30e881f0516 0x2fda371c7eb0962))) (q (q (w 0x349c41647eb8e5a 0x2a5e0378c92903f 0x2aee39b84bf1b1d 0x2c1ff86d50d91) (w 0x32424a83850c5e 0x1cb430e84710066 0x344c369882c87ff 0x1d141ff863304c6)) (q (w 0x193414584b705b2 0x1cb41ab87370ca2 0x18743718abb0962 0x399c3a886c887ff) (w 0x1d1416c87270516 0x1e5c24a83850016 0x11cc13186330c5e 0x1cb41ab8737096e))))) (q (q (q (q (w 0x12cc30e8abb0962 0xa2e37183ff0972 0x1c9c25c87410f51 0x18741ab828b0cf6) (w 0x28a21ffc72d0e6e 0x13ec1ff44b18d82 0x29fc12f863487ff 0xffc00884b1088e)) (q (w 0x1c9c43c8a9708ee 0x31a40a483b119d2 0xd5c30e873708e6 0x12fc324849f0e5a) (w 0x255c33f88ef0972 0xffe145867d0cf6 0xc0408e8b0b116d 0x21fc39343018756))) (q (q (w 0x187439b8301088e 0x12e4324872d06ae 0x21e433e895700de 0x19fc33d88ef1882) (w 0x35a449a43018516 0x192433d83570602 0x3bda180c3ff0516 0x18744c443ff8ae2)) (q (w 0x2562258c72d06ae 0xeb462344b78ee2 0x19241ab87370746 0x194618084b10516) (w 0xc0618084b1188d 0x97c36080a505f9 0x115c6348e93154a 0xd5c1d684331c8e)))) (q (q (q (w 0x1cdc32883010e5a 0x18d2180c28b0c92 0x1e54005445799a2 0xd5c3ca80108ca3) (w 0x1b8c32884728dc7 0xd5c30e87370602 0xc0625c84bf0e5a 0x2c0c1d3843502a9)) (q (w 0xd5c39b83ad1a0e 0x1f7c2c487be8ca3 0x8424685570aa2 0xcac54b8db700c2) (w 0x391c06f8ab2891b 0xeb43288d07074e 0x1cdc435848d124e 0x256c4b1849f06ae))) (q (q (w 0xec472083a6891b 0x238c4a5848d1882 0x1cb41ab87370c42 0x192433f867d0cae) (w 0x3a4a246c3010516 0xd5c62083b11d3a 0xd5c5598a288dc7 0x1f1c01983da8e8b)) (q (w 0x194423982630226 0xe9c393874501be 0xd5c30e8d071606 0xa2c32486e30e5a) (w 0x59a019c3010e6e 0x194603783db83f2 0x21b4494894d111e 0x21b23a2c58311ca)))))) (q (q (q (q (q (w 0x1d162c187450fc6 0x1cb41b8841308ad 0x21b469c894c86e3 0x24a4195858311ca) (w 0x19f432b858311ca 0xe5c3b5432b8cfe 0x115e019828b0c8a 0x1cb408683710709)) (q (w 0x130427b84990e8a 0x33a1b8c009001a 0x10fc2a682ef05f6 0x21240f688ad00c2) (w 0x25340378f0b02ce 0x160c472886d1252 0x3a422b83ab093e 0x44c2398053009a))) (q (q (w 0xcc1d683710e8a 0x19243718301091a 0x195c33e867f0e6e 0xa2c33d861d06ae) (w 0x21b454b894c80a7 0x18d423b858311ca 0x123424f872d00a6 0x1cdc32486e30602)) (q (w 0x1874145867d0cfe 0xe142078a2880a7 0x19f4396874500a6 0xeb418086e30cfe) (w 0x115c1d5848d0066 0xd5c39b828b0c92 0x14c11d832a80a7 0x1b8c2468033075a)))) (q (q (q (w 0xc0439b828b0c92 0x259c2c189748067 0x19ec180803300a7 0x2dac34d40338516) (w 0x2acc1fb8aa50603 0xd5c39b83ad18de 0x2962195c0330e5a 0x1cdc36743718e86)) (q (w 0x2a9412f8c0a887f 0x21f222bc72d1c8e 0x4fc50c448d83da 0x311c5cd89348983) (w 0x55c5b584568c93 0xa3c32a8357075a 0x55e019861d0e6e 0x3b8c60086e11a39))) (q (q (w 0x1dec4958dd517ea 0x115a33ec73b0efa 0xeb439b8b7116de 0x2a9420183008d37) (w 0x37c40f87c707ee 0xeb419581570d36 0x19ec39683570e6e 0x1922019c0330516)) (q (w 0xcc145867b0962 0xd5c5598a108067 0x434089881e82af 0xc062c188e48517) (w 0xbcc294432b91c6 0x1cdc25e8c9c85e7 0x8c465744b1851e 0x1a6e07b878e897b))))) (q (q (q (q (w 0x2a9a190c6c30641 0x320c583864f0502 0x1cb412c87971cf6 0xa0634183bd0c3a) (w 0x1b3e49a8d0b11b9 0x1b8e11c8ceb0c75 0x1804642831114fd 0x1edc2c387828e6f)) (q (w 0x20523a2c06300ce 0x2a0c7af47518766 0x1d4639c8751086e 0x1e562f287291b91) (w 0x35123cbcbcd0b1d 0xb4c61747bf8286 0x1f8e2018f4e8fbf 0x2bca40ac5e51b25))) (q (q (w 0x1684798482d8e82 0x27e343809e90ff 0x115a4c4c5a31a95 0x1cac6a644338866) (w 0x28462f28a1a88af 0x26b250cc66d14ad 0x391461e49ad8012 0xdc639083709437)) (q (w 0x362a11fc65f047d 0x1cac5d046678cce 0x7762a181dc94af 0x3402093c65f024d) (w 0x1bc2c5465f80d6 0x13165fc84c48b17 0xfa363c1590d8d 0xc4c062403f8cb6)))) (q (q (q (w 0x264a189c0d5019a 0x22c252cc9590cc6 0x1802541c8b30cb6 0x19d44ce4ab38aea) (w 0x3fc4844abb91e2 0x306c43d4b0390f6 0x16d454f8dcc960f 0x16d630e87eb04b2)) (q (w 0xbce35982f319dd 0x3c00584731b2d 0x1d046424a9f8022 0x2dce2ee8f1496df) (w 0xb1a5cdc5dd1961 0xd0462742c79452 0x19bc4784ba18d6a 0x287c3004bcd931a))) (q (q (w 0x29fc187864e97ef 0x6fa187c72f0e42 0x15bc76e8a9f0cda 0x1b4c5b78a7b0ace) (w 0xe6c3b44a9f8cae 0xaec1608297072a 0x1c005802b0e82 0x1c442b3856f0932)) (q (w 0xd0435a8def04aa 0xb4454f88c512a2 0x159c2a543958cae 0x1266081836c8737) (w 0x152e4ac86731339 0x39d254fc00b103d 0x18743968e2504b2 0x256433c88f097f3)))))))) (q (q (q (q (q (q (q (w 0xac37d82c09817 0x9645fc82810c5e 0x16d430e872d1c4a 0xb445b34281877a) (w 0x11cc3d788de8c5f 0x5940948e508f5f 0x39446a04b6782ce 0x2d9c03380630f26)) (q (w 0x340a48bbc8f27 0x104c0dc4b678e72 0x391c1d14bf98bca 0x340474c1b875a) (w 0x160c4944c2f8012 0x32241514c3d924e 0x4e40a089228547 0xf2e1e5838e98d3))) (q (q (w 0x2cfa637c1111b41 0x320e39486b116c6 0x1e925ffcbff0c31 0x15c46eb47a58af6) (w 0x324e2c189609913 0x179430b85691911 0x20543e54c89844e 0x160c4b78c890a02)) (q (w 0x324c4b7481592c2 0x324e2b787ca9913 0x32242f284f70c26 0x375c2db8612993b) (w 0x32242f28037193a 0x322427b8c92993b 0x324c44b8dd69927 0x324e53088979912)))) (q (q (q (w 0x234c48180ff1e15 0x21cc30b8953112e 0x32242d089610b46 0x179440a884f193a) (w 0x309460c8918912f 0x22cc0f58897125e 0x1ac2f286171926 0x16842d1887312a6)) (q (w 0x20544278c9d1912 0x1cec51f8902912f 0x1ac0f0816701fe 0x25842d1887312a6) (w 0x213c64e8c890b42 0x378240ac897102a 0x160c4bb420d841a 0x225e2d1884f92d2))) (q (q (w 0x285a469c5b70c31 0x15bc6e841cb8396 0x138428e87b2947f 0xd5c1d78bb09927) (w 0x32763328c1c9763 0x17443db80dd0f05 0x215a06ec629003a 0x1c4c3b34205840a)) (q (w 0xf4c1aa83830dfe 0xbac722841906b2 0xdf431786a3056e 0x3544227811104ae) (w 0xd5649b89210846 0xf4e211845506f9 0x32143b28e711325 0x1df44ce87db0e62))))) (q (q (q (q (w 0xca41e98263131a 0x50c490835511e2 0x78408e858312ee 0x85c45c822d10ae) (w 0x60c111822f126e 0xab210bc8970222 0xefc23642ad810a 0xd2c19343558696)) (q (w 0x444085882a87a7 0x18be12d82c08833 0xd2c5d68de31785 0x1d040c68daa8d47) (w 0x1e0e3a08768831b 0xdb23dbc681098d 0x25da078c36901e2 0x2aec4b485830046))) (q (q (w 0x19944c9861d1816 0x20aa011cbcd11e2 0xd423edc1410272 0x1c452a43518622) (w 0x2f041408a58912f 0x260a140c6570a96 0x152e4ce877b173e 0x22c12c88bd0d1a)) (q (w 0x1694085882b096a 0x25a42c189770fb6 0x1c0464348bd8222 0x1a3474b86a10582) (w 0x2aec2598e969577 0x260c5a78a550d1a 0x5043ed821704ae 0x16941de8da90286)))) (q (q (q (w 0x22c4b4858312ee 0x42c2a5882a9577 0x160c4bb81110fb6 0xf4c160454b92d2) (w 0x152c5d5868d1306 0x20ac25a808b077a 0x25dc08885a50216 0x2aec45e89690b06)) (q (w 0x152e38a860487a7 0x25a42c18d4912ed 0x160c69589768c0b 0x11844fb48bd92d2) (w 0x85c4c1832715f2 0x2ad4415817f0306 0xef41be854b117a 0x4e44d948bd92d2))) (q (q (w 0x160c4bb88bd13ef 0x225c19348bd92d2 0x181255dc3bd112f 0x295457c84590db6) (w 0x168c4c18abb064e 0x25dc1be854b117a 0x18164b483bd0b06 0x9441938bd314a9)) (q (w 0x25a42c189770c0a 0x22f414f8982917b 0x25dc30282570fb6 0x263214fc9690b06) (w 0x181611d825915de 0xd2c302827f1931 0x168c4c1832714aa 0xa7c0a0807502fe)))))) (q (q (q (q (q (w 0x25a42c189770502 0x5fe1e98959077a 0x20ac2c180db12ed 0x5fc0ba81110216) (w 0x225c4c1428192d2 0x1f6c14081810b46 0x42c55a83bd0222 0x25a42c1897702fe)) (q (w 0x16142c38bb282ff 0x169467242818b1e 0xeec193429f8282 0x27b441543d3912e) (w 0x16941dd8c37053e 0x18164b4858312ee 0x27da1e9c3d31305 0x315432448978b46))) (q (q (w 0x28fa302c3d30c0a 0x192430c8b1916de 0x108c1c982731326 0x25dc2d188f1126e) (w 0x333471648bd8b06 0x280c03889e713be 0x106445e83bb197a 0x5043ed88b91242)) (q (w 0x168c08e813d0286 0x160c4bb83d302fe 0x168c4d989690c0a 0x25a42c1897707a6) (w 0x1f6c0b5821687a7 0xf4c4b4858312ee 0x168c4d983d302da 0x160c4bb83271306)))) (q (q (q (w 0x26cc4bb421792d2 0x2da220cc9690b06 0x13443b6849f1662 0x25645ca806d0ab6) (w 0x8c478858312ee 0x8ac42b83bb02fe 0xf4c10b822f1306 0x11643b4460592d2)) (q (w 0x12cc64e8992917b 0x248430289a7093e 0x10640a187db02d2 0x5fc478858312ee) (w 0x134220cc3d312d2 0x25645ca806d0f36 0x1cc420c85a502de 0x8c478858312ee))) (q (q (w 0x25a4115885702fe 0xf4c10b822f1306 0x9cc64589928047 0x144c595416f84d6) (w 0x383a0bfc47d0b1e 0x5642d542178ce2 0x18845f943d38992 0x1dc41974419880a)) (q (w 0xa9416e8c2b018e 0x1f443c98271054e 0x1fc427a87891702 0x161441c8a8b0a5a) (w 0x10641d68913191a 0x25ac11481a512ee 0x188414c89710036 0x3a4037847d0ce2))))) (q (q (q (q (w 0x3fc47e80ef01fa 0xcbe49480f9111e 0x309c0b280431ca1 0x14b427a85610406) (w 0x2a5c64685851072 0x1066037847d0ce2 0x23f400d89710ee2 0x175a289c62114e2)) (q (w 0x25d42c788390b0a 0x212444785e51cd2 0x59c61381e103f2 0x1bc23e897107a6) (w 0x29c447e801b12d6 0x175e28989770c42 0x175c07c8cad111d 0x25ac28989770e56))) (q (q (w 0x188453888fd0036 0x78430a432f865e 0x78463b858e8a27 0x25ac037847d02ce) (w 0xf4c53888fd0036 0x39e2197c621065e 0x139a1e9c4a50ff6 0x149c36544e7850a)) (q (w 0x1b8c162452785f6 0x2b8a162c7ef104a 0x29ec39b45d79842 0x1b4c5b7876b1bfe) (w 0x19c63be88f48c0b 0x2282371c477152d 0x2dac692473783d6 0x3d61a380f48f27)))) (q (q (q (w 0x1eaa3e8c7150ec9 0x13dc6d747ab810a 0x1fbe33c80608fb7 0x59c03387450ba1) (w 0x1fc633d89be8ba3 0x209616c8a7f14d1 0x1df447a8c251bd5 0x2422534c2c3120e)) (q (w 0x1df43ba89070fda 0x29a6534843711ea 0x3e40b3806f0ba1 0x220c0f688fb1522) (w 0x1f4c53288611362 0x12a436d86dd1d16 0x2fd45cc873311f2 0x35cc47f868b0732))) (q (q (w 0x1dd43bf89071212 0x2a2e53483890efa 0x2362385c6b50e15 0x241c47d8031008e) (w 0x18be042862e952f 0x18b431a825b0d29 0x1c8c257875084b7 0x23ea3a8caf51396)) (q (w 0x2a5a55ac8d9008e 0x23d461289090ee2 0x1a342624a979516 0x32ec2cb871111b2) (w 0xe6429180471652 0xd1436c8dc511f6 0x18346f9876b15e6 0x1ccc5348a97045e))))))) (q (q (q (q (w 0x241c4168dff086e 0x23d461289090ee2 0xb3448044c59516 0x29fc5998de704d6) (w 0x1b3438a87210e46 0x240c1cc876b15ea 0x106c1d9843714d2 0x1dc4483834b0386)) (q (w 0x23d461282291212 0x1dc44838ab51516 0x2a2c47a8c251212 0x20b46ff84c50c2e) (w 0x30944848771120e 0x2ad2262ca8b11ea 0x1dec48489070886 0x23d426288ff0ee6))) (q (q (w 0x1ca42eb44c59516 0x175c6638a368baf 0x1dcc3bd8909120e 0x363456088fd11fe) (w 0x1e6c55545d791fe 0x2be17d80ae91ff 0x28de1a586830c01 0x160c47e85a316c9)) (q (w 0x1b72534c5d711f6 0x1dd448483991732 0x23ea36ec8f50bae 0x19ec47c89010832) (w 0x17ec48286050d02 0x218447a86e90bae 0xe6220cc8d90dba 0x1064484460597ea)))) (q (q (q (w 0xe3220cc6d30c0a 0x131447982731a62 0x13144798273123a 0x236420c89030cca) (w 0x17460fc85d08833 0x23ec4418a851522 0x2994310865b11f2 0x17ec48487d30d16)) (q (w 0x1b7443088f50dd2 0x1b6436d84190532 0xa5a20cc7310bae 0x95415c82c10096) (w 0x1062345c3410d12 0x10661cc89031ae2 0x1064302c6051af9 0x3a24269441991ea))) (w 0x1a94386854d0af6 0x175c4808a91085a 0x6dd91f2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150190451166623586725042732548100),(1,33854018603825024171868206),(2,220453289377796),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,468396903785209861),(13,8412530502476195242009),(15,7181353014),(17,138550613057660),(18,7674638256168252850309),(24,1085473625350676640),(25,127008962437301),(26,2072663),(27,139103322202328),(29,262473817100029646079260827668),(31,463926289104052231),(35,8892199937217837563945),(41,16107880560),(47,4169432575156477370375),(48,3837283095438648746009),(50,481942341511979081),(56,1085473625417883808),(68,62871559003799853940744334),(72,16778977470),(73,981902929958609095),(74,8486204919017993150497),(79,1085493418036633776),(86,3837251565841264443409),(87,130302598029444),(88,57181517045767),(89,7932964710997578661918),(95,7637807826662960914582),(96,40877939517238254298639882952757133456),(100,108312969494662),(108,9335043396576060678180),(109,14497276039),(110,31435797858556612519829510),(112,139103322202196),(114,100067639189659),(117,16980549822),(120,3910948459697859174406),(122,132503634845841),(128,1139543211641315502),(132,328785314934104084),(139,98966516727957),(141,495452590638030889),(143,382841706011402265),(147,3911173669917072728105),(152,72544293960501566989910176),(154,3837359656632179695633),(157,869295345141801113),(166,1108012516355858567),(171,9002839870919159234708),(173,9224444011776878903463),(174,139104060186805),(175,76473450488747290592059524),(183,76171218997757654090457127),(188,31435871776160389786099744),(191,2211045120614873819911350741155844),(194,1085495067438293168),(195,824258248752439446),(197,7896017197252722999317),(198,609139043364072639689982730397),(199,1126020867819806867),(209,1040449724912705683),(210,76472970819332340091953300),(212,137453383458975),(213,711647910324084761),(214,66800272805682562840428701),(219,36558191927280464109599749622318907532),(223,1026940575633997924),(225,869298094457880745),(226,1085494518219350184),(227,1108018012437602461),(228,609131482928494477004608053256),(229,74357977846842487905829064),(230,9039940542793661399240),(235,596756922851208703373591519240),(236,8301750990182512992398),(238,4239536171769933726358021428469917),(255,711654512695975969),(258,9297807599672186118169),(262,8080529675635695755414),(263,7932924204995587580049),(267,4612194980716322824233),(268,725166955476254736),(269,16980295764),(271,6678482549341814923397),(283,9334876759545986842757),(284,56631627399206),(286,68723033874473),(287,463926289976598566),(290,55530236485637),(293,10773132750418941878276),(294,10773348923201055662084),(295,722988418703555085364703068164),(301,4949502225844974456960681499984005),(311,262474420308376188456381071364),(314,16980558014),(316,4058752127207096115207),(317,8412679160296561352741),(319,55617081744409742328144007),(320,32039928803546089866297350),(325,1080963426908545158),(333,468429892825489476),(334,7932969250889076744342),(335,7933005276386017091719),(336,1139534415615606891),(337,3837170491152367140900),(340,1044962120432017583),(341,139104395649205),(342,70125113957525223443341445),(345,70427603671345663134802062),(353,16175128766),(354,18611402986110344452974753768157003820),(355,9076640358562769764518),(356,45943018532041836238258231),(357,123709488029849),(358,60480052568102),(359,307041168638452088749129244700),(362,72846562326915467196104877),(364,12483674284),(367,9335137994716411928769),(368,17614380569795091695721936420354703364),(369,604187283428337088971148689572),(377,4888627757516640124024896825491624),(379,508966138433806404),(383,74356280566225577106915463),(384,117659019157544),(385,463926290647785513),(386,981897982156210240),(387,468430989786751023),(391,9261337509272361509036),(393,515045321926098099812703469702),(396,69520245147285744533102742),(400,1139531665762689197),(402,57181383303245),(403,16913006689),(405,14362673192),(407,64681257979041852273532953),(409,123709488177350),(411,106115355779217),(413,69218308948374753267679286),(424,7084410009151618744464),(426,8892199942721033732249),(433,756683907134595081),(435,3394583752918373408805),(440,1130530513351966886),(441,1139543211641413805),(442,9298285048309339881502),(444,1085491219751182481),(445,56631627014151),(446,846777897163456660),(451,277329702366427932968436203593),(453,16510730467),(458,1085491218677604457),(460,14362771508),(461,8892402623948269338766),(462,1085494519158989007),(464,855785096552431766),(466,22290587530357466705311277388095123794250033373352),(468,828761848849604741),(485,33539064520726),(486,9335065929974206136480),(488,9335156015163040694444),(489,1393940871913791707738665235563190138924376085),(492,70124486754712069675851909),(493,292749920375570440),(494,16510312603),(499,2028451431028214260836165646172166),(500,900799095948648457),(506,58830852235332),(508,8265109728906215358614),(509,3837386685926861103129),(511,68009641311112967805321352),(512,139100905914525),(520,262460819782225059435908317188),(522,1139543209560957085),(523,80273342496855),(524,1085493966919860276),(525,1135011022027219100),(527,1108009217821368521),(528,8052379073469495423900540716916757),(532,981902380337037398),(533,1085494518957400233),(534,486445941139349577),(537,1031430430359216309),(543,8523251546600273862791),(545,1139543209829392553),(546,8523220018653901873302),(549,9003056068993060839629),(552,4462585730052859261148631011664020),(554,851216067862069280),(555,9335083946570933510313),(562,8892344074403931488409),(568,108311694327940),(569,109411205955716),(570,124804368744580),(573,62129185595465),(576,1035953271506542656),(577,7121289985949593690134),(578,1139544862318100653),(579,468429892288323589),(580,1139543212245352635),(581,30225949719762040749342724),(582,5829873724570430832665),(583,9335137994714801250478),(587,125358017413317),(588,46732801245213),(589,125357748953237),(590,125358017388676),(595,8892362091551219982469),(596,1035937877538447412),(598,139104731668687),(600,1040455772629557383),(603,138551887798344),(606,1013428677307277457),(608,8523224525002509590663),(609,1035941177416278150),(610,12282396724),(611,1035945575865442438),(613,131957302001805),(620,8892393607403165769904),(621,564565338840071053879502151705),(627,70126220802706441380372616),(631,30239321407495),(632,139104730144790),(633,139102649770006),(634,1837526928123871308),(636,112709740839044),(638,1085494517548261569),(639,113809252466820),(641,9298244508218461790415),(642,120406322233476),(643,1139511872942645421),(647,139104395632813),(649,123709823844385),(650,16912228436),(656,13423386765),(659,138554371768461),(663,57181517520975),(664,1139544860976062652),(665,135256105033900),(666,1139543210634780829),(667,132504104657077),(668,57181517635663),(669,1108018015457779889),(670,3837377671030823395333),(675,118211392749711),(676,131402243891334),(677,1130504673687797908),(679,3837386668332527419400),(681,8412679115214369923092),(682,8892199942722308792465),(684,1013428127551529143),(685,3837359656632179826705),(687,463926292258414633),(688,277330608876325199904686833680),(702,121510062096436),(704,55529699713069),(709,31435871731112846089723913),(710,609138438975003871658447847592),(713,90716957892709),(728,8892371076208741654664),(729,1139543211305771167),(730,72846340961489029965455529),(731,118761685917903),(736,9335178533707510620334),(737,1139516820744765464),(738,14610384314611744284750),(740,1026943871617933408),(741,85770296369245),(743,135256104861855),(744,141574247866742761473924143198854260662292),(745,824256599887757462),(747,15033860148),(748,8301958157414907936913),(758,138553499295900),(760,1013428677307343008),(761,968375087236817055),(762,8301791526421677801502),(764,3136194208104395808793),(766,869295895300268177),(767,132504104681649),(768,1085495069048963248),(769,1139543209829458101),(770,130853963833396),(783,15436906723),(791,70126147051758943091368069),(792,1062977070777794724),(795,47758325907476334858387476),(798,98531513050719485707272264),(800,1139543212245393585),(801,9113547359708362563741),(803,1085494519158989001),(804,16913400000),(808,2693517391279308349460),(809,702645111263600673),(812,5071211539956281620081358929363128),(815,328779816906178577),(819,3800358072196287201305),(820,72846082535910472374550687),(821,118761685704857),(824,105565196787764),(827,4169292949822187552793),(830,9335151506614134505585),(837,596756620619618681836570779817),(845,238706724847099912),(846,3837386685926659776537),(847,828762948294221974),(848,8560262142083443769477),(849,1085494519158808745),(852,14430027926),(853,118210789040278),(854,15503704239),(855,13429788193594314162220),(866,1135039063399366828),(867,7379454313388203778068),(868,1135039063399170220),(869,1135037413527748780),(871,1040437074555568168),(872,1648379043718479918),(878,40047821151067370615522781199652519961),(881,887249263464357913),(883,1080995317645164718),(885,3837251568591855362053),(886,1139534413736255641),(889,4169428086949006450729),(897,1013428127551529120),(901,72846562313399169212326057),(910,184664628830322705),(923,6641539463866080239633),(930,1319601424962887689),(936,72543851180095353537355945),(942,139104060407996),(943,46733271146521),(949,1949886),(950,9298185943824139460677),(961,16510574782),(962,7010483411371720622227),(963,216055242866692),(964,218254266122244),(965,869298094524981415),(966,1751958533056086060),(967,130618134431408136),(968,222652312633348),(969,609138741132487128346504085672),(970,1139545961024725149),(971,262471096758649569837196713990),(972,57181517258799),(973,135254359851079),(974,1026938374059794518),(975,8892199941622528712849),(976,40546078726349731936860903593536077972),(977,1035953273654026336),(978,72846082454832482526281868),(980,1080983771162443888),(981,70125667467949770584432773),(982,1040435979809628329),(983,65289927048272686871511094),(985,70126110225837986101665990),(987,72846377778403339872559238),(988,57181517307911),(990,119861130412236),(991,824242854582845526),(992,1783483730447679532),(993,1769972933713313868),(994,1819512527466643500),(995,9002857885867424759941),(996,1126035162880852174),(997,1139542662556868814),(998,711616575517999159),(999,972895730502393991),(1000,16510787822),(1002,3350845),(1003,1085473625350774944),(1004,32038895686789422668677150),(1005,138553499295951),(1006,118210990121095),(1007,7121222419309793493125),(1008,1126035162947633327),(1009,9002880402216092803241),(1010,7895918079571503816727),(1012,72846082459332233862955144),(1013,8892375604550803300525),(1014,16980517095),(1015,360328107062009881),(1016,1085494519158808759),(1017,76473671809121789301661864),(1018,3187055),(1019,42041906573286160531265475046471565472),(1020,3837283095438514528281),(1021,563007134804582473),(1022,35737819144217),(1023,131945757851678),(1024,1013428677374386335),(1025,139103590604993),(1026,1035953270835454006),(1027,7084310912915574169664),(1028,127008090284230),(1029,80273342496875),(1030,1080982120821088406),(1031,1040432681274720431),(1032,981897982156013608),(1034,1139537164662710374),(1035,59380540940324),(1037,1026900988382969956),(1038,292764214899236889),(1039,131951194325124),(1040,900800198816596040),(1041,80273342496852),(1042,9003051563741280059564),(1043,8301904132363334844569),(1044,864771401797632064),(1045,1134987379439861884),(1046,14698422455),(1052,3726625152843020312601),(1057,657604719426961424),(1063,16913186940),(1065,981897982155816976),(1070,9335160519309470924981),(1075,684627416702812184),(1083,702645108310474773),(1087,1013430876867518665),(1092,8523265057398753271955),(1099,123709487784083),(1102,563012082606973001),(1105,454914145603756037),(1107,711649014467035166),(1117,131955758202966),(1118,1126035159726399649),(1119,126459139391593),(1120,463926291520200745),(1121,963850593599782998),(1122,126457260343401),(1123,900803498021822473),(1124,7932964725840985636894),(1125,626470203840285489743847989396),(1126,16443564239),(1127,55528894136325),(1128,7379400274594278998037),(1129,1013428677844263072),(1130,8486484173537817460935),(1131,16980041887),(1135,819735405523927094),(1142,1139534415212847257),(1147,1139548160047898817),(1151,609131484625743565970310037577),(1158,1035908187637710950),(1165,9076770979991910400132),(1169,1008886589873487968),(1177,1076488417469587590),(1180,1139516820946346144),(1181,1139516820744904852),(1182,569517707998462831072835338393),(1183,9335115471767653818518),(1184,55528894308372),(1185,688193),(1186,3984965149812410720297),(1187,55529364168745),(1188,16779108542),(1192,126459139653737),(1202,7932955736791659626649),(1209,463901001410486280),(1215,1008926177124515936),(1220,8302012198407855849541),(1223,9076779987745552056524),(1227,238707824627228694),(1229,981886983952621719),(1231,9076653869361651949718),(1232,6936804533563372576901),(1233,6383316631413488566420),(1234,12953575596),(1235,14497276102),(1236,382835107532316694),(1237,125357748715625),(1238,68009641239055924328562821),(1239,972895726811005060),(1240,139104396026076),(1241,14497276054),(1242,262470492037476336639267717129),(1243,56826191963905616159858828),(1244,1013428127551529110),(1245,68723033743385),(1246,71334740861516989435453573),(1247,1085495069048840375),(1248,139104798736604),(1249,9297884160865784561694),(1250,9335065917328211648672),(1251,76473450448202800123027508),(1252,106115691282591),(1253,1013428127148851383),(1254,139104597278908),(1255,65289410679069454651039877),(1256,139102986404021),(1257,139102986444981),(1258,1013430876934512799),(1259,977365238222061640),(1260,977365238222078024),(1261,64987179143083960426365063),(1262,137455463833759),(1263,7121303501147932459156),(1264,828762948696793238),(1265,76473561187226685007274180),(1266,5829873772402676318229),(1267,65288783476248604302254213),(1268,1108004270018846867),(1269,139104597409980),(1270,65289927187903518518485139),(1271,1112492474403037332),(1272,106115355779241),(1273,106115691282516),(1274,69822218406320263755006085),(1275,118761685459091),(1276,1139543212245614780),(1277,139104060145843),(1278,1139537714687090857),(1279,1139548160853319900),(1280,1139543212245459140),(1281,1013428127618572441),(1282,1139543211641372845),(1283,8892199942722308997289),(1284,968384434159108228),(1285,7047480494406002516116),(1286,1139548159443738805),(1287,7121298993149788815517),(1288,9335151503314123161757),(1289,1013416029701980302),(1290,131956697792617),(1291,134704671678662),(1292,454910296508121096),(1293,1085495067505320125),(1294,7896039713597162946600),(1295,132506654875825),(1296,105015844151461),(1297,1139543210634739869),(1298,8781695141206178586793),(1299,1139511323186667673),(1300,12819292332),(1301,6641553030194527731764),(1302,1130522268155822230),(1303,7895931627206777421888),(1304,725165861937872960),(1305,626464154635858901331324870681),(1306,9335137999664684245200),(1307,1085494517749522601),(1308,1139534415280079053),(1309,824258248953766023),(1310,1013428677374107801),(1311,76171218979794942963597436),(1312,139104060407987),(1313,131954281480216),(1314,9335137996365679403184),(1315,9335137996364538290345),(1316,72845197092194933510815880),(1317,9335151485721332916377),(1318,454896551270359060),(1319,711652310518341665),(1320,8892199942722308776081),(1321,16980558062),(1322,16913399905),(1323,1139545961024364703),(1324,1135033563357347945),(1325,1085491219013042333),(1326,139100905971886),(1327,135255903682739),(1328,139102919057565),(1329,14429634631),(1331,62871706505693199774892168),(1332,98966785171508),(1333,3800484171886811750438),(1334,8302003220902125445140),(1335,9335160520960953245874),(1336,454910296507981865),(1337,1013430876330598560),(1338,8412616123095850721344),(1339,869299193499615293),(1340,869298094524850321),(1341,1085498367650955437),(1342,1108009217820975257),(1343,16845750444),(1344,1085473625417703581),(1345,1035953269224841246),(1346,810733700538114069),(1347,9334921792243591536797),(1348,5111763977345377460464585245327517),(1350,55314776489014043176312982),(1351,184665178586136593),(1352,8412616116498780954676),(1353,83015275585556),(1354,8412616117598292582454),(1356,125357748953253),(1357,81919790981188),(1358,9002857885867559002276),(1359,8855419053362740609158),(1360,46732801245209),(1361,1744497694461101755688331256176646),(1362,106115557138606),(1363,103915996954781),(1364,7084401004151520624668),(1365,4169419070955336572998),(1366,6715326495144419672197),(1367,120960977199261),(1368,6198808653876867432469),(1369,8892375605650247983280),(1371,864776896871931929),(1372,436866207963070484),(1374,4949482415780776796520441406890021),(1375,81915763957782),(1377,139104731644094),(1378,819741999438700567),(1379,106115154485398),(1380,138003743482060),(1381,62870636653085369849487502),(1382,8523260544995784310824),(1383,66499000599473590939918484),(1384,46733271146525),(1385,68725181423645),(1386,1044962122311327951),(1387,1085498367650930864),(1388,113260906135695),(1389,7121298997548305088657),(1390,6715317487940734992405),(1391,574474002033395896488501248134),(1392,869298094524858513),(1394,596759340850327303037004316812),(1395,118761685328007),(1396,963857191877664901),(1397,127008090284233),(1398,972895730301067411),(1399,468429892288585764),(1400,130299108040772),(1401,16778797239),(1402,137453383458999),(1403,1013429776952729733),(1405,711616575517696023),(1406,106115557081245),(1407,73752887558569537844977832),(1408,8301904129064263073949),(1409,9297969744653746610197),(1410,68009752068149049088393352),(1411,138554572472344),(1412,91816603746407),(1413,292751019887214600),(1414,2292182186669900681311935191465990),(1415,8892344059559383851165),(1416,8302007723402242293917),(1417,9335065929974206242976),(1418,54407491301512174035476500),(1419,1108003719122002073),(1420,1085491219751624864),(1421,1013430327178428573),(1422,4990042272347147856988088550359193),(1423,7969822190145161576581),(1424,4169432575156343218193),(1425,132506655170695),(1426,8892402627798036652237),(1427,9335043399330276221076),(1428,118761685704851),(1429,3911092592480805240836),(1430,109408387129382),(1431,8301899612812734611484),(1432,118761685827763),(1433,869295895434641574),(1434,846777897163235461),(1435,100617461948569),(1436,126457259827241),(1437,819750800968704151),(1438,105014636109975),(1439,1139548160853319868),(1440,68010010282024888819695752),(1441,846777897163456533),(1442,14362787894),(1443,1085473625350758577),(1444,73753035317191151377784965),(1445,1071983718196297894),(1446,1022420481855627428),(1448,262473817100029646078455365636),(1449,8892362091551220162729),(1450,8892371100950437871782),(1451,9003042556542897758381),(1452,3837283095438514528273),(1453,14428987415),(1454,8892199939423304261792),(1455,1013428126947401881),(1456,25390246441303524251942918),(1457,9261364533069014925476),(1458,1013428675495067700),(1459,8486470661089399333011),(1460,8449437547608159715461),(1461,9076874545743393079471),(1462,55617081735402543207481477),(1463,16175128795),(1464,8523251547150365401238),(1465,1013430326641549469),(1466,1126035153753006150),(1467,828762948898226326),(1468,8892199942722308972713),(1469,1139514621923090613),(1470,15033172055),(1471,9298239956233342033961),(1473,6494006103054195196039),(1474,9002880402215824334996),(1475,85772108734599),(1476,139104194322604),(1477,968380035106078879),(1478,139101174472878),(1479,569512871483514114816647397512),(1480,468430989786734633),(1481,604184865318429917036764512392),(1482,9298059812248247607377),(1483,135256105009324),(1484,139104395911375),(1485,1013430326641827997),(1486,131954818482281),(1487,1013428127148458119),(1488,72846340952479632224264361),(1489,125355601207437),(1490,864771401797632125),(1491,468430991397560388),(1492,30224768984008543076139012),(1494,1085497268071956649),(1495,9335160492370966266014),(1496,9002835366219214913669),(1497,262470492295739760873408970758),(1498,118210990366873),(1499,1026930676807311390),(1500,139104396026044),(1501,1787975784867209222),(1502,74357424376960783643492486),(1503,1085491220020134095),(1504,1135032463845720169),(1506,8855513643798457016494),(1507,72846267102439197969137798),(1508,3837138962656105013265),(1509,869295894964707481),(1511,9076834030941080527048),(1512,4624934140076169162931527503552660),(1513,132505581133996),(1514,3726656680789190877209),(1515,3579051196402905620505),(1516,465521072037195040879723323460),(1517,1080994217999442085),(1518,869295345343078550),(1519,34088551702553),(1520,702607724915138581),(1521,495453140528062505),(1522,125359158239364),(1523,815247201609703581),(1524,3578997135614520008726),(1525,14362542104),(1526,7932901679850289528979),(1527,85765463941141),(1528,8412584580857035210768),(1530,16980492503),(1531,1085495069048963265),(1532,76472859940697968619978892),(1533,34088551653395),(1534,968380035039142047),(1535,123709555318944),(1536,16980304062),(1537,139104597016685),(1538,106115690315806),(1539,9076622342514455814294),(1540,279806488549027055687113424900),(1542,1080994217999442092),(1543,4422030815271789737242769252040844),(1544,247715573772001300),(1545,1139531664151920812),(1546,139102650900639),(1547,4989943235330579381096770515427401),(1548,247715573772001288),(1549,74356059173770395689255078),(1550,468430990793433129),(1551,1139548161054449852),(1552,1139544862318321857),(1553,139104731275447),(1554,16980123831),(1556,7969961827025531617414),(1558,1013416031648350367),(1559,900812294652584073),(1560,1067459227310989472),(1561,137454927274174),(1562,37480832969667857997201445),(1564,1319612970976264268),(1565,328785314934104086),(1566,14362869824),(1567,869283249304879120),(1568,1031424932129742981),(1569,563012082808430660),(1570,1126035162746249388),(1571,16913006705),(1572,76471494534826902380118036),(1573,137454926880940),(1574,1035925232349929606),(1575,8892393620598513279152),(1576,8449437547608159789189),(1577,454914145604149268),(1578,1085491218744606873),(1579,869298093987979421),(1580,1085491219684466848),(1581,1040432131384615062),(1582,9335020885181033152542),(1583,37480832969667857997201452),(1584,76468395468302923059404820),(1585,238708374383042582),(1586,436895897662758932),(1587,1013428126947205273),(1588,8265109703064537825376),(1589,16174792879),(1590,414377899526103069),(1591,7121289988698641997957),(1592,139103389016245),(1593,139104396042455),(1594,1080958479307628694),(1596,247715023881969684),(1597,1085491220020125897),(1598,1085491220019675281),(1599,1108009217820926102),(1600,1108009217820925975),(1601,9335137994714465665188),(1602,16779190503),(1604,15436791910),(1605,132506655170726),(1606,563007134804648013),(1607,16174932158),(1608,46733606690845),(1609,70126110248360382553465030),(1610,1139540463197888669),(1611,64987179224159199817810068),(1613,74356870835014338048475289),(1615,70126147047260292071727273),(1616,382823562458898454),(1617,139103590424749),(1618,105007051694105),(1619,5608368697541545656344),(1620,869298644079050780),(1621,1139544861244358813),(1624,1013430876397641885),(1625,135254427492487),(1626,972895730904801415),(1627,562996687028002841),(1628,328798508603850769),(1629,138003206561927),(1630,1013430876934512793),(1631,184665178586120209),(1632,3136131157709478371345),(1633,968373436022988947),(1634,8892402629995650343087),(1636,8302007725051778171037),(1637,14765744282),(1638,14027448510),(1639,8781695141207319584934),(1641,1008926177124515965),(1642,65894464024312463240667261),(1643,1049465172316979241),(1644,1824004580007124998),(1645,9076834030941080502472),(1646,8523301086745326813319),(1647,56629010030633),(1648,139102650900663),(1649,72846340934460285912645768),(1651,65289410679070554162667655),(1654,3800308532600386084889),(1655,1085493418036633764),(1656,1139540462862327995),(1657,139103724642493),(1658,64987179224159200287596694),(1659,3136275284443231625238),(1660,824256599485046934),(1661,247715023613493265),(1662,119860593524820),(1663,127008090284182),(1665,382835107062530056),(1666,108308070047764),(1668,591805464962424588981524570308),(1669,16175128745),(1670,1071984270166769830),(1671,1085494517078237350),(1672,76472491059855291508211846),(1674,711647912471830561),(1675,981897982155882520),(1676,139103322202266),(1677,131956832010345),(1678,9335178535359059845294),(1679,1080925486777049109),(1680,463918594066292761),(1681,131957436235919),(1683,80273342496881),(1684,139104396042430),(1686,104460584804390),(1687,55315034761450421757214855),(1689,1139516820879048857),(1690,118210789040287),(1691,13893116079),(1693,106115154485383),(1694,11073454133),(1695,1040455223410417817),(1697,14905203422929881440260),(1699,9076653868811761819798),(1700,137454927143102),(1703,8302025742745802571921),(1705,1139548161256030396),(1706,1769943792292634630),(1707,74356059178275094559817878),(1708,11073396756),(1709,139104597278781),(1710,569520426900938313425690534038),(1711,53803323994527478711566364),(1712,1085491220019667089),(1713,132506654793887),(1714,8302030241949530955840),(1715,29139474292761),(1717,1076479072627450006),(1718,869283249305419806),(1719,138549740183592),(1722,3726535066004918345748),(1723,855784546461073558),(1724,131953475952692),(1725,1139544860908855453),(1727,8264573720276410548248),(1728,824258249155092630),(1729,1108017465165308110),(1730,869278299288141848),(1731,869299194305052705),(1732,132504104657068),(1736,127008090284239),(1737,1085491220019650705),(1738,9335065917328211706009),(1739,132506655170758),(1740,75566940456348175727583382),(1741,16980041900),(1742,68723436593188),(1743,46732801286149),(1744,7121289988698641997972),(1745,1035923583082487951),(1746,1139532208941039644),(1747,1139536056761712694),(1750,4989940759450500810372508963602568),(1752,124809201172684),(1753,6936696433976968110220),(1754,995397782834733202),(1755,328789163828871193),(1756,1139531664151330880),(1757,9003096605238333579460),(1758,1139537713949147248),(1759,69823767986873899437777020),(1760,9002880403315805626516),(1761,869283249036984348),(1763,6678424000340991131676),(1764,139104731693276),(1765,981897982156128310),(1767,16778715308),(1768,1135026966690889852),(1769,139104731586767),(1770,16980435151),(1771,1035947774888738918),(1772,9335065932723051692134),(1773,8892375591354986004653),(1774,106115691421877),(1775,106115020169376),(1778,869298094524932256),(1780,58336611337101117405700117),(1782,8892375604548789969060),(1784,139101173612598),(1785,16174735532),(1786,137455463948487),(1787,9076770979995400216723),(1788,1139543209829376169),(1789,391842306719981593),(1790,1139516819939524761),(1791,8892344073304956895284),(1792,1139536614907191453),(1793,1139543211641315487),(1794,1139516270989172894),(1795,9335065914578023194772),(1796,6715299436706505596949),(1797,12819202207),(1798,8264952076524132671509),(1799,4612194982366664106057),(1800,5756032705080064180249),(1801,131952670154792),(1802,8855247886883912065045),(1803,810733705034899477),(1804,9335138000213634588829),(1805,8892393616748611764393),(1806,626469901461126026355683360796),(1807,9335065906881441800340),(1808,109408789790823),(1809,105563317837848),(1810,1040457421158785193),(1811,1139543210634698909),(1812,609136323133350497794323972231),(1813,139627533044989972),(1815,1013398437112578076),(1816,9335047910077265846336),(1817,72845750530553640209686664),(1818,131398619684934),(1819,1139543210634682537),(1820,981897982155915292),(1821,1139548159443640494),(1822,6678405983748827086872),(1823,8892402623947866505385),(1824,824242854582845524),(1825,508963389520248870),(1826,12819341489),(1828,3837305613436785328133),(1830,8892402629997059506345),(1831,8523220020303169265814),(1832,1842018978516606982),(1833,1085491220020060320),(1834,486445391383273513),(1835,88255274563517779733061636),(1836,467996952189886081485147242632),(1837,8264843990133075779605),(1838,68010047270111171421732997),(1839,9076667382909313130665),(1841,4706088545150464936051577227116678),(1845,1067476821510561952),(1846,1139536614571491485),(1847,72844901930781155305906355),(1851,6789217066326187810969),(1855,495453140528062511),(1856,1013431426018943123),(1857,1139542110183596189),(1859,72846340947958439605567645),(1861,9335065932723052249140),(1862,626473226191606417275875491999),(1863,328776518169952263),(1865,74356280539203979342659716),(1866,1035927981732978822),(1871,3136239256746529644569),(1872,8892375604549595300013),(1873,106114214764697),(1874,7121271971552024567961),(1875,102266461036689),(1876,1139544861244244125),(1877,1080995317645164711),(1878,8301904131263823184031),(1879,139103590424767),(1881,436871705521192977),(1882,76472860120867245636517928),(1883,4990042273254063605149242020479144),(1884,574473094674898860917516206212),(1887,56628540153878),(1888,5071199146349534565207778727813277),(1889,1139543212447031489),(1890,1139548160047816861),(1896,1139543212379611241),(1897,1080989269927731296),(1898,8560329682332482371753),(1899,1026913084218613784),(1902,981897982156275784),(1904,103909553512473),(1908,1103502869683200157),(1909,486445391383175204),(1910,8264843959344669401113),(1912,103907405889556),(1913,127008023036054),(1918,1139536614907035805),(1920,127008694264009),(1922,132505044263071),(1924,328780366661976081),(1925,328798508603834385),(1926,105010273116201),(1928,15053101672080754704428),(1931,6715317451105015078933),(1932,7379508363184359145493),(1933,8486204891529061244949),(1934,8412417914134711410709),(1935,8486204919017993052181),(1936,16175128803),(1937,1026913084621266974),(1938,1035953270701236276),(1939,65894058146376852752597022),(1941,16107962433),(1943,8855198339041673674776),(1945,76473561182722535221584076),(1947,1139544861647274177),(1949,1139534415615606868),(1950,5829819668180561502217),(1952,1139534415614607388),(1955,8892235973167320187033),(1956,8892199942722308874393),(1961,1139545961829769405),(1963,864796144030818462),(1964,6715263401312416636937),(1965,1139543212245614811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1969571 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d420c86d30c09 0x5fc03384d28833 0x9e438883d30a9a 0x2e9c36686a5058a) (w 0x2a4436e842d0b0a 0x1ba426288f3120a 0x240c48088f90ff6 0xd1416d88fb0952)) (q (w 0x1cda033c41917a6 0x1d0403581c90352 0x15342bd8dff107a 0x6a639885d70832) (w 0x2f4c1a28ea100cd 0x32c444140678832 0x2a443cb85bf0baa 0x1fec31d84a111f6))) (q (q (w 0x9e42eb89051202 0x23e425484c511e6 0x388464942c59206 0x38fc3468ba10d9a) (w 0x23ec2c188fd0b42 0x15f420c834b0bae 0x19c34482c487a7 0x1b3436c8e8b1212)) (q (w 0x342c48183d30afa 0x23642c188fd17a6 0x175c20c88fb008e 0x19c38586dc80cf) (w 0x240c1a58bd307a6 0x23642c188fd1a16 0x15f420c88fb008e 0xe545d08f2480cf)))) (q (q (q (w 0x342c20c8bd30cae 0x175c47d858311fa 0xf4e09288a0858b 0x2a140f0821d1629) (w 0x23e40d48cb10c2e 0x2364162806718f6 0x23ec2c1804711fa 0x131447985d70832)) (q (w 0x19e0948e8e808f 0x28ac53441a98502 0x1064227804710c2 0x92a023c5d70bf6) (w 0x11c6bc424b8e8a 0x10662808d82858b 0x23cc16284f31211 0x2182254c399098a))) (q (q (w 0x2d942eb43d387a6 0x242460a86708afb 0x218409288a1058a 0x1314479857d0b46) (w 0xe642548047120e 0x8741e942c58bae 0x131447988f51456 0xb143be85d70bf6)) (q (w 0x11e2548047120e 0xb1644c80f910f1 0xe663208aff0bfd 0x1cac2038d95138a) (w 0xe621e9c22f0776 0xe661a584070e56 0x101c1cc860308cd 0x9b415144a98776))))) (q (q (q (q (w 0xa8e1dd807084db 0x11b429d86ff1a11 0x131621b8733076a 0x15f601b85f10f79) (w 0x1bd43f3850b0f85 0x11ac36683230c7a 0x22b2285c9710ed6 0x175e20e843d17be)) (q (w 0x9d428587131805 0x3e42c785850bae 0x2e344b7888f0cc2 0x34dc6ea85bf0bca) (w 0x256c264852b14e6 0x356a285cc251226 0x18e420c836b0e26 0x33ec45646058bb6))) (q (q (w 0x18144b7872f13ba 0x274c424804701fe 0x142c21485db1a9e 0x25d42be85a710da) (w 0x256c61289130e76 0x17842b586168a17 0x1852285c96b0a16 0x16ac01b87bd0bc2)) (q (w 0x223c75784da8c0b 0x18642df85e5199a 0x18144ad85ab0c2a 0xe3226dc94d10da) (w 0x40c1404605883a 0x1b341dd8279008e 0x2e34302876b08d2 0x223c214852b1a6e)))) (q (q (q (w 0x16fc2ed85e50bc2 0x1bb4472827312e2 0x2b42302cc251226 0x19c6447863d87c2) (w 0x1ca436ecd7b139a 0x274c02386f312da 0x239461289130c0a 0x253433984db0dda)) (q (w 0x1dc44bb88bb0a16 0x256c4ba877b12d6 0x25b423e89448deb 0x3abc02386ff8d4a) (w 0x176c13a8db90eba 0x25bc679895b0e5e 0x11c39486fe8e17 0x17844e98f370eba))) (q (q (w 0x3754472870b0f7a 0x1bfe4b78cf312b6 0x16ac01b83cd0f79 0x33cc6ea86ff1bfa) (w 0x253433986f512de 0x1df44b589770a16 0x25d445d877b0ee2 0x1a0c37f894c8a17)) (q (w 0x25bc76186570d02 0x26c44b646f5889e 0x11c4ad8a710c0a 0x136c37683d311ca) (w 0x1b421e9c6f5129a 0x23942af811b1722 0xdac4d28a7689b7 0x11c4368a4701fe)))))) (q (q (q (q (q (w 0x27146fe868d0696 0xb7c4ad896d09b6 0x244c37483d30aea 0x123a16fc6f5184a) (w 0x25b4472894d16a6 0xb7c32d86650cc6 0x1e0441787f50dea 0x17ec28586e9089e)) (q (w 0x1b6421442df8e8e 0x176c2f0870707a7 0x25344ff86b10aea 0x195c32d866312da) (w 0x17841e9448f8e76 0x27fc3438a350bb6 0xea1e9c5750e76 0x14ac43680f903f2))) (q (q (w 0x223c2be84290b4e 0x16fc2ed85e50bc2 0x25b430b895b12e2 0x317a1e9c57507a6) (w 0x136e5d382470b0a 0x11f42168aef138e 0x1d5c4ad85ab0e56 0x14242b786b70c36)) (q (w 0x1cec3a386e90852 0x223a2bec96d129a 0x294c0238e191922 0x1a943ab89c10e56) (w 0x15f40708617085a 0xf4c4a6873b1ca6 0x1d622bec48f12da 0x1dac38687131c8a)))) (q (q (q (w 0x1b642b384ad0d4a 0x17844ad8429085a 0x1cec4b6857d0bb6 0xf4e1e9894d091e) (w 0x1dac2bece450e19 0x178421486d90ace 0x27fc3588b3f0bb6 0x15f43ae46058e76)) (q (w 0x10a42b785e10d6e 0x34a45b786d31baa 0x24a430283d312de 0x11a16fc50b05be) (w 0x15bc30b43d38546 0x1bf4743457d8a16 0x175c447876b08d6 0x92459546d19376))) (q (q (w 0x26243148ba712b6 0x1fec3dc86d110da 0x25c46ef834b008e 0x24a441689130c2a) (w 0x196c16f89770eea 0x25344b68b6f12de 0x394c21486170aea 0xa368c50b0afa)) (q (w 0x1fec08d855f0f32 0x2394139806d054e 0x15d432d894d0da2 0x185c4b789131092) (w 0x16bc5b7882d18fa 0x25c42be8e530852 0x1dd4494850b0dd2 0xe4b682df12ee))))) (q (q (q (q (w 0xdaa2afcb5911c9 0x2b4c023457d87e2 0x223c23e855f1bbe 0x212433685dd12b6) (w 0x14642bd894d0852 0x157e2a685750ace 0x3a8c30c8e3f0b55 0xd2c21485ef0db2)) (q (w 0x2b4c44785e30bba 0x157c6ef804712b6 0x2bbc4ec46d192ee 0x17fc58083c30ddb) (w 0x18643b584370862 0x177421486d91a6e 0x223a37ac5fb0bc6 0xd942af86f50932))) (q (q (w 0x1b443ce827b12b6 0x1dd4494896d0006 0x157e28582df12ee 0xb864b8827305c1) (w 0x25bc5b784fd0bdd 0x32342df88a305c2 0x256c197894d12ee 0x1074676896e85c3)) (q (w 0x140c3b588ad0d02 0x177421486d91e0a 0xcbc4a682e10bc6 0xa8c489886d12b6) (w 0x1e742af80470fae 0x25b400186d111ca 0x25dc3ba89290a16 0x175c696400385be)))) (q (q (q (w 0x2fdc4b7866504e6 0x223a170c5750d0e 0x26942358ad315fa 0xd2c5a98ba1008e) (w 0x1a1c17088e51bbe 0xf842eb846a85c3 0xd2c02380ff06d6 0x33b4456432f9bbe)) (q (w 0x2a922afc41d087a 0x11b423583c318d6 0x25bc4b983230abe 0x239433c806f03ae) (w 0x564170894d065e 0x296c21441d78712 0x1e22106cf05041a 0x4b409787c11b3e))) (q (q (w 0x8344568425084e 0x2b4c11e811d111e 0x25c41398cdf0722 0x25ba106c2a3008e) (w 0x75c436820d0586 0x187433d858c841b 0x25ba151c72f0da6 0x107421d82a319be)) (q (w 0x8361c48299041a 0xefc21d868b1349 0x83447286a306aa 0x75e1c481d710da) (w 0xed42368b471639 0x59c0f588ac841b 0x21243a1806913ba 0xdaa151c34f0bfe))))))) (q (q (q (q (q (q (w 0xa8c23582e187c2 0x2394106886d01fe 0xc439987f1008e 0x75c48987d7086e) (w 0x1dd4494800312b6 0xe28582df12ee 0x21b2018caa5008d 0x22b420e8dfd17be)) (q (w 0x75e21b8913087a 0x2bbc76186811299 0x1e7413d8cdf12de 0x25b44ad81d711ca) (w 0x180c7578913008e 0x6a0ebc41d086e 0x12a4203886d167e 0x223c081895a841b))) (q (q (w 0x2cfc1f0840d06d6 0x834023830312da 0x836694896f0e76 0xc8c1a78bc91091) (w 0x11c59f846b04f6 0x1ccc1d6886d1ea6 0x83448989391a66 0x25bc39d88e50cca)) (q (w 0xdaa151c1d71a52 0x11ac1f0840d0316 0x37f46fc834b008e 0x24a44bb81d70546) (w 0xc4b5877f0ee6 0x176c7ad40038a16 0x223c0f08ca083af 0x87445681250452)))) (q (q (q (w 0x244c001822f10da 0x11a151c95b184a 0x342216fc9d30dba 0x11dc7a4868d0b52) (w 0x23942168625129a 0x256c4b88639024e 0xcbc694896e865f 0x1ae44d287670df2)) (q (w 0x1c4c7a9875d0d4a 0x25b4023873b05be 0xb7e4ad89d31362 0x9ec7a980d912dd) (w 0x10dc22187331a52 0x26c44b689d3008e 0x196c761896e81b3 0x36448982df0cae))) (q (q (w 0x36615189b112da 0x253413dc10318a5 0x9ac7518f47111e 0x10742eb838d10da) (w 0x3d24751867085bf 0xf8407589ea865f 0xb7c197886d0ebe 0x574023830311ca)) (q (w 0x1fb44b7895b0b7e 0x14e430440eb81b2 0x21b407f803b0a5e 0x23946fc8f49008e) (w 0x1ae43aa89a5041a 0x7844b8865b01d6 0x1fb44b785bf0006 0xa8c4ad896b01b2))))) (q (q (q (q (w 0x239436d8e4c8077 0x3abc59f820d171a 0xec4b686b10c82 0xee151896b0e76) (w 0xee01d8c251225 0xc0f08ca112b5 0x223c4568913024a 0x8a410e8c2510da)) (q (w 0x25d43bd896b145e 0xee22780030076 0x3662ba868117ed 0x8a444780f912b5) (w 0x1dcc517886d12d6 0xc227803b12ee 0x4940f0816081d7 0x87445680eb02bb))) (q (q (w 0x1dcc517886d12d6 0xec4bb8003089e 0x474563818a81d7 0x2394034816502ce) (w 0xbe46f9420d90da 0x8341a58e1b0386 0x25d42278a2f03c2 0x8c442482290ee2)) (q (w 0x25ac07589130006 0xa8e01d89770ee6 0x70c72f818b02cd 0x2534035820d0696) (w 0x3ac48987330546 0x8a43b8897503c2 0x21242278a2f10da 0x25dc3b9896b0462)))) (q (q (q (w 0x1da2075c0030076 0x1adc3ae89c11c8a 0x1dd44bb873b0bc2 0x22ec494877f12d6) (w 0x1bec4e0418b81d6 0x10a42ed876b04ea 0x1bec52941c3991e 0x176c68e875d0e26)) (q (w 0x83672283110e76 0x11c50e859306fd 0x1fb44b7860512da 0xa644f586a50e3e) (w 0x1214705834d0466 0x10a425687131956 0x62c0e18e45041a 0x25ac45d877512ee))) (q (q (w 0xc07589290efe 0xd441bc83c48547 0x324402382a30fe6 0x32ac242860d111e) (w 0x12b43898733139a 0x39144ad820d0852 0x1814001818b0386 0x1dd44bb877f12d6)) (q (w 0x62e07588bb1252 0x1fcc1c281730789 0x10a477584ad0476 0x176c2f086a51c0a) (w 0x18144b689d113d6 0xe2439587ed12de 0x24a40f0845511ca 0x176c2f0842882e7)))))) (q (q (q (q (q (w 0x382c7018c8f0387 0x5cc001420d8a1e 0x25ac10688ad0846 0x22ec3ba89770efe) (w 0x1d6a0b9c0eb1252 0xa8e395873b08aa 0x253416fc6a50859 0x10a436c8e3f0e1a)) (q (w 0xa8c17cc5db0c1e 0x7840b98e3712b6 0x25bc247860512da 0x108c0c580030fda) (w 0x1dfc4b5820d115a 0x24a445d877512ee 0xbe44b6417381d6 0x1fb44b7848f0c0a))) (q (q (w 0x25ac3ba89770006 0x3ac45d89290efe 0x10b44a642a38316 0x1d5c36d86a51c7e) (w 0x25b439d82a30202 0x1fb44b7848f0c0a 0x1cac0c5877f12d6 0x24a43ba89771c6e)) (q (w 0x11c4ad80eb1176 0x8b440e886c8317 0x239419482731092 0x1fb44b781730316) (w 0x11c10688ad0006 0x1dd44bb877f12d6 0x5ce07588bb1252 0x143c0b98df31225)))) (q (q (q (w 0x1dd44bb88bb008e 0x18f40b9c0eb1252 0x1ae43ae8401111e 0x256c25681c31be6) (w 0x22ec3bf896b0e66 0x3ac494877512ee 0x3ac64889288317 0x3a7c45641c382e6)) (q (w 0x223c111821310da 0x24a43bf896b0386 0x256c0b9800301d6 0x5ce0c580039226) (w 0xb4436d8b890005 0x22ec3ba897702e6 0x11a001c0eb1252 0xd0c2354173880e))) (q (q (w 0x1cbc3c1418b8806 0x8362e689688387 0xa8e0ed860d1365 0x246a17cc67d188d) (w 0x2bb427187cf00fe 0x1cd425985770b42 0x3a46e082c48607 0x17742f887a88623)) (q (w 0x1c54760432f8bc6 0x117454443518e32 0xde618b829686ab 0x1ea2214c1251d7d) (w 0x168401b8703079a 0x11562c18966879b 0x260222eca6d0f95 0x22dc092845d1572))))) (q (q (q (q (w 0x347c22a8975182a 0x8a4197861488bb 0x26ec44c432f8b42 0x29544c0832f091f) (w 0x255c029845d133a 0x11760928ab8865f 0x25d460a8d1f116e 0x14a254ca55006a)) (q (w 0x255c25489811e02 0xc24167432f865e 0xf2e1c8838f0796 0x11544ba85a5134d) (w 0x12cc25787c88953 0x25d4398873b0952 0x21e44ab8a5508aa 0x10643d444a9865e))) (q (q (w 0x260450187310ad6 0x12b602984b3095e 0x259c2c189a712e9 0x21e425688790b4e) (w 0x255c19784a91302 0x27b414f881e865f 0x169c02984a9939e 0x12b602383bb045e)) (q (w 0x22da257c0930665 0x39c5f6811d1c56 0x17742dc8899058a 0x259c257835b10f2) (w 0x15ac30c450b8c2a 0xf3620383cc8a73 0x14e428580df1365 0x3c0420c85ee8a17)))) (q (q (q (w 0x14e639889d517fe 0xe14064802909c5 0x1ea450b8b310ac6 0x2b3a2afc81f0126) (w 0xa2c588855f0bba 0x142c1e68539080a 0xf340a989b2879b 0xe2422a89750a16)) (q (w 0x255c19784ad008e 0xf3406d8052879b 0xf36162816081b7 0x87445b812512ce) (w 0x21e406d81e10452 0x36e4ab832f095a 0x255c06d85a100a5 0x12b652a898081b7))) (q (q (w 0x36c4c08c1514a9 0x1694254450b80a6 0x1cac52a44a98776 0x23bc47b801a8a73) (w 0x164452a8ddf0e76 0x11c4ab84a910f2 0x14c06d8981065e 0x269453f83de8953)) (q (w 0x4e464b455f85b2 0xc6c6a4458d8216 0x152c15b8aa508b2 0x207c08882571b42) (w 0x164e1dc858d0fba 0x584074893b14a9 0x26042c98879024a 0x164e02381e1116e)))))))) (q (q (q (q (q (q (q (w 0x164c02e8c191e5d 0x14c06d832f12ae 0x12a40f0850b116e 0xd6429c837e8b27) (w 0x175e3ee881e8b53 0x157a2c6c3b90b1a 0x8d429c8b85034e 0xd642d482570b1a)) (q (w 0xcc44f8833d0692 0x255c1dc859308c2 0x36c4c0832f008e 0x69e254850b00a6) (w 0x6c254c80314a9 0x175a285c8ef0b22 0x14e602381110216 0xdf2254c4a91301))) (q (q (w 0x274c29c858d97b6 0x2954395840713d6 0x14e602383bb1302 0x101c4f5858d13a5) (w 0x21e42548538880f 0x260402981a70a16 0x255c197804701b6 0x207c55f8b6881b7)) (q (w 0xa7408e81510292 0x69e2198357075a 0x247a197cd3b008d 0x12b406d8433984a) (w 0xd7c0d1893c8953 0xa7c67a8b1f103e 0x11a0d1c1430b4a 0x78c44c429f875a)))) (q (q (q (w 0x2ff40d38c51116e 0x33220d3c3ad06ae 0x123c2b585a10452 0x30944ce81a7008e) (w 0x12b604989ca891f 0x21542bb80970625 0x1c740f0805d1132 0x38540b08d03132e)) (q (w 0x53c0d388b7008e 0x12b4280859b023a 0x1ce42d08159091e 0x13aa0d3c00712ce) (w 0x8c403f8313005e 0x22dc38e88550aee 0x1c2d0811d029e 0xa64348859b0ab2))) (q (q (w 0xbe0d387390b42 0xbe01784b31395 0x69e0a88149103d 0x69c247c5a11365) (w 0x247c22a8975005e 0x23bc3a88052805f 0xecc34284e688ab 0x247c0178454895b)) (q (w 0xed40d18052805f 0xbc43c4053845e 0x36c48f84a900a6 0xab4365402f92ae) (w 0x1a34627862f0f56 0x15d461283b30696 0x36e7378eb680a7 0x68e34084b30d41))))) (q (q (q (q (w 0x1e4a156c5ef10fd 0x10dc57a876b0e46 0x16840d180530e72 0x178c00541a38aea) (w 0x8a458d8b190c36 0x13dc28082ac88ab 0x11c5428be0855b 0xdba273c1610953)) (q (w 0x216443583f11c2e 0x215a273c04709ce 0x139c43d88f1151e 0x26cc572811d0476) (w 0x8c422f8ddb0a4a 0x184c005834503c2 0x20b43b58df318b2 0xed422a82ad086e))) (q (q (w 0x168402981a3075a 0x2bea029c575184a 0xd146ed41a38b06 0x139406c84c6875b) (w 0x1c01484f70aea 0xfc452644558922 0x160c44688e312be 0x33ba22fc3650952)) (q (w 0xc22f868708aa 0x6e4340835488ab 0x250440b80e912c2 0xd56471895f0486) (w 0x160c07f855311c9 0x1a941aac22906aa 0x178c05189bd05e6 0x12442ba83b308aa)))) (q (q (q (w 0xd946128053109e 0x2142568e628147 0x124427b80070d1a 0x28c587845485e7) (w 0x14c427857505e6 0x1edc72e40a3984a 0x1c2d3808319c6 0x211a179c49109ee)) (q (w 0x68c47188ab0e3a 0x2ba456344558b06 0x28c02387d7043a 0x14e02982f317d6) (w 0x10dc4168c8f0015 0x2232029c02f00a6 0x1ef2051c88f0b06 0xbce21b882d191e))) (q (q (w 0xba248c7d7008d 0x16844f442f385e6 0x168465944ad8e72 0x12b448d44c78e72) (w 0xbcc26387390b42 0x2ca427c42f380a6 0x2122256c5a1098e 0x115445688e50e3a)) (q (w 0x131e1a78b0488ab 0x131c22a83b31491 0x154027804917d6 0x4742ba813f0296) (w 0x117e22f8002809f 0x17643eb809f008e 0x213c22a8231069e 0xeb46c444c7984a)))))) (q (q (q (q (q (w 0x37c5f584c70d1a 0x13e409b814501c6 0x1a7a027c11d009e 0x131e1d9868d075a) (w 0x1c34352852706a9 0x2c3c2358afd0db6 0x11c22f82290bc6 0x213c2ba8437158e)) (q (w 0x29aa1aac09f184a 0x35dc472896d04d6 0x9941ae81a319de 0xd3c1a285ff08aa) (w 0x10dc64483550646 0x13c2638ac7008e 0x13f426241a389fa 0x8bc2d384650a3a))) (q (q (w 0x68e2ba81a317d6 0x13e41a288890529 0x339c09d846d0742 0x10d426385a7076a) (w 0x190c060413b843a 0x994677845f15fa 0xce41a783450bfe 0x11c09d8beb06aa)) (q (w 0x68c21a821d0fae 0x13dc612884f098e 0x14c17984ad009e 0x323c76e404f805e) (w 0x8a421b8a5b105a 0x2562029c04f005e 0x11a060cc250afa 0x222c46880c10a6e)))) (q (q (q (w 0x13c4a5802f00a6 0x14c0a18c7e80a7 0x252c2c1894d0e72 0x1704023404f809e) (w 0x306011887a80a7 0x313209dc25d18dd 0x68e2338b79143e 0xba132cb7d12d5)) (q (w 0x167a179c0470a6e 0xd401d43558126 0x10d62888b608077 0x189222ac4950015) (w 0x249222fc917152a 0x1196496892714e2 0x26321edc0f907b5 0x6c02344ad94e2))) (q (q (w 0x25645f488b88037 0x131e6da81ae898b 0x139e2f185dd0015 0x90c1f8810306dd) (w 0x1b5425c8d0c86df 0x149e092865e8a17 0x2a8a29ccaaf1149 0x154e1c7838d0082)) (q (w 0x1daa2acc141103d 0x156467f45778dbe 0x156409c8cfe8ab3 0x15f65ec80468ab3) (w 0x16365708ddd15b5 0x238a0dbc1b70371 0x1f922c9c8e108fa 0x3c54f45a78256))))) (q (q (q (q (w 0x170607c86508b53 0x178c74085dd0b51 0x16a600885a88baf 0x13122f8c1251615) (w 0x179c2d444c5824a 0xfa40b245e78bbe 0x186e2b585a88c0b 0x21f2317c52505f9)) (q (w 0x4940358c3f0432 0x113c0f0816102ce 0x223471588aa8433 0x72a254c3650952) (w 0x72e38a8a171bea 0x184c30c82230bdd 0x384231ec50109ee 0x168430a464183f2))) (q (q (w 0x194639884188c87 0xf463ae83d10eb5 0x3cca202c405008d 0x16dc2eb467189f6) (w 0x1e443dd8e568cfb 0x269c2a28a528d0b 0x22fc710468b8e62 0x32143668a1711d6)) (q (w 0x1cec59f8a531842 0x1dec47787311ea6 0x160c472877311e2 0x30546b7469f91c6) (w 0x9ec02346a18602 0x23c4651850f11d2 0x23bc5e985cd0ee6 0x3042351c3010ef6)))) (q (q (q (w 0x169442f86cb9562 0xc040d086a311c2 0x238c350889f03d2 0x1ae45e943018d3e) (w 0x288c40885df0eba 0xcac3bd88ef1732 0x1ad4349469f881a 0x14fc25c82d50e1a)) (q (w 0x220434f8d6e8d43 0x10f40a387848d3f 0xc0434f46a38422 0x1a7e2a480ca8603) (w 0x23c2368cc150655 0x1b5646d8773184a 0x1b5236ec7c7008d 0x1dc447843018602))) (q (q (w 0x1b5237acc250dab 0x239c11486170bca 0x32943b446fb8602 0x15a440887410dff) (w 0x49432f883b0ae2 0x16842d188e110be 0x239c2c188e50e62 0x19f430a470b8602)) (q (w 0x238c2c188e50e16 0x239c11486e90df6 0x19f637a88db0602 0x19f444f86d10da9) (w 0xcac60086d48cfb 0x217c5588c788da3 0x238c2c188e51406 0x10f421b889f11b6))))))) (q (q (q (q (q (q (w 0x220418088e70da2 0x176c36a46d18cfa 0x182c28c85b71022 0x239c2c188e50da2) (w 0x2a4c40646d58602 0x78c60888db086e 0x1bd633e88810dd2 0x20ec1b181f70391)) (q (w 0x33343c188110ae2 0x2ac437a889f087a 0x168c4708b9d10be 0x1cc436a86150c86) (w 0xc04473858311ca 0x153433e88810dd2 0x23921b1c8e30da2 0x19f42c18ab10dea))) (q (q (w 0x8bc42f844f0bea 0x238c18088e706c6 0x190e07f816686c7 0x149c46d8537008e) (w 0x238c470806b03d6 0x204229bc36311de 0x30c438a8721074a 0x2bd464782c308d6)) (q (w 0x2f4c1a2882d086e 0x160c4728c7d0af6 0xc04473823111c6 0x11b21d2c36311de) (w 0x236c652818b0786 0x14dc41d8231074a 0x160c4728bd3068a 0x239c1b188ef11c6)))) (q (q (q (w 0xa8a1d2c1590602 0x53c5b38617033a 0x100c40883c30ade 0x30b40e382c30f06) (w 0x17d421e8b8b1e0a 0x113c0ac83a5113e 0x2f4c1a282d30e62 0x239c471858311ca)) (q (w 0xa8e1b188ef0602 0x15bc4088b6f179d 0x168c1178a031632 0x239439882a310be) (w 0xc0447388e30b06 0xcaa151c36311de 0x23bc15185751406 0xcae18088e706c6))) (q (q (w 0x238c2c18c5911c9 0x13c36588da874b 0x784195885f0992 0xe94114844f0bea) (w 0x239c1b188ef0546 0x2d0c02342a38602 0xa8e15188e28603 0x23a195c681199d)) (q (w 0x2aca047c0d3004a 0x15bc51c43638d02 0xdc7098b991022 0x23721d2c77511e2) (w 0xe961d285378546 0x23a402385931465 0x1cec47189b11c76 0x164c2f08eb48b27))))) (q (q (q (q (w 0x23bc5cc86d3118a 0x300446e831d0efa 0x217c2d082a317ea 0x14da151c3a50b46) (w 0xa8c47243a58eea 0xa8e1d288f1006a 0xa8c473877f0a6d 0x1b6c66287668547)) (q (w 0x43e0878046874b 0x11a29bc50119b5 0x1c545b1435b86b6 0x17d622487828b27) (w 0x33f21ddc3bb008d 0x19fc64f467d94b6 0x1b462db8a028d97 0x11a207c40f008d))) (q (q (w 0x944023425d84ba 0xdfe1bf804684a3 0x11a1c1c383008d 0x267c02343a98752) (w 0xe061c080468dab 0x11a1fbc3f7008d 0xe1402344038806 0xdf61be8046870b)) (q (w 0x11a37ac9b7008d 0xd9408c46fb9342 0x44e08980468233 0x11a086c10d008d) (w 0x444023410b8216 0x1c2e39580468223 0x11a395c72d008d 0xee4023437786ee)))) (q (q (q (w 0xef61de80468773 0x11a12bc257008d 0xec402343af875e 0xd5e1ab80468763) (w 0x11a1acc359008d 0x96402343fd87fa 0x97e12f804684b3 0xf1a131c263008d)) (q (w 0xd941e143c786ca 0xf061b283c08787 0x11a134c36504d1 0x2a7402344138826) (w 0x1cde55480468e5b 0x3923a2caa7008d 0x2d7402340e586ca 0x1d5656380468ea3))) (q (q (w 0x11a3c2cb35008d 0x141c0234793966e 0x1e6652e80468a0f 0x11a3cecb7b008d) (w 0x2da402347a996ee 0x1ede5a680468f57 0x11a20dc3650835 0xa740234237846e)) (q (w 0xaae1558046853b 0x11a287c50f008d 0x274402345b38b66 0x1f1e4e980468f87) (w 0x11a3e9cca9008d 0x217402347d793be 0x17f62fe80468fcb 0x11a3f8c7f3008d)))))) (q (q (q (q (q (w 0x1e8402347f397a2 0x1c603880468f43 0x11a301c603008d 0x283402345f38be6) (w 0x204666180468feb 0x11a1ecc3d9008d 0x27b402341ad835a 0x20ee4f38046905f)) (q (w 0x11a08bc365022d 0x301c02345c38b86 0x21766208046907b 0x11a42fcd47008d) (w 0x289c02348619b2a 0x22066c0804690ff 0x38320c3c187008d 0x2dc4023488386ca))) (q (q (w 0x227e70280469113 0x11a450c3651c2d 0x316c02348bb9c7a 0x23167128046917f) (w 0x11a46cce4f008d 0x2f9c02348db9b7e 0x238e1b28e1491c3 0x11a472c9c5008d)) (q (w 0x282c023445188a2 0x23a66e3804691cf 0x11a475cb27008d 0x39dc02348ef93de) (w 0x6960d2804691e3 0x3c62479ca57008d 0x115c02348f586ca 0x23e6609804688af)))) (q (q (q (w 0x11a47dcb79008d 0x1eb402347e38fc6 0x40608080468f5b 0x11a10fc21f008d) (w 0x19a402348fd971e 0x240671d80468cd3 0x11a481c9f5008d 0x28ec02349059b42)) (q (w 0x24266978046920f 0x11a48ecc71008d 0xd9458140338066 0x16d62da804686cb) (w 0x11a0abc157008d 0xa2c02347eb8fd6 0x24a660d80468517 0x11a49ccbf9008d))) (q (q (w 0x152c02340238046 0x24ee5d880468a97 0x11a060c0c1008d 0x62c02343118622) (w 0x4ee09d80468317 0x11a1ccc399008d 0x101c02341a38346 0x16362c68046880f)) (q (w 0x2a82023c6cb008d 0x168c29b46cb8032 0x251607c81a8927b 0x4cc21284270f89) (w 0x1600287910f62 0x422099c06b0d35 0x10640cf47b183c6 0x1c840ad8d0c8f8b))))) (q (q (q (q (w 0x12e456a86df144a 0x193c56b8db082b7 0x3c0058f268c9f 0x1f2c1cb89b892b7) (w 0x15144d3496b9802 0x25b65fa85a10f96 0x25be3a183590e4d 0x1eb230dc5630c35)) (q (w 0x2dac373497191ce 0x186c780865092eb 0x58a4bbc61918b2 0x17746c9498981d2) (w 0xbe0178934933f 0x24e2ed85e10125 0x20062d085751001 0xdf2109c21314b5))) (q (q (w 0x19f21dec111077a 0x1dc44b3467d96e6 0x26de5e989669343 0x26f639887410ec9) (w 0x1c0c58980370b51 0x139c11947038b42 0x1c34309861901ea 0x12e418286bb0ade)) (q (w 0xb4c39086550b2a 0x37cc642876b167a 0x53c3698b6f1a16 0x3d60a481511052) (w 0x310a119c0330035 0x5824e0c92d14ea 0x47449380ff0a26 0x2492289c7350b36)))) (q (q (q (w 0x1cdc0dc49c59e02 0x1a5c0ad82a91aca 0x340c4c480970066 0x21040f081e3110e) (w 0xa64037865f02ca 0x4744e284c9124e 0x56e1c488c9034e 0x373c753839716d9)) (q (w 0x1d0466581910ed2 0x25c6b2831315ee 0x5440f081e3110e 0x201c1c488c9029e) (w 0x3fc48142a98292 0x201c154816101d2 0x249c39a865f1082 0xe244648149023a))) (q (q (w 0x37544e089368553 0x2374566833b0552 0x1324493863902b6 0x69c49a89c50ce6) (w 0xc94604415b8712 0x24b450c8aab00c6 0x5433989271262 0x144c2eb8886802b)) (q (w 0x271400a8033132e 0x23240d3811d126a 0x165425c849f0712 0x298c50c401582b6) (w 0x2714496806f124e 0x54354415b802a 0x2a843718abc8553 0x2fd462343138e32))))))))) (q (q (q (q (q (q (q (q (w 0xc4c1d3864b0677 0x271449a87350552 0xcc1e38927002a 0x56c30e829902b2) (w 0xcea0adc01514c6 0x56c49a82a90c8a 0x9545a48b9282b7 0x1c641af8ed508e6)) (q (w 0x15444da42a98c3a 0x174c4fe8c468627 0x11ec18942a98552 0x23fc50c85870b0a) (w 0x127c25f82a9125a 0x249c39a89311de6 0x167c3228bf48553 0x19fc4968e0f126e))) (q (q (w 0x56c46e8acd0552 0xe244e28673002a 0x5649a89270e6a 0x14f4555847b1811) (w 0x56e4928931125a 0x155c5958bb30dd5 0xaa62c285870aa2 0x11dc23f86851189)) (q (w 0x18842c382a9099a 0x19cc033893111ba 0x171c3da820a8553 0x11fc1408bb30f12) (w 0x15442ae81250242 0x1fbc0b38163099e 0x19c0ad82a900de 0x56e49286731262)))) (q (q (q (w 0x24d453a872b05f1 0x24e2105c0ff0966 0x16bc49b8305013a 0x89c3cb84f50b8a) (w 0x133442085510aae 0x39443c4820b1642 0x249433984b91262 0x3bc07e80ff01d2)) (q (w 0x17ec0ad80f9110e 0x242c24f84b3126a 0x13bc46e409d924e 0x133c4968477118a) (w 0x27409480631432 0x242c493815b01fe 0x249449a8673093e 0xe0a04ec5fb0966))) (q (q (w 0x285c598859902da 0x1c4c38f838281df 0x82e2b1863c82b7 0xe441c687b90009) (w 0x2cb419942a98b0e 0x6e217cc66504e6 0x4bc1c84313898e 0x146465e433b84e2)) (q (w 0x1f5440c43c79406 0x1d521f9c6af07e6 0xce4233447b8f7e 0x2b0c7228708898f) (w 0xc2c186838c899b 0xed47a480da8617 0x18a4076843481b7 0x196c550862706da))))) (q (q (q (q (w 0x10d610e8668861b 0x133e44283f11241 0x13be56285a71225 0x13d60f0846f156d) (w 0x144e1828539110d 0x21ea29cc9a5140d 0x7ac4574205840a 0x61429d892a8a7b)) (q (w 0xbfa2a8c6d90eea 0x97c31842ff80ae 0x9741c245578d6a 0x184a2cac40f0ac7) (w 0x44c0dc45a78c36 0x3fc2a945af812e 0x28a40d3880c8aa7 0x1716131825f1be6))) (q (q (w 0x9342c284791871 0x3fc550858f0042 0xe34020838e8043 0x93654d83848083) (w 0x1d7223cc0e90709 0x17945fa8c011d06 0x41608288ce8b8f 0x350a1b3c36715dd)) (q (w 0x3c2c1bd80fd19b2 0x14b450c40fd9972 0x1d342c7437b89a6 0x2ebc30f896e8a5b) (w 0xaac2d9870b0da6 0x1742313c73117ea 0xdc2d345d181f2 0x1bc48745a78b42)))) (q (q (q (w 0x19160f181671822 0x176c140852b0b51 0x3a32325c5bf0bc2 0x213435f82e90b26) (w 0xb8453c8ead08de 0x1d62334cc250786 0x1c2c35f825f0b26 0x6a233fc1731392)) (q (w 0x2a544c381bf0a56 0x16fc2f085db0cfe 0x309423b8d610aaa 0x6a60b9847d0992) (w 0x6fe36381f71089 0x25b42f086df0b51 0xf2a2aac5a717ea 0xdb4608836b03c6))) (q (q (w 0x28e44c743cb824a 0xdc2ba87311732 0x168401b85550b42 0x19fe2c180ea8aab) (w 0x2ab22aac5550075 0x11402f46858012 0x17e33983910502 0xea34bc3bf0545)) (q (w 0x12e42cf46c791da 0x325445046e38e6a 0x41402086a502fe 0x21c420e847d05ee) (w 0x200c600887310f2 0x21a42958dd51732 0x2fac43588750aaa 0x318456842f78d8e)))))) (q (q (q (q (q (w 0x1bae23e88591142 0x2fe7368439017d 0xabc2f280af0c61 0x185c15980250a42) (w 0x2ec1a480d1160a 0xfec07540258ad2 0x2be17b866d182a 0x86c075c7351ba5)) (q (w 0x2be45580af12c2 0x2fbc114840d1c0d 0x1d1c05783cb01d2 0x2be4b182f7089e) (w 0xabe0578e0112bd 0x1d1c1578bef0795 0xabe4b182f7089e 0x87453c80250785))) (q (q (w 0x3d0405f888c804b 0x211c0b1869b023a 0xdac1f0802507d2 0x772012c21d02b2) (w 0x10e454383c313e2 0x284430b86bf05ae 0x2fbc7a08c951dfa 0x22ac10e802501ee)) (q (w 0x2bc4af8729055e 0xbdc0ac85550712 0x94401867e804b 0x1894033817e815f) (w 0x2edc23e836d0492 0x19e07f88b51162 0xd9c1fa829b1655 0x19a05fc47d0492)))) (q (q (q (w 0x14ac17b80af182a 0x19e012867f0aaa 0x78c2b48da50c2d 0x149c608885103c2) (w 0x9407f80670796 0xbdc22787470bf6 0x1d1c1e58c5c804b 0x3fc33f8955089e)) (q (w 0xbdc2aa80251296 0x26941ca8a14804b 0x253439d8c0111ee 0x15544a585550b06) (w 0x1ca42f08f3680cf 0x34640728a6e815f 0x39405785a881cb 0x346c394861d0e6a))) (q (q (w 0x942aa8389142a 0x375a072ced1015f 0x2914072895103ae 0x942aa80af0696) (w 0x19e415186630cae 0x3002033c03b00ce 0x2fbc43b40af934a 0x14d43ae83e106d6)) (q (w 0x33f2072c5e10d6e 0x10b445840e181c2 0x1944c340f79152 0x3dc1e5806592aa) (w 0x1d1c3ae89f90d4a 0xf8407f8555089e 0x256a0ebc0670ebe 0x75c2ed82a10796))))) (q (q (q (q (w 0x3fc012844f0e8e 0x11f4641881a83af 0x2c008800f08ee 0x16fc2ed858f1dba) (w 0x1c144e4846a83bb 0x7741b9875d0c2e 0xf8411d81d7043a 0x15543af80ff1542)) (q (w 0xb7c64a41d7804a 0x1cf44ff88710dd6 0x75c4348d170bb6 0x38403380250aaa) (w 0x396363802501ca 0x32c026807d0a09 0x4c40e881d30b3e 0x64c0ca83370996))) (q (q (w 0x10345688858809b 0x10b4438413187c2 0x1d7435286bd032b 0x21ac09888690bc2) (w 0x6520e8c0670aaa 0x1d741e886a50d7e 0x7442d485db0e7a 0x94434886b0262)) (q (w 0x4c6033855501ca 0x16fc0e8c321015d 0x19a20e9c0ff0b1e 0x22c44268bf1009a) (w 0x261c4c583cb1642 0x1d6c35f8713092e 0x16a468c873d07a2 0x1d74352862503a6)))) (q (q (q (w 0x113c3a3858f0b7e 0x1d7c1f080e5004a 0x19c2aa813101fe 0x15fc02683c283a7) (w 0x22c410e861708de 0xbbc38989870796 0x1d741e8875b0d7e 0x16a42ed8d190e7a)) (q (w 0x9422787470712 0x1d7c1f080ff01ca 0x7420ebc5550262 0x1d720ebc1d70bc2) (w 0x15fa0eec5e11cd6 0x1d7430b8713009a 0x16a42ed8d190ce2 0xf2a026c21d03ba))) (q (q (w 0x189407b847d12aa 0x22a207bc62101fe 0x1a6431183cb03a6 0x2504151804d01ee) (w 0x1d7c1f081d70c42 0x113c3a380ff1542 0x19c2aa80e5004a 0x744070404d8262)) (q (w 0x96012804d1e76 0x1b1c012821b0cfe 0x11a428389f2804b 0x8bc33f83bb10c2) (w 0x136012817311da 0x273445581e31e81 0xa8c0378165182a 0x5cc435894b0e16))))))) (q (q (q (q (q (q (w 0x784118860480cf 0x134435806711ca 0x19e2aa80250436 0x19c0928c151155) (w 0x19e026886b0436 0x30444548f09106d 0x39601287c681c3 0x3c00881531851)) (q (w 0x1c3c59f869281ef 0x4c62cd8d6b0e36 0x57e59f815f0eb1 0x1c6c3a784d90b2d) (w 0xe141dc846302be 0xd6c38581730702 0x4c423187f083a3 0x5cc2cd871b167e))) (q (q (w 0x3840ca88688263 0x4c41a5870f0cae 0x1c6c59f87590d4a 0x3a406f859b1ad6) (w 0x1c2c0b98d9103a2 0x12f42b38067004a 0x178407b8b1903c2 0x1554026803701ca)) (q (w 0xee40af41318712 0x12ec5988381070a 0x4c408a84ff1976 0x1794012870b02e6) (w 0xdc07285e101ee 0x4561c48555009a 0xdf2098c4630731 0x23f20afc3b904ae)))) (q (q (q (w 0x23ec12b878506f2 0x1c3435886930772 0x35ac25c81310e1e 0x45400386850b32) (w 0xe2407b85671632 0x9402681730aaa 0x305407285e1006e 0x59c09289e481ef)) (q (w 0x78446385c302ca 0x155415185b70c32 0x17940128067009a 0xdc07b85a9097a) (w 0x45660a80e50bc2 0x3e4092865f1069 0x361407089e511a2 0x305408a88e503c2))) (q (q (w 0x178407b85a9097a 0x1d1c01b80e50bca 0x15540268067004a 0x21c423e862a81cb) (w 0xafc32b80e110d2 0x23e4046823b0f16 0x1f8c36e837f13e2 0x2e1c391873f0d4a)) (q (w 0x1fd43ae845701d2 0x8c410e860d11d6 0x23941dc81e10452 0x19c012870b02e6) (w 0x3de0728555009a 0x30bc024819d03b1 0x2ec19b80d3011e 0x2c3462f408f885e))))) (q (q (q (q (w 0x134c28685870086 0x189450c8aef0b0a 0x2514449404388fa 0x222a021c04310e2) (w 0x2ee43488d1037e 0xb6c05d8043071d 0x1d1c04788c71392 0x18342ed85bf0546)) (q (w 0x179429580e50c16 0x3dc4d5804d00ca 0x10e20e855500ce 0x9c414086e31e3d) (w 0xe3c1c6811d04e6 0x1914445408f8a56 0x23c43488d11152 0xa8c1c4841d0086))) (q (q (w 0x13403285e50b7e 0x155403380f71356 0x163a021c8031802 0x7dc4ad88530352) (w 0x1bc07c81670c8a 0x345c76e8e390b52 0x17942f085db0086 0x13401283890b7e)) (q (w 0x19c07b82a30aaa 0x19c33f80250f8e 0x2a845d380be804b 0x10e3dc847d0ebe) (w 0xf601e80451431 0x167a022c22b0111 0x1d6a026c59702e2 0xe8a032c759181a)))) (q (q (q (w 0x19e1ab873311ce 0x10b2044c4371c45 0x83444d408f8cba 0x31b444c40bb8b96) (w 0x27604e892a817f 0x39627b85010bd5 0x101a07bc7711301 0x260208ac70b0fca)) (q (w 0x4c612e877117a6 0xdf42a584590121 0x1cc408a80230262 0x24608883bb0306) (w 0xdf2098c2c10545 0x98c38f8723117a 0xeec0c180910f56 0x5ac2ce40918222))) (q (q (w 0x1b8418a84c308da 0xc44d287670dca 0x20c2a5815b0806 0xeec04880290f0a) (w 0xf4c07b40838222 0x8ec57789788123 0x1c8c2a587ab02e3 0x1dc44c086db0ece)) (q (w 0x4441dd82a30cf2 0x100c4d280310e62 0xc6c3b341958046 0x20419882b70a96) (w 0xc44d2819504ae 0x1cc408883bb0806 0x25e42e48aee832b 0x24140af823b04c6)))))) (q (q (q (q (q (w 0x24120afc111032a 0x57c0b9811504c6 0x276408883bb0e62 0x20e001895d0106) (w 0x152c0ad87d70ed1 0x8bc2d181830052 0xc1dd81110106 0xa8c2da881a8107)) (q (w 0x198c33c866d121a 0x207a0adc81f0cae 0xeec117882f07a6 0x5cc1c0415f8b46) (w 0x24401141838e16 0x42c1ad81830123 0x20c0af83bb1246 0x70c20c41958006))) (q (q (w 0x66c0cec73117a6 0x66e20183f708b2 0xeec133853901ed 0x1bb44d940f7920a) (w 0x25e407b82510b92 0x24141c0823b0e56 0x65451882150336 0x20444ae8c69089e)) (q (w 0x42c1ad81830046 0x20c001815f1246 0x14c43e340838776 0x26ca07bc70b02e6) (w 0x57e00180830282 0x11641be82511349 0x1b42a741838776 0x212c0c181958546)))) (q (q (q (w 0x11641be823b0456 0x12fc58b41838776 0xa8c03682a48337 0x25ea0d4c26b050e) (w 0x116447781830336 0x11c4bc41838776 0x19e4336897b0546 0x11ec48a40478cc6)) (q (w 0x116402381830337 0xc2d28083000e 0x60e0af817513b2 0xdf411d866315dd) (w 0x9640ca41bf8776 0xdf411d81bf12f2 0x1d9a0cac6630776 0xa9436d823b0a96))) (q (q (w 0x9cc153832d1302 0x5c20dfc66300da 0x6fc151827f04b2 0x65401884610e62) (w 0x212c1dd897b0cc6 0x50414e89150456 0x16c18f8b4a82e3 0xe020cac031051a)) (q (w 0x30a0dfc7170e4a 0x16c7148655063e 0xdf411d81bf0352 0x212c10a83bb032a) (w 0x16c4018405b8456 0x19e402389810546 0x1cd425f805b0ce6 0x5d40bb818302e2))))) (q (q (q (q (w 0xeec0af85a513b2 0xc041895d0282 0x11a40b98090808f 0xeec6f2405b8776) (w 0x24466f82a28123 0x5042cf4091883a 0x2444bd84bf0e6a 0x964151409180b6)) (q (w 0x1c048819a82bf 0x2460018083008e 0x16c04884031349 0x2b9c0c04047808e) (w 0x504023822f0b46 0x11e00183bb0106 0x100c09d405b8ee6 0x3bc06484e28107))) (q (q (w 0x2460a081390b4a 0x1fdc04181750ab1 0x300447b89a5022a 0x292c07285a90832) (w 0x1f943e3873b01ee 0x8c38581730e62 0x17ec00183bb00b6 0xd641ef4047808e)) (q (w 0x1c54391838080b7 0x3963b9895c8107 0x11a077c22f07a5 0x79442541158b06) (w 0x4ee0ff88af1122 0x8a03ac0750545 0x5c602380350ee2 0x4540b880ef12cd)))) (q (q (q (w 0x11c01a802301ca 0x150c06240e5822a 0xb441a187df01aa 0x1c3203dc07b0456) (w 0xaf415140d58d6a 0x11c42398e3281df 0x2b5c4bf4115903e 0x120a0b8c39d0cf6)) (q (w 0x41c4578dc3025a 0x1e9c2108c5710de 0xfc43c687c11122 0x90c4be8d9d15de) (w 0x41e4a383e11282 0xdcc0bac5190e19 0x2e644d2897f0d86 0x26f450f87311586))) (q (q (w 0x8f408341818da6 0x90c33c824504da 0x25fc7908ad4820f 0x2eb451b86830a36) (w 0x60e36989bd143e 0x1c842cf8b3b0ca9 0xb0c642843b086e 0x65639786d30972)) (q (w 0x11c425852710dd 0x22bc38681070ae6 0x10dc21e86bb122a 0x164439782c30a66) (w 0x25e40c089830546 0x13f44a78a1f02e2 0x26f40c1819512fe 0x41e13280478da6)))))))) (q (q (q (q (q (q (w 0x25920b8c5190e0d 0x220c4ae4181876a 0x656167836c8307 0x22020cdca710545) (w 0x1adc4bf41a98286 0x70e1a282fc837f 0x1b420e8c9a508d5 0x9f46d641d38b46)) (q (w 0x8dc36e80270f32 0x95c1d783570e16 0xe8c13e874483af 0x3020ecc3af06ae) (w 0xe24474887f0ee6 0x7962f98bea83bb 0x77c16880b50529 0x2fac05ac449041e))) (q (q (w 0x112439983570756 0x8360a78bea83ef 0x194c0f283af03ee 0x8240ee8a4f1066) (w 0x7760f0820103ea 0x83442f83190755 0x1ccc0f083570892 0x7de18d876a83cb)) (q (w 0x1ccc1ab83ab052a 0x16ec3b7420d8112 0x175c373800f036a 0x3341a385690ae2) (w 0x144025809b1706 0x15ec533800e841f 0x15a40074215991e 0x8541a983ff01a6)))) (q (q (q (w 0x29fc16c805b0322 0x1441448745041e 0x83404483ab0096 0x2164227873306ae) (w 0x34c0a88bea81a7 0x79c65381f11066 0x77443781e510b6 0x36cc189419183c2)) (q (w 0x836169840f0136 0x15c468b87411895 0x32c06683150ad2 0x8542bd8352842b) (w 0x2faa10ac0cb019a 0x25c10dc8670292 0xb8c4384215842a 0x1e9443c86c9113a))) (q (q (w 0x21a43a383850e8a 0x8ac38a87688457 0x1fc014802b10d6 0x85410d8097135a) (w 0x28a4437873306ae 0x2f468b4029841a 0xae625874114fe 0x1764015407f935a)) (q (w 0x152403f886701c6 0x64445d820d0052 0x21bc22781e101a6 0x79c42c81dd194e) (w 0x79442d81f11066 0x219c071805a8053 0x83437d808305b2 0x19c36a81d904fa))))) (q (q (q (q (w 0x216439988bb11ce 0x944484402b875e 0x1cc1d18a29067e 0xa41d7802b0506) (w 0x216c0f381f11066 0x1ccc0f0835703ca 0xae0a18b408053 0x22344488583111e)) (q (w 0xac456405b8762 0x79c45788ab0b06 0xb4412888f100b6 0xae04383b103c2) (w 0x16e45685831155 0xac0d4806783ce 0x1ce01481dd0f26 0x1fa203fc21f0145))) (q (q (w 0x248c27f834d15b2 0x1cc03f8087103e 0x6a43d483a3026e 0x1ccc1ab802b1452) (w 0x241c1d8879303ba 0x764051402b8052 0x5ec72c8143073e 0x44412b8081077a)) (q (w 0xec439981e106ae 0x210c0f888a680e7 0x217c47380a280ff 0x168c09d40878e66) (w 0x42c0be88e7010e 0x1cc03f813710be 0xec43c9873303c2 0x79c41b4073920e)))) (q (q (q (w 0x1e4c015807303fa 0x2d7c02d402b8052 0x20f40c3829500b2 0x16a039c7930e66) (w 0x1ce45780730286 0xa43c981dd03ce 0x1e4c039407f8056 0x390441d884680e7)) (q (w 0x20ec46140878762 0xec404385831092 0x21e09b813f0286 0x2f601481430005) (w 0xea44af8a29182d 0x160c4eb8e4110ba 0xec439983571912 0x21c05e81430146))) (q (q (w 0xac03f807303e2 0x1ce01481e103ba 0x43c4488b5f0145 0xa54025805902f6) (w 0x1fc039883d030e 0x77401483b10056 0x368a014c73303c2 0x11240ef885f0172)) (q (w 0xe24320887d1abe 0x7b439981e106ae 0x7da015c02903f2 0xa2a025c295088e) (w 0x303a039c1b91b26 0x3441a3828b185e 0x151c04d840f019a 0x15a42c188ad1372)))))) (q (q (q (q (w 0x17742f1895b1156 0x1104207809b00e6 0x7840258d771452 0xac6ae81ab02b2) (w 0x12e01481ed06ae 0x2dc06883470c91 0x178c2f2800f0ad2 0x1062039c09b0bba)) (q (w 0x1cc0da819f1b26 0x28a4220840f0136 0x341ab8d5d0e66 0x83c53f876880e7) (w 0x1cc1d582890e8a 0xd5c6ae81ab0096 0xa439981e1089e 0x434453404b8056))) (q (q (w 0x1ea447382830752 0xebc42f89e1074e 0x1ccc1ab802b0096 0x992015c02903da) (w 0x112467c885f016a 0xac448884b115e 0x80c39981e106ae 0xa40fc81ed040e)) (q (w 0x23843a285628057 0x22bc0a782648097 0x15ec2c1867c80e7 0x210c40f88c3191e) (w 0x1e0c005407f8892 0x16aa043cc8f0426 0x139c5ff86170ad6 0x1b9402540b58016)))) (q (q (w 0x1da43b58715016a 0x564043818d0226 0x51403f835703c2 0x1cc399814f0296) (w 0x80c10381ed0056 0x12e22481e10052 0x364c0d883fd0f89 0x1fe04b81130b5e)) (q (w 0x139c6478777116d 0x24e451488b900fe 0x229c0898097041a 0x6ac02d814902a2) (w 0xac03987330096 0x784014820703da 0x97 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2150190451166623586725042732548100),(1,1753174),(2,17614015387373118663031096323856187396),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,594281042625068489440999505945),(11,468396903785209861),(13,8412152194057900466201),(15,7181353014),(16,17614299412917160263215487136743882777),(17,138548733771828),(18,139103321989175),(20,8486326468375820378136),(21,8486326515105937129505),(23,131948912115776),(24,106115557081140),(25,127008962437172),(26,2072663),(27,139103322202328),(29,16980295873),(30,454910296507867143),(31,463926289104052231),(32,4161200135),(33,257522661737839322873788276761),(34,62871559080369843699064974),(35,8892371098201658761312),(37,8486326518954227826721),(38,1108003719122198681),(39,1013416031312281672),(41,9335178533707510562868),(45,14362591262),(47,18777495603686583562028863096031969297),(48,3837283095438648746009),(50,76473782561672415852069036),(51,963857186038226973),(56,1085473625417711668),(58,84121834545192),(61,477897147035715376582063341701),(65,1130506872912248884),(68,860288144343277592),(71,486445391383535689),(72,35727221625628917193072515927422074932),(73,9335065932723656401095),(74,8486204919017993150497),(78,4868350298161656220653188702273561),(79,1085493418036633776),(81,14362574876),(86,3837251565841264443409),(87,139102650900652),(88,57181517045767),(89,7932964710997578661918),(93,138548934877277),(95,72541305065482489367658549),(96,138546787024920),(100,108312969494662),(106,8892402626147359522989),(108,1085494518890438849),(109,609139345595410449758844018841),(110,31435797858556612519829510),(112,60452120800407336012423188),(114,12953264180),(117,139103724822735),(119,8560118003803140194344),(120,3910948459697859174406),(122,40878649503096951304527991724731195456),(123,139101979811892),(126,140213118399059006712896628683442376351761),(128,1139543211641258036),(130,55531041890309),(131,1085494518823264352),(132,328785314934104084),(133,84122639949876),(135,86321931657268),(136,84122639835188),(137,86321663090740),(138,65289410611496217176227972),(139,85772108734517),(140,684629066775560245),(141,495452590638030889),(143,382841706011402265),(147,3911173669917072728105),(152,8560118009300698333224),(153,328791911802544145),(154,3837359656632179695633),(166,1108012516355858567),(171,9002839870917078843444),(173,58336057849230305750753332),(174,725109778656993300),(175,125905154768936),(183,76171218997757654090457127),(184,8892402629997261201613),(185,139101174472756),(186,8892402629996522873008),(188,31435871776160389786099744),(191,2211045120614873819911350741155844),(192,7932969250889076621465),(193,1008889885857587221),(194,1085495067438293168),(195,824250001542791220),(197,7121298991499581726772),(199,1126020867819806867),(202,2515281253486199511036715667259412),(205,756660268440297525),(206,986406528847691948),(209,596745436616959224264910749748),(210,76472970819325192528101428),(211,1080982120351064196),(212,968374536742576180),(213,711647910324084761),(214,66800272805679813255995444),(219,4462669912998103529001676059066508),(223,76473450488745094924583008),(225,72846488364282292471103628),(226,1085494518219350184),(227,1108018012437602461),(228,609131482928494477004608053256),(229,9076901592632139636936),(230,9039940542793661399240),(232,869298093988085920),(233,1013428127551463577),(235,9335160487422022688820),(255,711654512695975969),(258,9297843639466133823521),(261,9298172441826921357465),(262,428375616455404435738861903924),(265,1085491219013034141),(267,4612194980716322824233),(268,58336610976790603402256404),(281,69822218027972258880102425),(284,56631627399206),(286,68723033874473),(287,463926289976598566),(293,1724185571273786800188645080899588),(294,604171565252566992884712636468),(295,722988418703555085364703068164),(296,95119098552372),(299,92919806599220),(301,4949502225844974456960681499984005),(302,95118829854772),(303,125905692565556),(306,15034138720),(308,1026913085091250229),(311,262474420308376188456381071364),(314,16980558014),(316,4058752127207096115207),(317,3726656680789191073821),(320,32039928803546089866297350),(325,1080950232232017972),(335,106115288719412),(337,1376296),(340,17614380569790558223803799921259380740),(341,139104395649076),(342,9298172441277165543580),(353,16175128766),(354,8855139800492855173141),(355,9076640358562769764518),(356,45943018532041836238258231),(357,123709488029849),(358,60480052568102),(362,72846562326915467196104877),(364,12483674284),(368,12684009492),(377,869295340913229876),(380,8302003217597014138921),(383,9076694405056833142919),(384,846777896021688341),(385,69823768085962438095593617),(386,981897982156210240),(387,468430989786751023),(389,7449534511),(390,31133566421667903223046150),(391,9261337509272361509036),(392,4949502212847287555320637985030165),(400,1139531665762689197),(402,57181383303245),(403,16913006689),(405,8892402627247341117606),(407,106115154108468),(409,123709488177350),(413,30239321481223),(424,606663464151767115854265966749),(426,9076779987195058004118),(427,12282388532),(433,1085494518890438832),(434,9297843628468399939605),(439,4612140928722553610269),(440,1130530513351966886),(441,1139543211641413805),(442,9298285048309339881502),(443,134702590763060),(444,1035932929870848134),(445,31435797935132651807080456),(446,846777896022474804),(447,9002857885867223318580),(449,9002839868169239298100),(450,9002857882567748780084),(451,277329702366427932968436203593),(453,16510730467),(458,1085491218677604457),(461,8892402623948269338766),(462,1085494519158989007),(464,855785096552431766),(466,9224480054870099493039),(468,828757449729155124),(470,8892375591354986143917),(471,101717107875892),(472,101717107744820),(476,106115288604724),(480,864792845495762997),(481,833265997897203765),(483,8302007728900069138585),(486,594258372572262150786754224150),(492,70124486700667223738982452),(493,382841704400756744),(494,16510312603),(499,2028451431028214260836165646172166),(505,2515296122367639835612800574914588),(507,106115557187636),(508,8265109728906215358614),(512,139100905914525),(513,106115557072948),(514,106115556941876),(519,103915459944500),(520,262460819782225059435908317188),(521,139100905775156),(522,1139543209560957085),(523,80273342496855),(525,1135011021691519029),(527,1108009217821368521),(532,463901000940642329),(533,1085494518957400233),(534,486445941139349577),(537,1139542660072996918),(538,8892344059559383654452),(543,8523251546600273862791),(545,1139543209829392553),(546,8523220018653901873302),(549,9003056068993060839629),(552,4462585730052564090721055274074164),(554,1031444175261311109),(558,436879402505281556),(559,68916151235377859568246838),(562,8412616123094441304105),(568,108311694327940),(569,109411205955716),(570,124804368744580),(572,9002857882567747993621),(576,1035953271506542656),(578,1139544862318100653),(579,468429892288323589),(580,1139543212245352635),(581,30225949719762040749342724),(582,5829873724570430832665),(583,123709488177302),(584,1085473625350602804),(588,46732801245213),(589,125357748953237),(590,125358017388676),(595,8892362091551219982469),(596,5829873735017133449238),(598,76170738909512337499529257),(599,1013429777355866313),(600,1040455772629557383),(603,138551887798344),(608,8523224525002509590663),(609,1035941177416278150),(610,5111662443893080203132202519879705),(611,8892199942722308997295),(613,131957302001805),(614,76473634974207928319148221),(615,9297978754047796494389),(621,1382798666922120283421281272789201810906062885),(627,1013431426018943109),(631,963870386418819095),(632,139104730144790),(633,139102649770006),(634,56826302716425999160188953),(636,112709740839044),(638,1085494517548261569),(639,113809252466820),(641,9298244508218461790415),(642,120406322233476),(645,8892375605649576943782),(647,139104395567156),(649,66498521056202854339166236),(650,16912228436),(656,13423386765),(659,328793011448389649),(662,4612176957520579371028),(663,57181517520975),(666,1139543210634780829),(667,9076834032590415126728),(668,8892199941622528835753),(669,1108018015457779889),(670,8264852966541776592913),(676,131402243891334),(677,1130504672546816052),(680,609139345669337046988851486816),(681,25995041347460474903707669),(683,8892375604548789968948),(684,8855477605656192819332),(685,3837359656632179826705),(687,7121289987050045800602),(688,277330608876325199904686833680),(699,15503843518),(702,465521069196382937781298036788),(704,55529699713069),(709,31435871731112846089723913),(710,869295893890867252),(713,1130533264211607716),(714,73751042816591677388529716),(723,9335133488917425873097),(724,131956026753228),(727,66497856775238581174181940),(729,1139543211305590836),(731,118761685917903),(736,3136275291040301424665),(737,1139516818797789208),(738,1031442524450103348),(739,1139540463198068893),(743,135256104861855),(744,17282012679045747250234880761578889241),(745,824256599887757462),(747,1080987620459790493),(755,1139542661952815261),(758,138553499295900),(760,292764214429425672),(762,135254628556959),(764,3136194208104395808793),(766,869295893823758388),(767,132504104681649),(768,1085495069048963248),(769,1139543209829457972),(781,1080987620258488521),(783,15436906723),(787,9335137994165984952372),(791,71334777741484990446018724),(792,1062977070777794724),(795,47758325907476334858387476),(798,9298172441826988515481),(801,382835107532316680),(803,1085494519158989001),(804,16913400000),(805,5132043908952960891422371498590214),(807,4990069521536893074355536837083302),(808,131956832166103),(809,702645111263600673),(812,5071211539956281620081358929363128),(815,328779816906178577),(819,3800358072196287201305),(821,118761685704857),(827,4169292949822187552793),(837,139102718189775),(843,106115288473640),(846,3837386685926659776537),(847,591788537418144567137638875270),(848,40047821126313104297871049165358080168),(849,968380033428332691),(852,14430027926),(853,118210789040278),(854,15503704239),(855,13429788193594314162220),(866,1135039063399366828),(869,382835107062423557),(871,1040437074555568168),(878,9002857885867223064628),(883,1080995317645164718),(889,4169428086949006450729),(890,56825417196149820548546612),(895,1126035150464081945),(897,9335133488917090214048),(901,16980549684),(910,184664628830322705),(917,16443547700),(918,9002857885867558862900),(923,7084401000295847854108),(930,103915527053364),(936,8892199939422767284276),(938,106115154231348),(942,139104060407996),(943,46733271146521),(949,1949886),(950,9298185943824139460677),(961,16510574782),(962,846777894210412596),(963,216055242866692),(964,218254266122244),(967,130618134431408136),(968,222652312633348),(969,100615985504308),(970,1139545961024725149),(971,262471096758649569837196713990),(972,139100905914420),(973,135254359851079),(974,1139514621923090484),(975,8892199941622528712849),(976,40546078726348824873525280700976234548),(977,1035953273654026336),(981,8449437545956878884916),(982,1040435979809529908),(983,65289927048272686871511094),(984,2693409299390693318676),(985,70126110225837986101665990),(987,1022420481855488052),(988,57181517307911),(990,119861130412236),(991,824242854582845526),(992,1783483730447679532),(993,139102986403892),(995,139102986444852),(996,1126035162880852174),(997,1139542662556868814),(998,711616575517999159),(999,972895730502393991),(1000,16510787822),(1001,869298640253255708),(1004,32038895686789422668677150),(1005,138553499295951),(1006,118210990121095),(1008,1126035162947633327),(1013,8892375604550803234868),(1014,16980517095),(1017,4624934140076169104380334099824692),(1018,1139548159443738676),(1020,3837283095438514528281),(1021,563007134804582473),(1022,35737819144217),(1023,131945757851678),(1024,8892344071655152689311),(1025,139103590604993),(1026,1035953270835454006),(1028,127008090284230),(1029,80273342496875),(1030,1080982120821088406),(1031,1040432681274720431),(1034,1139537164662710374),(1035,59380540940324),(1037,1026900988382969956),(1038,292764214899236889),(1039,131951194325124),(1040,900800198816596040),(1041,80273342496852),(1042,9003051563741280059564),(1043,8301904132363334844569),(1044,864771401797632064),(1045,1134987379439861884),(1046,14698422455),(1052,3726625152843020312601),(1057,657604719426961424),(1063,16913186940),(1075,684627416702812184),(1087,1139511321576022068),(1088,824253300077674548),(1092,8523251547150365147188),(1099,123709487784083),(1103,1139516270854783028),(1104,702645110458195989),(1105,454914145603756037),(1107,711649014467035166),(1117,5608481308422950846488),(1119,1040432130579152948),(1120,463926291520200745),(1121,963850593599782998),(1124,7932964725840985636894),(1125,626470203840285489743847989396),(1126,16443564239),(1129,1013428677844263072),(1130,8486484173537817460935),(1131,16980041887),(1132,8523220017003157962804),(1133,69823767986873897961095220),(1135,819735405523927094),(1136,783720903834050612),(1137,8855121764102300934165),(1139,7047480487808127369268),(1142,1139534415212847257),(1144,6789185535630768283700),(1145,1139545961024184372),(1146,7379400237759766896661),(1152,1139548159443583028),(1158,1035908187637710950),(1165,9076770979991910400132),(1166,139103389016116),(1169,1008886589873487968),(1172,74356059173768746019110964),(1177,1076488417469587590),(1181,9002835359620735737908),(1182,74357424422003927749820569),(1183,9335115471767653818518),(1185,688193),(1187,55529364168745),(1188,16779108542),(1192,126459139653737),(1197,981897982155931678),(1205,626470203914094998882981716151),(1207,1108019663919865908),(1208,8523220013704891498548),(1209,463901001410486280),(1210,609139043696163581410359566514),(1211,1013428677844213920),(1215,1008926177124515936),(1220,81915294171144),(1227,238707824627228694),(1229,981886983952621719),(1231,1085491219952541841),(1232,16107151444),(1233,6383316631413488566420),(1234,12953575596),(1235,14497276102),(1236,382835107532316694),(1239,972895726811005060),(1240,139104396026076),(1241,14497276054),(1243,968380034300379220),(1244,1013428127551529110),(1245,68723033743385),(1246,15973703895),(1247,1085495069048840375),(1249,9297884160865784561694),(1252,106115691282591),(1253,1013428127148851383),(1260,977365238222078024),(1261,64987179143083960426365063),(1265,76473561187226685007274180),(1269,139104597409980),(1275,118761685459091),(1277,139104060145843),(1280,1139543212245459140),(1281,1013428127618572441),(1282,1139543211641372845),(1284,968384434159108228),(1287,7121298993149788815517),(1289,1013416029701980302),(1290,131956697792617),(1291,134704671678662),(1293,1085495067505320125),(1295,132506654875825),(1296,105015844151461),(1297,1139543210634739869),(1300,12819292332),(1302,1130522268155822230),(1305,626464154635858901331324870681),(1310,1013428677374107801),(1311,76171218979794942963597436),(1312,139104060407987),(1313,131954281480216),(1319,711652310518341665),(1320,8892199942722308776081),(1321,16980558062),(1322,16913399905),(1324,1135033563357347945),(1325,1085491219013042333),(1327,135255903682739),(1328,139102919057565),(1335,9335160520960953245874),(1336,454910296507981865),(1338,8412616123095850721344),(1341,1085498367650955437),(1342,1108009217820975257),(1343,16845750444),(1344,1085473625417703581),(1345,1035953269224841246),(1350,55314776489014043176312982),(1353,83015275585556),(1354,8412616117598292582454),(1356,125357748953253),(1360,46732801245209),(1371,864776896871931929),(1380,138003743482060),(1381,62870636653085369849487502),(1384,46733271146525),(1385,68725181423645),(1387,1085498367650930864),(1388,113260906135695),(1390,6715317487940734992405),(1391,574474002033395896488501248134),(1397,127008090284233),(1399,468429892288585764),(1400,130299108040772),(1401,16778797239),(1402,137453383458999),(1406,106115557081245),(1408,8301904129064263073949),(1411,138554572472344),(1412,91816603746407),(1419,1108003719122002073),(1425,132506655170695),(1426,8892402627798036652237),(1428,118761685704851),(1429,3911092592480805240836),(1431,8301899612812734611484),(1432,118761685827763),(1433,869295895434641574),(1436,126457259827241),(1439,1139548160853319868),(1442,14362787894),(1448,262473817100029646078455365636),(1450,8892371100950437871782),(1451,9003042556542897758381),(1453,14428987415),(1455,1013428126947401881),(1456,25390246441303524251942918),(1459,8486470661089399333011),(1461,9076874545743393079471),(1463,16175128795),(1466,1126035153753006150),(1470,15033172055),(1471,9298239956233342033961),(1475,85772108734599),(1477,968380035106078879),(1478,139101174472878),(1482,9298059812248247607377),(1483,135256105009324),(1484,139104395911375),(1485,1013430326641827997),(1487,1013428127148458119),(1489,125355601207437),(1490,864771401797632125),(1491,468430991397560388),(1492,30224768984008543076139012),(1495,9335160492370966266014),(1498,118210990366873),(1500,139104396026044),(1501,1787975784867209222),(1502,74357424376960783643492486),(1503,1085491220020134095),(1504,1135032463845720169),(1506,8855513643798457016494),(1507,72846267102439197969137798),(1509,869295894964707481),(1513,132505581133996),(1514,3726656680789190877209),(1515,3579051196402905620505),(1518,869295345343078550),(1519,34088551702553),(1521,495453140528062505),(1522,125359158239364),(1525,14362542104),(1527,85765463941141),(1530,16980492503),(1533,34088551653395),(1536,16980304062),(1538,106115690315806),(1544,247715573772001300),(1546,139102650900639),(1550,468430990793433129),(1551,1139548161054449852),(1553,139104731275447),(1554,16980123831),(1561,137454927274174),(1562,37480832969667857997201445),(1565,328785314934104086),(1566,14362869824),(1570,1126035162746249388),(1571,16913006705),(1572,76471494534826902380118036),(1575,8892393620598513279152),(1577,454914145604149268),(1578,1085491218744606873),(1579,869298093987979421),(1580,1085491219684466848),(1585,238708374383042582),(1586,436895897662758932),(1587,1013428126947205273),(1589,16174792879),(1593,139104396042455),(1594,1080958479307628694),(1597,1085491220020125897),(1600,1108009217820925975),(1602,16779190503),(1604,15436791910),(1605,132506655170726),(1606,563007134804648013),(1607,16174932158),(1608,46733606690845),(1609,70126110248360382553465030),(1613,74356870835014338048475289),(1618,105007051694105),(1619,5608368697541545656344),(1624,1013430876397641885),(1625,135254427492487),(1626,972895730904801415),(1627,562996687028002841),(1631,184665178586120209),(1632,3136131157709478371345),(1637,14765744282),(1641,1008926177124515965),(1642,65894464024312463240667261),(1643,1049465172316979241),(1645,9076834030941080502472),(1646,8523301086745326813319),(1647,56629010030633),(1648,139102650900663),(1649,72846340934460285912645768),(1654,3800308532600386084889),(1656,1139540462862327995),(1657,139103724642493),(1659,3136275284443231625238),(1666,108308070047764),(1671,1085494517078237350),(1672,76472491059855291508211846),(1674,711647912471830561),(1675,981897982155882520),(1676,139103322202266),(1677,131956832010345),(1680,463918594066292761),(1681,131957436235919),(1683,80273342496881),(1684,139104396042430),(1686,104460584804390),(1690,118210789040287),(1691,13893116079),(1694,11073454133),(1695,1040455223410417817),(1705,1139548161256030396),(1706,1769943792292634630),(1707,74356059178275094559817878),(1708,11073396756),(1713,132506654793887),(1714,8302030241949530955840),(1715,29139474292761),(1718,869283249305419806),(1722,3726535066004918345748),(1723,855784546461073558),(1727,8264573720276410548248),(1730,869278299288141848),(1731,869299194305052705),(1737,1085491220019650705),(1739,132506655170758),(1740,75566940456348175727583382),(1741,16980041900),(1747,1139536056761712694),(1754,995397782834733202),(1755,328789163828871193),(1757,9003096605238333579460),(1758,1139537713949147248),(1764,139104731693276),(1765,981897982156128310),(1768,1135026966690889852),(1771,1035947774888738918),(1772,9335065932723051692134),(1773,8892375591354986004653),(1780,58336611337101117405700117),(1782,8892375604548789969060),(1784,139101173612598),(1785,16174735532),(1787,9076770979995400216723),(1789,391842306719981593),(1796,6715299436706505596949),(1799,4612194982366664106057),(1806,626469901461126026355683360796),(1807,9335065906881441800340),(1808,109408789790823),(1811,1139543210634698909),(1813,139627533044989972),(1815,1013398437112578076),(1816,9335047910077265846336),(1818,131398619684934),(1825,508963389520248870),(1826,12819341489),(1828,3837305613436785328133),(1832,1842018978516606982),(1834,486445391383273513),(1837,8264843990133075779605),(1855,495453140528062511),(1856,1013431426018943123),(1865,74356280539203979342659716),(1866,1035927981732978822),(1873,106114214764697),(1874,7121271971552024567961),(1876,1139544861244244125),(1877,1080995317645164711),(1881,436871705521192977),(1884,574473094674898860917516206212),(1887,56628540153878),(1890,1139548160047816861),(1897,1080989269927731296),(1899,1026913084218613784),(1902,981897982156275784),(1904,103909553512473),(1908,1103502869683200157),(1910,8264843959344669401113),(1912,103907405889556),(1920,127008694264009),(1925,328798508603834385),(1926,105010273116201),(1928,15053101672080754704428),(1931,6715317451105015078933),(1933,8486204891529061244949),(1934,8412417914134711410709),(1935,8486204919017993052181),(1937,1026913084621266974),(1941,16107962433),(1950,5829819668180561502217),(1961,1139545961829769405),(1963,864796144030818462),(1964,6715263401312416636937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1969571 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c43e814f0145 0xa40f681f90056 0x235c6b186488053 0x16a015c029089e) (w 0x12e5f5802b03da 0xb40d783dd05b1 0x207c47887450752 0xec4260810f101e)) (q (w 0x1ccc0f083570096 0xb4c622402d8052 0x2e8c0d780831336 0x43c40788f10e8a) (w 0xcc39983570762 0x15c1c586548097 0x2dbc025815500aa 0x1ccc0f0802d0da6))) (q (q (w 0x24ea016c02b0052 0x1a0c38b8e9307b2 0x1ccc1ab842b1a1e 0x1852025c285075e) (w 0x1edc2d584b10bae 0xa2c087825119ba 0x12c4738a290e8a 0xb41d787ad101e)) (q (w 0xb601481e106ae 0x28a43a289a306f9 0x1dba025c397088e 0x6cc38a8e810dbe) (w 0x1ab43a240578f42 0x25c4025805700e7 0xd5c01680df01c6 0xa4019873303c2)))) (q (q (q (w 0x7e40f3885a805b 0x12c24688588097 0xb40f380a280af 0x1dba016c02b00b6) (w 0x139c6da86df0e86 0x1cc04b85af035e 0x22ec419808900e7 0x7b40f88867194e)) (q (w 0x17ec014873303c2 0x15c02581510292 0x12e015802d0286 0x44c1068a2900e5) (w 0x12c42d88a70356 0x50c0a4815100ae 0x1ccc0f0802b005a 0x7b4437402d8052))) (q (q (w 0x53c025ca4f115e 0x81c13240738286 0x1cc5f5802d00e6 0x11046da4073805a) (w 0x1fcc5d181af1292 0x25c43a288f10106 0xec409b810f101e 0x7841ab80730f26)) (q (w 0x21f2039c0290066 0x224203fc20103ea 0x1fe03f8d7f03ce 0xb41c481590f26) (w 0x3bb4437408780e6 0xb403980870ca6 0xae0158056805b 0xe1427387151b31))))) (q (q (q (q (w 0x207c050825d0372 0x2a343a2828b0312 0x10fc2228d6303b6 0x15e39983570892) (w 0x10b44568f011151 0x22e435388ab0b06 0x22c4147828b034a 0x1ce45b80331e46)) (q (w 0x127445683031151 0x22ac0048583085a 0x22e42f18db50d4e 0x22c40d281af0372) (w 0x22a2043c0331e46 0x22e44568217173e 0xddc4558ea90b06 0x1d1404d80870516))) (q (q (w 0x35dc22084471452 0xd5c45b8073074e 0x6ac45f82a30e66 0x78401680571162) (w 0x1ce014803303da 0xd1c35486a112b5 0x1b4c6f981c514b6 0x6ac039805b16de)) (q (w 0xb402b88bf03da 0x21e202bc1e10052 0x21a44388ed71c1e 0x21ac2c1886d1e02) (w 0x17ec0d08ca70066 0x329c04482c3117e 0xa401685fb00ae 0x2522019c02b0342)))) (q (q (q (w 0x15e12e83850e2a 0x20cc04d86f510ce 0x68443788bb0412 0x1d1402588e103c2) (w 0x248c089805680b7 0x81c425809b0dea 0x23843a2805b0406 0x12c224843f088a)) (q (w 0x7841ab802b0066 0x35fa015c029005a 0x2b2c68a884b03e2 0x16e456c85e90a32) (w 0x114451089a30fb6 0x1fc43f810f11e2 0x56445f81e10712 0x22240c388d90f26))) (q (q (w 0xac44082d30762 0x3a02019c029005a 0x268c2ee819f119a 0x43c478845102ae) (w 0x23641d88793117e 0x28a025c88105a6 0x1e4c0be85a300ce 0xac019804b0762)) (q (w 0x15e0f08029005a 0x42c00981e7114d 0xcc02580570222 0xac3c983b10982) (w 0x7841ab8029005a 0x27ac17a872c8053 0x1c2c6008a290f3a 0x75c0d388be8057)))))) (q (q (q (q (q (w 0x1ce42c882330546 0x2cfc00d81be805b 0x307a019c70b0eb2 0x169408a404b8e76) (w 0x1a0456f40578116 0x16940cd882080b7 0x19e40d84171186 0x167451683e11aa5)) (q (w 0xe44352811d06d2 0x16c6eb82731caa 0x1ebc1c4819b1dba 0x230c23a881f00ce) (w 0x141427f8473082e 0xa8c40d824309f2 0x121c15440679046 0x16444058823047e))) (q (q (w 0x564151866504e6 0xe2402d8dd71036 0x13fc40f847508e6 0x278a02dc4f90a0a) (w 0x3fc5b040738e52 0xdb409081290a22 0x90c72a8ebf1182 0x9446f407f8036)) (q (w 0x87430b4087984a 0x25e3b989228113 0x1eba04dc17f011d 0x1ef42d2805700b6) (w 0x1cc27f84f90a0a 0x207c23a84711056 0x16e34682a280af 0x110c453845d11bd)))) (q (q (q (w 0x90c41482a3182a 0x248c07f8aa10efe 0x1cc40d84730666 0x11d402b886708e2) (w 0x14143de881f1dba 0x208c41584ff09f2 0x110c0cd881a80af 0x16747a981531772)) (q (w 0x1dfc4148731182a 0x14143de8473103e 0x208c27f84f91056 0x15c26481590b5a) (w 0x4f42cf40578bf6 0x17ac1b940a18e62 0x19c1df8ea30a72 0x20a43988f531772))) (q (q (w 0x17ec02b8d170efe 0x20ac28287bd103e 0x4a02bc4ff09f2 0x5840f081f91c3e) (w 0x168c433811901fe 0x2fd448d811d0db6 0x1ef423987310d52 0x208c27f84f90a0a)) (q (w 0x248c0438829103e 0x186a02bc82b00ae 0x3942e140678aea 0x2de0728d84816b) (w 0x39205cc7330be9 0x1cc429b40bd9bd2 0x3462d08976819b 0x131a069c5a3078d))))) (q (q (q (q (w 0x10ec3f040df8876 0x4361ab89288217 0x173a087c7311279 0x316438141158e62) (w 0x1ee003807a8253 0x72a09dc8e30621 0xb9c1f9413d8e26 0x5164d2819c827f)) (q (w 0xdea0a4c21106a1 0xcf4151414b8cda 0x5561a082a2829f 0xa8a0abc2530545) (w 0xcc4151417b84a2 0x5fe1a582a282fb 0xa8a0c3c6890545 0xecc15141898d06))) (q (q (w 0x6461dc82a2831b 0xa8a0cdc34d0545 0x22c151419d866a 0x20604082a28117) (w 0xa8a03ec07d0545 0x95c151407980f2 0x6961db82a28343 0xa8a0d5c2b50545)) (q (w 0x9f415141af8562 0x6ce14382a28363 0xa8a0dcc2850545 0x21415141bf84aa) (w 0x71614182a2810b 0xa8a0e5c2b90545 0xafc15141d7856e 0x76e15d82a283b3)))) (q (q (q (w 0xa420eec2990525 0xa6414a41df8532 0x7c614c826883cb 0x1a520fac2990789) (w 0xa6434841f78532 0x7f614c83c283f3 0x14143de8627103d 0x15c07284f909fe)) (q (w 0x247446f42019056 0x42c3fe8828840f 0x25bc2d98053114e 0x207c23a87310e76) (w 0x14143de80570e16 0x219c41584f909fe 0x15c23a82070402 0x1c6c48d40539056))) (q (q (w 0x3940438b3f0b5a 0x13fc28287bd02e6 0x11d4238807309f2 0x1ce40f80571056) (w 0x229a043c4230719 0x1ef413980870b66 0x20a427c84ff0a0a 0x36ec486818700e6)) (q (w 0x11c440f86b10c5a 0x15c415870b08ea 0x15c23a820700a6 0x15e3b980539056) (w 0x1244414407392fe 0x33dc0b2802903c2 0x4743df886700de 0x1aa44108823103e))))))) (q (q (q (q (q (q (w 0x1a1c0c3859108e6 0x54c3544087903e 0x13e40438cd508e6 0x26bc02984ff0a0a) (w 0x5ce23980a0810f 0x8ec31a86b50229 0x5cc100c8670cce 0x21c23884750e56)) (q (w 0x19ec48686871042 0x219a103c81f030e 0x11cc1038cb70142 0x81e4118053010e) (w 0x4c0b981fd1501 0x208c029881f15a6 0x1cac072820082e7 0x237c103882902e6))) (q (q (w 0x21c0c3847108ea 0x1a1c410867b121a 0x21c2398d35103e 0x1d7c3ec838c810f) (w 0x18cc3958823196e 0x25cc11d82dd060e 0x11d440582730cce 0x5ce029806f08e2)) (q (w 0x219c0b98d3511bd 0x284453808708e6 0x207a050c8a708e6 0x13820b9c4731b2e) (w 0x334c033c5a100ce 0x243405082019042 0x13e4239847102e6 0x14c04384ff0a0a)))) (q (q (q (w 0x1cac0af86328143 0x1ad44e4814882e7 0x4c41486330c62 0xf841f883eb0476) (w 0x208c07f836b06da 0x15c4918c6710ce 0x11c423a80a102e6 0x21c2398053103e)) (q (w 0x365c48640a1914e 0x248c03388210cc6 0x1414239881f08e2 0x2860508057010e) (w 0x54a0a4c77900a5 0x37cc35485970b46 0x52449181538e62 0x1fac05081bb08e6))) (q (q (w 0x5260438475103e 0x199c46f87390219 0xa941358b55121a 0x8ec40f87eb08e6) (w 0x11c423a872b0c66 0x394433806f010e 0x334a0a4c1491052 0x11cc029881f02a6)) (q (w 0x6ec27f850509f2 0x8ec550882282e7 0x11c440f86b50c62 0x21c0a480a102e6) (w 0x14c66a89ae8293 0x219c27f850509f2 0x6fc6f641498292 0x11cc40f847102a6))))) (q (q (q (q (w 0x28605081bb010e 0x248c05086790291 0x14c238820100ae 0x13fc28284f908e6) (w 0x19c0394087810e 0x16c27c84ff0a0a 0x11c42398821103e 0x242c0e2882880cf)) (q (w 0x28621b80da80e7 0x36e3998a5f0745 0x5fc0a4c6971795 0x5ce3ba805282a7) (w 0x248c3de85a3135d 0x13e428284ff00ae 0x8061218aa080af 0x206a103c05710ce))) (q (q (w 0x81e1038209810e 0x83640d866d00cd 0x23c107c52d0ebd 0x83a108c0ff08fa) (w 0x83e07f8aa10c46 0x83c312847d00cd 0x15c4338053041a 0x208c043881b040e)) (q (w 0x21e2c188c280cf 0x2082033c82300ce 0xb0c5e3420781a2 0x20a4400820d887a) (w 0x47409288a702e6 0x15c433881f02ca 0x5cc35588de82e7 0x219c0b2811d08e6)))) (q (q (q (w 0x168448d417380ae 0x11b2107c7311042 0x210c1188751134a 0x1bc035819102fe) (w 0x5cc3ba8829041e 0x15c433881f00a6 0x10143cf417380ce 0x78c0f580131086)) (q (w 0x19c02b8867103e 0x83c21a88a6841f 0x83e033881f02e6 0x4c2ea8bd50411) (w 0x4e02b886700a6 0x16fc15382710f2d 0x15342b08cb1018e 0x32342c288390296))) (q (q (w 0x82403785fb08fa 0x15c4338d271016 0x237c0c8817300a6 0x83c033815b053e) (w 0x5cc0f082070026 0x4e4118053174a 0x208c0438053012e 0x14bc2c4838680a7)) (q (w 0x15e2c587fb09a2 0x187462b8b5718e9 0x1eec12782731326 0x20e423f872b0f22) (w 0x226c03784c90eda 0x22e4090811d0fa6 0x19d43fc8477024a 0x2632043c969133a)))))) (q (q (q (q (q (w 0x641b64097859a 0x326a063c0fb02c6 0x226a07dc739034a 0x1b2c72441219922) (w 0x56e07c878e8297 0x193432a81df0311 0x5ce64286d30e42 0x16520d2c40f0709)) (q (w 0x44e39187150226 0xb62103c19108cd 0x13a2104c155033a 0x2cca107c08b00b6) (w 0x1c420dcc1b9031a 0x15bc359817f030e 0x17ec4e18616842b 0x7140a883a0842f))) (q (q (w 0x86e08e838e838b 0x1dd44c081071255 0x1c044de421f8ee2 0x44608887aa8457) (w 0x3be0988e9501dd 0x224203dc09900f5 0x2f7204cc95d15a6 0xf941b5423386be)) (q (w 0x4de09b8232846f 0x25ea119c733058d 0x11e4c0892b008e 0x3b4c79588031255) (w 0x87c4c182650fda 0x135426e8596843f 0x30045008a1b047f 0x9164c08bb90e62)))) (q (q (q (w 0x1ad4318823f0e21 0x27c4bf8145037e 0x1dd42a8892b02fe 0x195c39882451306) (w 0x19844c086650f46 0x87c4bd8663129e 0x21ba04fcb7d0006 0x276420e891517be)) (q (w 0x2df44d38c0115e6 0x99460a88af0e76 0x107410d8914843f 0x1cec6008af30b3e) (w 0x87a11fc2650e62 0x260c13284c90966 0x3cac49589810ee2 0x22442f388ca843f))) (q (q (w 0x9160748103017a 0x25744bc847d1892 0x93e4018cf301d6 0x93c437812509e1) (w 0x99460a88af0e62 0x38aa127cc25122a 0x179c4ae88911cb6 0x39405a87f5024a)) (q (w 0x253c6128915049e 0x1cec04f80eb043e 0x3cac4958c15115e 0x26043b8898304ca) (w 0x10745ef8914843f 0x1cc405a8275184a 0x2d61328c15115e 0x1cc45298545047d))))) (q (q (q (q (w 0x26043b8898304ca 0x18ba11fcf2b1256 0x269419086c3029e 0xdb434b823b0cb2) (w 0x25744bc82450de6 0x1cc439d804b0e52 0x3cac495897b016a 0x87c328823f12fe)) (q (w 0x26043b8898304ca 0x2244081895c843f 0x87c1f0840d06d6 0x26043b88983016a) (w 0x245210fcf2b1256 0x3cac495821f1846 0x1dc44c182650e62 0x3384132421f9302))) (q (q (w 0x3fc0ca875e847f 0x265c212842712ba 0x8fc48a812517be 0x22bc05a821f10de) (w 0x24ac4c18265182a 0x25f44c08f2b0ee2 0x35540ca836a843f 0x265c3dc8425084e)) (q (w 0x20c405a8125071e 0x30540238781115e 0x87c374809f12fa 0x2d61328747089e) (w 0x2d605a8c251229 0x4143dc85870f0d 0x25e44ae80a1122a 0x41c3988bb91062)))) (q (q (q (w 0x1ba404f80470f02 0x9943a3844f043e 0x11e05a886f01ca 0x11c05ac7311ea5) (w 0x12023c21f04ca 0x65675f8cdf0676 0x11b44578697047a 0x102419c843b022a)) (q (w 0x2f4079889115fa 0xda400e895d0206 0x41c4bd897d06d6 0x3940ac83e10b22) (w 0xdac05e895c803b 0xd742ff846d01ca 0xed40a1843717ba 0x761f0801d122a))) (q (q (w 0x744378ee112b9 0x47461d81b0817b 0x1d54018810d03c2 0x2f417984030922) (w 0x7443787310dd2 0x304472d895c817b 0x45444888af03c6 0x2f448a8403080a)) (q (w 0x2f64c1801d10de 0x2bf4079c43b18d5 0x2f44dd8891047f 0x764c1801d10de) (w 0x16c1f78d3d03b5 0x253c076805d0002 0x197c6088165084a 0x11ac42581e11ada)))))))) (q (q (q (q (q (q (q (w 0x5fc135830914a2 0x3afc1c880c7083a 0x26ec448897d071e 0x4940e388ae817b) (w 0x25ec4dd8891017a 0x71a05ec731020e 0x5c1b640c78e62 0x337c11e80050482)) (q (w 0x54c096812f04e6 0x25ec4be80c7115e 0x2644378591020e 0x5fc34b8466800b) (w 0x141c78ebf083a 0x41c4bd80bd10de 0x5ec1808c10800b 0x10f44d281e1115e))) (q (q (w 0x5fc0c8820700e2 0x307200bc0e510de 0x26675f811d0f36 0x41c4bd8005002e) (w 0x68c1d140058e62 0x10dc14f8357065e 0x355c02a81e4802f 0x5fc2ff83450466)) (q (w 0x2f621b846701be 0x212c034818302cd 0x2242076c86f14a2 0x63443780ed1376) (w 0x1cc40508017017a 0x14f2076c437020e 0xd3c1a2884b022a 0x21bc07681e108d6)))) (q (q (q (w 0x1448a84370142 0x41c4c18731003a 0xc40d8810c800b 0x14132401d8806) (w 0x16023809f043e 0x104c4ae8e5b02c1 0x2e6439d8b7d0066 0x2452019c15904ca)) (q (w 0x11e2878df31d7e 0x25ec36989bd0065 0x2452019c265008e 0x7b401981250556) (w 0x260c13285b3115e 0x1e6428c83a48067 0x1cec35b804b0eae 0x122430f40478e16))) (q (q (w 0x29bc60080ed879e 0x25fc642889f175e 0xcc43781a9008e 0x24ac2d9870b0a1e) (w 0x9943988b990e76 0x251c4bc40339306 0x436648895c820f 0x25ec66f89151c3a)) (q (w 0x26f46008c85083a 0x4b639d82650dd2 0x288c76283e1020d 0x4b44bf810d1122) (w 0x2e6439d892b0066 0x3002019c98304ca 0x389c4bf89bd1c3a 0x41e4488b990dd2))))) (q (q (q (q (w 0x29845d78ee91b91 0x253a086c7310bbe 0x204c2b686af011e 0x10041b583a51776) (w 0x1adc511895d07c2 0x1604086897f0a12 0x224408389150f72 0x1cc45cc873b0dd2)) (q (w 0x9943f6897b1256 0x25744bc8c911306 0x1b6c20041079256 0x32440c384cd1122) (w 0x24ac08386b11772 0x9944ae80330e62 0x3b439340339306 0x3004155889f175e))) (q (q (w 0x1fb401985b30e16 0x260c132873b0e62 0x87c002892b0eea 0x1b6c4de4005813e) (w 0x1cc40238799060a 0x249a019c0b51732 0x38c444383e115a2 0xcc05a8b991362)) (q (w 0x17e4452409f9772 0x4e40a3890b10ca 0x1aa2076c9b31652 0x33426185ad0272) (w 0x2a4c71086a8820f 0x4be55b80f9025b 0x4bc43285a513ed 0x26f43668927020e)))) (q (q (q (w 0x51e31c8e31110e 0x37dc261808b09d5 0x60e53a858e82a7 0xeaa0a9c1530b4a) (w 0x39c48583d71612 0x219408b8c111526 0xd8445281ff02a6 0x8240cd86cd022a)) (q (w 0x1cc4388870702aa 0x40c496865b0c72 0x24920a9c927110e 0x40c0a9805b18a6) (w 0x1adc0238519124e 0x1cc432d8147060a 0x221c2df809f125a 0x5c20d1cb991c62))) (q (q (w 0x6244de83050d6e 0x2f940d1892f0da6 0x5c6029809f1732 0xc1435b84cd0eb9) (w 0x1cc43698189137a 0x34140a941a39732 0x221c2e6810300a6 0x15b40c14153924e)) (q (w 0x221c08185cd02a6 0x2e6426686db0802 0x1cc402386b7125e 0x40c6324153924e) (w 0x219409c859e8307 0x54c02d84c30ebe 0x11c493875d07c2 0x14c5cc87310d6e)))))) (q (q (q (q (q (w 0x2ed443241538346 0xf740c9812f089a 0x1b6c4438927020e 0x63c60085bd0d9a) (w 0x196c0a98305137a 0x1cec0b881a3125e 0x24b40298b990e62 0x90c24c412f813e)) (q (w 0x404443892702a7 0x1b6c4978147031e 0x2e6439d89bd190a 0x51e04f892d0cde) (w 0x221c51183e1128d 0xc14023892702a6 0x1cc4496812f028e 0x4be029809f1732))) (q (q (w 0x225440b813f128d 0x269416c8d290792 0x224c0f882430386 0x2bbc26d8624827f) (w 0x16c44a888b08fa 0x1c3438886d30cae 0x42c449813f02fe 0x3dc29a85090e76)) (q (w 0x1adc3ae85250a32 0x2f60c680bc827f 0x11bc09e8b170b59 0x8d40e841478e62) (w 0x6bc0d581c3019e 0x16c49981470d2e 0x5fc38687110da6 0x9046088194819f)))) (q (q (q (w 0xdac1f6836d122e 0x261c45881e9130a 0x35c09f810302a6 0x269469481e50ba6) (w 0x7c40e1855f01c6 0x27ec3ae852501ee 0x14c39d810b0d6e 0x33c0f881c3136e)) (q (w 0x12c3ae85190a4a 0x27c35b853501ee 0x1cec08580c5016a 0x2e640978c150e62) (w 0x258475f891081af 0x3afc4d4887281c7 0x22140a98916827f 0x4740f080e3027e))) (q (q (w 0x45c0fe80e708de 0x70c0558579008a 0x1aa2022c34503e2 0xdb2073c9b309ae) (w 0x359c43541179142 0x39c09c8117111a 0x15e405581c30476 0x41c022805b0e22)) (q (w 0x1ae42ef85b913f6 0x2bcc3018373068a 0x446008c8517a6 0x42c05a80c501ae) (w 0x1cec029812f182a 0x11604f8b990e62 0xd4001811d09e5 0x146429280ce8157))))) (q (q (q (q (w 0x2d429a89eb0eba 0x3fc60840cf8d6e 0x55c0ed40d783de 0x21402d8bd302fe) (w 0xc3411d80ee820f 0x24b449788650782 0x16c0428041020e 0x130c1fc41178992)) (q (w 0x21cc1008984825f 0x45c1c6827312c2 0x300420e8379025e 0x2ef208bc09f1732) (w 0x2e6439889b30b4a 0x4e63988bbc825f 0x1cec08580c5019d 0x30d2062cb990e62))) (q (q (w 0x33e0478629174e 0x114055812f022d 0x1dec3b980350006 0x2212055c0050efe) (w 0x14d4062891102a6 0x1340a340c5982a 0x1cc426186a91a22 0x41c0a98910809b)) (q (w 0x12142ef804d110a 0x2c5e98373068a 0x42c05a8297018a 0x1cec055890b122e) (w 0x2404f8b990e62 0x1dcc01a8003008a 0x26002877f0ef6 0x1360f780ff0259)))) (q (q (q (w 0x2ae5da81430271 0x2ac432804d124d 0x1b344978481114a 0x1cec4de80b915e6) (w 0xb8417e404d9732 0x37cc052815702aa 0x221c0a981030d6e 0x2c49689271c4e)) (q (w 0x246128b99009a 0xd40018045013e 0x143bf877b0ee6 0x29bc5e9889e8013) (w 0x1c2c28780470016 0x1cc430f80090b66 0xc022809f1732 0x1dfc3bd8773006a))) (q (q (w 0xd40018c73000a 0xdb457788f48013 0x11478e836c808b 0x11431d8960808b) (w 0x16c0d78147093e 0x1c3438886cd0cae 0x70c1a2823b03e2 0x66428c85250abe)) (q (w 0x14d4025875d13f6 0x27c27d86b7008e 0x1cc439d810b182a 0x8ec0eb4047816a) (w 0x1d434b80f10097 0x2f7c135827710d6 0x258c455888d071a 0x13601c891112c2))))))) (q (q (q (q (q (q (w 0x18ec4a98f1b18a5 0x474354849f1412 0x25460840a5871e 0x196c2d28f1b10e6) (w 0x25605289511506 0x9245a885f702f1 0x2214052c1e906da 0x201448c8c051e2e)) (q (w 0x1c0068095003e 0x2bcc60a8c730072 0x10744de86cd0e76 0x1cc46598c010c06) (w 0x2f4c1b985df0b7e 0x11402c804a803f 0x1a5c2d286a912a2 0x3044438814100ea))) (q (q (w 0x369c78e889303d2 0x31cc026801f1162 0x107439d8af3182a 0x180c3988cb3068a) (w 0x2f4c1b985df1802 0x261466f8da6803f 0x54c04a8884808b 0x244408d89608097)) (q (w 0x177c00f80450096 0x107430183730b7e 0x2bcc5e98cb30d9a 0x11c00789bd1802) (w 0x2e64398873b182a 0x246398007001a 0x1dfc01a8003013e 0x24c4093401f800a)))) (q (q (q (w 0x221c718893e808b 0x205c352892702a6 0x90c022890b02a2 0x3ec450836a808b) (w 0x344858073082a 0x1892023c3e1000e 0x14242b686af14ea 0x434200800f074a)) (q (w 0x91c5dd88871026 0xe241b4836b15a2 0x1d7452083e1008e 0x11401c87310e76) (w 0x24b4639892f0902 0xf5c2de40459732 0x3c6008df3175e 0x11435c86b7022a))) (q (q (w 0x1165cc87310e76 0x30046f983d5175d 0x1d4c08a800f14de 0x2e6439886b90d6e) (w 0x1f041858e7e808f 0xdac2c383e30f12 0x40c1b68105048e 0x12c05280b28097)) (q (w 0x16fc71888870206 0x12044988039008a 0x27c4968c73125e 0x11c4f540459732) (w 0x11438580330f86 0x31cc30f801f124e 0xd4001809f0012 0x143b9877b0efe))))) (q (q (q (q (w 0x7e0bd89a48013 0x5fc0c88207035a 0x3afc4c94033880a 0xcc00d8b23008b) (w 0x3041978921024a 0x213c06388b90b06 0x215c21b8a508067 0x3fc6088eb31242)) (q (w 0x213c06388b903de 0x77403b89da808f 0xce40618b95009b 0x7042358a510c12) (w 0x3afc66f841d037a 0x2840a082211242 0x22e4398804710f6 0x1664c9884f018e))) (q (q (w 0x52443d836508b9 0x16405e817f1242 0x213c06388b90e62 0x1ce291817480b3) (w 0xce436d810b1592 0x26f4039800e80eb 0x2bf402c86d3143e 0x17b43ed803300ea)) (q (w 0xce42787310b7e 0x304449080470179 0x22e4398887b06ca 0x11aa023c84f018e) (w 0x8840a489211e1a 0x16430380470142 0x264c4278731064e 0x1db406e40598ee6)))) (q (q (q (w 0x3afc0c3805b131a 0x7bc49081251822 0x264c02c80c1065e 0x1c4438686570da6) (w 0x213c06388b90072 0x2482039c773064e 0x1d6060832f0a4e 0x213c06388b900b2)) (q (w 0x1de3b98959064e 0x2f043b6855b0311 0x1dc3698b230e12 0x15b42b9895910ae) (w 0x2563b984f700e6 0x15942cf81410b59 0x1c34007853f0b6e 0x39204fc731137a))) (q (q (w 0x1b4c19385ad00b2 0x27c36c87311966 0x1dcc004884f012a 0x6440ec40a5800a) (w 0x26a42ab898d00fe 0x21ec102811d00aa 0x15e407384df09ba 0x248405284c90b4a)) (q (w 0x1d045e98cb315e6 0x264c039800f0dfa 0x25404f86d30db2 0x213c3988583064e) (w 0x1ce00287730012 0x2f4c02486b51d71 0x340038a090d52 0x1e2024c6f90dee)))))) (q (q (q (q (q (w 0x1acc272898d00fe 0x1bdc37c80490a3e 0x1c50484c90b06 0x16a04ac00d109e) (w 0x1acc56b898d00fe 0x160c04a89bd001e 0x5a03fc4c9109e 0x264c03f892100b2)) (q (w 0x1dcc4278731064e 0x13f44de800e812b 0x16405b409f8da6 0x213c193809f012a) (w 0x10a40c840958ee6 0x304197879f1242 0x264c03b805910ae 0xc9c42780c71172))) (q (q (w 0x29fc61940598ee6 0x26f400786bb134a 0xc9c04a80590da6 0xdfa03bc773109e) (w 0x5040da811908b6 0xbd417d819f036e 0x1c5439187430b3e 0x12ec3b2876b17a6)) (q (w 0x1c00685010db2 0xdc2052c0c70e62 0xb44085828d097e 0x29404a807700b2) (w 0xcc427873100e6 0x143b98009064e 0xa9c13989208067 0x1b403a80470142)))) (q (q (q (w 0x7cc4c986650e62 0x16642780c71172 0x1cc405081410099 0xa9c0b78920809b) (w 0x11c034832f0036 0x1644ac804d10f6 0x215c061866503e6 0x14ec1a789930db2)) (q (w 0xc8c0bf8339143e 0x22e439885830066 0x1dcc193884f018e 0xc9c11f8009000a) (w 0x712019c0050012 0xdd2026c437031a 0x3e45c380831822 0x8c018819109ea))) (q (q (w 0x2ea202cc89b0182 0x163c2c383ed08fe 0x40c025836d06d6 0x264c52c80f300b2) (w 0x2ec39880391332 0x24840bf89591136 0x193a025c84f009a 0x6240d989bd0a16)) (q (w 0x1cc40bf804b0da6 0x6c060404b909e 0x1662c1898d02a6 0x161c49084110551) (w 0xfb41f182410142 0x40c1b5836d07c2 0x264c5eb80b710f6 0x12c33c80591646))))) (q (q (q (q (w 0x1cc42c1899912b2 0x12aa025c89b109e 0x122c3f3863f09da 0x163c2c3878704de) (w 0xfb41f1836d0482 0x1a6332810306d6 0x7ec0b0811d0d51 0x264c03480c101f2)) (q (w 0x266402c86211646 0x282426485830072 0xe6006884f000e 0x57c13586cd012d) (w 0x1fc09881d90e12 0x248403c80c10322 0x61404f8993009a 0x1a6427805b02fe))) (q (q (w 0x76c02ac0550d51 0x1c504836d0476 0x16c03c800d109e 0xe40bf80690206) (w 0xcc05d889b0096 0x1400483270ee6 0xce00280090a2a 0x1b4c27e89bd1ba1)) (q (w 0x12e10688b88073 0x1a626481bb0989 0x1ce00280090a29 0x42c3b386d303c9) (w 0x6040a18bdd0e46 0x256203ac731086e 0x322c195898d14e2 0x1b4c161843b03be)))) (q (q (q (w 0x213c43d8075016e 0xe3420e8d2c80ef 0x1dc4c9866504e6 0x213c43d80751242) (w 0xd5434383ac80eb 0x22e402581150f06 0xe4404b811d024a 0x1b34369899304e6)) (q (w 0x12e427876b0e62 0x26a400d86470089 0x1a40f7812512b2 0x160c025843d1172) (w 0x1ad45e9401b909e 0x215c1a785790e22 0x11a022c6871d66 0x26fa023c6391de2))) (q (q (w 0x7bc02389930d02 0x90c44d80c71172 0x3fc022898d00b2 0x56442784c905e6) (w 0x226c06388b8808b 0x3fc0b38bd703de 0x1f4a023c06f109e 0x2564023801717ae)) (q (w 0x24844278731008a 0x1dec03980750036 0x1400483270ee6 0x16b42db401b8066) (w 0x26f456b8dd1030a 0x5fc36981890c02 0x16dc3874045909e 0x23c4c640478db2))))))))) (q (q (q (q (q (q (q (q (w 0x12e4ac86a50d66 0xa5c4d2817b0395 0x64401880bd040e 0x1ac321805982fe) (w 0x1c442b98857040a 0x374456b86db0096 0x25642d680cd008e 0x264c427873102fe)) (q (w 0x2f4a023c159008a 0x2482034c17f1bb6 0x1d04579837501ae 0x3742039c84f0e62) (w 0x614427807300d2 0x2b5c6e8406982fe 0x1a402c86db137a 0x1cc40bf8047030a))) (q (q (w 0x11e0ac8045109e 0x1a6201817b06fd 0x1d945e9813d0e46 0x1ce0c887310db2) (w 0xc403ac0bd1241 0x1c3407c86db1822 0x8942b988b91136 0x12c09a88570bfa)) (q (w 0x1c40f080731ba2 0x264c398817f0322 0x12e42780cd12b2 0x1d7c02183e100e9) (w 0x1db44ac85ad0096 0x195c0c3805b131a 0x1cc40228993008e 0x36a022c159109e)))) (q (q (q (w 0xdf2023c6db0362 0x7e0c88207003e 0xcc3b9804512d1 0x1400483270036) (w 0x12e20d80de808b 0x1a5c4d282e108cd 0x5fc0a4889b0206 0x764055829680e3)) (q (w 0x16c04581850072 0x75a01cc69702fe 0x1ce21b83791ab2 0x4c40c3876d0305) (w 0x40c039846705e2 0x1a5c02580391136 0x2632039c17f0292 0x8ec0e5818718a6))) (q (q (w 0x14c09b829706da 0x226c08180730102 0x1a5c025803912b2 0x5ca01cc17f0292) (w 0x6244df89bd05aa 0x1cc403880390da6 0x12c4b4884f0176 0x2dc43d81490d2e)) (q (w 0xcc00d817f008a 0x143b98009064e 0x3fc60884328013 0xec60a88b703de) (w 0x1dec3bf893514aa 0x247a00dc0050012 0x1944162802d1822 0x1f1c34585a90bce))))) (q (q (q (q (w 0x16b40f7801b01ee 0x22dc01784c910f2 0x24d452a803b182a 0x24002877b0efe) (w 0x2f140bb81d88037 0x53c354859b08de 0xe3c538811d0d2e 0x107448f838d04d6)) (q (w 0x300461281450dc2 0x1cc432889bd19e6 0x2fa016c98b01ca 0xc840a78ea50b7e) (w 0xce34b80e505a2 0x11a411081831131 0x29c434b8033134a 0x9ea019c47d01ca))) (q (q (w 0xcc20688990b9a 0x3944c5802d0b52 0x295401d802f1006 0x1dfc00489350036) (w 0x11ba016c0050ef6 0x53c2a28697162e 0x294c48f8cdf0816 0x30944c8841d134a)) (q (w 0x6c01680eb04ea 0x1dfc49a803b0e62 0x143bd800914aa 0x143bd800912ce) (w 0xa0444f8478800b 0x9e40af879911e6 0x37242df844f1922 0x48c32540098e52)))) (q (q (q (w 0x79c52182c502c2 0x2448f87ff16be 0x265422789571a36 0x2264600831d0d9a) (w 0x16a42a2852b0f2a 0x17846de899117ea 0x1cc43948dc90bb6 0x1df400280350006)) (q (w 0x17842ed85a9083e 0xc39887291b92 0x27aa004c005006a 0x2264648870b0f32) (w 0xc7404786a50b8e 0xc3be8c0117ea 0x290a00dc005006a 0x113c519838f1902))) (q (q (w 0xc74480847d083a 0x376439d8c0117ea 0x1cc400d899101d6 0x1401a80030efa) (w 0xb2c5198a42805b 0x3764480802d123e 0x11f400d899101d6 0x1cec2278957142a)) (q (w 0xc6008bf5063a 0x244c58005006a 0xf3c032402d8efa 0x290a019c44d1eae) (w 0x25ac5af802b18c6 0x36f408e81cf0066 0x176c2cc8a171132 0x24c0f085e10bca)))))) (q (q (q (q (q (w 0xb409485a70b42 0x1cec4b3844f0012 0x1df46008bf5063a 0x2600280350006) (w 0x79c52182c50211 0x2f8c48f87ff16be 0x1df444c844f000a 0xccc4ab402b8cca)) (q (w 0x16a44c885450056 0x37242f085db1b7a 0x1b3439887290f2a 0xd4001877d17ea) (w 0x29c4480402b800a 0x6c4c880eb1bb2 0x30045fa831d0e76 0x262c00280350006))) (q (q (w 0x7e200dc02b0efa 0x17842ed87b31b7a 0x169c2d080930c1e 0xac00d89570252) (w 0xc00289670012 0x4a004c77d006a 0x176c005800f0022 0x2a5451940138bc2)) (q (w 0x167a00dc91710c6 0x6c1c7811d1c42 0x21cc08f88948037 0xc002801b102a) (w 0xb8200dc951006a 0x1ae42e3875d1142 0x300420e801b1be6 0x1b6c08089b10d9a)))) (q (q (q (w 0x37240e685a317ea 0x31ec39d8c850e62 0xc0028b990026 0x260048943006a) (w 0x6e036832912e5 0x1b5c0ce8af10e11 0x168c404402b8312 0x946d3402d8972)) (q (w 0x944314039925a 0xee0028a43086e 0x3fc5f78cb1124d 0x167c08e803b02c2) (w 0x185c48085a303c2 0x1cc439d80090c26 0xc6008bf5063a 0x17a022c005006a))) (q (q (w 0x5b442081110206 0x20a41168033023a 0x4f42cc8b311216 0x249c492888711a6) (w 0x28f465a8931126a 0x225c0e985a316be 0x14ac600831d0e76 0x2402285e50b7e)) (q (w 0x2fd43e585410a8a 0xce00280350006 0x8414080b119ed 0x17e07c836b07da) (w 0x304435f8d9b1215 0x1e6445289eb03c6 0x221c07c805f11e6 0x1ca44988925125e))))) (q (q (q (q (w 0xc7439886211006 0x1f2c2958d1b17ea 0xd40018c010076 0x94612845e80bf) (w 0xdb42c78a750c46 0x196004800517de 0x11f40128c25121d 0x27ac352862514ea)) (q (w 0xe4032870b0f32 0x17942df831d00be 0x15042a28009008a 0xec68d8bf50f96) (w 0xd40018c010066 0x946f84033800a 0x146c678405f924e 0xdc309800b175e))) (q (q (w 0x23b42ac8a7d0596 0x3ac0098c010b46 0x27402240378e62 0x3ac00985fb002a) (w 0x17c01980370076 0xd40018c010012 0x3d640b34045800a 0x946128231121e)) (q (w 0x3fc30b81e1008a 0x4c48080370076 0x2402f803301d6 0xc6008bf5063a) (w 0x11639d8005006a 0x274485821b0b3d 0x1a7a00ac5fb002a 0x232a003c00700fa)))) (q (q (q (w 0x32a032c18f0232 0x340b3854900ba 0x194442819703c6 0x132c1778231000e) (w 0x1d742bf8a711a32 0x3014190890f1b96 0x309460a8431171a 0x11400a8025015e)) (q (w 0xe401b803b01fe 0x4c6e489010e52 0x2402f803301d6 0xc7420e87310e76) (w 0xd40018c0117ea 0x1a2c0094007800a 0xc00385a70b42 0x37ca003c005006a))) (q (q (w 0x1d7c48583e1140a 0x249449788650086 0x1cec64289b112a2 0x341b980ae801b) (w 0x40401c81cd0b46 0x4c63d89b11b92 0xc740038b99190a 0x300439d873117ea)) (q (w 0x2402f80350006 0x15bc1824007800a 0x68405485288013 0x2c4140400d9532) (w 0x4e331806f02c6 0x43c3098bbf147d 0x364c09040158b46 0x141b28f0b10ae))))))) (q (q (q (q (q (q (w 0x1dd4003887b0c92 0x1ad40aa8710804b 0x1ff445c4033830e 0xcc6f981151242) (w 0xd600386490eea 0x215c03582030391 0x69201bc54d0af6 0x248411d8df306ae)) (q (w 0x364c42b801b015a 0x42407480f91136 0x1dd4324872b006a 0x14003861703c2) (w 0x226c6c988568037 0x192400285d101fa 0x23c17280070eea 0xc94788403595de))) (q (q (w 0xd408488391ca2 0x23c577803f05ca 0x78400d898d0eda 0x25640028c470c2e) (w 0x9401b80070eea 0x256452c801510f6 0x19243ba89431326 0x560038731000a)) (q (w 0x43c3098bbf0011 0x49445240098b46 0xcc6f981151216 0x185c0f081610212) (w 0x6e00280070c92 0x59c0f585670a25 0x15ec420806b0266 0x844496801b0ade)))) (q (q (q (w 0x24dc324800501fe 0x17140d24025800e 0x242c6f98357006b 0x2cbc6c988410a4e) (w 0x6c07480f9110e 0x1c30b86490e56 0x1d243cb401b800a 0x323401f8625174e)) (q (w 0x78400d8a75125a 0x24dc49880050c2e 0x21940128663000e 0x56c39b401b924a) (w 0x97c2ab852105fa 0xe6492806b124e 0xb6401c8a7509a5 0x1b6c37e86f907ba))) (q (q (w 0x26f4115806b1996 0x15bc2bd83051082 0x9400d854d0ace 0x24bc331800910ca) (w 0x192400a8927124a 0x260038731000a 0x88c2f188d31ba1 0x168c011810f0242)) (q (w 0x560038775000a 0x59c084806307cd 0x163c2c3845308fa 0x1c43d836506d6) (w 0x66c0ed401b8eea 0x149c135805d10ae 0x248445c881d0be2 0x57c0198df3022a))))) (q (q (q (q (w 0x1dd40038649030e 0xe63988098804b 0x3e41c287451135 0x1714168816701d2) (w 0x24846f9802906ae 0x1cac012806f0072 0x9600387750c92 0xc943fc824b09a5)) (q (w 0x228c2c282e5019e 0x26343b68aef0c4a 0xdc012402992b2 0x5443d801b0052) (w 0x250c4c9895914b2 0x1462386490eea 0x242df80070e62 0x6e2b3863c802b))) (q (q (w 0x6c012c73119b5 0x1c00286490b46 0x14ac00980208037 0xfbc10888871aca) (w 0x16fc07f836b07e2 0x329445240219262 0x37cc08a8b971216 0x152a014c7310066)) (q (w 0x242c0fa86670476 0xd46f9403790ca 0x1d940748723006e 0x359429586d90026) (w 0x24c42df87310c92 0x24dc43280210e56 0x182010c005000e 0x3e4009852f0942)))) (q (q (q (w 0x19240148021110e 0x198c00389310b7e 0x129411c401390ca 0x32345d38797007a) (w 0x198c4988a75125a 0x35942f74021924a 0x182c2b3856f019a 0x6c43280210026)) (q (w 0x249c4928937125e 0x1400485bf002a 0x14a004c0070c92 0x3ba009c4a70fba) (w 0x324055859b02da 0x83c04584b519c6 0x15d42d0873100b6 0x35d44c64015912e))) (q (q (w 0x250c011889b0206 0x225c00982230eea 0x3442d0820b002a 0x1400386490012) (w 0x4c1b7892c8037 0x127c0484021912e 0x123c60e816902d6 0x38bc010890b0aea)) (q (w 0x24dc497866b01a2 0x5400d8481124e 0x168444b820b0026 0x1c324800901a2) (w 0x124c0294013800a 0x37cc3e78b290aae 0x178c2ee84ae802b 0x474247401b98f6)))))) (q (q (q (q (q (w 0x3e406881e102c2 0x14324801b1136 0x1dd44a1800710f6 0x359200dc0130012) (w 0xfc408e88871372 0x78407f836b02c2 0x143248c7b01a2 0x242a010c007126e)) (q (w 0x1a1c01482f9002a 0x1432485750b42 0x338a00ac865000e 0x3b402980851a0a) (w 0x359425a888701f2 0x168402d85031926 0x16fc06881e10aea 0x1c002864918f6))) (q (q (w 0x89c4434023924e 0x58438e80f91082 0xbe4247811d1192 0x3440f080150046) (w 0x844938865000a 0x6c493892f10ca 0x30f2004c0090026 0x1c004884f0eea)) (q (w 0x4e38987d08013 0x5633184a300ad 0x19ec1ce8b251ba1 0x193416a8a7e8037) (w 0x1b4c0c4802b0412 0x863a187210e5e 0x22e2011ca7112d1 0x59444d81250426)))) (q (q (q (w 0x1400387750b82 0x126c1c2402980de 0xae17682eb0a52 0x37cc35d870d1442) (w 0x185c0f080291242 0x1d0c39180130ed6 0x2f0401080230182 0x6c4c68c850eda)) (q (w 0x25644b4884f0da6 0x15bc3ba800916de 0xa60038649000a 0xa42f183db1135) (w 0x8401180c100de 0x6c3b6898d1782 0x25a44278c850da6 0x145b7877512b2))) (q (q (w 0x6e00386490012 0xc5c1cf81d50899 0x12e432a839b0b3e 0x1c843a1801b1ba2) (w 0x2dbc4278c850ed6 0x1cbc32486d3000a 0x6e3ba80070012 0xd8c53d830f0ec9)) (q (w 0x6c010c5750d02 0x1cbc32486d3000a 0x2c9200dc0070012 0x49459740238cf6) (w 0x784084816501f2 0xba4015402980de 0x242c6f986bb0e1a 0x168c43284650052))))) (q (q (q (q (w 0x249c49286130c2e 0x1c8c0098c470d9e 0x15bc00d8c3d190a 0x192400486d30046) (w 0x932014c005000e 0x1c341b78e451442 0x16fc6b28523110e 0x8c53a892d0052)) (q (w 0x24dc5b783050ade 0x1b4c009876b124e 0x1d0c3918c470d9e 0x24002801b190a) (w 0x5ca009c0070c92 0x167c18b805101ea 0x12e401686550736 0x32143b587210026))) (q (q (w 0x19243698005187a 0x6c00380090e5e 0x24369872f0042 0x2600380050c92) (w 0x11ac0f08c111385 0x24841b2836b07c2 0x142fd896910f6 0x4e004844f000e)) (q (w 0xf841f8821908d5 0x247c43c88e306d6 0x24009877112ce 0x9c5c3808c8037) (w 0xe0c0eb84050462 0x6440af820708da 0x1b9c0be831b0036 0x1c5400480050ec2)))) (q (q (q (w 0x147430b40218e46 0x148428b82fd08b2 0x53c36081bf0c6a 0x8e0048005134a) (w 0x113c00384b7005d 0x34c2d440278012 0x160c4d040298ca2 0xae0038003109e)) (q (w 0x9c01180210ed5 0x19442d480090052 0x1cc43e487210e2a 0x32010c0050056) (w 0x72c30686110462 0x81c0c8840508da 0x5f418d86c50036 0x9c3b086e705a2))) (q (q (w 0x2401486510b52 0xac39887c9004a 0x843478005000e 0x2484021898c801b) (w 0x6e4c9896910f6 0x247c43c80431315 0x6c3b889671322 0x644034401b800e)) (q (w 0x343b589a50036 0xa468d80270042 0x1f2439187150012 0x36002802b0e62) (w 0x6345998eab0ed5 0x1c8c004800d086e 0x3601587310f92 0x4740928a131171)))))))) (q (q (w 0x264c43d89211d7e 0x860028009000e 0x1dc44c88039123d 0x22e2010cd230042) (w 0x264c43d892119da 0x21e467688b68047 0x8c3b88991123e 0x843b5841d087a)) (w 0x86003802b0012 0x25a443d836502c1 0x47 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2150190451166623586725042732548100),(1,1753174),(2,224),(3,253),(4,192),(5,119860593524869),(6,1080990368232177704),(7,119860593524871),(8,119860593524883),(9,7010582499909035851829),(10,309518863544778468921860079641),(11,9076883557890785730612),(13,594280740504145409442725830709),(14,9076667382909312073768),(15,7121289985948788359208),(16,8855473083360639516713),(17,9297843628466252283926),(18,1035946675981107400),(19,16107765832),(20,72544035692579784360468633),(21,1966294),(23,131948912115776),(24,106115557081140),(25,1085493418237730856),(28,968331101401964585),(30,454910296507867143),(32,4161200135),(33,257522661737839322873788276761),(35,8892186428624556384296),(36,596759340998000343616455188615),(37,76171218835661060907958325),(38,968380035038765096),(39,1013416031312281672),(41,9798992004),(42,118210788909191),(44,4990069519723430386796318308073512),(45,132506789158952),(51,80273342496821),(61,7121222422059109458053),(67,188590711931782094639776529094048365606898242624348166),(68,1013430876397641887),(71,486445391383535689),(76,9076766415366501359657),(77,2150190464163683096357859592552452),(81,14362574876),(104,123709488177312),(105,1013428127417245849),(106,8892402626147359522989),(108,1085494518890438849),(110,31435797858556612519829510),(112,60452120800407336012423188),(113,1035927975490822166),(114,12953264180),(130,55531041890309),(132,328785314934104084),(135,8486515704233505390745),(137,1130498624762978356),(157,604187281841709906655351316501),(162,120410953228460),(165,31435207585274148428128261),(166,1108012516355858567),(167,106114751766568),(173,382821912922955784),(174,725109778656993300),(175,125905154768936),(185,74357830277383600037281926),(189,95118829191208),(191,132504104607784),(194,1085495067438293168),(195,132506789388328),(196,132506789404712),(197,7121298991499581726772),(198,106115288719400),(200,106115287646248),(211,1080982120351064196),(220,1040437629077045288),(223,125905692565544),(225,72846488364282292471103628),(228,609131482928494477004608053256),(229,8560118009300832780328),(232,869298093988085920),(233,1013428127551463577),(235,6789194543930004275240),(242,1035923583015108649),(251,1080992019110232105),(254,833265996822650921),(259,7121298999746991915048),(264,37782732347146642385182745),(266,8892362091551488745512),(267,76170628661461082857537566),(283,68723436593172),(301,4949502225844974456960681499984005),(316,4058752127207096115207),(320,32039928803546089866297350),(335,106115288719412),(342,9298172441277165543580),(353,16175128766),(356,45943018532041836238258231),(358,60480052568102),(364,12483674284),(383,9076694405056833142919),(434,9297843628468399939605),(442,9298285048309339881502),(446,846777896022474804),(447,9002857885867223318580),(450,9002857882567748780084),(458,1085491218677604457),(470,8892375591354986143917),(486,594258372572262150786754224150),(507,106115557187636),(513,106115557072948),(549,9003056068993060839629),(554,1031444175261311109),(596,5829873735017133449238),(598,76170738909512337499529257),(615,9297978754047796494389),(631,963870386418819095),(656,13423386765),(659,328793011448389649),(681,25995041347460474903707669),(684,8855477605656192819332),(699,15503843518),(702,465521069196382937781298036788),(710,869295893890867252),(713,1130533264211607716),(724,131956026753228),(767,132504104681649),(768,1085495069048963248),(792,1062977070777794724),(795,47758325907476334858387476),(808,131956832166103),(827,4169292949822187552793),(843,106115288473640),(846,3837386685926659776537),(849,968380033428332691),(852,14430027926),(878,9002857885867223064628),(883,1080995317645164718),(895,1126035150464081945),(917,16443547700),(943,46733271146521),(949,1949886),(950,9298185943824139460677),(962,846777894210412596),(984,2693409299390693318676),(988,57181517307911),(990,119861130412236),(996,1126035162880852174),(998,711616575517999159),(1024,8892344071655152689311),(1030,1080982120821088406),(1042,9003051563741280059564),(1043,8301904132363334844569),(1046,14698422455),(1063,16913186940),(1130,8486484173537817460935),(1133,69823767986873897961095220),(1210,609139043696163581410359566514),(1220,81915294171144),(1231,1085491219952541841),(1234,12953575596),(1245,68723033743385),(1246,15973703895),(1249,9297884160865784561694),(1253,1013428127148851383),(1281,1013428127618572441),(1287,7121298993149788815517),(1325,1085491219013042333),(1336,454910296507981865),(1343,16845750444),(1385,68725181423645),(1387,1085498367650930864),(1390,6715317487940734992405),(1397,127008090284233),(1401,16778797239),(1402,137453383458999),(1406,106115557081245),(1408,8301904129064263073949),(1411,138554572472344),(1429,3911092592480805240836),(1433,869295895434641574),(1436,126457259827241),(1442,14362787894),(1453,14428987415),(1459,8486470661089399333011),(1461,9076874545743393079471),(1463,16175128795),(1466,1126035153753006150),(1471,9298239956233342033961),(1475,85772108734599),(1477,968380035106078879),(1485,1013430326641827997),(1491,468430991397560388),(1507,72846267102439197969137798),(1513,132505581133996),(1519,34088551702553),(1521,495453140528062505),(1525,14362542104),(1527,85765463941141),(1533,34088551653395),(1538,106115690315806),(1544,247715573772001300),(1550,468430990793433129),(1575,8892393620598513279152),(1578,1085491218744606873),(1589,16174792879),(1602,16779190503),(1604,15436791910),(1607,16174932158),(1624,1013430876397641885),(1631,184665178586120209),(1632,3136131157709478371345),(1643,1049465172316979241),(1647,56629010030633),(1659,3136275284443231625238),(1677,131956832010345),(1680,463918594066292761),(1691,13893116079),(1695,1040455223410417817),(1731,869299194305052705),(1755,328789163828871193),(1765,981897982156128310),(1771,1035947774888738918),(1785,16174735532),(1789,391842306719981593),(1796,6715299436706505596949),(1808,109408789790823),(1818,131398619684934),(1825,508963389520248870),(1935,8486204919017993052181),(1950,5829819668180561502217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1969571 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1dc44b383cd10f1 0x185c65881e10046 0x112c22a825b0a46 0xa7c40681a7023a) (w 0x1dac39186e716d6 0x340fb8021086e 0x1cc43e487150e42 0xac01486510b52)) (q (w 0x346c0028009000e 0xb625689688047 0x1dc44b38a711315 0xa7c011802d805a) (w 0x10dc3b586e716d6 0x1f24391800d0042 0x1401380090052 0x1c0158d1b0e62))) (q (q (w 0x8c40928636801b 0x22430b8cb1042e 0x113c1b282810b7e 0x21ec4cc80050012) (w 0x1bfc1ba4021800e 0xc4395837f0e46 0x9e4010819102be 0x264c4b4887b1242)) (q (w 0x863988009000e 0x3fc1b5874b0501 0x175465888988047 0xdf407482810b7e) (w 0x8c0c8815f0062 0x264448f887904f2 0x843b8899512ce 0x74c29586cd0a82)))) (q (q (q (w 0x240028d370056 0xa65ef88b88043 0x22da01ac87b1242 0x247c43c803797be) (w 0x107421e80350ee2 0x1c0e980210ed6 0x86004802b000a 0x37404d801909a5)) (q (w 0x18a4721803d0de2 0x26343b6801b011e 0x26744cc899312d2 0x140e980210a56) (w 0x346c00680090056 0x23a00cc007004e 0x644018857d0e92 0x26444c5847d0036))) (q (q (w 0x8400c877112ce 0x74c69b8d1b004e 0x240158005001a 0x25a43af887a8033) (w 0x21e409d81608037 0x78400d877112ce 0x119c23683e10062 0x1c5453f811d029e)) (q (w 0x10dc579818d101a 0x340e98d370032 0x240158005000e 0xa9c3778be28033) (w 0x21ec490806f04e6 0x1c0e9899d1326 0x6e00280090056 0x1dc44c88099123d))))) (q (q (q (q (w 0x6e01587310036 0x864b48cf710f5 0x1dc44b38cf710f1 0x794599829f0042) (w 0x2034391811d02a2 0x6400d843715e6 0x346c00681d31a6e 0x1c01580270012)) (q (w 0x1ec0a2400d800a 0x34fc2ac85a90afe 0x74c2d18a0301a6 0x87411880e08033) (w 0x6e004800503c2 0x1d0c370814f05b1 0x863b4876b08d6 0xa620e843d0051))) (q (q (w 0x1d7c1f0801b0042 0x25a443d873106ca 0x1c015800d0032 0x163201dc0050012) (w 0x149c42b803d8462 0xec0c888db1172 0x64013887b1242 0x24003802b001a)) (q (w 0x10f401b403b800a 0xf840108037883a 0x3fc398801b06d6 0x3400c887912ce) (w 0x247c00280090056 0x119a010c03b0ee2 0x1b8416c8031029e 0x6443b4876b0e86)))) (q (q (q (w 0x11bc074815c807f 0x53c20188b7003e 0x64401f89a5087a 0x21e401087710012) (w 0x1cc401d8771123e 0x24015800d0032 0x1c8c0dc4021800a 0x34004802115e6)) (q (w 0xee0038b068043 0x22e401fc12519ed 0x24841b2801b1716 0x7f401d802712d2) (w 0xac00680190042 0x1160028009000e 0x6c5c5803f116d 0x1dc44b3891f01fe))) (q (q (w 0x8401381fd008a 0xac00680190076 0x62a00dc0050012 0x26241c2403f8462) (w 0x9c411d89c3010e 0x36dc0ad85270aba 0xfc5bf88570cee 0x1d0c37082d90062)) (q (w 0x1da43b587150e46 0x14004844f0bf6 0xa4003899d00de 0x1cc400489691242) (w 0x14a014c0070056 0x22dc3518113029a 0x21540ad85271132 0x1d0c37082d9007e)))))) (q (q (q (q (q (w 0x1400487690ed6 0x259c48f80370e62 0x1bc00d80290ee2 0xac00680190076) (w 0x8401380050012 0x98424a85928033 0x1c016401b8d82 0xa7c01886dc8053)) (q (w 0x1b84412801b0052 0x1c8439185a9034e 0x20342bb876b0e2a 0x6421b8af3105a) (w 0x24015800d0042 0x1a5c413400d804e 0x2400280130033 0x43c46a85988027))) (q (q (w 0x4742d18a0301a6 0x107421e838f006a 0x1442789210026 0x24006817f000e) (w 0x4400780668027 0x2e9c59540218016 0x21c423e81050f72 0x21d4435887310c6)) (q (w 0x24641088916804f 0x84444940299222 0x296a016c88d112a 0x26ec01680358452) (w 0x842848215004e 0x1da43a080250b46 0x323c00980090e62 0xb22012c005001a)))) (q (q (q (w 0x32245a285830946 0x5fc00c80250006 0x960028009001a 0x198c1ca8bd31911) (w 0x340048005004a 0xbf4053888a804b 0x1aec11d83e107e2 0x1d04010836d06d6)) (q (w 0xc398876917a6 0x252c434858301fe 0x146478019004a 0x4c004800d02fe) (w 0x74c08780208033 0x1aa43668e20804b 0x1a94047402d937a 0x1b64019870d10e2))) (q (q (w 0x47401680210ace 0x21ac4398863071e 0x26941ca841d02fe 0x24012800d0032) (w 0xf840e1402d800a 0x1ad4318852106d6 0x38240148187037e 0x52c00040299222)) (q (w 0x8c13b82370942 0x22d445588b30aa6 0xe340208bdf17f6 0x4c012802d0052) (w 0xe5416d843d083a 0x340048019134a 0x22c2000c591000a 0x2f7c45588b30086))))) (q (q (q (q (w 0x34c10a80270052 0x107400980010a12 0x644d28395087a 0x6002800d0012) (w 0xc5a285830f99 0x8e5ef88688027 0x22a401180d30049 0x10f40098001121e)) (q (w 0x240028019083a 0x2c04267836a8003 0x38245e982d1068a 0x1400480071222) (w 0x1d04010401983fa 0x863988c8f0ed2 0xe3c43981251165 0x107421e8cdf0047))) (q (q (w 0x2401280190042 0x960008005001a 0x17fc5698b0110b1 0x1c002887b10d6) (w 0x26ec44a40278012 0xd401c899310e6 0x1401280d30032 0x2ce40068009000e)) (q (w 0x128c60e40258002 0x32245a285831296 0x459c80250006 0x31ac01882068003) (w 0x75c3c2808c804b 0x2c041be8b87052e 0x10ec0bd8403007a 0x5fc0728005134a)))) (q (q (q (w 0x40048191001a 0x4006817f004a 0xe46e540258012 0x323c3b487411bae) (w 0x7ac0e440298e62 0x267c5cd883f0a9a 0x35466b402d8e62 0xce2b386d90e1e)) (q (w 0xb456e87b11109 0x243c602806f1b96 0xd14019891110c6 0x39459c8029134a) (w 0x3401280090002 0x2d6c1c9402d800a 0x8c019c273183a 0xa4016841d087a))) (q (q (w 0x2400080e5001a 0x11aa011c0251672 0x100c0f081e3180a 0x22145e98109068a) (w 0x2444431890f15ba 0xd4012800101ca 0x14004800d0046 0xc46c381088053)) (q (w 0x25844398f1f0bfe 0x1da401c874312a6 0x394398800d18d6 0x2252016cb390012) (w 0x25844398f1f0f62 0x10f401988b312a6 0xd4014802d083a 0x140128b390046))))))) (q (q (q (q (q (q (w 0x2400080e5001a 0x128c331869c8047 0x2d142c1894b10d6 0x39401180031912) (w 0x283a000c0090002 0x2c02940238452 0x159c005c011001e 0x6240bf860115ae)) (q (w 0x2007c6d316de 0x1952008c00d0586 0x1b4c397817300aa 0x1c32012cc850e42) (w 0x12e4005856f0d76 0x10ec1a28013004a 0x4420e89a5087a 0x1b4c0028b6f0012))) (q (q (w 0x2dd2000c00d0002 0x17fc33184a30e86 0x280c23680031912 0x1ba402783b5045e) (w 0x323c005856f0e66 0x24000882d086e 0x21c2008c00d000a 0x582009c873059a)) (q (w 0x474135801317de 0x1c8c5e386cd0746 0x4457a804d0ed6 0x2c10a8733031a) (w 0x20b40068437191e 0x78400480050002 0x22ac6fd886a8027 0x4c00180a30b06)))) (q (q (q (w 0x11c2368023043a 0x40068437031a 0x4e0088009000a 0x19c0a882ff0d51) (w 0x1aec3888cd70036 0x2bd45b387231be6 0x323c005856f0e66 0x1c3200dc82d086e)) (q (w 0x544af86b31c6a 0x32242c184a310d6 0x2ce400d8003109e 0x13c1c480070026) (w 0x323c005856f0dd2 0x24000882d086e 0x46008800d000a 0x400883451be5))) (q (q (w 0x335a008c00d0012 0x1b6c56b870d0d66 0xfdc00e80310bfe 0x15bc0088733002e) (w 0x20b421b8c8f0016 0x3400280090002 0x2400084370586 0x31544354001801a)) (q (w 0x34400185830056 0x1ef2005c0050002 0x2bf40e883ad1736 0x1c3c36d81850012) (w 0x14068802b0aea 0x26ec051400d8002 0x25a402d817f001a 0x160c00480070056))))) (q (q (q (q (w 0x1406880030016 0x34845a2400d8002 0x36402780119912 0x2c015800d0dd2) (w 0x2400280d10006 0x25d2005c0010992 0x2bd43b584b30e46 0x1cc421b89cb031a)) (q (w 0x346088920801b 0xab45f788b9001b 0xbc015803b0ee2 0x4264844f000e) (w 0x8bc10e822903c2 0x4e00280090016 0x8414b845b0395 0x2f4c1d682f50092))) (q (q (w 0x1c3c36d8c4f01b2 0x5602d857502fe 0x2fac27785830951 0x1ba402780150006) (w 0x8a400084c90026 0x24005822f043a 0x32fc42b4013800a 0xbc01d877117de)) (q (w 0x4264844f000e 0x8c4117822903c2 0x1400980090016 0x2c1178018802b) (w 0x54374804f0026 0x2400084c9000a 0x13c0fe8026802f 0x8bc00084c90dd2)))) (q (q (q (w 0x6600580050012 0x2fbc0b38c111e79 0x2f4c16980170032 0x12c118821d03c2) (w 0x1324374804f03fa 0x8a4009822f0002 0x1c00480050016 0x445f54017802a)) (q (w 0x36402780170006 0x426480150dd2 0x14004800b045e 0x3e4006400b8026) (w 0x784114889b055a 0x1dc406889691386 0x17ec017802b0076 0x4264844f000a))) (q (q (w 0x1c004800b01ca 0x1d8c5c38058801b 0xc45808207003e 0x5fc007870f0db6) (w 0x644006857500b6 0x2c0728001000a 0x330442b400d8012 0x78411482311136)) (q (w 0xec3b880d112d2 0x1324227802f0056 0x2400580e50002 0x1e002800d000e) (w 0x244456e8cbf107d 0x199401c400f90c6 0x8c400788730023 0x2bac06881e10452)))))) (q (q (w 0x1c374804f0b42 0x3400280010992 0x4e004800b01ca 0x22cc4b08f1f1821) (w 0x8c400788010022 0x2bac06881e10452 0x1c374804f0b42 0x3400280010992)) (q (w 0x4c004800b01ca 0x4ac06c80e2801f 0xc5f58b450b06 0x1c374804f001e) (w 0x42648005001a 0x4800b01ca 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h41 h44 h60 h64 h81 h106 h111 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u41 Z2917 41) 57)
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1969571 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,(R u1 Z6 1),(R u1 Z6 1)⟩,Z793,Z1536,(R u64 Z2443 64)⟩,⟨⟨Z181,Z3943,Z181,Z181⟩,Z969,Z1728,Z2679⟩,⟨⟨Z476,Z4042,Z476,Z476⟩,(R u21 Z1130 21),(R u101 Z1895 101),Z2895⟩,⟨⟨Z616,Z4137,Z616,Z616⟩,Z1337,Z2061,(R u64 (R Z3288 u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3822,(R u1 Z45 1),(R u1 Z45 1)⟩,Z815,Z1558,Z2541⟩,⟨⟨Z290,Z3964,Z290,Z290⟩,Z1001,Z1771,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z515,Z4063,Z515,Z515⟩,Z1180,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨Z671,Z1388,Z2254,Z3385⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3903,(R u1 Z102 1),(R u1 Z102 1)⟩,Z897,(R u127 Z1592 127),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z349 u69 69),Z3987,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1041,Z1813,Z2798⟩,⟨⟨Z547,Z4088,Z547,Z547⟩,Z1221,(R u101 Z1987 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z743,(R Z1443 u124 124),Z2330,Z3521⟩⟩,⟨⟨⟨Z149,Z3923,Z149,Z149⟩,Z928,Z1646,(R u60 Z2652 60)⟩,⟨⟨(R u65 Z437 65),Z4022,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1080 21),Z1865,(R u127 Z2850 127)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z4117 u106 106),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u121 Z1280 121),Z2035,(R u127 Z3252 127)⟩,⟨Z777,Z1500,Z2369,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,Z797,Z1540,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z185,Z3948,Z185,Z185⟩,Z979,(R Z1734 u33 33),Z2686⟩,⟨⟨Z484,Z4048,Z484,Z484⟩,(R u21 Z1140 21),Z1905,(R Z2907 u128 128)⟩,⟨⟨Z645,Z4143,Z645,Z645⟩,Z1341,(R u57 (R u41 Z2076 41) 57),Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z819,(R Z1575 u63 63),(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R Z294 u69 69),Z3969,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R Z1015 u28 28) u148 148),Z1785,Z2765⟩,⟨⟨Z520,Z4069,Z520,Z520⟩,Z1199,Z1957,(R u121 Z2977 121)⟩,⟨Z700,Z1392,(R (R Z2272 u106 106) u124 124),Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3908,(R u65 Z116 65),(R u65 Z116 65)⟩,Z903,(R u127 Z1598 127),Z2630⟩,⟨⟨(R Z375 u136 136),Z3997,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1050 21),Z1818,Z2803⟩,⟨⟨Z554,Z4100,Z554,Z554⟩,Z1225,(R u101 Z2000 101),(R u64 Z3172 64)⟩,⟨Z751,Z1447,Z2340,Z3545⟩⟩,⟨⟨⟨Z158,Z3928,Z158,Z158⟩,(R Z933 u81 81),(R Z1655 u128 128),(R u60 Z2658 60)⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,(R u85 Z1103 85),Z1869,Z2859⟩,⟨⟨Z592,(R Z4122 u106 106),Z592,Z592⟩,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2046,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨Z781,Z1512,(R Z2376 u106 106),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,Z806,Z1544,Z2479⟩,⟨⟨Z262,Z3952,Z262,Z262⟩,(R Z983 u81 81),Z1751,(R Z2695 u124 124)⟩,⟨⟨Z499,(R Z4054 u106 106),Z499,Z499⟩,(R u85 Z1157 85),(R u37 Z1911 37),(R Z2911 u128 128)⟩,⟨⟨Z654,Z4150,Z654,Z654⟩,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2170,Z3325⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3888,(R u65 Z69 65),(R u65 Z69 65)⟩,Z823,(R u127 Z1583 127),Z2590⟩,⟨⟨(R Z323 u5 5),Z3973,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1030,Z1797,Z2790⟩,⟨⟨Z531,Z4073,Z531,Z531⟩,Z1213,(R u37 Z1962 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z719,Z1423,(R u37 Z2278 37),Z3427⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3912,(R u65 Z126 65),(R u65 Z126 65)⟩,Z920,Z1608,Z2644⟩,⟨⟨Z403,Z4005,Z403,Z403⟩,(R u85 Z1060 85),(R (R Z1843 u44 44) u164 164),(R Z2830 u63 63)⟩,⟨⟨Z558,Z4106,Z558,Z558⟩,Z1229,Z2017,Z3193⟩,⟨Z762,(R u85 Z1481 85),Z2345,Z3551⟩⟩,⟨⟨⟨Z163,Z3932,Z163,Z163⟩,Z944,(R u101 (R u65 Z1692 65) 101),Z2663⟩,⟨⟨Z465,Z4032,Z465,Z465⟩,(R u85 Z1107 85),(R u37 Z1879 37),(R u64 Z2873 64)⟩,⟨⟨Z601,Z4127,Z601,Z601⟩,Z1325,Z2052,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z785,Z1519,(R Z2381 u106 106),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,Z811,Z1550,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z285,Z3957,Z285,Z285⟩,Z989,(R Z1760 u106 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z509 u106 106),Z4058,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u85 Z1167 85),(R u101 Z1933 101),(R u121 Z2934 121)⟩,⟨⟨(R Z666 u69 69),Z4158,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1375,(R (R Z2218 u105 105) u111 111),Z3373⟩⟩,⟨⟨⟨Z88,Z3898,Z88,Z88⟩,(R u21 (R u1 Z842 1) 21),Z1587,Z2594⟩,⟨⟨Z334,Z3979,Z334,Z334⟩,Z1037,Z1808,Z2794⟩,⟨⟨Z542,Z4080,Z542,Z542⟩,Z1217,(R u37 Z1972 37),(R u121 Z3041 121)⟩,⟨Z723,Z1431,(R u101 Z2311 101),Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3918,(R u65 Z130 65),(R u65 Z130 65)⟩,Z924,Z1635,Z2648⟩,⟨⟨(R u1 Z408 1),Z4017,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1850,(R u127 Z2840 127)⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,(R u121 Z1268 121),Z2024,(R Z3206 u128 128)⟩,⟨(R Z772 u111 111),(R u85 Z1488 85),Z2354,Z3610⟩⟩,⟨⟨⟨Z177,Z3936,Z177,Z177⟩,Z956,Z1723,(R u60 Z2667 60)⟩,⟨⟨Z472,Z4038,Z472,Z472⟩,(R u85 Z1111 85),(R u101 Z1890 101),Z2888⟩,⟨⟨Z611,Z4133,Z611,Z611⟩,Z1331,Z2056,(R u64 Z3280 64)⟩,⟨Z789,Z1529,(R Z2408 u63 63),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3750,(R u1 Z10 1),(R u1 Z10 1)⟩,Z794,Z1537,(R u64 Z2445 64)⟩,⟨⟨Z182,Z3944,Z182,Z182⟩,Z970,Z1729,Z2680⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,(R u21 Z1131 21),(R u101 Z1896 101),Z2897⟩,⟨⟨Z617,Z4139,Z617,Z617⟩,Z1338,(R u57 (R u41 Z2067 41) 57),Z3317⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3823,(R Z61 u130 130),(R Z61 u130 130)⟩,Z816,Z1559,Z2560⟩,⟨⟨Z291,Z3965,Z291,Z291⟩,(R (R Z1011 u28 28) u148 148),Z1773,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z517,Z4066,Z517,Z517⟩,Z1182,(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨Z688,Z1389,Z2256,Z3386⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3905,(R u1 Z103 1),(R u1 Z103 1)⟩,Z898,(R u127 Z1595 127),(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z350 u69 69),Z3990,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1044 21),Z1814,Z2799⟩,⟨⟨Z548,Z4090,Z548,Z548⟩,Z1222,(R u101 Z1988 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z745 u143 143),(R Z1444 u124 124),Z2333,Z3522⟩⟩,⟨⟨⟨Z150,Z3924,Z150,Z150⟩,Z929,Z1649,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z443 65),(R Z4023 u106 106),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1081 21),Z1866,Z2851⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z4118 u106 106),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R Z1282 u81 81),Z2042,(R u127 Z3255 127)⟩,⟨Z778,Z1506,Z2370,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,Z801,Z1541,Z2472⟩,⟨⟨Z187,Z3949,Z187,Z187⟩,Z980,(R Z1735 u33 33),Z2689⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,(R u21 Z1142 21),(R u37 Z1906 37),Z2908⟩,⟨⟨Z647,Z4144,Z647,Z647⟩,Z1358,(R u57 (R u41 Z2080 41) 57),Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z820,(R Z1577 u63 63),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z295 u69 69),(R Z3970 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1019,(R Z1787 u33 33),Z2770⟩,⟨⟨Z522,Z4070,Z522,Z522⟩,Z1200,Z1958,(R u121 Z2979 121)⟩,⟨Z703,Z1393,(R (R Z2273 u106 106) u124 124),Z3422⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,Z904,(R u127 Z1599 127),Z2639⟩,⟨⟨Z400,Z3999,Z400,Z400⟩,(R u21 Z1052 21),Z1822,Z2804⟩,⟨⟨Z555,(R Z4103 u106 106),Z555,Z555⟩,Z1226,(R Z2009 u111 111),(R u64 Z3174 64)⟩,⟨Z752,(R u21 Z1449 21),Z2341,Z3546⟩⟩,⟨⟨⟨Z159,(R Z3929 u106 106),Z159,Z159⟩,Z936,(R Z1656 u128 128),Z2659⟩,⟨⟨Z460,Z4027,Z460,Z460⟩,(R u85 Z1104 85),Z1870,(R u64 Z2861 64)⟩,⟨⟨Z596,Z4124,Z596,Z596⟩,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2048,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨Z782,Z1513,(R Z2377 u106 106),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3813,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z807,Z1545,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨(R Z271 u5 5),Z3953,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z984 u81 81),Z1754,(R Z2697 u124 124)⟩,⟨⟨Z502,Z4055,Z502,Z502⟩,(R u85 Z1158 85),(R u37 Z1913 37),(R u121 Z2930 121)⟩,⟨⟨Z657,Z4152,Z657,Z657⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3895,(R u65 Z70 65),(R u65 Z70 65)⟩,Z824,Z1584,Z2591⟩,⟨⟨(R Z326 u5 5),Z3974,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1033,Z1799,Z2791⟩,⟨⟨Z534,Z4074,Z534,Z534⟩,Z1214,(R u37 Z1969 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨Z720,Z1425,(R u37 Z2285 37),Z3445⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3913,(R u65 Z127 65),(R u65 Z127 65)⟩,Z921,(R u64 Z1622 64),Z2645⟩,⟨⟨Z404,Z4006,Z404,Z404⟩,(R u85 Z1062 85),(R (R Z1844 u44 44) u164 164),(R u127 Z2837 127)⟩,⟨⟨Z559,Z4107,Z559,Z559⟩,Z1230,Z2018,Z3201⟩,⟨Z764,(R u85 Z1482 85),Z2346,Z3602⟩⟩,⟨⟨⟨Z173,Z3933,Z173,Z173⟩,Z945,(R u101 (R u65 Z1698 65) 101),(R u60 Z2664 60)⟩,⟨⟨Z469,Z4034,Z469,Z469⟩,(R u85 Z1108 85),(R u37 Z1885 37),(R u64 Z2874 64)⟩,⟨⟨Z603,Z4128,Z603,Z603⟩,Z1326,Z2053,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z786,Z1524,Z2386,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,Z812,Z1551,(R Z2487 u128 128)⟩,⟨⟨Z287,Z3959,Z287,Z287⟩,Z990,(R Z1762 u106 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z511 u106 106),Z4059,(R Z511 u106 106),(R Z511 u106 106)⟩,(R u85 Z1168 85),(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨⟨(R Z668 u69 69),Z4159,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1376,(R (R Z2219 u105 105) u111 111),Z3375⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3900,(R u1 Z90 1),(R u1 Z90 1)⟩,Z883,(R u127 Z1588 127),(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z335,Z3981,Z335,Z335⟩,Z1038,Z1809,Z2795⟩,⟨⟨Z544,(R Z4082 u106 106),Z544,Z544⟩,Z1218,(R u37 Z1973 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z724,Z1432,(R u101 Z2322 101),Z3495⟩⟩,⟨⟨⟨Z139,Z3919,Z139,Z139⟩,Z925,Z1638,(R u60 Z2649 60)⟩,⟨⟨(R u1 Z411 1),Z4018,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1076,Z1851,(R u127 Z2841 127)⟩,⟨⟨Z566,(R Z4114 u106 106),Z566,Z566⟩,(R u121 Z1271 121),Z2029,(R Z3207 u128 128)⟩,⟨(R Z773 u111 111),(R u85 Z1490 85),Z2358,Z3612⟩⟩,⟨⟨⟨Z178,Z3938,Z178,Z178⟩,Z957,Z1724,Z2674⟩,⟨⟨Z473,(R Z4039 u106 106),Z473,Z473⟩,(R u85 Z1112 85),(R u101 Z1891 101),Z2889⟩,⟨⟨Z612,Z4134,Z612,Z612⟩,Z1334,Z2057,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z790,Z1530,Z2435,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3752,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z795,Z1538,Z2450⟩,⟨⟨Z183,Z3945,Z183,Z183⟩,Z971,Z1731,Z2683⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,(R u21 Z1132 21),(R u101 Z1898 101),Z2901⟩,⟨⟨Z622,Z4141,Z622,Z622⟩,Z1339,(R u57 (R u41 Z2070 41) 57),Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,Z817,Z1565,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z292,Z3966,Z292,Z292⟩,(R (R Z1013 u28 28) u148 148),Z1775,Z2753⟩,⟨⟨Z518,Z4067,Z518,Z518⟩,Z1188,(R u101 Z1940 101),(R u121 Z2943 121)⟩,⟨Z689,Z1390,Z2258,Z3390⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3906,(R u1 Z104 1),(R u1 Z104 1)⟩,Z899,Z1596,Z2626⟩,⟨⟨(R Z352 u69 69),Z3993,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1046 21),Z1815,Z2801⟩,⟨⟨Z550,Z4093,Z550,Z550⟩,Z1223,(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨(R Z748 u143 143),(R Z1445 u124 124),Z2335,Z3524⟩⟩,⟨⟨⟨Z155,Z3925,Z155,Z155⟩,(R Z930 u81 81),Z1653,(R u60 Z2656 60)⟩,⟨⟨(R u65 Z449 65),Z4024,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1083 21),Z1867,(R u127 Z2852 127)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z4119 u106 106),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1288,Z2043,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨Z779,Z1507,Z2371,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,Z804,Z1542,Z2474⟩,⟨⟨Z189,(R Z3950 u106 106),Z189,Z189⟩,Z981,(R Z1737 u33 33),Z2692⟩,⟨⟨Z491,Z4052,Z491,Z491⟩,(R u21 Z1144 21),(R u37 Z1908 37),(R Z2909 u128 128)⟩,⟨⟨Z648,Z4146,Z648,Z648⟩,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2135,Z3323⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,Z821,Z1580,Z2588⟩,⟨⟨(R Z296 u69 69),Z3971,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1022,(R Z1789 u33 33),Z2776⟩,⟨⟨Z524,Z4071,Z524,Z524⟩,Z1201,(R u37 Z1959 37),(R u121 Z2981 121)⟩,⟨Z710,Z1421,(R (R Z2275 u106 106) u124 124),Z3424⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3910,(R u65 Z118 65),(R u65 Z118 65)⟩,Z906,Z1600,Z2641⟩,⟨⟨Z401,Z4001,Z401,Z401⟩,(R u21 Z1053 21),(R (R Z1839 u44 44) u164 164),Z2806⟩,⟨⟨Z556,Z4104,Z556,Z556⟩,Z1227,Z2011,Z3178⟩,⟨Z753,(R (R (R Z1470 u25 25) u61 61) u157 157),Z2342,Z3547⟩⟩,⟨⟨⟨Z160,Z3930,Z160,Z160⟩,Z941,(R Z1657 u128 128),(R u60 Z2661 60)⟩,⟨⟨Z462,Z4028,Z462,Z462⟩,(R u85 Z1105 85),(R u37 Z1873 37),(R u64 Z2867 64)⟩,⟨⟨Z597,Z4125,Z597,Z597⟩,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2049,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨Z783,Z1517,(R Z2378 u106 106),Z3661⟩⟩⟩,⟨⟨⟨⟨Z35,Z3814,Z35,Z35⟩,Z809,Z1546,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R Z272 u5 5),Z3954,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z985 u81 81),Z1757,(R Z2698 u124 124)⟩,⟨⟨(R Z507 u106 106),Z4056,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u85 Z1159 85),(R u37 Z1915 37),(R u121 Z2931 121)⟩,⟨⟨Z660,Z4154,Z660,Z660⟩,Z1372,Z2205,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3896,(R u65 Z71 65),(R u65 Z71 65)⟩,Z825,Z1585,Z2592⟩,⟨⟨Z331,Z3975,Z331,Z331⟩,Z1035,Z1800,Z2792⟩,⟨⟨Z538,Z4075,Z538,Z538⟩,Z1215,(R u37 Z1970 37),(R u121 Z3039 121)⟩,⟨Z721,Z1426,(R u37 Z2291 37),Z3471⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3914,(R u65 Z128 65),(R u65 Z128 65)⟩,Z922,(R (R Z1627 u28 28) u160 160),Z2646⟩,⟨⟨Z405,Z4009,Z405,Z405⟩,(R u85 Z1064 85),Z1845,Z2838⟩,⟨⟨Z560,Z4108,Z560,Z560⟩,Z1232,Z2022,Z3204⟩,⟨Z767,(R u85 Z1484 85),Z2348,Z3604⟩⟩,⟨⟨⟨Z175,Z3934,Z175,Z175⟩,Z946,(R u101 (R u65 Z1704 65) 101),(R u60 Z2665 60)⟩,⟨⟨Z470,Z4035,Z470,Z470⟩,(R u85 Z1109 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2882 u184 184)⟩,⟨⟨Z604,Z4129,Z604,Z604⟩,Z1329,Z2054,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z787,Z1526,Z2389,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,Z813,Z1553,(R u121 Z2516 121)⟩,⟨⟨Z288,Z3961,Z288,Z288⟩,Z995,(R Z1763 u106 106),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,(R u85 Z1170 85),(R u101 Z1936 101),(R u121 Z2936 121)⟩,⟨⟨(R Z669 u69 69),Z4163,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1379,(R Z2220 u105 105),Z3380⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3901,(R u1 Z91 1),(R u1 Z91 1)⟩,Z894,(R u127 Z1589 127),(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z336,Z3983,Z336,Z336⟩,Z1039,Z1810,Z2796⟩,⟨⟨Z545,Z4084,Z545,Z545⟩,Z1219,(R Z1983 u167 167),(R u121 Z3137 121)⟩,⟨Z730,Z1434,(R (R Z2325 u105 105) u111 111),Z3505⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,Z926,Z1643,Z2650⟩,⟨⟨(R u41 (R u1 Z415 1) 41),Z4019,(R u41 (R u1 Z415 1) 41),(R u41 (R u1 Z415 1) 41)⟩,(R u21 Z1077 21),Z1855,Z2842⟩,⟨⟨Z567,(R Z4115 u106 106),Z567,Z567⟩,(R u121 Z1274 121),Z2030,(R Z3208 u128 128)⟩,⟨(R Z774 u111 111),(R u85 Z1493 85),Z2359,Z3613⟩⟩,⟨⟨⟨Z179,Z3940,Z179,Z179⟩,Z967,Z1726,Z2676⟩,⟨⟨Z474,Z4040,Z474,Z474⟩,Z1128,(R u101 Z1892 101),Z2891⟩,⟨⟨Z614,Z4135,Z614,Z614⟩,Z1335,Z2059,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z791,Z1532,Z2437,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3753,(R u65 Z19 65),(R u65 Z19 65)⟩,Z796,Z1539,(R u64 Z2451 64)⟩,⟨⟨Z184,Z3946,Z184,Z184⟩,Z972,Z1732,Z2685⟩,⟨⟨Z481,Z4046,Z481,Z481⟩,(R u21 Z1133 21),(R u101 (R Z1904 u69 69) 101),(R Z2906 u128 128)⟩,⟨⟨(R Z643 u5 5),Z4142,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1340,(R u57 (R u41 Z2074 41) 57),Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,Z818,Z1570,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z293,Z3968,Z293,Z293⟩,(R (R Z1014 u28 28) u148 148),Z1782,Z2764⟩,⟨⟨Z519,(R Z4068 u106 106),Z519,Z519⟩,Z1194,(R u101 Z1941 101),(R u121 (R Z2945 u105 105) 121)⟩,⟨Z698,Z1391,Z2267,Z3412⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3907 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,Z901,(R u127 Z1597 127),Z2627⟩,⟨⟨Z373,(R Z3995 u106 106),Z373,Z373⟩,(R u21 Z1049 21),Z1817,Z2802⟩,⟨⟨Z551,Z4096,Z551,Z551⟩,Z1224,(R u101 Z1997 101),Z3158⟩,⟨(R Z749 u143 143),(R Z1446 u124 124),Z2336,Z3525⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,(R Z932 u81 81),(R Z1654 u128 128),Z2657⟩,⟨⟨(R Z455 u105 105),Z4025,(R Z455 u105 105),(R Z455 u105 105)⟩,(R u21 Z1085 21),Z1868,Z2855⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z4120 u106 106),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1305,Z2045,(R (R u127 Z3259 127) u128 128)⟩,⟨Z780,Z1511,Z2375,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,Z805,Z1543,Z2476⟩,⟨⟨Z191,Z3951,Z191,Z191⟩,Z982,Z1750,(R Z2694 u124 124)⟩,⟨⟨Z497,Z4053,Z497,Z497⟩,(R u85 Z1156 85),(R u37 Z1910 37),(R Z2910 u128 128)⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3324⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3887,(R u65 Z68 65),(R u65 Z68 65)⟩,Z822,Z1582,Z2589⟩,⟨⟨(R Z298 u69 69),Z3972,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1029,Z1796,Z2777⟩,⟨⟨Z529,Z4072,Z529,Z529⟩,Z1206,(R u37 Z1961 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z718,Z1422,Z2276,Z3425⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3911,(R u65 Z125 65),(R u65 Z125 65)⟩,Z908,Z1606,Z2642⟩,⟨⟨Z402,Z4003,Z402,Z402⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z1842 u44 44) u164 164),Z2813⟩,⟨⟨Z557,Z4105,Z557,Z557⟩,Z1228,Z2016,Z3192⟩,⟨Z756,(R u85 Z1475 85),Z2344,Z3548⟩⟩,⟨⟨⟨Z161,Z3931,Z161,Z161⟩,Z943,(R Z1658 u128 128),(R u60 Z2662 60)⟩,⟨⟨Z463,Z4030,Z463,Z463⟩,(R u85 Z1106 85),(R u37 Z1875 37),(R u64 Z2868 64)⟩,⟨⟨Z598,Z4126,Z598,Z598⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2051,(R u127 (R Z3263 u111 111) 127)⟩,⟨Z784,Z1518,(R Z2380 u106 106),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,Z810,Z1547,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z284,Z3955,Z284,Z284⟩,(R Z988 u81 81),(R Z1759 u106 106),(R Z2699 u124 124)⟩,⟨⟨(R Z508 u106 106),Z4057,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u85 Z1166 85),(R u101 Z1932 101),(R u121 Z2932 121)⟩,⟨⟨(R Z665 u69 69),Z4155,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1373,(R (R Z2217 u105 105) u111 111),Z3359⟩⟩,⟨⟨⟨Z87,Z3897,Z87,Z87⟩,(R u21 (R u1 Z836 1) 21),(R u127 Z1586 127),Z2593⟩,⟨⟨Z333,Z3977,Z333,Z333⟩,Z1036,Z1801,Z2793⟩,⟨⟨Z541,Z4077,Z541,Z541⟩,Z1216,(R u37 Z1971 37),(R u121 Z3040 121)⟩,⟨Z722,Z1428,(R u101 Z2310 101),Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3916,(R u65 Z129 65),(R u65 Z129 65)⟩,Z923,Z1634,Z2647⟩,⟨⟨Z406,Z4013,Z406,Z406⟩,(R u85 Z1066 85),Z1849,Z2839⟩,⟨⟨Z564,Z4110,Z564,Z564⟩,(R u121 Z1265 121),Z2023,(R Z3205 u128 128)⟩,⟨Z771,(R u85 Z1487 85),Z2353,Z3609⟩⟩,⟨⟨⟨Z176,Z3935,Z176,Z176⟩,Z954,Z1712,Z2666⟩,⟨⟨Z471,Z4037,Z471,Z471⟩,(R u85 Z1110 85),(R u101 Z1889 101),Z2886⟩,⟨⟨Z609,Z4131,Z609,Z609⟩,Z1330,Z2055,(R u64 Z3279 64)⟩,⟨Z788,Z1527,Z2391,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,Z814,Z1554,(R Z2537 u81 81)⟩,⟨⟨Z289,Z3963,Z289,Z289⟩,Z999,Z1765,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,(R u85 Z1171 85),(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨(R Z670 u69 69),Z1384,(R (R Z2222 u105 105) u111 111),Z3382⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3902,(R u1 Z92 1),(R u1 Z92 1)⟩,Z896,Z1591,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z346,Z3985,Z346,Z346⟩,Z1040,Z1811,Z2797⟩,⟨⟨Z546,Z4086,Z546,Z546⟩,Z1220,(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨Z742,Z1437,Z2329,Z3517⟩⟩,⟨⟨⟨Z148,Z3922,Z148,Z148⟩,Z927,Z1644,Z2651⟩,⟨⟨(R u65 Z434 65),Z4021,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1078 21),Z1862,(R u127 Z2849 127)⟩,⟨⟨Z570,(R Z4116 u106 106),Z570,Z570⟩,(R u121 Z1277 121),Z2034,(R Z3210 u128 128)⟩,⟨(R Z775 u111 111),Z1496,Z2365,Z3632⟩⟩,⟨⟨⟨Z180,Z3941,Z180,Z180⟩,Z968,Z1727,Z2677⟩,⟨⟨Z475,Z4041,Z475,Z475⟩,Z1129,(R u101 Z1894 101),Z2892⟩,⟨⟨Z615,Z4136,Z615,Z615⟩,Z1336,Z2060,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z792,Z1533,Z2439,Z3746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
