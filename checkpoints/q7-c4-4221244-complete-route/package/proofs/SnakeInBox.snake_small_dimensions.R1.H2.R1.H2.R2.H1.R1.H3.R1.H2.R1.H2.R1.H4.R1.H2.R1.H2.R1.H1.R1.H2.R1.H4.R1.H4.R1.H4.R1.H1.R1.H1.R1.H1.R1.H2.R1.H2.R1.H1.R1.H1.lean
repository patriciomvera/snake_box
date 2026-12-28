import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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

def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev n4 := ReplayFast.Store4.node
private abbrev l := ReplayFast.lf
set_option maxRecDepth 524288 in
private def sShared : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 303139) (l 0x5f82dc14e097) (l 1204243) (l 1204243)) (n4 (l 0xc105f02f01600a0) (l 3424565) (l 1204243) (l 1204243)) (n4 (l 15101206733) (l 13758931085) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 92919001325701) (l 88521357631641) (l 1204243) (l 1204243)) (n4 (l 0x7203580c8056) (l 0xf407603941880a4) (l 1204243) (l 1204243)) (n4 (l 1204243) (l 0xce057027811e086) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 12214255651) (l 14362001443) (l 1204243) (l 1204243)) (n4 (l 0x7e82f417609d) (l 0x23002000c8058028008) (l 1204243) (l 1204243)) (n4 (l 0x4d80ec03801b80c804c016) (l 3825655861) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 14832771277) (l 0x648264112087) (l 1204243) (l 1204243)) (n4 (l 0xd8050026412c094) (l 14027432081) (l 1204243) (l 1204243)) (l 0x7203800c8060) (l 1204243))) (n4 (n4 (n4 (l 2056379) (l 0x6082f416a0ad) (l 1204243) (l 1204243)) (n4 (l 16980549813) (l 0x6082fc17609f) (l 1204243) (l 1204243)) (n4 (l 98966247473176) (l 14966989007) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 1007733) (l 7315693637) (l 1204243) (l 1204243)) (n4 (l 22541666164741) (l 4362543129) (l 1204243) (l 1204243)) (n4 (l 3244363) (l 0x7e03800f8060) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 1122313) (l 3342667) (l 1204243) (l 1204243)) (n4 (l 0x6b827c12e093) (l 0x230038010006402c014) (l 1204243) (l 1204243)) (n4 (l 0x5b82bc14e087) (l 15906218125) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 10134560903) (l 14966972575) (l 1204243) (l 1204243)) (n4 (l 12953575599) (l 0x4480a403200d0058028013) (l 1204243) (l 1204243)) (l 35738356244511) (l 1204243))) (n4 (n4 (n4 (l 0x230038010006402c008) (l 68726792429645) (l 1204243) (l 1204243)) (n4 (l 0x5e82d415a09d) (l 0x6b03200ac048) (l 1204243) (l 1204243)) (n4 (l 0x1ac0b604f026012e086) (l 53330676293657) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 1007699) (l 7852433461) (l 1204243) (l 1204243)) (n4 (l 46732801187861) (l 4362543157) (l 1204243) (l 1204243)) (n4 (l 0x70828413e091) (l 0x5f010007d03d01d00b803c) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 3408183) (l 0x70828413e099) (l 1204243) (l 1204243)) (n4 (l 0x2c008003081700a0020) (l 0x2c008003081780b8020) (l 1204243) (l 1204243)) (n4 (l 0x1b80a004e826812808c) (l 14027399313) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x7202d80c8036) (l 0x7e837419a09d) (l 1204243) (l 1204243)) (n4 (l 0x6002d0080034) (l 88520954912905) (l 1204243) (l 1204243)) (l 1925155) (l 1204243))) (n4 (n4 (n4 (l 86871082516496) (l 0x6b826412e087) (l 1204243) (l 1204243)) (n4 (l 15772418144) (l 0xba04f0270136092) (l 1204243) (l 1204243)) (n4 (l 0x5c80f407603a01880a4032) (l 0x50010004101f00f0070030) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 3416479) (l 1925187) (l 1204243) (l 1204243)) (n4 (l 1597573) (l 11074084997) (l 1204243) (l 1204243)) (n4 (l 15906513101) (l 13087506460) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0xe106f03701b00d0) (l 3825655833) (l 1204243) (l 1204243)) (n4 (l 8658067553) (l 12819226791) (l 1204243) (l 1204243)) (n4 (l 1925295) (l 6107603027) (l 1204243) (l 1204243)) (l 1204243)) (n4 (l 0x2a807402e0154088014) (l 12148170899) (l 12214501430) (l 0x1bc0be050027c12c08e)))) (n4 (n4 (n4 (n4 (l 0x6e8274136095) (l 958547) (l 1204243) (l 1204243)) (n4 (l 0x7002d00c0034) (l 15772155968) (l 1204243) (l 1204243)) (n4 (l 0xda05d027813809b) (l 0xfd07a03b01b80bc) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 974903) (l 14967038111) (l 1204243) (l 1204243)) (n4 (l 0xfd07d03d01d80dc) (l 1597475) (l 1204243) (l 1204243)) (n4 (l 0x2a807402e01540a4044) (l 12953460909) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 98966650126366) (l 99517413531813) (l 1204243) (l 1204243)) (n4 (l 14967070879) (l 0x1ac0b604f026012e092) (l 1204243) (l 1204243)) (n4 (l 0x50010004101f00f0070020) (l 13087473688) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x6082f81780b0) (l 0x7e82f415a09d) (l 1204243) (l 1204243)) (n4 (l 55531042086981) (l 15302418532) (l 1204243) (l 1204243)) (l 10403111059) (l 1204243))) (n4 (n4 (n4 (l 14430134419) (l 12953575607) (l 1204243) (l 1204243)) (n4 (l 0x64831c18a089) (l 53331750363153) (l 1204243) (l 1204243)) (n4 (l 0x7202600c8018) (l 99516071190675) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 35736342700049) (l 3506485) (l 1204243) (l 1204243)) (n4 (l 1384489) (l 3187075) (l 1204243) (l 1204243)) (n4 (l 15906250925) (l 1007723) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 3449251) (l 8389615675) (l 1204243) (l 1204243)) (n4 (l 0x6082fc16e0af) (l 15101206673) (l 1204243) (l 1204243)) (n4 (l 0xf407603941c40a4) (l 2056315) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 40133852274697) (l 68725987057693) (l 1204243) (l 1204243)) (n4 (l 12953460905) (l 3383707) (l 1204243) (l 1204243)) (l 14832738501) (l 1204243))) (n4 (n4 (n4 (l 0xe106f03701b00a0) (l 10603749406) (l 1204243) (l 1204243)) (n4 (l 0xcc056027011a084) (l 12819325111) (l 1204243) (l 1204243)) (n4 (l 0x7283341920c5) (l 12013756563) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 3293443) (l 98966515908636) (l 1204243) (l 1204243)) (n4 (l 53330676293663) (l 11074183301) (l 1204243) (l 1204243)) (n4 (l 3482023) (l 0xd80648318188088) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 4630585349) (l 1941613) (l 1204243) (l 1204243)) (n4 (l 87421443301511) (l 3522881) (l 1204243) (l 1204243)) (n4 (l 22541666164743) (l 0x1bc0a004f826812c08e) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 4362543159) (l 0x6b833c1920c7) (l 1204243) (l 1204243)) (n4 (l 3522847) (l 6778560549) (l 1204243) (l 1204243)) (l 0x6082f417609d) (l 1204243))) (n4 (n4 (n4 (l 99517145063557) (l 1220629) (l 1204243) (l 1204243)) (n4 (l 3326211) (l 0x50010004101f00e0060020) (l 1204243) (l 1204243)) (n4 (l 0xd8068032418c088) (l 0x7002a00c0028) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 15101321423) (l 16980484325) (l 1204243) (l 1204243)) (n4 (l 95118293082253) (l 1597587) (l 1204243) (l 1204243)) (n4 (l 12819325083) (l 3539285) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x1780a004e826812808c) (l 0xe106f03701a00a0) (l 1204243) (l 1204243)) (n4 (l 0x2ac07602b814808c016) (l 3375385) (l 1204243) (l 1204243)) (n4 (l 0x7e82f416a0ad) (l 876643) (l 1204243) (l 1204243)) (l 1204243)) (n4 (l 0x6402a0090028) (l 0x1b80bc050027412808c) (l 0xb605702a014e086) (l 0x60828413e09d)))) (n4 (n4 (n4 (n4 (l 12819341499) (l 0x1a00b0050024411c088) (l 1204243) (l 1204243)) (n4 (l 0x17c0a004f826812c08e) (l 0x2900500248118088008) (l 1204243) (l 1204243)) (n4 (l 0x5100c804c0240114084004) (l 0x7282d41520a5) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 10469269532) (l 3490067) (l 1204243) (l 1204243)) (n4 (l 96768366002340) (l 0x6402d0090034) (l 1204243) (l 1204243)) (n4 (l 8389566517) (l 14966972559) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x4d80ec03e01c00dc064026) (l 99516339658901) (l 1204243) (l 1204243)) (n4 (l 55531042021381) (l 827465) (l 1204243) (l 1204243)) (n4 (l 92919873962120) (l 40136939708425) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x5b026006c018) (l 1007667) (l 1204243) (l 1204243)) (n4 (l 0x1ac09e04c025c124086) (l 51132995510293) (l 1204243) (l 1204243)) (l 95119098552453) (l 1204243))) (n4 (n4 (n4 (l 0x7282d415a0a5) (l 3326217) (l 1204243) (l 1204243)) (n4 (l 3318163) (l 0xe40660314184084) (l 1204243) (l 1204243)) (n4 (l 84122774184073) (l 1630279) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 5839167571) (l 0x6b82dc132097) (l 1204243) (l 1204243)) (n4 (l 15771828248) (l 12953575611) (l 1204243) (l 1204243)) (n4 (l 14967087323) (l 0xd804c8258128088) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 35737953558581) (l 0x7282d414a085) (l 1204243) (l 1204243)) (n4 (l 0x1b00d00648318188088) (l 0x70834419a0c9) (l 1204243) (l 1204243)) (n4 (l 0x67827c11e087) (l 12684992653) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x70837c19e09f) (l 0x5b82a414e087) (l 1204243) (l 1204243)) (n4 (l 827433) (l 70926889394241) (l 1204243) (l 1204243)) (l 0x640300090040) (l 1204243))) (n4 (n4 (n4 (l 0x6002a0080028) (l 565315) (l 1204243) (l 1204243)) (n4 (l 0x7e83b41ca0ad) (l 0x7e02d80f8036) (l 1204243) (l 1204243)) (n4 (l 3825639465) (l 958565) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 70922862583869) (l 68723839311901) (l 1204243) (l 1204243)) (n4 (l 16913031292) (l 3473749) (l 1204243) (l 1204243)) (n4 (l 1237015) (l 86871619387416) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 417827) (l 3219847) (l 1204243) (l 1204243)) (n4 (l 0x6082c415a0a9) (l 0x61024810c084) (l 1204243) (l 1204243)) (n4 (l 2072827) (l 99516071190661) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 1794253) (l 1532077) (l 1204243) (l 1204243)) (n4 (l 0x5b826412e087) (l 84122371432583) (l 1204243) (l 1204243)) (l 0xa004c8258128088) (l 1204243))) (n4 (n4 (n4 (l 0x2ac05e02b814808c016) (l 0x648244112085) (l 1204243) (l 1204243)) (n4 (l 0x67827c12208f) (l 0x1c20de06e03601a00a0) (l 1204243) (l 1204243)) (n4 (l 46731190509573) (l 11879686309) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 88521357598865) (l 0xf405e02d4164094) (l 1204243) (l 1204243)) (n4 (l 3408153) (l 47832447049751) (l 1204243) (l 1204243)) (n4 (l 0x6082fc15e09f) (l 3539297) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 86321394720901) (l 12819243183) (l 1204243) (l 1204243)) (n4 (l 15906480269) (l 4362543145) (l 1204243) (l 1204243)) (n4 (l 3408193) (l 33538930286613) (l 1204243) (l 1204243)) (l 1204243)) (n4 (l 13221666949) (l 0xda05d0270136092) (l 68725718556701) (l 3309867)))) (n4 (n4 (n4 (n4 (l 0x6b827c132097) (l 16846119067) (l 1204243) (l 1204243)) (n4 (l 11074117765) (l 0x5b02a006c028) (l 1204243) (l 1204243)) (n4 (l 0x708304142099) (l 85772107743256) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 98967321215016) (l 1581121) (l 1204243) (l 1204243)) (n4 (l 15906611405) (l 46732801155093) (l 1204243) (l 1204243)) (n4 (l 35738356211743) (l 15033172035) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 3490145) (l 12684992677) (l 1204243) (l 1204243)) (n4 (l 0xfd07d03b01b80bc) (l 0x4e008003901b00d0050018) (l 1204243) (l 1204243)) (n4 (l 0x7083641ae099) (l 7986667575) (l 1204243) (l 1204243)) (l 1204243)) (n4 (l 0x6d827c13a09b) (l 96218610196615) (l 13087522846) (l 13422461000))) (n4 (n4 (n4 (l 13087801408) (l 3490133) (l 1204243) (l 1204243)) (n4 (l 12819292335) (l 0x66827412208d) (l 1204243) (l 1204243)) (n4 (l 15772336214) (l 11879686289) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 3825655849) (l 8389566549) (l 1204243) (l 1204243)) (n4 (l 99517413499013) (l 12080144436) (l 1204243) (l 1204243)) (n4 (l 68725987057749) (l 2617319431) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 99516339626131) (l 15906676941) (l 1204243) (l 1204243)) (n4 (l 11879686313) (l 14967038159) (l 1204243) (l 1204243)) (n4 (l 2056437) (l 0x7502e815c0ac) (l 1204243) (l 1204243)) (l 1204243)) (n4 (l 16912449620) (l 1532079) (l 0xb405602a014a084) (l 1679555))) (n4 (n4 (n4 (l 1925347) (l 0x4d00e803c01c00d4064014) (l 1204243) (l 1204243)) (n4 (l 0x7003200c0048) (l 0x7e82f416a09d) (l 1204243) (l 1204243)) (n4 (l 1204359) (l 1859779) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x7203000c8040) (l 0x23003800c8058028008) (l 1204243) (l 1204243)) (n4 (l 0x7e83841ba0cd) (l 0x600260080018) (l 1204243) (l 1204243)) (n4 (l 11745419407) (l 10000343173) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 15906676909) (l 3424597) (l 1204243) (l 1204243)) (n4 (l 35737953542169) (l 0x70837c1b20a1) (l 1204243) (l 1204243)) (n4 (l 0x1c00c00508278138090) (l 13087703092) (l 1204243) (l 1204243)) (l 1204243)) (n4 (l 958515) (l 46730922074117) (l 53332555767837) (l 958517))) (n4 (n4 (n4 (l 1433773) (l 688163) (l 1204243) (l 1204243)) (n4 (l 7315497029) (l 3825541145) (l 1204243) (l 1204243)) (n4 (l 0x4780bc03e010007c03400e) (l 16980484269) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x4d00e803801a80c8048014) (l 12885426211) (l 1204243) (l 1204243)) (n4 (l 0xfc07003741b409c) (l 11208302727) (l 1204243) (l 1204243)) (n4 (l 2072701) (l 16980549861) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x2300380100064028008) (l 15101206735) (l 1204243) (l 1204243)) (n4 (l 0x6082f41760b5) (l 1859763) (l 1204243) (l 1204243)) (n4 (l 92369580261406) (l 8657838145) (l 1204243) (l 1204243)) (l 1204243)) (n4 (l 16912449571) (l 0x7002780c001e) (l 0x6082c415e0a9) (l 3514795))))) (l 1204243) (n4 (n4 (n4 (n4 (n4 (l 10469531676) (l 0x5b82bc1520a7) (l 1204243) (l 1204243)) (n4 (l 0xf407603941c40c4) (l 0x5b826412e093) (l 1204243) (l 1204243)) (n4 (l 1728707) (l 0x6082f41620a1) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x6002d8080036) (l 1810525) (l 1204243) (l 1204243)) (n4 (l 0x5d827c13a09b) (l 0x7003641ac098) (l 1204243) (l 1204243)) (n4 (l 1925307) (l 0xf405e02d41640a4) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 15033172003) (l 0xe006e836819809c) (l 1204243) (l 1204243)) (n4 (l 25840603766799) (l 0x5580ec05e02b814808c016) (l 1204243) (l 1204243)) (n4 (l 0x5b827c132097) (l 3473689) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 9664225296) (l 0x1bc0be050027c134096) (l 1204243) (l 1204243)) (n4 (l 0x648264112085) (l 3293515) (l 1204243) (l 1204243)) (l 14362894422) (l 1204243))) (n4 (n4 (n4 (l 0xcc0640314184084) (l 0x1a40b204d0258128093) (l 1204243) (l 1204243)) (n4 (l 13356032135) (l 1925204) (l 1204243) (l 1204243)) (n4 (l 4228341787) (l 0x5b027806c01e) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x70830414209f) (l 3391829) (l 1204243) (l 1204243)) (n4 (l 0x4d007803801a80c8048014) (l 99516339626117) (l 1204243) (l 1204243)) (n4 (l 6376087635) (l 0x7002d80c0036) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x60828413e091) (l 0x2a807402a8148088014) (l 1204243) (l 1204243)) (n4 (l 0x2f407c03d81a80b403a) (l 0x2ac07602f015c0a4046) (l 1204243) (l 1204243)) (n4 (l 18144022470681) (l 0xbc05a82c8148094) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 9463472261) (l 0xfd07d03d01b80bc) (l 1204243) (l 1204243)) (n4 (l 1007735) (l 1253401) (l 1204243) (l 1204243)) (l 92369177608216) (l 1204243))) (n4 (n4 (n4 (l 3825639449) (l 10603487262) (l 1204243) (l 1204243)) (n4 (l 12953575583) (l 0x2ac07602f015c08c016) (l 1204243) (l 1204243)) (n4 (l 0x6b03000ac040) (l 87420906365063) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x6082f81600a0) (l 0x6082fc1760b7) (l 1204243) (l 1204243)) (n4 (l 0x1b00a004c8258128088) (l 10200834072) (l 1204243) (l 1204243)) (n4 (l 1613893) (l 70376663973944) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0xf405e02d4148094) (l 11879702695) (l 1204243) (l 1204243)) (n4 (l 0x7e03000f8040) (l 0x1f80c005e82e815809c) (l 1204243) (l 1204243)) (n4 (l 0x6b832418e087) (l 11208417415) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 35736342749213) (l 10201096216) (l 1204243) (l 1204243)) (n4 (l 974899) (l 0x70837c1b60d7) (l 1204243) (l 1204243)) (l 0x708304142091) (l 1204243))) (n4 (n4 (n4 (l 15772074038) (l 13221798021) (l 1204243) (l 1204243)) (n4 (l 86321931657349) (l 0x70828413a091) (l 1204243) (l 1204243)) (n4 (l 0x6082fc1620a1) (l 0x6082f416a09d) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 974935) (l 3227973) (l 1204243) (l 1204243)) (n4 (l 92919001325703) (l 13422362691) (l 1204243) (l 1204243)) (n4 (l 0x2c008003081780b8050) (l 0x7e830417a09d) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 3359031) (l 0xd80680324188088) (l 1204243) (l 1204243)) (n4 (l 87421711769747) (l 0xfc070037419809c) (l 1204243) (l 1204243)) (n4 (l 13087604776) (l 12819325087) (l 1204243) (l 1204243)) (l 1204243)) (n4 (l 0xda04f0270136092) (l 0x6082c415a091) (l 53330676293661) (l 1204243)))) (n4 (n4 (n4 (n4 (l 0x70828413a099) (l 974931) (l 1204243) (l 1204243)) (n4 (l 13221601413) (l 13355901063) (l 1204243) (l 1204243)) (n4 (l 0x7003000c0040) (l 581699) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x1b80bc04e826812808c) (l 3408215) (l 1204243) (l 1204243)) (n4 (l 3162371) (l 18143888220177) (l 1204243) (l 1204243)) (n4 (l 0xf405a82c8148094) (l 3195139) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 14027448519) (l 0x60027808001e) (l 1204243) (l 1204243)) (n4 (l 3375457) (l 92369446043676) (l 1204243) (l 1204243)) (n4 (l 15101206729) (l 0x204042011004800c004) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0xf806402e007) (l 3391797) (l 1204243) (l 1204243)) (n4 (l 0x60828413a099) (l 92919001391241) (l 1204243) (l 1204243)) (l 3522845) (l 1204243))) (n4 (n4 (n4 (l 3375445) (l 12282405043) (l 1204243) (l 1204243)) (n4 (l 68723839311931) (l 18144022437905) (l 1204243) (l 1204243)) (n4 (l 0x70837c1ae0cf) (l 0xe405602a014a084) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x5e82ec16a09d) (l 0x4d00e803c01a80c8048014) (l 1204243) (l 1204243)) (n4 (l 1826911) (l 53332690001951) (l 1204243) (l 1204243)) (n4 (l 0xd8050026412c088) (l 0x1f80c005e82e81680ac) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 47832447000599) (l 0x5f010007d03d01d00d803c) (l 1204243) (l 1204243)) (n4 (l 0x6b826412e093) (l 15101321435) (l 1204243) (l 1204243)) (n4 (l 1482805) (l 0x25406a01d00b8058022) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 3342715) (l 13422362659) (l 1204243) (l 1204243)) (n4 (l 1941739) (l 46730922074131) (l 1204243) (l 1204243)) (l 0x4d807c03801b80c804c016) (l 1204243))) (n4 (n4 (n4 (l 1024117) (l 6375989319) (l 1204243) (l 1204243)) (n4 (l 0x70837c1ae09f) (l 47830836371475) (l 1204243) (l 1204243)) (n4 (l 0x2a807402e01540a4014) (l 0x66832418a085) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 12550840499) (l 3350935) (l 1204243) (l 1204243)) (n4 (l 0x6482a4132089) (l 3457353) (l 1204243) (l 1204243)) (n4 (l 15101321375) (l 15101321431) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 1269787) (l 53328528777241) (l 1204243) (l 1204243)) (n4 (l 0x5e828413a09b) (l 0x7e830417a0ad) (l 1204243) (l 1204243)) (n4 (l 3408225) (l 1302559) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 16980598971) (l 0x7e83841ba09d) (l 1204243) (l 1204243)) (n4 (l 1630403) (l 15772221512) (l 1204243) (l 1204243)) (l 10403094675) (l 1204243))) (n4 (n4 (n4 (l 0x7282b41520a5) (l 35736342732825) (l 1204243) (l 1204243)) (n4 (l 1543626759) (l 12282388627) (l 1204243) (l 1204243)) (n4 (l 0xea06d03381980c2) (l 11611185293) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 11274616867) (l 2056371) (l 1204243) (l 1204243)) (n4 (l 3506557) (l 15033983072) (l 1204243) (l 1204243)) (n4 (l 3359063) (l 680003) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 96217938911367) (l 11274977320) (l 1204243) (l 1204243)) (n4 (l 14362001475) (l 0x4d00e803c01c00d4064024) (l 1204243) (l 1204243)) (n4 (l 11208351879) (l 0x1f80ed07503901980ac) (l 1204243) (l 1204243)) (l 1204243)) (n4 (l 8389566565) (l 3691405331) (l 3691421747) (l 1204243)))) (n4 (n4 (n4 (n4 (l 0x5f010007d03d01b00b803c) (l 3490073) (l 1204243) (l 1204243)) (n4 (l 1417261) (l 0xd8068032418c0c4) (l 1204243) (l 1204243)) (n4 (l 0x7083741b609d) (l 3547567) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 70926889607229) (l 12819226767) (l 1204243) (l 1204243)) (n4 (l 0x6b02a00ac028) (l 0x5f010007d03a01b00b803c) (l 1204243) (l 1204243)) (n4 (l 3244331) (l 84122371432581) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 14832853147) (l 3326235) (l 1204243) (l 1204243)) (n4 (l 3522871) (l 0x6b02d80ac036) (l 1204243) (l 1204243)) (n4 (l 4899528773) (l 11274838056) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 10134659219) (l 0x1d80bc05802b414808c) (l 1204243) (l 1204243)) (n4 (l 13087719478) (l 3522869) (l 1204243) (l 1204243)) (l 53328528793625) (l 1204243))) (n4 (n4 (n4 (l 2007219) (l 0x7e830417a0b5) (l 1204243) (l 1204243)) (n4 (l 0x7e02d00f8034) (l 0xcc056024011a084) (l 1204243) (l 1204243)) (n4 (l 16443547829) (l 0x7e02a00f8028) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x23405a01d007803801b) (l 0x1a00a00488238118088) (l 1204243) (l 1204243)) (n4 (l 0xf806402e013) (l 1597524) (l 1204243) (l 1204243)) (n4 (l 15301640259) (l 0x2ac07602f015c0a4016) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 4630683653) (l 14966972615) (l 1204243) (l 1204243)) (n4 (l 0xd00648318188088) (l 0x50010004101e00e0060020) (l 1204243) (l 1204243)) (n4 (l 15772450916) (l 0x7083641ae0c9) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 53328528793617) (l 0x5e82d414a095) (l 1204243) (l 1204243)) (n4 (l 12885450816) (l 15301640276) (l 1204243) (l 1204243)) (l 0x708364192099) (l 1204243))) (n4 (n4 (n4 (l 0x45806c01e00c005c024006) (l 0x5b02d006c034) (l 1204243) (l 1204243)) (n4 (l 3441021) (l 0xe106e03601a00a0) (l 1204243) (l 1204243)) (n4 (l 0x1f80bd05d02d015809c) (l 92368640737296) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x2a805c02a8148088014) (l 15839396016) (l 1204243) (l 1204243)) (n4 (l 958549) (l 0xc105f02f01600a0) (l 1204243) (l 1204243)) (n4 (l 0xf407283881880a4) (l 3391859) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x1b80bc0500274134094) (l 679987) (l 1204243) (l 1204243)) (n4 (l 1614019) (l 10469670940) (l 1204243) (l 1204243)) (n4 (l 0x7202a00c8028) (l 3227907) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 30238247673875) (l 1318945) (l 1204243) (l 1204243)) (n4 (l 6376104027) (l 12080021539) (l 1204243) (l 1204243)) (l 43432789811215) (l 1204243))) (n4 (n4 (n4 (l 12685107355) (l 0x600240080010) (l 1204243) (l 1204243)) (n4 (l 3178821) (l 53328528777233) (l 1204243) (l 1204243)) (n4 (l 0xce057024011e086) (l 0x72832418a085) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 12953460911) (l 86321931657363) (l 1204243) (l 1204243)) (n4 (l 0x420090028008002400c004) (l 47830836387863) (l 1204243) (l 1204243)) (n4 (l 15301640227) (l 1712209) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 70926889607261) (l 0x70834419e0c9) (l 1204243) (l 1204243)) (n4 (l 1548349) (l 31339772813337) (l 1204243) (l 1204243)) (n4 (l 3375413) (l 0x608284132091) (l 1204243) (l 1204243)) (l 1204243)) (n4 (l 1564735) (l 0xd80500264128088) (l 0xda05d0278136092) (l 1204243)))) (n4 (n4 (n4 (n4 (l 6241755205) (l 1351717) (l 1204243) (l 1204243)) (n4 (l 35738221977629) (l 96768366002312) (l 1204243) (l 1204243)) (n4 (l 1597575) (l 4764803079) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0xe106f03601a00a0) (l 0x60027008001c) (l 1204243) (l 1204243)) (n4 (l 0xfc06e836819809c) (l 0x7e83841ba0db) (l 1204243) (l 1204243)) (n4 (l 46731190542357) (l 53328528793629) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x1800bd05d02d015809c) (l 0x5500e805c02a8148088014) (l 1204243) (l 1204243)) (n4 (l 12214362166) (l 0x6082f01600a0) (l 1204243) (l 1204243)) (n4 (l 12819226783) (l 15771959336) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 22541666230281) (l 0x5f010007d03d01d00d805c) (l 1204243) (l 1204243)) (n4 (l 16980599003) (l 0x60828413e099) (l 1204243) (l 1204243)) (l 0x70837419a09d) (l 1204243))) (n4 (n4 (n4 (l 0x7e02700f801c) (l 0x29406a02d0138098042) (l 1204243) (l 1204243)) (n4 (l 0x4780bc03e010007c034016) (l 13893165199) (l 1204243) (l 1204243)) (n4 (l 11879702697) (l 47832446984199) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x6082f81780a0) (l 68723839311925) (l 1204243) (l 1204243)) (n4 (l 319523) (l 0x648264122089) (l 1204243) (l 1204243)) (n4 (l 1597507) (l 0x6082f415a09d) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 0x4d80ec03e01c00dc064016) (l 0x1a00b00500244118088) (l 1204243) (l 1204243)) (n4 (l 0xec07283881880a4) (l 0xfd07d03d01d80bc) (l 1204243) (l 1204243)) (n4 (l 13423370312) (l 0x7e02600f8018) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 3522841) (l 0x6082c415e091) (l 1204243) (l 1204243)) (n4 (l 8658067521) (l 16980484301) (l 1204243) (l 1204243)) (l 0x7e82f41760b5) (l 1204243))) (n4 (n4 (n4 (l 0x5b027006c01c) (l 29139004497941) (l 1204243) (l 1204243)) (n4 (l 0x6402d8090036) (l 16845889723) (l 1204243) (l 1204243)) (n4 (l 0x4d80ec03e01c00dc04c016) (l 96768365985928) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 3252619) (l 68723570810909) (l 1204243) (l 1204243)) (n4 (l 35736342749209) (l 14027448521) (l 1204243) (l 1204243)) (n4 (l 87421443301523) (l 3211577) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 30238650343447) (l 12080283700) (l 1204243) (l 1204243)) (n4 (l 598057) (l 0x4700b803c0100074034014) (l 1204243) (l 1204243)) (n4 (l 2007267) (l 0x1f40be05e02ec16409a) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 14027432133) (l 0x70830414209d) (l 1204243) (l 1204243)) (n4 (l 12550856883) (l 2056419) (l 1204243) (l 1204243)) (l 0x7e830417a0bb) (l 1204243))) (n4 (n4 (n4 (l 47830836371463) (l 3539287) (l 1204243) (l 1204243)) (n4 (l 0x70828413e09d) (l 0x7003580c0056) (l 1204243) (l 1204243)) (n4 (l 15906349229) (l 3490135) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 811043) (l 0x66827411a085) (l 1204243) (l 1204243)) (n4 (l 12953460881) (l 70925010329693) (l 1204243) (l 1204243)) (n4 (l 2056427) (l 1106053) (l 1204243) (l 1204243)) (l 1204243)) (n4 (n4 (l 14967070875) (l 3359091) (l 1204243) (l 1204243)) (n4 (l 16912449603) (l 688195) (l 1204243) (l 1204243)) (n4 (l 0x4d00e803c01c00d4048014) (l 15906480325) (l 1204243) (l 1204243)) (l 1204243)) (n4 (l 13221568645) (l 0x6c835c192099) (l 3391869) (l 1204243))))) (l 1204243))
set_option maxRecDepth 524288 in
private def pShared : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe023c9cc15079117ee05885fa8f1701e41dc84548f07230416085ea8ef72d342ee8d388ee724e422482048ed7013405885ea8ec7029409580c48eb7110422c8b088ea7142c0c4474b982a2d22299c53309191bae21a893109190bce11c82f28dc71b8c11086ea8d6730a402986b28e8703d42854703872a13e420c84ad06f60fd40858a0d0e061aca39dc3b1038110ae2158d0c8e670dc4124472b886a2b840fe87238e26135238dc4e114a91c4e2ae8b7909191c2e2ae8b7919091c0e286809d14aa0cc425885a905391bee244847313391bce632891106f60684261c8f10d16130a375c0b914a11b8e36182a9017210645288835017a1b6c58e8d5112e2178c69c8a5d0d56182a36dcb1d11e2051406682c28da7208458e8c7102891b2e2da80b90d650b0e4b882c28d8702e403246bb817220a415486a316c210642f48af9095a16d4359c35d04b91aae4748b3c8d472d844008d450bd11a6e02682d503711a4e20c80bc8d17336457080228d0702e441481908cf70a146ae4673918a34e2335c0bd163a23141948c891a71198e05e8b1d07ca04aa32dc8210a1604ac329c9450189172e24688f10022172a325c4ad19b20e02321c385078518ee4bc842d013918ce05e8b1d191204aa315c2d916622952311c623191203d469c86030895188e0628b1d0652180a30dc0f50189184e6a883f515c21232305c9d1019a30b464244fb89f633022c1c5831601180e2e48cbd1a7117ee0198143089917ce58e8c71004517ae2f8844c8bc712a459e88ed0bb731c464244e38be2138a2e9c10d14e1172e48c8b448a17208428545c3859a0fd22ddc4d908e916ce03a8cac8b57124446e8c9d0805168e24188ac89c7124446e82c109c5166e164857887e717a441683f28b272bd4612458b88ba0f142d6453b8002054429d45838a9611322bdc44d0a962c82229c4fd08a515ce2ec8b408ad702c468c812d0196036c1b4456395520a34686455b82f2154e492854b83860bc2235ca9908d5150e2648acc8a77230454c80f88a672464478452b81c222942fe84890a470304660451b94122274289c241015a34e2285c3791a71140e45c83a5101a267427dc473089913ce24a8d2c89d722e427144ab953222e42558359117a2644271c48310b1136e01884b289a730545ca44cb95322dd42f680f889870f845a844bb982a0c52255ca9906b212aa259c82d190912ae45e849289470a144c2449b89c235b2249c8b90906330442c825512aa04a44ac844c890722e4241448b81ba35546864483940222a409487f904aa20e423dccc101821132239c1eb04a911ae24e88c888c730540de445b876624b2229c0211a7103ce68c80f28807100c5a041db83b62d02225c8c5017902ce0598340888723042ec82c1089910ee1ee8d3888671fe463e442b919a09a2211c301131234e220dc1310bda0442209c0dd0941102e1a08403816633021fdc0e10bfa33021f9c8f107d716f42b48d3887c703746aa43db859233421e9c95510b10f2e18a8b05182a21f21e1c26507e90eee1d18b6c8767052c2fe43ab957a0b121d1c1a304a90e6e1c68ce516390e4e1d48a1c871720b411082ea870716645a8437b871a24441fa42a3814a13341514373875203121b5c351121231721b1c09d14aa24d425885a908d90d6e4e682aa86a70454024434b9282133404e43438fe234b219dc0e506550cce2548d3886570b546624323801a0e34206431b98220c4e1d48c5c861729f420c844484e70f341394303841210641e042fb8ff220e2179ca491a710bae52c88f085c71f645608cc485b720e43fc88a885a727045de8072859703844c642c398e234e215dccc903ba11a2159c7d905350aae52c822113490a8e12287e0853702246808cc4837717b40448d010376074a149cb9d048a0312145c0d510120782141c835134909ee6288cc484e715145a8426b87520622131c04b0189096e696883d0fe208c45c24253906a01ca125c8e900e5090e2be81d90549074e2f681d28477143452a423391023522115c3a91639088e1a88d3884372204108421385aa2472105c50d08d1064e07281928407242460885351a7107ee2a88b3c83e716c42da840c83d704a44ac41e38ff204620edc17b1649074e68080f882f705ec27641cb8a9a070e07088a4837704440d9c0930ae9056e256815b08322504486415b82b610320d5c1ab0a3216d452041ab84b20ff453e41a3825228020cdcba912fa11820c9c0b105aa062e5928183828624920bdcba9061905ce41a816b844204ea0b1c50d02c1056e256815388322e741fc414b81c215c20a1c4ed175200b209dc551134904ce5ce84ac825728842788d38824706e44748bb4823702c468c811395e20da2085cc291aa22d42081c0b1089903ee2a8828881e72bc4075c5ed0279038e1e289551969036e0458b6881a715041f480750be9032e0968b2081870cf42ae8a8081772d044ce80b38a9a02ae07085fc81472a642f68b21027a026e5b4809397520592045cba909d9020e63288f080f717b44608a9910b101ce6048539063101ae21a8a3080c7300451a405b948a2034038405393020e145a8404b95620e8469c4043933a0304244403b923231b40b44033816232d2015caa500d2008e69280350289006e5b881c91431004e0e2800b89321422001cca90649) (ReplayFast.packedGroup 6 0x6c0288d1d0a1603d41494ccb9976330c439834910c22dea661c4dd065a2dea65dcd5116852fce1fa8bb3192a2fca659c8731aa2192c6588d75070a2fca655c381173a15e2651cbd113022fce5f98c54968710d4375893116f2008c29483751685326e578895a99270a54556895a98a7327453a857918a63152645c7bb1907012c05e4c639a3a318a63dc8e903f531ce68e836118d730d4631c221106a2b8c0fd88e91655316e3258d510ab232546584c5398a6312c6a88c2910e5314e5e880f1069212b2625c0f107020fd426e8349188732544394c3b80520a523f5c09900760144488801b105a1bac4b54343803635e41c58c33097230d2475c099007601444888cb111d620b400d4b3b90e630b45a08481104a0854678854d029a1e4c0e180ab167611e411e8a1304da0c142ea834304b61fac1888a9a98671344458850518460a542bc80b101ca2ab40bd403b92220e341bd8c6507020684345802310e60f842c48083007610d46164c2b95820142611c9d512d614142bc8c9d036a2c3462a8265183732541fa4c13895a192c5dd46739aea34743394b7b96f60a523cdc29501622ab4226857910d21e6a605c2950162039459285150911300e25c8b410a9a070c460878311ba03042014bfb871a2e7458685790f0603042d54bf3945207a20bdcb4102f632d25f5caf919612f8e49c88d4977729b45dd4bdb9a0228625e9c1e917972c442aa4bc391d20a225ddcaf910e501ae4c28c910b752e6e5c985b51a3a0e041fa838512d6286400d8d0100a2026405e874301891b6e11086da972716d468e8b93186a2e6c04c8bb3174625ac00d805100d617ce02588210be501ae2da809917662e8c4b58a19011213440268d1d10d225b44888c2908622c3443985f110c2283414a85fb055a012c04e882116622c742548c710e163324585806b0a512e8e5d18bb3870a35441fa4b9b9a022b0450c882900a1190e321896b070212b447a8b9a972716d468e8bab00a22e4c67c85e30132340450c8329118a1dec69c8b1d04a231c459e8bdd0a51178e67c8d1d106a2c744b885e31a7223a452e8b3c97572b0400d8099105a0884309896b17470e042568c29173726044394b939a3a266c04c8d01105228625c5c1b112ea02725c1c5e50ae52dee556857896e72d940e882f896d716242fa4b6385aa17ea5a9cb530a992d6e2b88b53998a0e944068ab2969712e44d48b549687252454a4b3b8156070c0f688410712010a599ca1b16f92cae3058af29327264c4784b239682072c2264b1b88d207f450a4b1383960a2a585c2bb0f963322581cc4d12c92a0e4e4854515052bee25c8a5095e72b6c0c44aeb91da1232571ca7b00952b6e64480f51a712b4e25c8b4095972224424445b88b61422561c8e314a5122e50589cb1486122a55dcd3907d631e459e4ab3838602ac24488a113392aae0e68b3c95470bf40928200953735842444a938872234c46d88e311452a2e1d882809507234c42d4a7b844215a45114a7382ba1402535cd7906c20d124f5ca0913d5298e46d88d311c621ea52dc22d0b421422529c8651085292e41a8c650079290e15083d902f128ee3f489fa942708b45094a33905a23c2515c04b144731e40fd4a1b99da21442444a1392523302505c549031a0102501c885027527ee122820093e705c4438893c93d7236c47188d31125278e0ae804093b730041f2824893a7057459082f116d2070c049844d12aa203409e49cb975a0ad459049c39052091461249bb83aa0fb409e49b382720d941f08029064220924d5c299120919ee066867a89d70f944de8d388c17033430588f0933720d4110899a8927124c4c884ea9347152c14547c380461f0c1f4499b8db62c7405e85e312e234e4305c60b019a264e5648c848ce719cc3bd89bd13170ca40624673963a02f44de83e50ce5260e1d080c492f70f4450288c292e70ef4662496b87a22814439496381d225e40b0495b81ca00ca4a9cbb516221e624a5c221105a01a42464943940a0f4447d885b199124ee0e48ac110a924ce16a8c51176924ae60883e10919248e59680e911c5246e60884350e26008c2468529019a05645a2491399f223a4039828911aa073419c811c921712ec09e490389322bc409e48fb87a2281442148f398ea2592475c48d0a662b8461645e38442178a471c41d08d9236e170846c91a72ba423648cb99c22d42461cd5916a122ee5768b50916734245a848ab872a2d42451c58516a1226e1688b50912700e45a8488b956a2d42441c53d16a121ee5c48b5090e715945a8486b8f722d42431cc5916a1216e1e68b5090a712f45a8484b95122d42421c35516a120ee2028b5090672334418482b919a24523f5c2310fd51fce4a887f2904730542c647fb8ff21fea40dc7f91029202e070880a902706b4001480b99aa1182401c92110791fee4488ba08fe7323468647eb819234321f9c22107e516ae4d485aa81472dd4051436386aa0d8a2f1c5690bc517ae45c85ea83771f640dd44cb9182132a03dcb7500f51f8e42884108107244404147db875a35b23e9c355004901ae1aa806a8f970d545184063841a018a3e1c21918da30b236dc835017a23c436d88ed075a2cf23ddc82119122c72209c411107a104c47247b394a2234402e47ab88a229e421047a388a202e442a479b8a0a)) (q (ReplayFast.packedGroup 6 0x36ac779506392c2394a741c36d1b4621f444684d30386202c741837d19f2418c1ba8c7aa0c701ec5be4e838fb205d459950739a52202c0cd81410aea41cc1ba8cbd1d0541ce18e8ab90bda27144b0808920e610241229062a0e728ec4ee8849040205740fa813ca0d733e42a88b4d1679418e1b08c99014a02f26e9c435091a03341f083f10bea2b6c7fd8a3aa09712d44b0808910a20ec468a8b7d1c56326482589d5014a2774424800502ba12742f88dd2a0a7088441a905318f620d411084b520c63124478506390a601a4811c3b11a29414e41a80229c37340455c8e1b20a60df4110883520b723c401183e100d2214a829ce1b20a612d45be905b004601a442985891dd60b3481185d107fa16d45ce836d1932212425c8f7aa0b7414c25a807518ca3fec2048589173a17441668eeaa0a73c4c21a892b1ff5412e4708dcb00ea3194410850b081217e43b14e1b8b9a386a821c3611d4540ce0249033055a21a40c9503b92d23e2e2008f8aa06710648194f539e5640cc2e6885304ca192c00c81e49e5714641fe8c9915ca38ac588837d096a33e42a88f2aa027378c2ec901306f940ce1c083f50b12214c8198f5315c940ce4299003070a0fd2811c2cd204540ae1668cb0a04732c41fa85892005406e1d48292a0270014805c3a90735400e1c68b9d03c93c2e55c8d511ff6008c49880691e153fee03a8c6507e118ce434800910b207941ba86329c97079459c89c111b53ece6768c0d1f660da27f9cadb0ef627ea7f5cc9914362b442a18feb15ca3fcc1b683fd1c960e345ce82f9081208842ee88f09fe717345be88851ef621245ce83650db60be27f5ce5b145206146ba85d1171a3d2a7f1c43512553f6e16088589fa710641c04fcb86da3f0e7bd88489f77106416a8ced181a16d428c8a1b15ca0db4016808b06d23d4c7d9c4d10ba1372e6e580229f3710647cd4fab896a1aae67c86aa9f4710642e680091f370fc403a8f9389d202f2109c85905b6084a7c5c9791f07234c46d88529ef70b5404481130286286a069c88d03862df416a8925198a21a41de837d0aa2034c7b9c5b515ca2c4476584b519f20a22069c8e1009229544b184cd0802034a7b5c853011233b44708c0d164a0ab44b4840112f2234a7adcced181a2c9415688e11eb625a27b1c3b503920cea7adc40112f2236a7a9c0811e970d7468a40d391a6034a009c36d011233b4606800d12820014204884900ea2bc4009887d06d1004e24c81c90976004c07983bd1e95004e24c874b0976004c07988d11e972ae40b5837c9e8717344298f3304ca3d0c0f24f3b80523ccc79d8f43849a012279dc0d3085a25e45384f33801a25040f245d38b12174c069c8e110a6079446d88fd01a5174e21685d29e573b2c1444f1b9e360c72791c1c919893c6e1da8ebb19313c4e60880229e1734541d884b4822733b460681129e070ef477dc04d1dc5388e1de8e229de714345724eeb96222b92771c1c91ca53b6e16a8b7c9da735e47554ecb91d23b0e58884b49d7735e40e48eb381123aae1958b7c9d4705cc1be4e9b92c23a4e0448e2a9d17022473d4e8390b221740024e7b9b862df2739c7d910a233b454c892519d200b4269808b00f637ec1ba836d134a33e425a8b1115ca39ae2868d3502c1398e0fa8245109214944e94e5b90a23034508835d1622048468a831b0969394e0448cc49c972ecc42985cd0b120e02721caf11c772ab464e817a9c673404715c3611c4701346624e1b9aa2214a709c37519ca00145be8e0b8fb20b042218e0385b621626fdcd1919da30346d14df3893a17641454deb90ba2c826f1c4b91172286a6edc49d129a17646e9c9a31641278e4708adb05fa0a140c28849033a28b44f14dcb963a02f427482c29b870b540228cc49b7703946d9c961198936ae4288c0d19ea2ca450881a90309368e09683689b370af40a881109b270f54252844c9b1734d46c1c50d013935ee28688d48bb723b42ed84529ae72a840284d6b832a35144394d6392c228626adc0450131354e0ac80310a51352e25c85d9186a2c344148ce51a870e3405e4d3b93aa0e345a08b0d0a9a070c2214d33870a17442688505196a2d8c0bd8579111a022c16081b503860c345868c55091213940b884c519ea22d449e8335137a28f464044eb918a34e427582e9127934ae17e8810843715b4290821b0c060a1456d8ad49a4701444ed82ad155a15e412287e102da142c05e49db961a2c945a084e5186229d464e8cf518aa15e419a8c451022276c45a4d1b93aa2e742bc8aad02f62d045788a4d00fa153458c81c319ba122422681350fe502ce0598a949a27134461e85d1157a315453a8b410a9a070c055852b089a2a5423882791a17158c13a87e29a0715e4446808b155a070c186848909ca131467a833499f731a44b688850972176461a8b0d0716006c0b980508f87221425c85d9186a2c341c58a590036008c0288931071a1f0a679c051039201546a68ceb9a821562671c3fd052a25b45d28899173a2c6464d857898d734746bc836118d6014266dc05119b60d8461a88351915336e05882d501ca32d444681c30912131466d843512621c8a66dc0b105aa039465a888d0386122405585551142336c1ba8835152a30d266dc0230572336a2cdcc691af2006c0bd85050b35336e68e8c8299a7) (ReplayFast.packedGroup 6 0x73429480311a7203d46bd539b91d213d29c9c501025a24029c5c8db2707238c469884aa62714a44d687130e160b34989537b8b820ef41b088f9020a10643355373998a0b5443c536b936216241c85363962226b29adc1950b8220049ad884b0342144448482f2a6b701a466c851096b717c416a8aa110da23441de8b5b0a114d4e6148d5110954d2e4d8884aa68720b41e88a0510964cee6a886ea9bd714946f55333934a0a2423e932b802234e2991c2b111b6238c46988b2a63712e429543db98820f6a989c3eb136a31744a28510844717e4111530b98220334642467b9aca19ea981ca2511c6236c469888aa5f7038c28052f381ea1dea975cc1125954b8e5508cc4a5b731b42dc52d3886a3044614848ca59720b421a848ca5871f6466252bb930212b2959c0e505c54aae286896484a70c740e48d01076a094c55c52a39ca60c7294dcd15017238aa949c3b5039238aa945cc11086a3174495927a86672cf41c6833284270dd46728835000a2ae42f68d0104254a0e5568b40a4f70b940408852a4e71794284526b903a030a195cc99063a2584044832a84c735e466250f38aa22964355522b970228e449e526386fa0ef41da9263124a494c01680950335498e3ec808915320b044e280050832498c91590f3082a00b40458262a45729540248b2d2455498e200859d14a9496e1ba925315320b044e28005001a2734672804907960ed2929c85119da380c492524b801a27340aa4fab96223eaa131d23b2486098c04e524391c2484a131c2ad19da303431d81b106da21245788b049f0712d47c183b5204623841d487bb04c53e0e76d808911c20724919923b013a331458883bd15ca0df431580e912463e0a91dc181245548ce76d8a9d240548ae4bc88e11f152aae4748aaaa44702742868ae506ba3454608822b0a16486e21e829116c20312909c8e31f05482e47080f519122b6c28580cd08a6012c6ae45db91c203d46028adb08ca176c0668d5ca40725cc1be51fb839225841da8419138903ee1968c2907c200a4412445b91c22954024840112f22cb47c5c8e31f1543ee42480a512e60ed2031c15d0aa621a424e800513ba29941da806309320ef404690fb06ea116a2adc96113aa02245be82d50ab621240ae8553093a00144ee83b5198a0ef407d837c8ab727544288ced04fa13040028185093a06742ad455390a233b42a98b20a3e70d7457251eb85aa0c7420c83b5039245aa8f1c419001a10d4608852909aa35f4474891b185235445e088530fa61444112820aa3b733e407dc8e901f543ae4288ced181a34d41b68b7d1b460b540c1888d1b7600140e190f3124a436c4348ab923a60ed41de90eb06f9474e4ee8c6502a9472e69a836d1b4622340e1850d099a43cc4b451c39a6a0db45be8f7b110a14344b451bb82fa2d640f285f513c633341b651b390922b9400281e50a4a05f408a83530b8a06140d480411a0a150c6d58160a35706645c551a38eb627748cdcccd1b15278e274807512c202246768c0d1b46080443e83a908c6278c68a4b8b91c22e2c471859d21c5464e026918b83062df28c1c17d022a058a7e5c0050be212b443083491f9545ee4ba88e2a2e729540248b3112450d4e0be8352a2d70ef472951638bda21628adcf0306f9454e0268e528e371c6c039514b938a2df44e6855106b639cc55c514382fa09340f2513b938a43ae0448c0d19da368c44681c30aa20d6c55c90db16f93e4e1da8ce500e63e4c1994dcb85aa394a85dc2c11572088409d800516fa0b0455c845911c201d41f583f114c205b40be8941069242ea7b9c00505aa060c4e288e108323dcc43482c1157220d46e54f73800a0b540c189c508b2440c044885119da23846068925032600b4156808b022621247b9811505b20fc447184e90a6243aa7b9c4191ee601225e1ccf91785060e4288ced093a060c6fd49ab876a35e47594df3800a440c6f9894d0bb21274674882316ba0dd44d28b3d022a26aa501c961011238ac1be82d510a204b46fd8ddb111a00140e18ce51406286a899c2d5198a3404895c1731571448e6768375224635e41da883519ca2ae400285ed1a02382a891c2d50112448c1da8835198a340455c512385aa3b8a769c3b503923b4a88dcab906ea33942f68e0b0009444e57283fd1302444c2a282baa22733f447187cb15ba2592885c54515c9404e1b0837d05aa070c50d88852026176468a80050762339412584b48ea702244708e2b0172340468a8ab905ca0ea41b58a1d00960e643a95103839a20641f850fb8112028466250f3910a2cca875c4591e660d243f050e3809229540be8c210802238a86dc85119da230454c8924a1a723a429450cb848a17d21e5c2ad19da30342668ccd10920db424c8af101e634641e54f8b91c23e2a861cbb105922d02109c5d910a233b446082c1042542ee28e87e08667238405e8b1d12e20cca859c26507d2069416250ab99322df44e2896101120ed4195cd790655428e4e6896311b61004169834d14a9426e16a9062a1270db46d1888d0386249454c849d15720d6c002508395721f642f6885119da420c002821d10ba216445482fb211724945be508386ca212424c82dd02ba028c5be4eb3938a3acc18e490b921621f2759c9611d6541ee03a813a85d7088462485cd05d53bce71183b49b57))) (q (q (ReplayFast.packedGroup 6 0x12e44ae562399e2588c2a645b38a8216cc1f4566b859602acb3544839172120c456899112aa13ea281c04d0a063312589cb1309c9610e2a886aab07706541c85833929260aabe1c8dd2f8560ae00a80a11529608e16a979ab0372a2c14a5813b01624345168874b01702a416e8060b0072a844b08084aff75fcc210896110a95fce0228d0103215fae5208b1105015f8e68092c2aa87550c186928385924a0abedc3b117695f4e1ae8798af97011455083c0af872174ba9570ba5f65c2aaa1c0930116550abddc90919095ece16683928b2704b42c957ab953a0b6498157a384e21f82bcdc7d912b95e0e5609782af270b54bc5cd7901ca3c8abc1caa108415dee160805caee7169424e8b0caed706644c2575b8bda126457881312eb55bae57a96eaaec70394715575b9a32242ab7dc4352df5560e2f89582a63722e498d56638922598aba9c7d922c55c6e21a971aa67720b499d574b8ae231828b1cd0122c55bee60896faad4704b457a96a2ae870b546dd573b83022352b99ccf921a55cae63483b10b015c8e56e88d4ae3731d449884d4ae272a6446080b1025a00cc43e888d09a6070c2658bc912495c2e5b48b209217242c0195703874217e4062560b9762582ab7dcf130e164f0ab79c9390892030ab75caad0b2a05ea9e1c4d50a5207c49e14e439a32390ab71caad059205ea33dc4530cf5170e48885c2adb751ec2d856d3ace616c2b51d6a319495b2e24e876aad8758cc52856bb86122684add56b3861226844f556ab886a304425956a3814a3092b4dcaf51bd55a4e0968412ad172a840e48190ad072a64214567b88d630641608420ace716d4166820aacd759ac66045c3801a170ab35c99116d9598e45e8a94acb71f4c0408c5caca701b4b25c1590185590e03681590a51406e80d8108ac7710642f980bcac670f4444d52db84324b6a3fdc34523b60362b09cca91ad2066a209c0b1089a249400e80331b260da446c884d0292344420949bb85ea26ec1f68a8d145a584c3fd562b99920cd42868a84ac47134c0e195db12aa110a815c3fd2055550e5568af101c6550ab0dc2290185584e21280b4abd704b460e8cb92bd5582e25c84aaac07310453455fb87fa2af4234420380b20eb424285610a6a080c29455f386ba2f32af5c50112aa552aaf1c3a91a39430e25c90c2abb7230410e8fdaaba7201421d55cb85ba570e57a80daab77098446988db11c622eaad9cd19025a036aad5c2e513622872995c985046615040aa88951a624caaad1c0e501122c52acdc32d18520e02ac9c2e513621442531c53514c5562e4b0812d11b1560e45c899112aa330423985ea81b72c8406d8032a5f7024c04592faaaf70a2459e888506ea113416d82429587234c561493392663312ab9ccc903e22c2aab5c3e125a54bee68c92fa96a707b45a9556381ca2d8aaadc8b90a55554e0728262aa9734646d155439a32240aa9dccf91555186e5ea80450fb2000415e81f51052040404481bb10ba024466289dd0c3554ce0fa882903760402a95c1591912080448c8528aa4704040fa81baaa370f7456d551385662f52a85c23905e6108ca81cc7900e553ee5ea80450a7621e2a79cbd529d7011496154e390ca1f4aa6dcb1109e9534e16081cd073a02445b5924aa997098c08254c3977a07eaa5dc2c110f142ce4808151057a13444588101011214029c5c5c127154e0e48085c1139a00345e290b327054d8e5ea88c10002054407c8b6d05820dd404889cd1349514e0488375058222b2225c0910896275420c8b9d020a211455685729a8703b408088f9158a0e3404882c1115a20a41d48375031152ce5ea88c10002054429d80f916da2b1443482c106ea0244a5980ed1a86366c080945311f235e408286ab001a170c9b154b387621aac27a5493801a524aa39c15528e603b41cd80bd09d2088aa39c35d28e5170e2da85c2a9572f542288d01158203b408088f919ca514aa51cbd5118222144e6844d05820242a4dcbc3292708ec9b1d36309e9522e5ea841905c623e2a41cbd5118211344928885098a510c58889ad28f70b342da92aaa897041420c944b01220b04226888528862c44a39c9ad047716d411d544b99ca514ca2580bca8d72f54221900b0121518e20c838d020a110c048545b97aa23042e083751ae2514c22680910bb2041420c844b88962c72a29c5c107360e34225c44b0445350e1ba81f501a2350c47c544b820207d46cd54439a5207e45e184f4a8772b1454c80450a7615d4454819b05f611340ba8cc48b472f54248800102a2237416085f10b4550ce4ea8419173a0e34082884501222ab4601542b83861e0c3118090a8470084111541b91520bec3c18cc5281602441de83230c4623e29bdcbd5092200040a88b6d06ea4dec66253cb82820b2c9e58d01198a02545b6540386c204142da9402a8272f542488cc4a8170d8466254038a1a0d2a9fdca6d07ba26c44028223109634e404093f38b2231729f5c361020a10649f1c82906e5186e1b081048f77322c3dd850b0096186a9edc43506f24c2a9e9c1f9077a454a081c4b902054f2e07e8151117202c440553c39afa1f4a9ddc5510b822b8c11085c1106a062435583a916554ece080808926e54eae27a83b101da0ea4115818913aa02940fa89d310894e8e47c8835044217044748b3d17ba) (ReplayFast.packedGroup 4 0x636e5a598db00792bee57d85e0b27712e4281593393620684288592b80ba23745285663976212e4c7d88bd2cc64c6ac85d22b127228e461c80c30b52642ac91c81d0905646e07a8188b227568c662590b8a5a16cac81c52d0f1563ee45e8492af472684bd158f38062208464258eb9172040ac71cc29065a40aac6dc5d90371634e59680e9152560ce1769832b19724240118bc118b9630e6e58854aa870f0449d9542b1772324c298e3aa037406c1e058b3af162152c51d8a3046962ae42a820906c25fec8a958a389f60822c4dcd2106e21f6a95dc86107fa4aea575c53915d5624e608957296270ab4488803d10d20b341058ca118ba11a466485d9075233d42628a6b1625622e430832d11355e4e65097930689620e05880db15fa15eabb5c30911025daab35c32d10c222eab31c8bd015613145c896632cd62524935587b9a7a2a6411a565b80da596cb29415b81b22c44b6d96d30b6207cc2628c310452170c44e85f1091200b4045836909a22bc40ad5873af962b62c35c0352c85618e99d956b1822564c42d555b96620aec4b28c31098a2c94aad888cae1704b4b85566b892259aaac1c3bd05c5138e46e84e2af772084bdd44e389c60b04ac14d53886a354ac2dc4b901625baac29c0b112b9612e5888a9087f715c41d283fa89f7)) (q (ReplayFast.packedGroup 2 0x64aead182e2b2475decc959922b3471a6c662599b810a600c8a95903b206646acc9cb71198964ee1b0993ab3172c4443d591b8742646acc1cccd31a565ee6448994b2e70204189596b84e62c2acb1c0b922a5656e05c8e92acd759ac616902b32a72c4412c594b8112650e05c8cc48df70b541d2880d0df5) (ReplayFast.packedGroup 1 0xba5d663117a5d2ac85d90b198220741dd59bb859212e4cd9d58307f62cd2cd5c4512585))))
set_option maxRecDepth 524288 in
private def commonOut : List (Nat × Nat) := [(237,0x8003b01840bc05c02b814808c020),(649,0xea05e82d415c09d),(2025,0x1c20d8060826412c094),(2369,0x58010006102e015c08201f),(2829,0x1d80e5064831c148089),(1141,0x1e80e406c02a013a09904b00e4068028),(301,0x6a02d013809804201d00b8058022),(2549,0x30416e0a904c82040fa023),(2909,0xe006f833013e060),(1325,0xa002000fa04101d80e004001f),(2525,0x7e830416a023),(3245,68725986746409),(2145,0x5800fa06102f015408201f),(2849,0xf4072838815a0a9),(2745,0x1c80d8064831812a088),(2989,0x1780ae05502080dc06a01f),(2109,0xfd07a037017609b),(2609,0xaa030414209902a814806a023),(3105,16980418748),(2005,0xfd07d02f0092043),(2541,0xe506082ec16a0a9),(1485,0x7083241500a004c8250072028),(2813,0x1ae0d00648318132091),(2669,15301419043),(1601,0xea06082f01580a0),(2509,0x7e83b40c8023),(2629,0x3841680a104c82000ec023),(2073,0x1c20dc06d03601820a004d826410c05702a8118088043),(2417,0x8003b01d0082019),(2361,0xa002000c204101f00f007001d),(2701,0xea06082dc1660b1),(537,3514711),(2581,0x3420ea06082dc14007d02a814806a023),(1457,0x1d80bc05c02b815402c014),(2193,0x1fa0bd0308154086037),(1285,0x460070029010007c032007),(2801,0x758304162028),(1625,0x3601820b5054026412c09204301840a2028),(2689,0x7e83701780ad),(2077,0x7503841bc0dc06d028010c043),(977,0x5b02d0072029),(357,3416373),(637,0xb403e81840ba034),(1753,0x8003b01d006e019),(489,0x4d00e805301e00e006a014),(1529,0x1b00b5054028013209404281840a2028),(265,0x3f41820bd0308154086037),(2757,0x23005701b8064028008),(1213,0x16e0b404c825c108034),(2489,70376663482403),(193,0x1d00ae05502180dc03a019),(2553,0xb005682a4110085),(269,0x3a81820be05b829c14009f04e826412c087),(1093,80273342496852),(2653,29139407183893),(57,0x7e83b01b80bc),(2937,0x7283341920a4),(533,0x332042011004800c004),(2837,0x1ac0c90630310130088),(1021,0xdc06001f00c8040),(2053,0xfd06082a413a099),(1345,0x3a81b40d7066032418e084),(1037,3514649),(793,0x13407503741b40c1050026c12a09203a00e006a032),(325,0x15402e0154088014),(1633,0x2a013209704981840be028),(2229,0x7d03a0104070037),(105,0x2ae0e106e036814009b04c82180ec052022010c082038),(1869,68725986746393),(1861,0x8002180dc06a019),(737,0x1c20c905a82a413a099),(1781,0x46007003500f8074032016),(645,0xea06082f416a0ae),(1561,0x1b00b7054026412e08003081700aa028),(341,0xfd07d037016a09d),(173,0x3901c20c005a82a413207d03b01d00c005702a8148080037),(241,3514721),(2249,0xfa05702180dc03a019),(1105,0xd60490218108056),(3253,0x3901b00d70648248110084),(2853,0x72831015a0a4),(1893,0x7e83b4092043),(189,0x8003b01840bc05c02b8148040016),(333,70376529256501),(2545,0x6082dc1520a0),(2833,0x5840c205502080e006a01d),(1081,0xa80490218108028),(3001,0x15009c04c0154050015),(157,0x7e83d01b80bc),(1749,0x1480708344086019),(993,0x16a0a804c825010a06102e8154072028),(3257,0xc10548290132085),(2033,0xe505a82a4128093),(745,0xe106e03681b00d7063828013c09b04b825010c043),(37,0x75030417e0ac),(41,0xc90610264124089),(2277,0x7083641920a004f81d80e8052023010c06e019),(749,0x3d01820b50588284134043),(2465,0x1ca0b705a826412e023),(221,0x7c03701a8098048014),(1033,0x19803e01ec0b403a),(2265,0x7083601900c104f027013609202180e0032016),(857,0x6102d816a09904a822406c029),(3161,0x2d8168074030815c082034),(3217,0x1f80b6052827010007d02e015406c035),(25,0x2ac07602f015c0aa016),(3177,0xe106f8358198056),(1029,0x6840f407603a01880a4032),(1961,0x3701b40d7060828013609904301d8086038),(741,0x7e03d01800bf05a82c8138094),(2449,0xda0670330130018),(3265,0x70837c198056),(3213,12953551023),(765,0x3b01d00bc05c02b815402c014),(2057,0x68418209904081840aa043),(2505,0x13606b01d80700370190098046019),(1381,0x6f835c08601e),(2573,0x9a83a816e09903e81d80e805502900e006a023),(2197,0xfd06e0304086034),(1129,0xea06d0338198093),(1333,0x7e0300102061),(461,0xfd06082c013a099),(1433,0xaa01d00b8043),(1901,958531),(2585,0xc1050826410007d02b815406a023),(3149,0x7e03b41c808d),(849,0x5f82a014e097),(1857,0xe506b02040ec074031014808c04301b80d4064019),(2777,0x2f015c0aa03801b8080032014),(1853,0x8003b010c06a019),(2557,0x75030416e0b3054829c132023),(1697,0x9a02840e805502000d806a0320140090046018),(2733,0x1c20d8066832411008003e81d80bc05c02b81540a403c),(441,0x6082f81520a0),(85,3416445),(677,2793753),(2821,0xfa06102a810406a019),(1717,0x1500a704b8254108028),(2513,0x3f41ca0e106482d4080023),(1733,0xe106f035c1920a0),(2021,0x1b00a004e026411008703e8154086037),(1761,0x8003b015406a019),(1189,0x1fa0b705a82a4128085),(1793,0x5540e803c01c00d4064014),(2017,0x13c05c02b8154086037),(1621,0x6c030415009904b025005001e),(761,0x1d40c105f82d4140094),(3273,0x8003b01d0082029),(2297,13422321705),(1113,0x980490218108018),(905,0x7182d4148094),(445,0x1b00c105a8274132088),(1513,0x720320150028),(937,0x30413208703e8184086037),(1593,0x1820b505402040c2028),(233,0x26807401b80d4048014),(2897,0x30416c0a1030015c032017),(1077,0x66824810c084),(1377,0x1d40da067033018a0a5),(1193,15302459476),(2661,0x1c007603a0104070023),(1865,68725986754615),(2165,0x70836419209a03b010c06e019),(1877,70376663572536),(1017,0x312042011004800c004),(1161,0x7e83941b80d006002d015209c),(1549,0x1b00a004c8250122085),(1065,80273342496835),(1013,0xe506c02a013a09904b80e4068028),(1737,0x2a807402f816c0aa014),(2973,0x76037419a0b0),(2001,0x3841ba0da060826c132095),(561,3547417),(1389,0x7503041740b1),(2381,0x15007d03b0184086037),(293,0x7e83941b80bc),(253,0x7e83d01d80bc),(185,0x7e83701820b5),(1069,0x63824810c084),(1505,0x7e83e81ca0dc),(1981,0xb805702a810c06e01f),(2285,16980418780),(2885,0x5b0260082039),(2373,0x39416a0b00548264128043),(909,0x3f41c20dc06c03341780a0),(1773,0x1840aa04401c0074032016),(2253,0x70835c1920a0),(757,0x2a807d02a814803a014),(2257,0x7083241820b604f0274130097),(1057,0x62824810c084),(3025,0x19e0be050027c12c091),(725,0x4001f40f406102f00d403e01d),(2437,0x1e80e505e02ec16a0a9),(257,0xf407582d4152064),(1637,0x17c07282d415009904b82000fa074030817c0b8028),(1369,0x1a104001f40f407403281700aa052),(93,0x8003e81e80e806c03081780b8020),(813,0x3a81820bd05a829c14009f),(3077,0x9e0480104042019),(2749,0x3f41f40f407601d00aa05201c00d4048014),(65,0x1e80c105a82c813a099),(2233,0x3a81c20dc06c0324140087),(2565,0x7d03b01d00c2038),(1581,0xe006c030016a09e04e026412c085),(1229,0x3f41d40e406082d41500a0),(1089,0xc80490218108048),(493,0x9e04c0184082021),(2633,0x1c80e106e0274132023),(2433,0x6d0338198054),(1921,8389140535),(2685,0x9a02d0046019),(2121,0xfd07d03841ac07603a01540a4046022010c06e019),(541,0xea05b82cc15c0ac),(3021,12080554068),(505,0x7e83a816a0ae054029c128086),(1221,0xc105b82c015e0a0),(1321,0x628294124086),(1401,0xea06082f81780ba),(3065,0x5b0260072035),(3005,0x16c09c02a80d806a015),(3117,0x4001f40ec06102b815403e019),(3221,0xd605b0200082035),(2069,0x1ae0c9054826412c094),(805,0xd8050026412c085),(2169,0x7e839416a09d),(821,0xea06082f016e0a0),(1757,0x8003a015c06e019),(3169,0x16c0b40400154070034),(1661,0x38016a0a804a0174072028),(2149,0x1b40c105f82e8136092),(2773,0xb705802a4132087),(2385,0xb604001d0086038),(2517,0x7203841820bc03a01700aa03801b808c032014),(785,0xea06082dc14009d),(3045,0x6002d0072019),(781,0x30417e0b405081f4046019),(829,0x2f01760b505702b013e09d),(45,0x15602f015c08c016),(1725,0x7603841920b0),(417,0x6c02d415009d04c825c12806102a8104072028),(1805,0xda06082a4136099043010c072037),(133,0xc205a826412a086),(277,0x6082f01520a0),(2729,0x74030815c082038),(1477,0x1c20da06c032414009f04e826c10e043),(1937,0x8003b01d0082037),(2413,98967322140813),(529,0xfd07502f415c09d),(2141,0x3f41c20dc04e026c13208702a810c03a015),(3225,0xb7054829012e087),(141,0x2ac05702a811806e01f),(3173,0x2f016a0b005682a4142099),(13,0x5b02a0082039),(165,3400001),(1397,0x7d82d4148094),(481,0x1b00a004e8264110085),(2241,0xe106d836019209b),(1181,0x5b02d0082039),(1149,0xc505b826412e084),(3037,0x1e80c105a82c815a0a9),(1569,0x2a0132092048822410c028),(2045,0x1b40c105e82d4136092),(3017,0x3f01c00c003e015c0aa037),(145,0x7681f00c8054),(2153,0xfd07a03941c40a4),(2805,0x15609b01d80ae03801b8064012007),(2613,0x2a80fd06082d015209903081540a4023),(2717,0x7e83941780bb),(2861,0x3941980c805802b4152099),(873,0x1e80c105a82b4140094),(1061,80273342496803),(2273,0x7083781b20c9050010c06e01f),(377,0x7502fc16e0ac),(3233,0x8003b01d006e029),(2825,0x33a07603a01ac0a4032),(469,0x3601920a004c8258128091),(2469,0x16e0a90538248108023),(2341,0x3f41c20bc04e8268132094),(497,3252483),(1301,0x1fa0f4075030417e0bc),(2225,0x26807401e00dc06a014),(653,0x1800bd05a82b808001c),(877,0xfd06082d4140094),(2865,0xd083940fa06102a8104070035),(1565,0xd3054024c0ac028),(1557,0xc005400e406a028),(2953,0x3b01940bc05702a80dc06a019),(685,0xf407283841b80a102180dc052019),(989,0x75030416a0a0),(2333,0xe106e83681a2043),(2985,0x13401e00dc06a014),(2309,0xc105a82c4134043),(1797,0x3081540a403c01c00d406401d),(861,0x3841820bf0538264072029),(1973,0x2ac0e106e0368140086042015c086037),(2269,0x1c20df06c830413c09b049010c06e019),(1117,0xe00490218108060),(317,70376663851064),(1,0x17a03e01ec0b403a),(409,0xfd07d03d01820bc05d0274132043),(1393,0xfd075030417e0b5),(1025,0x33006a02d0138098042),(2905,0xdf066030013e040),(53,0xbe053828013e09a04b024011e086),(2041,0x3f41d40c105d02b814009f),(29,0x3601820b50540274132028),(413,70374583345208),(3049,13422460969),(1609,0xab035815006102a80a003e016),(557,0xe106e0360140043),(1441,0x17c07282d412808504001f40e805c),(1577,0x6c02d415009903080a004201d),(2301,0xe1050810c072037),(1669,0x64026012008a042011004800c004),(2889,0x2ac15408c01d80e806a032015c0aa04201c00dc032014),(2161,0x3a81c20dc06c0280136087),(693,0x2b815408c03801b8080032014),(773,0x1e80e405e02ec16a0a8),(3145,0x6c032418c0b5054829412a088),(1425,0x8003a01840bc05c02a8148040014),(297,0x1fa0ec06e02d8086039),(1241,0xd705a827c13a093),(973,0x15406c035816e0a805002640e806102f81700aa028),(697,0x58010006102f015404001d),(2869,0x1c80e006b82b014a09904a02100ca060),(101,0x4600ae03801b8080032014),(665,0xf405a82c815a094),(1509,0x7202a0092028),(1693,0x6082a014209904001840bc05c02a814806a028),(1269,0xda0670330180040),(361,0x7e833417809d),(1873,0xdc06082d40f8043),(1785,0x7e83d01c009c04d82480c2055022010c034019),(2321,0xea07283841bc0d806082d4140043),(865,0x7582d8072029),(1233,0x11902e0154088014),(2157,0x15402a810c06a019),(2617,0x3f41d40e106e03041780a004e8264128023),(1929,0xe505e02d4152094),(177,0xe106f03701b00c9),(801,0x6c032416e0a80500274132028),(437,0xc105a82b4152088),(2721,0x1800b605a02000c205c02b80dc06801f),(81,0x3b015407c03701a8080032016),(1841,0x30417e07402e015408603801b8074032014),(577,0x4001f40b805501e00d4048014),(1281,0x7a03040c205702a810c06e019),(349,0xd8066832418c088),(453,0xfd05b82d413a094),(1137,0xea06d0338198087),(2329,0x3841ba0db03b010c082038),(2761,0xb70548290132087),(2601,0x13405e82700e805501a80c8048023),(1745,0x5580ec057029011806e019),(2425,0xfd075030417a0b1),(593,0x37817c0bb050027c13a096),(2201,0x7e837018208003b0154086037),(3237,70376529256489),(889,0x7a03601840c105a8274132097),(2173,0x7082840fa07603a010c07001e),(585,0x4001f40b805501e00e006a014),(1665,0x2ae0c906302a013c08804001d00c205c02b81540a4028),(209,3449141),(97,0x7603941880a4),(3153,0xfc07002d00ba034),(1789,0x15602b810c06e019),(945,0x1d40e106082c015809f),(1825,0x4001840b805702900dc03e01d),(1253,0x4600aa038010007c032013),(2957,0xe5071032416a085),(509,0x50410007d03b81d00b803c),(565,0xb404e0154032015),(1461,0xda05d0278136097),(2877,0xb404e02600aa015),(3157,0x1c00b605a02600fa034),(1257,0xe805c02a80f8070037010007c032014),(613,0x26805501b80d4048019),(513,0x8003e81e80e806102f0170078020),(201,0xbc05702a8118088014),(1265,0xc105d828013a09b02b810c06e019),(573,0x17c0aa02000fa07402e0154078014),(2181,0xd7063821c090043),(117,0x4d80ec03e01c00dc06a016),(1205,0x16e0a804c825c108028),(3209,0xd605b02000e8038),(1909,13422600259),(589,0x1f80ed07503901a20ac),(3285,70376663457833),(385,0x1680a104c8180080034),(2681,0xb404001d8046019),(1353,0xda06b0338198056),(405,0x1c00b602a810c082019),(1945,0x1c20da050826c132092),(289,0x26803c01c00d4048014),(797,0xe106c035c19e0a0),(3041,0x26807d01b80d403a019),(1957,11274887235),(545,0x2a806102a814806a01d),(925,0x7202d806c029),(625,0x10007d02a80e006a01d),(1545,0xd805b82cc1500a7050026412c028),(1469,0x1ac0a804f01840be028),(3189,0x2a807d030815c0aa014),(1165,0x3f01ca0c005a82a4138094),(1341,16980025517),(5,0xa0020008203c01c00dc04001f),(1721,0xc005400e4050019),(261,0xe106c032418c088),(2125,70374448881689),(1453,0x1f40ca05502080f803a019),(1949,0x3841b80da06c035c1a609b04c825010c043),(673,3481929),(1465,0x7e03801ba09c),(3113,98961885650996),(1357,0x2a807402e016c0aa044),(2709,0x3d01ca0e206082f815a0a0),(2093,0x3d01780b5054825010c043),(789,0x1fa0e106c03341920a0),(2389,0xe106c0324188088),(205,0x6740f407603a01880a4032),(1673,0x6482a014009904a02000fa07403201840bc05c02b81540a404802100f006e028011007402e012),(1417,0x7e037c1b00c906302d41520a404c82540f8055),(1405,0xfc05b01840ba036),(3141,0x1f80d704c825c10807c),(965,0xfc05e82d015e09c),(1373,0x3f41f40f407502e816a0ae),(161,2810197),(2921,0x38418c0c00548264090040),(2237,0x3a81c20da0688330192087),(2261,0xe106c032414009f04e826c10e043),(3089,1474677),(1153,0x9b01d80ae04101c00dc06401f),(1493,0xfd06c03241500a004c8104072028),(2913,0x3f013209704902100f8036),(2941,0xe506402f016a0a9),(2917,0x2a807d02b815403a019),(629,0x1d40d006082fc16e0ae0500274122088),(1085,0xe40490218108064),(1501,0x2dc1660a80538224108028),(1097,0xc00490218108040),(2693,0x1fa0ea06e02fc16e09d),(729,0xfc06e03001680ac050027412808c),(2481,0x13407e83e81e80e105a0154070023),(721,0x16808003e815404601d),(2961,0x76033c1920b0),(33,0x17c0aa02000fa07403601700aa044),(3081,0xc004f0240042019),(369,70376663556149),(969,3547423),(617,3547445),(3069,0x5b02d0130039),(853,0x7e83e81ca0bc),(3165,0x16809c04001d80c205c02b80d003e016),(2725,0x2ac057029011806e019),(1409,0x1b00d00668324110085),(2477,0x2fc16e0b5054825c12a023),(1953,0x1c20dc06d03601ae09b04c825410c043),(2081,0x1b80c105a82040c2043),(2997,0x1b60be04f8274132096),(2177,0xfd07d8270136092),(1533,0xaa03041500a104c82000fa06102f015406a028),(1641,0x5e82d816a0a804f8264072028),(1521,0x72834019a0b0),(1157,0x7602f015c0aa03e01c00dc064016),(217,2548021),(1977,0x1fa0e1060827013608702b8154086037),(1309,0xc105e02c013e09d),(2765,0x1b00d705a8280132093),(2429,0x6740bc05701c00dc04c016),(1041,3547421),(153,0x1b00c104f826412c088),(121,0x4d80ae03e01c00dc06a01f),(2313,0xea06d0338198043),(2357,0x760394188025),(2969,0x7e83941c40a4),(1177,0x7202000ec038),(837,0x5e02d4112085),(1317,0xc105e82d40f801c),(3201,0xfc06082bc138035),(2741,0xe505a82a4132093),(181,0x7e83701780b5),(1197,0x15602f015c0aa016),(1585,0xfd06082d4150028),(2345,0x3a015408603c01c00d4064014),(1821,0x8003b01840b8057029007c03a016),(465,3121461),(473,3121473),(285,0xe106e0324140099),(1849,0x1fa0fa07083781b805502180dc06a019),(2305,0x1f807603a010c082038),(1573,0x36015009f04c8250122028),(605,3547447),(2245,0xe805702180dc03a019),(701,0x7402e01540a4038010006402c014),(1169,0xea070837c198087),(2097,70376529256473),(2577,0xfb07503041620a9),(1885,53330810773559),(1933,0x70030016c043),(149,0xea06082fc15809f),(1249,0x6082fc06c01e),(2453,0x1d40de06e028013e09d04d026412c094),(2205,0x3f41c209d04c015c086037),(3185,0x1ae0c905a82a4132093),(389,0x1ac0a104c81800ac040),(2293,0x38416c0a104c81f40aa043),(2881,0x1c8098032015406a015),(125,0xd705a8268132093),(2641,0xaa03f41c20dd05a01540a4023),(3013,0x74030815c082037),(1045,3350811),(1145,0x1ca0d80680324110085),(3293,0x2000fa074030815408203c01c00d406001f),(921,0xed056027011a084),(1289,0x5f010007d03a017008203b),(869,0x1c20d905b0264072029),(1261,0x2c015606483041500a004e022010e08404001d80c205e02e015c0a4028),(2445,0x68410007d030815408803c),(3129,0xc005a0260080039),(841,0xe106082f8178099),(689,0x30a042011004800c004),(1225,0xf405e02d4164085),(957,0xfd075030417a0ae),(1185,0x3601920b704c825c110084),(21,0xbc05a82a413a085),(601,0xf405e02dc16a0a4),(3249,70377133236265),(2421,0xe505b82d4152094),(1517,0xb605400e406a028),(229,2892117),(961,0x2a807d02a814806a01d),(2529,0x1e80e50710320148095),(3109,0x6402d00ca034),(1293,0x15403a01700aa043),(245,3449173),(2645,0x1fa0b404e8264072023),(609,0x3d01840bc05a8250112086),(1009,0x288064026012008a004),(3241,0x7003200ca060),(429,0xfd07d038416a09d),(705,0x7402e01540a402000c8058028008),(1553,0x6c02dc15009904b8184050021),(3277,0x1800b604001f4080019),(2105,0x1f60e106d03041740b605a02c015a09b04c02040fa07603a01880a404301c00d4064019),(1833,70376529264695),(1989,0x3a81c20da0688338198043),(1449,0x58410007d03281700aa038),(3281,0x7e02000ec038),(89,0x8003e81d00d806102e0140078020),(1993,0x3f41b80a004e826c086040),(525,0x4d80ec04101f00dc06a026),(17,0x5e02d4148094),(3097,0x3580ed04001f40b803c),(1173,0x1e80e505a82a4128093),(1313,0x4600aa0380148080032005),(1905,70376529338423),(1053,0x69824810c084),(433,0x3a81c20d8068031c18a0a0),(1337,0x9b01d8070037019009803e019),(2797,0x4d00aa04101c00d406401d),(2993,68725987008568),(309,0x6082f81780a9),(2217,70377133244471),(3053,15301509161),(2597,0xaa04d81fa0c105482640f807b03b01d00c005502900e006a023),(553,16845750444),(2589,0x13007d03b01d00c405502900d4064023),(1649,0xab04e01b20c906082a014209902f00e4068028),(337,0xe1060827c12c08e),(2501,0x6d0338198023),(2401,70376663482421),(393,0x6082a4148088),(3073,0x6002d8072019),(2533,0x4dc0fa07603a015c0aa03701a80c8048023),(2817,0xa002000c204101f00e0060019),(3289,0x10007d03a017008203c01c00d4060020),(733,0xce053824011e086),(1245,0x6b426c11a08401d80b405202400e006e028010806402c014009802400c004),(321,0x1fa0fa07a03701820b5),(621,0x1e80e505e02dc16a0ad),(501,0xfd07502f416a0ae),(1741,0x26c07601f00e006e023),(3009,98966247579705),(1769,0x7503941b40c105a8290136094),(949,0x2a807d02b815403a014),(1701,0x6082dc15009903081740aa028),(113,0x15602f015c066016),(1537,0x4001f40c205e02a80d404001d),(633,0x31806a01d00b8058022),(933,3547457),(1941,0x3701b20d704c81d8086038),(2769,14362787959),(2713,0x30417e0350130090046014),(1713,0xb605400e4050019),(2317,0xc105782a41480a0),(1837,0x2900c105a8140092043),(2349,0x3f41c20d805e81d00aa04301c00dc06a032),(1925,0x6d03041360990490214086034),(661,0xd082000fa07402e015408803c),(845,2064501),(2113,0xb404d824c0ec04302080e006e019),(769,0xea06082f415c09d),(1817,0x7d03b018406e035),(1813,68727396376632),(1809,68727396114488),(3197,0x4001f40b805502080e006a014),(2393,70374583181365),(365,2793781),(69,3383639),(3125,0xe507102cc15a0a9),(329,0x6082c013e099),(1617,0x2a013208904381840a2028),(2209,0x1c20df06b8270136092),(137,0x2ac07602b810c06e01f),(917,0xe505a8250112085),(77,2547993),(1445,85770296369245),(457,0x6082a414c088),(3229,0xfa06c0308154070014),(885,0xe505a82c8128085),(2677,70376663457817),(169,0xc105082640c001e),(1429,0x7a03a81c80c105f02f016a0a8),(3085,0x720358150056),(1365,0xfd07a03941780bb),(753,0x7e83941820bf05a82a0140028),(681,0x3a0154086038010006402c014),(2473,0xb504c825410c023),(3181,0x7e02700c205d),(2841,0x3f016e09904b824810807c),(1349,0x7203580ac029),(2521,0x5b0200070023),(2377,0x18007d03b0184086037),(1685,0x1a00c1050024411c088),(2809,15772221481),(73,3383607),(1329,0xe406d0338198064),(1729,0xe106f03601920a0),(2933,0x4001d80c205c02b814803e019),(1049,3350793),(2289,0xe507103841b00b50548284132043),(1881,0x5b0260100043),(2461,0xe505b82d4132085),(3061,0x720358190056),(1277,0xc105e02c014009f),(1413,0x1c80d80648318110084),(717,0xe0054026412e07602f01700ae05202080e4050016),(569,3121493),(249,0x1b20c004c8180090040),(1629,0x17c07282d413208504001f40e805c),(1605,0xea06082f016a0a0),(1709,0xb405400e4050019),(9,0x1c20dc06d035814209b04c810c082037),(2353,0x3f01c20d804081d80e806202a814808804301c00dc06a032),(953,0xf4072838819a0c9),(1997,0x3841b40c104e026c132092),(1209,0x7d03b01d0082038),(3057,70376663474229),(2101,0xfd07603941820ad),(929,0xea06082f416a0b1),(3033,0xc906082a414c099),(2569,0x16808003e81d8070023),(777,0x3d01b00b50590280132085),(2441,0x3f41e80ec075039416a0a90520264090023),(2901,0xe505e02dc16a0a9),(273,0xea06082e81620a9),(313,0xd7064831c124084),(1597,0x7e83d01ca0bc),(1965,0x15607083701b40a004281d80ae043),(3121,0x1ca0c705b82d4152099),(129,0x5500fa074030815c0aa014),(2785,0x7602f015c0aa038010007c032014),(1897,0xc003b0184086037),(1541,0x2ac15406b02a00e805e02e0154092028),(1421,0xd8068032418c085),(2485,0x6b02dc1520a704f026c130097),(1305,0xf405e02dc16a094),(2325,0x19a0b00500274122088),(2561,0x19209f04c82040fa023),(881,0x70830416c0b504c81f0072029),(353,0xea05f82e81620a5),(2657,0x7e83d019a0bc),(2493,0x9a02dc16809903e81d8070023),(3133,0x1f80b404c01f00aa015),(61,0x26805501e00dc06a019),(2133,0xe00600260086037),(2185,0x7503901b40d704c821c090043),(941,0xd605b0278130097),(1005,0xfc07683901980ac),(549,0xb003a81820bc05b82a4138099040015c0aa023),(1889,15301419075),(3193,0x1e80e506082d41640ad),(401,0xa104e82640c0040),(2781,0xe006d0338198060),(2189,0x1fa0c105e82d00c2055029010c070037),(197,0x7603a01780ae0550290118088014),(449,0x9e049021810801e),(1689,0x64830416e0a8050026412808604282000ec07403081780b805702a814806a028),(2753,68727396114485),(1109,0xb60490218108036),(3261,0x1d80c105e02b414808c),(2365,0xa904c8248112043),(2873,0xe10648318152099),(1437,0x1c80d205902a014a09604a021810808003e81d00d406503081780b8055021010407c028011008003e011),(2925,0x3841880c00548264090040),(825,0x3f41820b70540264122028),(641,0x2000fa06c02e0154070014),(1125,0x9c049021810801c),(2117,0x2a80740290110086014),(1385,0x58010007d03081780aa020),(49,0x70837018a0ac05082680fa074036015408603801b808003e019),(985,0x1f80b604e010407a036),(109,0x7602f015c0aa038010006402c014),(1001,0x66032018a084),(2649,0x26c13407e83e816808103b0154070023),(1589,0xb505402040c2028),(2893,0x4600ae03801a807c03a019),(1829,0x1fa0ea06f83741b40d704f026c124085),(1497,0x1b00c905a8280132085),(1801,0xfd06082f40c205202180e006a032),(213,0xd904c81800ac048),(1133,0xea06d0338198085),(2049,0x1b40c1050826c132092),(2213,0x3f41c20de04e8260086037),(2537,0xfc02080e006e023),(2789,0x7602f015c0aa04101c007c032014),(1525,0x1b00a704c8258128087),(2949,0x2f015c0700370130080032014),(281,0x37813e09d04d026412c08e),(809,0xc105f02bc14e0a0),(2665,0x7e83ec1c20bc04f026412e09402a80d4046015),(1705,0x72838816a0ad),(2085,0x1c80da06082d413609403e810c06e019),(1201,0x7083701b00cf),(1913,0xc003e81d8086038),(581,0x31a11802a8108070029011008003e019),(1653,0x3801a20c9060028413c09c),(1917,70377133318199),(713,0xb604f015c032017),(1645,0x1d40b5054028012808503081780b805702a8100050016),(1481,0x70832417e0a80500264072028),(897,0x1c20d806082d816a09904401f406c029),(2129,0x7e83a81c20da06c0274136085),(1777,0x15403e81840aa043),(1121,0xb40490218108034),(1217,0x6082c015e0a0),(1297,0x7e83d01780ad),(1969,0x18008002b8154086037),(817,0x1d40c105e028013e091),(305,0x7603a0184082038),(1765,70374448889911),(2705,0x2fc16c0350130090046014),(1985,0x7203841ba0d805a8280086037),(1845,0xe106f03701ae0c9),(1361,0xc105f02f013e091),(2037,0xe006e83681820b5059026c13209604a024c10c07402e0154086037),(2061,0x1680a904c810006801e),(2637,0x3f41f40e106e0280132023),(2281,0x3841b80c105a8274134094),(3137,0x2040ec074030815c0aa038010006402c014),(2457,0x3f41f40f4075037017e0ae),(517,0x8003e81e80e806102e0140078020),(2845,0x3a81c20c105e02d4132094),(521,0x2ac15408c01d80e806a032015c0aa04201c006402c014),(1101,0xfc049021810807c),(2857,0x72831015a0a9),(2977,0x8002b815406e019),(1657,0x22c0e006883241800a8050827007202800c005c024006),(3101,0x1ac09e04c025c12a086),(2009,0xab028013209404401d80ae043),(2497,0x7e83841be0d8067033017809d04c82580ac023),(1237,0xc005b02600c2043),(2409,0x1ca0b505902a4132093),(2793,0x1d40b705982b01520a7),(3093,0x2f808003e81b00b803c),(2945,0x6082bc1520a0),(981,98966247514153),(1073,0x71824810c084),(1677,0x3041500a104c82000ec07403081700ae055029010808003901a00a0044018),(2965,0x720380150060),(657,0x5f010007d03a01700a603c),(1613,0x2ac05e02b815406e01f),(345,8590385205),(1473,0x58010006102f015408201d),(225,3416405),(997,0x72033018a084),(381,3514709),(485,0x3841be04302080e006e035),(373,0xfd05a8274136093),(425,0xe106d836014009b),(2621,0xe10648310152099),(2337,0x6d0338198043),(893,0x2000fa07703601700aa044),(913,0x1e80e506202d4148094),(2673,0x66032018a0a5),(901,0x7182f016a0a4),(397,0xe506082d4152088),(1489,0x6c032416a0a8050026412c028),(421,0xe106c034013e099),(2137,0x26c09904b8158070023),(669,0x26805501c00d4046019),(709,0x26c03e01c00dc04c016),(2029,0x9a01d00aa03c01c00d406401d),(2089,0x3f41820b504d825010c043),(2737,0xbc05c02b815402c014),(3205,0x1f80e5066830014009d04a024411008003e81e80e805c01e00e006a032),(2221,0x7e010c082037),(2929,0x8003b01840b8057029010403e016),(1273,0x3401920b00500274122085),(3029,0xfd070837419c054),(2397,0xd70648280132087),(1681,0xb005581d40c905a82a014009c04b022010e08404001d80c205c02b8148080028),(597,0x2000fa05c02a810406a019),(2065,11275116611),(3269,0xe40490218108049),(2625,0x5501c20b405482640f807b02a8148046014),(2593,0xdc03e01ec0c8023),(2981,0x1ca08003e81840aa04101f00e006a030),(2697,98964636885027),(833,0x1820bf04c00e4052018),(2405,0xe505b82d4148094),(2013,0x1c20d9060826412808503b01700aa043),(2605,0xaa03f41820b705a02a413205502900f4072023)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem commonOk : (fits4 (runProg 6 (evenMask 217) (sShared,get4 sShared 0) pShared).1 commonOut) = true := by rfl
set_option maxRecDepth 524288 in
private def sNeg : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 0x8003b01840bc05c02b814808c020) (l 0xea05e82d415c09d) (l 0x1c20d8060826412c094) (l 0x58010006102e015c08201f)) (n4 (l 0x1d80e5064831c148089) (l 0x1e80e406c02a013a09904b00e4068028) (l 0x6a02d013809804201d00b8058022) (l 0x30416e0a904c82040fa023)) (n4 (l 0xe006f833013e060) (l 0xa002000fa04101d80e004001f) (l 0x7e830416a023) (l 68725986746409)) (n4 (l 0x5800fa06102f015408201f) (l 0xf4072838815a0a9) (l 0x1c80d8064831812a088) (l 1105927))) (n4 (n4 (l 0x1780ae05502080dc06a01f) (l 0xfd07a037017609b) (l 0xaa030414209902a814806a023) (l 16980418748)) (n4 (l 0xfd07d02f0092043) (l 0xe506082ec16a0a9) (l 0x7083241500a004c8250072028) (l 0x1ae0d00648318132091)) (n4 (l 15301419043) (l 0x7e83b40c8023) (l 0x3841680a104c82000ec023) (l 0x1c20dc06d03601820a004d826410c05702a8118088043)) (n4 (l 0x8003b01d0082019) (l 0xa002000c204101f00f007001d) (l 0xea06082dc1660b1) (l 1105927))) (n4 (n4 (l 3514711) (l 0x3420ea06082dc14007d02a814806a023) (l 0x1d80bc05c02b815402c014) (l 0x1fa0bd0308154086037)) (n4 (l 0x758304162028) (l 0x3601820b5054026412c09204301840a2028) (l 0x7e83701780ad) (l 0x7503841bc0dc06d028010c043)) (n4 (l 0x5b02d0072029) (l 3416373) (l 0xb403e81840ba034) (l 0x8003b01d006e019)) (n4 (l 0x4d00e805301e00e006a014) (l 0x1b00b5054028013209404281840a2028) (l 0x3f41820bd0308154086037) (l 1105927))) (n4 (n4 (l 0x23005701b8064028008) (l 0x16e0b404c825c108034) (l 70376663482403) (l 1105927)) (n4 (l 0x1d00ae05502180dc03a019) (l 0xb005682a4110085) (l 0x3a81820be05b829c14009f04e826412c087) (l 1105927)) (n4 (l 80273342496852) (l 29139407183893) (l 0x7e83b01b80bc) (l 1105927)) (n4 (l 0x7283341920a4) (l 0x332042011004800c004) (l 0x1ac0c90630310130088) (l 1105927)))) (n4 (n4 (n4 (l 0xdc06001f00c8040) (l 0xfd06082a413a099) (l 0x3a81b40d7066032418e084) (l 3514649)) (n4 (l 0x13407503741b40c1050026c12a09203a00e006a032) (l 0x15402e0154088014) (l 0x2a013209704981840be028) (l 0x2ae0e106e036814009b04c82180ec052022010c082038)) (n4 (l 68725986746393) (l 0x8002180dc06a019) (l 0x1c20c905a82a413a099) (l 0x46007003500f8074032016)) (n4 (l 0xea06082f416a0ae) (l 0x1b00b7054026412e08003081700aa028) (l 0x3901c20c005a82a413207d03b01d00c005702a8148080037) (l 1105927))) (n4 (n4 (l 3514721) (l 0xfa05702180dc03a019) (l 0xd60490218108056) (l 0x3901b00d70648248110084)) (n4 (l 0x72831015a0a4) (l 0x7e83b4092043) (l 0x8003b01840bc05c02b8148040016) (l 0x6082dc1520a0)) (n4 (l 0x5840c205502080e006a01d) (l 0xa80490218108028) (l 0x15009c04c0154050015) (l 0x7e83d01b80bc)) (n4 (l 0x1480708344086019) (l 0x16a0a804c825010a06102e8154072028) (l 0xc10548290132085) (l 1105927))) (n4 (n4 (l 0xe505a82a4128093) (l 0xe106e03681b00d7063828013c09b04b825010c043) (l 0x75030417e0ac) (l 0x7083641920a004f81d80e8052023010c06e019)) (n4 (l 0x3d01820b50588284134043) (l 0x1ca0b705a826412e023) (l 0x7c03701a8098048014) (l 0x19803e01ec0b403a)) (n4 (l 0x7083601900c104f027013609202180e0032016) (l 0x6102d816a09904a822406c029) (l 0x2d8168074030815c082034) (l 0x1f80b6052827010007d02e015406c035)) (n4 (l 0x2ac07602f015c0aa016) (l 0x6840f407603a01880a4032) (l 0x3701b40d7060828013609904301d8086038) (l 1105927))) (n4 (n4 (l 0x7e03d01800bf05a82c8138094) (l 0xda0670330130018) (l 0x70837c198056) (l 1105927)) (n4 (l 12953551023) (l 0x3b01d00bc05c02b815402c014) (l 0x68418209904081840aa043) (l 1105927)) (n4 (l 0x13606b01d80700370190098046019) (l 0x6f835c08601e) (l 0x9a83a816e09903e81d80e805502900e006a023) (l 1105927)) (n4 (l 0xea06d0338198093) (l 0x7e0300102061) (l 0xfd06082c013a099) (l 1105927)))) (n4 (n4 (n4 (l 0xaa01d00b8043) (l 958531) (l 0xc1050826410007d02b815406a023) (l 0x7e03b41c808d)) (n4 (l 0xe506b02040ec074031014808c04301b80d4064019) (l 0x2f015c0aa03801b8080032014) (l 0x8003b010c06a019) (l 0x75030416e0b3054829c132023)) (n4 (l 0x9a02840e805502000d806a0320140090046018) (l 0x1c20d8066832411008003e81d80bc05c02b81540a403c) (l 0x6082f81520a0) (l 3416445)) (n4 (l 2793753) (l 0xfa06102a810406a019) (l 0x1500a704b8254108028) (l 1105927))) (n4 (n4 (l 0x3f41ca0e106482d4080023) (l 0xe106f035c1920a0) (l 0x1b00a004e026411008703e8154086037) (l 0x1fa0b705a82a4128085)) (n4 (l 0x5540e803c01c00d4064014) (l 0x13c05c02b8154086037) (l 0x6c030415009904b025005001e) (l 0x1d40c105f82d4140094)) (n4 (l 0x8003b01d0082029) (l 13422321705) (l 0x980490218108018) (l 0x7182d4148094)) (n4 (l 0x720320150028) (l 0x30413208703e8184086037) (l 0x1820b505402040c2028) (l 1105927))) (n4 (n4 (l 0x26807401b80d4048014) (l 0x30416c0a1030015c032017) (l 0x66824810c084) (l 0x1d40da067033018a0a5)) (n4 (l 15302459476) (l 0x1c007603a0104070023) (l 68725986754615) (l 0x70836419209a03b010c06e019)) (n4 (l 0x312042011004800c004) (l 0x7e83941b80d006002d015209c) (l 0x1b00a004c8250122085) (l 80273342496835)) (n4 (l 0xe506c02a013a09904b80e4068028) (l 0x2a807402f816c0aa014) (l 0x76037419a0b0) (l 1105927))) (n4 (n4 (l 0x3841ba0da060826c132095) (l 3547417) (l 0x7503041740b1) (l 1105927)) (n4 (l 0x15007d03b0184086037) (l 0x7e83941b80bc) (l 0x7e83d01d80bc) (l 1105927)) (n4 (l 0x7e83701820b5) (l 0x63824810c084) (l 0x7e83e81ca0dc) (l 1105927)) (n4 (l 0xb805702a810c06e01f) (l 16980418780) (l 0x5b0260082039) (l 1105927)))) (n4 (n4 (n4 (l 0x39416a0b00548264128043) (l 0x3f41c20dc06c03341780a0) (l 0x70835c1920a0) (l 0x2a807d02a814803a014)) (n4 (l 0x7083241820b604f0274130097) (l 0x62824810c084) (l 0x19e0be050027c12c091) (l 0x4001f40f406102f00d403e01d)) (n4 (l 0x1e80e505e02ec16a0a9) (l 0xf407582d4152064) (l 0x17c07282d415009904b82000fa074030817c0b8028) (l 0x1a104001f40f407403281700aa052)) (n4 (l 0x8003e81e80e806c03081780b8020) (l 0x3a81820bd05a829c14009f) (l 1105927) (l 1105927))) (n4 (n4 (l 0x9e0480104042019) (l 0x3f41f40f407601d00aa05201c00d4048014) (l 0x1e80c105a82c813a099) (l 0x3a81c20dc06c0324140087)) (n4 (l 0x7d03b01d00c2038) (l 0xe006c030016a09e04e026412c085) (l 0xc80490218108048) (l 0x9e04c0184082021)) (n4 (l 0x1c80e106e0274132023) (l 0x6d0338198054) (l 8389140535) (l 0x9a02d0046019)) (n4 (l 0xfd07d03841ac07603a01540a4046022010c06e019) (l 12080554068) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7e83a816a0ae054029c128086) (l 0xc105b82c015e0a0) (l 0x628294124086) (l 0x5b0260072035)) (n4 (l 0x4001f40ec06102b815403e019) (l 0xd605b0200082035) (l 0x1ae0c9054826412c094) (l 0xd8050026412c085)) (n4 (l 0x7e839416a09d) (l 0xea06082f016e0a0) (l 0x16c0b40400154070034) (l 0x38016a0a804a0174072028)) (n4 (l 0x1b40c105f82e8136092) (l 0xb705802a4132087) (l 1105927) (l 1105927))) (n4 (n4 (l 0xb604001d0086038) (l 0x7203841820bc03a01700aa03801b808c032014) (l 0xea06082dc14009d) (l 0x6002d0072019)) (n4 (l 0x30417e0b405081f4046019) (l 0x2f01760b505702b013e09d) (l 0x15602f015c08c016) (l 0x7603841920b0)) (n4 (l 0x6c02d415009d04c825c12806102a8104072028) (l 0xda06082a4136099043010c072037) (l 0xc205a826412a086) (l 0x6082f01520a0)) (n4 (l 0x74030815c082038) (l 0x1c20da06c032414009f04e826c10e043) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 98967322140813) (l 0xfd07502f415c09d) (l 0x3f41c20dc04e026c13208702a810c03a015) (l 0xb7054829012e087)) (n4 (l 0x2ac05702a811806e01f) (l 0x2f016a0b005682a4142099) (l 0x5b02a0082039) (l 3400001)) (n4 (l 0x7d82d4148094) (l 0x1b00a004e8264110085) (l 0xe106d836019209b) (l 0x5b02d0082039)) (n4 (l 0xc505b826412e084) (l 0x1e80c105a82c815a0a9) (l 0x2a0132092048822410c028) (l 1105927))) (n4 (n4 (l 0x1b40c105e82d4136092) (l 0x3f01c00c003e015c0aa037) (l 0x7681f00c8054) (l 0xfd07a03941c40a4)) (n4 (l 0x15609b01d80ae03801b8064012007) (l 0x2a80fd06082d015209903081540a4023) (l 0x7e83941780bb) (l 0x3941980c805802b4152099)) (n4 (l 0x1e80c105a82b4140094) (l 80273342496803) (l 0x7083781b20c9050010c06e01f) (l 0x7502fc16e0ac)) (n4 (l 0x8003b01d006e029) (l 0x33a07603a01ac0a4032) (l 0x3601920a004c8258128091) (l 1105927))) (n4 (n4 (l 0x16e0a90538248108023) (l 3252483) (l 0x1fa0f4075030417e0bc) (l 0x26807401e00dc06a014)) (n4 (l 0x1800bd05a82b808001c) (l 0xfd06082d4140094) (l 0xd3054024c0ac028) (l 0xc005400e406a028)) (n4 (l 0x3b01940bc05702a80dc06a019) (l 0xf407283841b80a102180dc052019) (l 0x75030416a0a0) (l 0xe106e83681a2043)) (n4 (l 0x13401e00dc06a014) (l 0xc105a82c4134043) (l 0x3081540a403c01c00d406401d) (l 1105927))) (n4 (n4 (l 0x3841820bf0538264072029) (l 0x2ac0e106e0368140086042015c086037) (l 0x1c20df06c830413c09b049010c06e019) (l 1105927)) (n4 (l 0xe00490218108060) (l 70376663851064) (l 0xfd07d03d01820bc05d0274132043) (l 1105927)) (n4 (l 0xfd075030417e0b5) (l 0x33006a02d0138098042) (l 0xdf066030013e040) (l 1105927)) (n4 (l 0xbe053828013e09a04b024011e086) (l 0x3f41d40c105d02b814009f) (l 0x3601820b50540274132028) (l 1105927)))) (n4 (n4 (n4 (l 70374583345208) (l 13422460969) (l 0xab035815006102a80a003e016) (l 0xe106e0360140043)) (n4 (l 0x17c07282d412808504001f40e805c) (l 0x6c02d415009903080a004201d) (l 0xe1050810c072037) (l 0x64026012008a042011004800c004)) (n4 (l 0x2ac15408c01d80e806a032015c0aa04201c00dc032014) (l 0x3a81c20dc06c0280136087) (l 0x2b815408c03801b8080032014) (l 0x1e80e405e02ec16a0a8)) (n4 (l 0x6c032418c0b5054829412a088) (l 0x8003a01840bc05c02a8148040014) (l 0x1fa0ec06e02d8086039) (l 1105927))) (n4 (n4 (l 0xd705a827c13a093) (l 0x15406c035816e0a805002640e806102f81700aa028) (l 0x58010006102f015404001d) (l 0x1c80e006b82b014a09904a02100ca060)) (n4 (l 0x4600ae03801b8080032014) (l 0xf405a82c815a094) (l 0x6082a014209904001840bc05c02a814806a028) (l 0xda0670330180040)) (n4 (l 0x7e833417809d) (l 0xdc06082d40f8043) (l 0x7e83d01c009c04d82480c2055022010c034019) (l 0xea07283841bc0d806082d4140043)) (n4 (l 0x7582d8072029) (l 0x11902e0154088014) (l 0x3f41d40e106e03041780a004e8264128023) (l 1105927))) (n4 (n4 (l 0xe505e02d4152094) (l 0xe106f03701b00c9) (l 0x6c032416e0a80500274132028) (l 0xc105a82b4152088)) (n4 (l 0x1800b605a02000c205c02b80dc06801f) (l 0x3b015407c03701a8080032016) (l 0x30417e07402e015408603801b8074032014) (l 0x4001f40b805501e00d4048014)) (n4 (l 0x7a03040c205702a810c06e019) (l 0xd8066832418c088) (l 0xfd05b82d413a094) (l 0xea06d0338198087)) (n4 (l 0x3841ba0db03b010c082038) (l 0xb70548290132087) (l 0x13405e82700e805501a80c8048023) (l 1105927))) (n4 (n4 (l 0x5580ec057029011806e019) (l 0xfd075030417a0b1) (l 0x37817c0bb050027c13a096) (l 1105927)) (n4 (l 0x7e837018208003b0154086037) (l 70376529256489) (l 0x7a03601840c105a8274132097) (l 1105927)) (n4 (l 0x7082840fa07603a010c07001e) (l 0x4001f40b805501e00e006a014) (l 0x2ae0c906302a013c08804001d00c205c02b81540a4028) (l 1105927)) (n4 (l 3449141) (l 0x7603941880a4) (l 0xfc07002d00ba034) (l 1105927)))) (n4 (n4 (n4 (l 0x15602b810c06e019) (l 0x1d40e106082c015809f) (l 0x4001840b805702900dc03e01d) (l 0xe5071032416a085)) (n4 (l 0x50410007d03b81d00b803c) (l 0xb404e0154032015) (l 0xda05d0278136097) (l 0xb404e02600aa015)) (n4 (l 0x1c00b605a02600fa034) (l 0xe805c02a80f8070037010007c032014) (l 0x26805501b80d4048019) (l 0x8003e81e80e806102f0170078020)) (n4 (l 0xbc05702a8118088014) (l 0xc105d828013a09b02b810c06e019) (l 0x17c0aa02000fa07402e0154078014) (l 1105927))) (n4 (n4 (l 0xd7063821c090043) (l 0x16e0a804c825c108028) (l 0xd605b02000e8038) (l 13422600259)) (n4 (l 0x1f80ed07503901a20ac) (l 70376663457833) (l 0x1680a104c8180080034) (l 0xb404001d8046019)) (n4 (l 0xda06b0338198056) (l 0x1c00b602a810c082019) (l 0x1c20da050826c132092) (l 0x26803c01c00d4048014)) (n4 (l 0xe106c035c19e0a0) (l 0x26807d01b80d403a019) (l 0x2a806102a814806a01d) (l 1105927))) (n4 (n4 (l 0x7202d806c029) (l 0x10007d02a80e006a01d) (l 0xd805b82cc1500a7050026412c028) (l 0x1ac0a804f01840be028)) (n4 (l 0x2a807d030815c0aa014) (l 0x3f01ca0c005a82a4138094) (l 16980025517) (l 0xc005400e4050019)) (n4 (l 0xe106c032418c088) (l 70374448881689) (l 0x1f40ca05502080f803a019) (l 0x3841b80da06c035c1a609b04c825010c043)) (n4 (l 0x7e03801ba09c) (l 98961885650996) (l 0x2a807402e016c0aa044) (l 1105927))) (n4 (n4 (l 0x3d01ca0e206082f815a0a0) (l 0xe106c0324188088) (l 0x6740f407603a01880a4032) (l 1105927)) (n4 (l 0x6482a014009904a02000fa07403201840bc05c02b81540a404802100f006e028011007402e012) (l 0x7e037c1b00c906302d41520a404c82540f8055) (l 0xfc05b01840ba036) (l 1105927)) (n4 (l 0x1f80d704c825c10807c) (l 0xfc05e82d015e09c) (l 0x3f41f40f407502e816a0ae) (l 1105927)) (n4 (l 2810197) (l 0x38418c0c00548264090040) (l 0x3a81c20da0688330192087) (l 1105927)))) (n4 (n4 (n4 (l 0xe106c032414009f04e826c10e043) (l 1474677) (l 0x9b01d80ae04101c00dc06401f) (l 0xfd06c03241500a004c8104072028)) (n4 (l 0x3f013209704902100f8036) (l 0xe506402f016a0a9) (l 0x2a807d02b815403a019) (l 0x1d40d006082fc16e0ae0500274122088)) (n4 (l 0xe40490218108064) (l 0x2dc1660a80538224108028) (l 0xc00490218108040) (l 0x1fa0ea06e02fc16e09d)) (n4 (l 0x13407e83e81e80e105a0154070023) (l 0x16808003e815404601d) (l 1105927) (l 1105927))) (n4 (n4 (l 0x76033c1920b0) (l 0x17c0aa02000fa07403601700aa044) (l 0xc004f0240042019) (l 70376663556149)) (n4 (l 3547423) (l 3547445) (l 0x5b02d0130039) (l 0x7e83e81ca0bc)) (n4 (l 0x16809c04001d80c205c02b80d003e016) (l 0x2ac057029011806e019) (l 0x1b00d00668324110085) (l 0x2fc16e0b5054825c12a023)) (n4 (l 0x1c20dc06d03601ae09b04c825410c043) (l 0x1b80c105a82040c2043) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1b60be04f8274132096) (l 0xfd07d8270136092) (l 0xaa03041500a104c82000fa06102f015406a028) (l 0x5e82d816a0a804f8264072028)) (n4 (l 0x72834019a0b0) (l 0x7602f015c0aa03e01c00dc064016) (l 2548021) (l 0x1fa0e1060827013608702b8154086037)) (n4 (l 0xc105e02c013e09d) (l 0x1b00d705a8280132093) (l 0x6740bc05701c00dc04c016) (l 3547421)) (n4 (l 0x1b00c104f826412c088) (l 0x4d80ae03e01c00dc06a01f) (l 1105927) (l 1105927))) (n4 (n4 (l 0xea06d0338198043) (l 0x760394188025) (l 0x7e83941c40a4) (l 0x7202000ec038)) (n4 (l 0x5e02d4112085) (l 0xc105e82d40f801c) (l 0xfc06082bc138035) (l 0xe505a82a4132093)) (n4 (l 0x7e83701780b5) (l 0x15602f015c0aa016) (l 0xfd06082d4150028) (l 0x3a015408603c01c00d4064014)) (n4 (l 0x8003b01840b8057029007c03a016) (l 3121461) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 3121473) (l 0xe106e0324140099) (l 0x1fa0fa07083781b805502180dc06a019) (l 0x1f807603a010c082038)) (n4 (l 3547447) (l 0xe805702180dc03a019) (l 0x7402e01540a4038010006402c014) (l 0xea070837c198087)) (n4 (l 70376529256473) (l 0xfb07503041620a9) (l 53330810773559) (l 0x70030016c043)) (n4 (l 0xea06082fc15809f) (l 0x6082fc06c01e) (l 0x1d40de06e028013e09d04d026412c094) (l 1105927))) (n4 (n4 (l 0x3f41c209d04c015c086037) (l 0x1ae0c905a82a4132093) (l 0x1ac0a104c81800ac040) (l 0x38416c0a104c81f40aa043)) (n4 (l 0x1c8098032015406a015) (l 0xd705a8268132093) (l 0xaa03f41c20dd05a01540a4023) (l 0x74030815c082037)) (n4 (l 3350811) (l 0x1ca0d80680324110085) (l 0x2000fa074030815408203c01c00d406001f) (l 0xed056027011a084)) (n4 (l 0x5f010007d03a017008203b) (l 0x1c20d905b0264072029) (l 0x2c015606483041500a004e022010e08404001d80c205e02e015c0a4028) (l 1105927))) (n4 (n4 (l 0x68410007d030815408803c) (l 0xc005a0260080039) (l 0xe106082f8178099) (l 0x30a042011004800c004)) (n4 (l 0xf405e02d4164085) (l 0xfd075030417a0ae) (l 0x3601920b704c825c110084) (l 0xbc05a82a413a085)) (n4 (l 0xf405e02dc16a0a4) (l 70377133236265) (l 0xe505b82d4152094) (l 0xb605400e406a028)) (n4 (l 2892117) (l 0x2a807d02a814806a01d) (l 0x1e80e50710320148095) (l 1105927))) (n4 (n4 (l 0x6402d00ca034) (l 0x15403a01700aa043) (l 3449173) (l 1105927)) (n4 (l 0x1fa0b404e8264072023) (l 0x3d01840bc05a8250112086) (l 0x288064026012008a004) (l 1105927)) (n4 (l 0xfd07d038416a09d) (l 0x7402e01540a402000c8058028008) (l 0x6c02dc15009904b8184050021) (l 1105927)) (n4 (l 0x1800b604001f4080019) (l 0x1f60e106d03041740b605a02c015a09b04c02040fa07603a01880a404301c00d4064019) (l 0x3a81c20da0688338198043) (l 1105927)))) (n4 (n4 (n4 (l 0x58410007d03281700aa038) (l 0x7e02000ec038) (l 0x8003e81d00d806102e0140078020) (l 0x3f41b80a004e826c086040)) (n4 (l 0x4d80ec04101f00dc06a026) (l 0x5e02d4148094) (l 0x3580ed04001f40b803c) (l 0x1e80e505a82a4128093)) (n4 (l 0x4600aa0380148080032005) (l 70376529338423) (l 0x69824810c084) (l 0x3a81c20d8068031c18a0a0)) (n4 (l 0x9b01d8070037019009803e019) (l 0x4d00aa04101c00d406401d) (l 68725987008568) (l 1105927))) (n4 (n4 (l 0x6082f81780a9) (l 70377133244471) (l 15301509161) (l 0xaa04d81fa0c105482640f807b03b01d00c005502900e006a023)) (n4 (l 16845750444) (l 0x13007d03b01d00c405502900d4064023) (l 0xab04e01b20c906082a014209902f00e4068028) (l 0xe1060827c12c08e)) (n4 (l 0x6d0338198023) (l 70376663482421) (l 0x6082a4148088) (l 0x6002d8072019)) (n4 (l 0x4dc0fa07603a015c0aa03701a80c8048023) (l 0xa002000c204101f00e0060019) (l 0x10007d03a017008203c01c00d4060020) (l 1105927))) (n4 (n4 (l 0xce053824011e086) (l 0x6b426c11a08401d80b405202400e006e028010806402c014009802400c004) (l 0x1fa0fa07a03701820b5) (l 0x1e80e505e02dc16a0ad)) (n4 (l 0xfd07502f416a0ae) (l 0x26c07601f00e006e023) (l 98966247579705) (l 0x7503941b40c105a8290136094)) (n4 (l 0x2a807d02b815403a014) (l 0x6082dc15009903081740aa028) (l 0x4001f40c205e02a80d404001d) (l 0x31806a01d00b8058022)) (n4 (l 3547457) (l 0x3701b20d704c81d8086038) (l 14362787959) (l 1105927))) (n4 (n4 (l 0x30417e0350130090046014) (l 0xb605400e4050019) (l 0xc105782a41480a0) (l 1105927)) (n4 (l 0x2900c105a8140092043) (l 0x3f41c20d805e81d00aa04301c00dc06a032) (l 0x6d03041360990490214086034) (l 1105927)) (n4 (l 2064501) (l 0xb404d824c0ec04302080e006e019) (l 0xea06082f415c09d) (l 1105927)) (n4 (l 0x7d03b018406e035) (l 68727396376632) (l 0x4001f40b805502080e006a014) (l 1105927)))) (n4 (n4 (n4 (l 70374583181365) (l 2793781) (l 3383639) (l 0xe507102cc15a0a9)) (n4 (l 0x6082c013e099) (l 0x2a013208904381840a2028) (l 0x1c20df06b8270136092) (l 0x2ac07602b810c06e01f)) (n4 (l 0xe505a8250112085) (l 85770296369245) (l 0x6082a414c088) (l 0xfa06c0308154070014)) (n4 (l 0xe505a82c8128085) (l 70376663457817) (l 0xc105082640c001e) (l 1105927))) (n4 (n4 (l 0x720358150056) (l 0xfd07a03941780bb) (l 0x3a0154086038010006402c014) (l 0xb504c825410c023)) (n4 (l 0x7e02700c205d) (l 0x3f016e09904b824810807c) (l 0x5b0200070023) (l 0x18007d03b0184086037)) (n4 (l 0x1a00c1050024411c088) (l 15772221481) (l 3383607) (l 0xe406d0338198064)) (n4 (l 0xe106f03601920a0) (l 0x4001d80c205c02b814803e019) (l 3350793) (l 1105927))) (n4 (n4 (l 0xe507103841b00b50548284132043) (l 0x5b0260100043) (l 0xe505b82d4132085) (l 0x720358190056)) (n4 (l 0xc105e02c014009f) (l 0x1c80d80648318110084) (l 0xe0054026412e07602f01700ae05202080e4050016) (l 3121493)) (n4 (l 0x1b20c004c8180090040) (l 0x17c07282d413208504001f40e805c) (l 0xb405400e4050019) (l 0x1c20dc06d035814209b04c810c082037)) (n4 (l 0x3f01c20d804081d80e806202a814808804301c00dc06a032) (l 0xf4072838819a0c9) (l 0x3841b40c104e026c132092) (l 1105927))) (n4 (n4 (l 0x7d03b01d0082038) (l 70376663474229) (l 0xfd07603941820ad) (l 1105927)) (n4 (l 0xea06082f416a0b1) (l 0xc906082a414c099) (l 0x16808003e81d8070023) (l 1105927)) (n4 (l 0x3d01b00b50590280132085) (l 0x3f41e80ec075039416a0a90520264090023) (l 0xe505e02dc16a0a9) (l 1105927)) (n4 (l 0xea06082e81620a9) (l 0xd7064831c124084) (l 0x7e83d01ca0bc) (l 1105927)))) (n4 (n4 (n4 (l 0x15607083701b40a004281d80ae043) (l 0x1ca0c705b82d4152099) (l 0x5500fa074030815c0aa014) (l 0x7602f015c0aa038010007c032014)) (n4 (l 0xc003b0184086037) (l 0x2ac15406b02a00e805e02e0154092028) (l 0xd8068032418c085) (l 0x6b02dc1520a704f026c130097)) (n4 (l 0xf405e02dc16a094) (l 0x19209f04c82040fa023) (l 0x70830416c0b504c81f0072029) (l 0xea05f82e81620a5)) (n4 (l 0x7e83d019a0bc) (l 0x9a02dc16809903e81d8070023) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1f80b404c01f00aa015) (l 0x26805501e00dc06a019) (l 0xe00600260086037) (l 0x7503901b40d704c821c090043)) (n4 (l 0xfc07683901980ac) (l 0xb003a81820bc05b82a4138099040015c0aa023) (l 0x1e80e506082d41640ad) (l 0xa104e82640c0040)) (n4 (l 0xe006d0338198060) (l 0x1fa0c105e82d00c2055029010c070037) (l 0x7603a01780ae0550290118088014) (l 0x9e049021810801e)) (n4 (l 0x64830416e0a8050026412808604282000ec07403081780b805702a814806a028) (l 68727396114485) (l 1105927) (l 1105927))) (n4 (n4 (l 0xb60490218108036) (l 0x1d80c105e02b414808c) (l 0xe10648318152099) (l 0x1c80d205902a014a09604a021810808003e81d00d406503081780b8055021010407c028011008003e011)) (n4 (l 0x3841880c00548264090040) (l 0x3f41820b70540264122028) (l 0x2000fa06c02e0154070014) (l 0x9c049021810801c)) (n4 (l 0x58010007d03081780aa020) (l 0x70837018a0ac05082680fa074036015408603801b808003e019) (l 0x1f80b604e010407a036) (l 0x7602f015c0aa038010006402c014)) (n4 (l 0x66032018a084) (l 0x26c13407e83e816808103b0154070023) (l 1105927) (l 1105927))) (n4 (n4 (l 0xb505402040c2028) (l 0x4600ae03801a807c03a019) (l 0x1fa0ea06f83741b40d704f026c124085) (l 0x1b00c905a8280132085)) (n4 (l 0xfd06082f40c205202180e006a032) (l 0xd904c81800ac048) (l 0xea06d0338198085) (l 0x1b40c1050826c132092)) (n4 (l 0x3f41c20de04e8260086037) (l 0xfc02080e006e023) (l 0x7602f015c0aa04101c007c032014) (l 0x1b00a704c8258128087)) (n4 (l 0x2f015c0700370130080032014) (l 0x37813e09d04d026412c08e) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 0xc105f02bc14e0a0) (l 0x7e83ec1c20bc04f026412e09402a80d4046015) (l 0x72838816a0ad) (l 0x1c80da06082d413609403e810c06e019)) (n4 (l 0x7083701b00cf) (l 0xc003e81d8086038) (l 0x31a11802a8108070029011008003e019) (l 70377133318199)) (n4 (l 0xb604f015c032017) (l 0x1d40b5054028012808503081780b805702a8100050016) (l 0x70832417e0a80500264072028) (l 0x1c20d806082d816a09904401f406c029)) (n4 (l 0x7e83a81c20da06c0274136085) (l 0x15403e81840aa043) (l 0xb40490218108034) (l 1105927))) (n4 (n4 (l 0x6082c015e0a0) (l 0x7e83d01780ad) (l 0x18008002b8154086037) (l 0x1d40c105e028013e091)) (n4 (l 0x7603a0184082038) (l 70374448889911) (l 0x2fc16c0350130090046014) (l 0x7203841ba0d805a8280086037)) (n4 (l 0xe106f03701ae0c9) (l 0xc105f02f013e091) (l 0xe006e83681820b5059026c13209604a024c10c07402e0154086037) (l 0x1680a904c810006801e)) (n4 (l 0x3f41f40e106e0280132023) (l 0x3841b80c105a8274134094) (l 0x2040ec074030815c0aa038010006402c014) (l 1105927))) (n4 (n4 (l 0x3f41f40f4075037017e0ae) (l 0x8003e81e80e806102e0140078020) (l 0x3a81c20c105e02d4132094) (l 0x2ac15408c01d80e806a032015c0aa04201c006402c014)) (n4 (l 0xfc049021810807c) (l 0x72831015a0a9) (l 0x8002b815406e019) (l 0x22c0e006883241800a8050827007202800c005c024006)) (n4 (l 0x1ac09e04c025c12a086) (l 0xab028013209404401d80ae043) (l 0x7e83841be0d8067033017809d04c82580ac023) (l 0xc005b02600c2043)) (n4 (l 0x1ca0b505902a4132093) (l 0x1d40b705982b01520a7) (l 0x2f808003e81b00b803c) (l 1105927))) (n4 (n4 (l 0x6082bc1520a0) (l 98966247514153) (l 0x71824810c084) (l 1105927)) (n4 (l 0x3041500a104c82000ec07403081700ae055029010808003901a00a0044018) (l 0x720380150060) (l 0x5f010007d03a01700a603c) (l 1105927)) (n4 (l 0x2ac05e02b815406e01f) (l 8590385205) (l 0x58010006102f015408201d) (l 1105927)) (n4 (l 3416405) (l 0x72033018a084) (l 3514709) (l 1105927)))) (n4 (n4 (n4 (l 0x3841be04302080e006e035) (l 0xfd05a8274136093) (l 0xe106d836014009b) (l 0xe10648310152099)) (n4 (l 0x6d0338198043) (l 0x2000fa07703601700aa044) (l 0x1e80e506202d4148094) (l 0x66032018a0a5)) (n4 (l 0x7182f016a0a4) (l 0xe506082d4152088) (l 0x6c032416a0a8050026412c028) (l 0xe106c034013e099)) (n4 (l 0x26c09904b8158070023) (l 0x26805501c00d4046019) (l 0x26c03e01c00dc04c016) (l 1105927))) (n4 (n4 (l 0x3f41820b504d825010c043) (l 0xbc05c02b815402c014) (l 0x1f80e5066830014009d04a024411008003e81e80e805c01e00e006a032) (l 0x7e010c082037)) (n4 (l 0x8003b01840b8057029010403e016) (l 0x3401920b00500274122085) (l 0xfd070837419c054) (l 0xd70648280132087)) (n4 (l 0xb005581d40c905a82a014009c04b022010e08404001d80c205c02b8148080028) (l 0x2000fa05c02a810406a019) (l 0xe40490218108049) (l 0x5501c20b405482640f807b02a8148046014)) (n4 (l 0xdc03e01ec0c8023) (l 0x1ca08003e81840aa04101f00e006a030) (l 98964636885027) (l 1105927))) (n4 (n4 (l 0x1820bf04c00e4052018) (l 0xe505b82d4148094) (l 0x1c20d9060826412808503b01700aa043) (l 0xaa03f41820b705a02a413205502900f4072023)) (n4 (l 303139) (l 0x5f82dc14e097) (l 2023635) (l 0xc105f02f01600a0)) (n4 (l 14161240211) (l 3342661) (l 0x7e03900f8064) (l 15101206733)) (n4 (l 13758931085) (l 92919001325701) (l 88521357631641) (l 1105927))) (n4 (n4 (l 0x7203580c8056) (l 0x16c09e04c025c124086) (l 1204243) (l 1105927)) (n4 (l 0xce057027811e086) (l 3375433) (l 12214255651) (l 1105927)) (n4 (l 14362001443) (l 0x7e82f417609d) (l 0x23002000c8058028008) (l 1105927)) (n4 (l 0x4d80ec03801b80c804c016) (l 3825655861) (l 16577650871) (l 1105927)))) (n4 (n4 (n4 (l 14832771277) (l 0xce057027812008f) (l 0x648264112087) (l 0xd8050026412c094)) (n4 (l 0x7203800c8060) (l 34636696870935) (l 3211543) (l 12885737536)) (n4 (l 2056379) (l 0x6082f416a0ad) (l 0xfc07003741b40cc) (l 16980549813)) (n4 (l 3309933) (l 10201423896) (l 98966247473176) (l 1105927))) (n4 (n4 (l 4765048839) (l 3326251) (l 14966989007) (l 1925327)) (n4 (l 7315693637) (l 4362543129) (l 0x7202700c801c) (l 3244363)) (n4 (l 0x7e03800f8060) (l 47830433718291) (l 1122313) (l 6778593321)) (n4 (l 0x6b827c12e093) (l 0x5e8274136095) (l 3260715) (l 1105927))) (n4 (n4 (l 0x230038010006402c014) (l 909419) (l 1286173) (l 0x5b82bc14e087)) (n4 (l 16040730831) (l 10134560903) (l 3309863) (l 53330676293649)) (n4 (l 0x7503901c60c2) (l 14966972575) (l 3457357) (l 12953575599)) (n4 (l 35738356244511) (l 85771570872336) (l 0x230038010006402c008) (l 1105927))) (n4 (n4 (l 0x6c83441920c5) (l 68726792429645) (l 0x5e82d415a09d) (l 1105927)) (n4 (l 0x6b03200ac048) (l 53330676293657) (l 14027448463) (l 1105927)) (n4 (l 1007699) (l 12080472116) (l 7852433461) (l 1105927)) (n4 (l 46732801187861) (l 4362543157) (l 3342687) (l 1105927)))) (n4 (n4 (n4 (l 52231030448159) (l 0x6f83641ae0c7) (l 0x5f010007d03d01d00b803c) (l 52232909938719)) (n4 (l 35737416622121) (l 3408183) (l 0x70828413e099) (l 0x2c008003081700a0020)) (n4 (l 1925293) (l 0x1600a00488238118088) (l 0x2c008003081780b8020) (l 14027399313)) (n4 (l 0x7202d80c8036) (l 0x7e837419a09d) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6002d0080034) (l 3539325) (l 88520954912905) (l 1925155)) (n4 (l 86871082516496) (l 0x6b826412e087) (l 15772418144) (l 1695949)) (n4 (l 0xba04f0270136092) (l 3416479) (l 97318121824421) (l 1925187)) (n4 (l 11074084997) (l 0x7002600c0018) (l 1105927) (l 1105927))) (n4 (n4 (l 15906513101) (l 0xe106f03701b00d0) (l 3825655833) (l 8658067553)) (n4 (l 12819226791) (l 0xfa07b03b81bc0be) (l 1925295) (l 6107603027)) (n4 (l 0x5b02b814e086) (l 0x2a807402e0154088014) (l 12148170899) (l 5839151123)) (n4 (l 11275124776) (l 14362132566) (l 1105927) (l 1105927))) (n4 (n4 (l 3195163) (l 12214501430) (l 0x1bc0be050027c12c08e) (l 88520954929289)) (n4 (l 15973843152) (l 0x68832418a089) (l 548899) (l 15906513073)) (n4 (l 0x64027809001e) (l 0x7202d00c8034) (l 0x7002d00c0034) (l 15772155968)) (n4 (l 0x7703b01a00b0) (l 0xda05d027813809b) (l 1105927) (l 1105927)))))) (l 1105927) (n4 (n4 (n4 (n4 (n4 (l 0x1ec0de06c035c1a40c6) (l 0xb404c0254124084) (l 1499191) (l 47834058006599)) (n4 (l 974903) (l 14967038111) (l 0xfd07d03d01d80dc) (l 835651)) (n4 (l 0x6c8344192089) (l 0x2a807402e01540a4044) (l 12953460909) (l 98966650126366)) (n4 (l 99517413531813) (l 0x6b02600ac018) (l 16040714439) (l 1105927))) (n4 (n4 (l 16040714415) (l 14967070879) (l 0x68832418e0c5) (l 0x1dc0be05802bc14c08e)) (n4 (l 0x50010004101f00f0070020) (l 13087473688) (l 0x6082f81780b0) (l 0x7e82f415a09d)) (n4 (l 55531042086981) (l 10403111059) (l 14430134419) (l 12953575607)) (n4 (l 0x64831c18a089) (l 0x2bc05f02d015809c01e) (l 0x7a82d414a095) (l 1105927))) (n4 (n4 (l 53331750363153) (l 16040714415) (l 0x5f00fa07a03a01b00b803c) (l 0x6082fc17a0b1)) (n4 (l 0x6c83441920c7) (l 8389615707) (l 16040845503) (l 0x7202600c8018)) (n4 (l 96216999387271) (l 99516071190675) (l 843817) (l 3359079)) (n4 (l 35736342700049) (l 3506485) (l 1384489) (l 1105927))) (n4 (n4 (l 3187075) (l 15906250925) (l 1007723) (l 1105927)) (n4 (l 3449251) (l 0x7e02400f8010) (l 8389615675) (l 1105927)) (n4 (l 0x6082fc16e0af) (l 44531361882121) (l 15101206673) (l 1105927)) (n4 (l 0xf407603941c40a4) (l 2056315) (l 0x6c826412e095) (l 1105927)))) (n4 (n4 (n4 (l 68725987057693) (l 12953460905) (l 3383707) (l 14832738501)) (n4 (l 0xe106f03701b00a0) (l 10603749406) (l 1728691) (l 4899512329)) (n4 (l 0xcc056027011a084) (l 12819325111) (l 3162443) (l 0x7283341920c5)) (n4 (l 35737953558553) (l 12013756563) (l 12214689846) (l 1105927))) (n4 (n4 (l 0x5700f806002e816809801c) (l 98966515908636) (l 53330676293663) (l 32437673631771)) (n4 (l 16912449643) (l 1958123) (l 11074183301) (l 92918464454789)) (n4 (l 3482023) (l 0xd80648318188088) (l 3285391) (l 4630585349)) (n4 (l 1941613) (l 87421443301511) (l 0x1bc0a004f826812c08e) (l 1105927))) (n4 (n4 (l 15772057652) (l 0x4780bc02000f806802c00e) (l 0x18004081f00c0040) (l 0x700364190098)) (n4 (l 4362543159) (l 0x6b833c1920c7) (l 0xb404e0254124084) (l 6778560549)) (n4 (l 0x6082f417609d) (l 99517145063557) (l 6107619411) (l 1597547)) (n4 (l 15973843120) (l 1220629) (l 0x50010004101f00e0060020) (l 1105927))) (n4 (n4 (l 0xd8068032418c088) (l 0x7002a00c0028) (l 15101321423) (l 1105927)) (n4 (l 47832446984211) (l 16980484325) (l 95118293082253) (l 1105927)) (n4 (l 12819325083) (l 3539285) (l 0x1780a004e826812808c) (l 1105927)) (n4 (l 0x45006801c00c0054024004) (l 0xe106f03701a00a0) (l 0x2ac07602b814808c016) (l 1105927)))) (n4 (n4 (n4 (l 0xbe05b82c814c096) (l 53328528744465) (l 0x6b834c18e097) (l 0x6482a4112085)) (n4 (l 0x7e82f416a0ad) (l 876643) (l 0x6402a0090028) (l 0x7d03d81bc0be)) (n4 (l 0x1b80bc050027412808c) (l 0x60828413e09d) (l 12819341499) (l 2023603)) (n4 (l 0x1bc0be04f826812c08e) (l 0x1a00b0050024411c088) (l 0x17c0a004f826812c08e) (l 1105927))) (n4 (n4 (l 0x6482a4122089) (l 0x2900500248118088008) (l 0x7282d41520a5) (l 0xf605f02dc14c096)) (n4 (l 10469269532) (l 0x67832418e087) (l 96768366002340) (l 0x6402d0090034)) (n4 (l 8389566517) (l 53332690001999) (l 0x27c03f01d00d805c01e) (l 0x4d80ec03e01c00dc064026)) (n4 (l 0x7a83b41ca0c5) (l 99516339658901) (l 55531042021381) (l 1105927))) (n4 (n4 (l 827465) (l 70922862583841) (l 92919873962120) (l 15033262176)) (n4 (l 0x5b026006c018) (l 1007667) (l 0x18c0a604b0238110087) (l 0x1ac09e04c025c124086)) (n4 (l 0x7e02780f801e) (l 0x64027009001c) (l 835668) (l 0x6b833c18e087)) (n4 (l 0x1dc0de068033c18c08e) (l 95119098552453) (l 16040845519) (l 1105927))) (n4 (n4 (l 0x1d80dc068033418808c) (l 0x7282d415a0a5) (l 3318163) (l 1105927)) (n4 (l 12013723795) (l 0xac04e024011a084) (l 0x6c826412a089) (l 1105927)) (n4 (l 3424537) (l 0x6b02700ac01c) (l 1630279) (l 1105927)) (n4 (l 92918464454791) (l 5839167571) (l 0x6b82dc132097) (l 1105927)))) (n4 (n4 (n4 (l 15771828248) (l 0x7b03b81bc0be) (l 12953575611) (l 3375485)) (n4 (l 14967087323) (l 0xd804c8258128088) (l 35737953558581) (l 0x7282d414a085)) (n4 (l 0x1b00d00648318188088) (l 88521357615255) (l 0x70834419a0c9) (l 35737416622097)) (n4 (l 0x67827c11e087) (l 0x70837c1b20d1) (l 1105927) (l 1105927))) (n4 (n4 (l 0x5f828413e09b) (l 0x1ec0be05b82c814c096) (l 0x5b82a414e087) (l 827433)) (n4 (l 70926889394241) (l 0x640300090040) (l 0x6002a0080028) (l 0x1ac0b604f025c124086)) (n4 (l 12885778496) (l 34638307647519) (l 565315) (l 7986798679)) (n4 (l 0x7e83b41ca0ad) (l 0x7e02d80f8036) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7e83b41ba0bd) (l 0x6f835c19e09f) (l 3825639465) (l 843877)) (n4 (l 0x2a00600288138090010) (l 70922862583869) (l 68723839311901) (l 3473749)) (n4 (l 1237015) (l 86871619387416) (l 0x7282a414a085) (l 0x1f40f607a03881a40b2)) (n4 (l 0x1bc0be050027c13408e) (l 417827) (l 1105927) (l 1105927))) (n4 (n4 (l 3219847) (l 0x6082c415a0a9) (l 0x61024810c084) (l 0x9c04c0254124084)) (n4 (l 2072827) (l 99516071190661) (l 1794253) (l 1532077)) (n4 (l 745551) (l 0x5b826412e087) (l 0x7002400c0010) (l 0x6f836c1ae09f)) (n4 (l 11879653521) (l 16577847519) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 0x7e83b41ca0cd) (l 84122371432583) (l 0xa004c8258128088) (l 1056825)) (n4 (l 2023639) (l 0x648244112085) (l 3293511) (l 1204357)) (n4 (l 0x1c20de06e03601a00a0) (l 55531042054213) (l 10469818396) (l 11879686309)) (n4 (l 0x7003641ac0c8) (l 88521357598865) (l 0xf405e02d4164094) (l 1105927))) (n4 (n4 (l 0x6082c4152091) (l 97318121808009) (l 3408153) (l 47832447049751)) (n4 (l 3959873587) (l 0x1f40de06e036c1a409a) (l 3539297) (l 86321394720901)) (n4 (l 0x708284132091) (l 2056439) (l 12819243183) (l 15906480269)) (n4 (l 4362543145) (l 3408193) (l 14027432137) (l 1105927))) (n4 (n4 (l 33538930286613) (l 13221666949) (l 0xda05d0270136092) (l 83572547584016)) (n4 (l 68725718556701) (l 0x4980cc02e014009c044006) (l 0x6b827c132097) (l 16846119067)) (n4 (l 0x5b02a006c028) (l 1597542) (l 1794243) (l 0x708304142099)) (n4 (l 85772107743256) (l 0x1a00b0050024411c08c) (l 98967321215016) (l 1105927))) (n4 (n4 (l 1581121) (l 15906611405) (l 46732801155093) (l 1105927)) (n4 (l 35738356211743) (l 15033172035) (l 12684992677) (l 1105927)) (n4 (l 7315529805) (l 0x7083641ae099) (l 7986667575) (l 1105927)) (n4 (l 0x6d827c13a09b) (l 9663963152) (l 2056403) (l 1105927)))) (n4 (n4 (n4 (l 96218610196615) (l 13422461000) (l 68723839311917) (l 70925010329633)) (n4 (l 12819292335) (l 0x6c8358190098) (l 0x66827412208d) (l 3178773)) (n4 (l 11879686289) (l 1056887) (l 3825655849) (l 1433647)) (n4 (l 8389566549) (l 99517413499013) (l 52231030431767) (l 1105927))) (n4 (n4 (l 0x2d806d035019009802c) (l 12080144436) (l 68725987057749) (l 14362173526)) (n4 (l 99516339626131) (l 15906676941) (l 0x6d8274136093) (l 11879686313)) (n4 (l 13087408144) (l 14967038159) (l 2056437) (l 0x1800a104f0270130090)) (n4 (l 0x1ec0d806b834818c096) (l 70926889361469) (l 0x5f82dc166097) (l 1105927))) (n4 (n4 (l 0x7502e815c0ac) (l 16912449620) (l 1532079) (l 1925347)) (n4 (l 3277151) (l 0x4d00e803c01c00d4064014) (l 0x7003200c0048) (l 0x1800bf05d02d815c09e)) (n4 (l 1204359) (l 1859779) (l 0x6b02780ac01e) (l 0x5d827c136093)) (n4 (l 0x50008203e01e00e0060020) (l 0x7203000c8040) (l 0x23003800c8058028008) (l 1105927))) (n4 (n4 (l 0x7e83841ba0cd) (l 56630687883271) (l 0x600260080018) (l 1105927)) (n4 (l 11745419407) (l 10000343173) (l 15906676909) (l 1105927)) (n4 (l 0x7202780c801e) (l 35736342732817) (l 35737953542169) (l 1105927)) (n4 (l 0x70837c1b20a1) (l 0x1c00c00508278138090) (l 0x4d80ec03e01b80c804c016) (l 1105927)))) (n4 (n4 (n4 (l 4228243495) (l 0x7002700c001c) (l 6913040425) (l 958515)) (n4 (l 46730922074117) (l 53332555767837) (l 958517) (l 0x6b827c12e087)) (n4 (l 1433773) (l 688163) (l 7315497029) (l 3825541145)) (n4 (l 1531963) (l 0xb00548298148088) (l 16980484269) (l 1105927))) (n4 (n4 (l 0x4d00e803801a80c8048014) (l 12885426211) (l 0x1ec0de06c035c18c096) (l 11208302727)) (n4 (l 2072701) (l 10201382936) (l 0x6d82ec13e09b) (l 16980549861)) (n4 (l 16040452263) (l 745549) (l 0x2300380100064028008) (l 15101206735)) (n4 (l 0x6082f41760b5) (l 1794139) (l 1859763) (l 1105927))) (n4 (n4 (l 12685025453) (l 92369580261406) (l 3326271) (l 3178861)) (n4 (l 8657838145) (l 16912449571) (l 3293509) (l 2056411)) (n4 (l 33538661785629) (l 0x7002780c001e) (l 0x6082c415e0a9) (l 10469531676)) (n4 (l 95118293049477) (l 16912449638) (l 3506487) (l 1105927))) (n4 (n4 (l 0x5b82bc1520a7) (l 0xf407603941c40c4) (l 0x5b826412e093) (l 1105927)) (n4 (l 6376005711) (l 0x6082f41620a1) (l 0x6002d8080036) (l 1105927)) (n4 (l 4764917767) (l 0x1fa0fa07a03b01b80bc) (l 7315496973) (l 1105927)) (n4 (l 1810525) (l 0x640260090018) (l 1646665) (l 1105927)))) (n4 (n4 (n4 (l 0x5d827c13a09b) (l 0x7003641ac098) (l 3211649) (l 0xf405e02d41640a4)) (n4 (l 5436448837) (l 15033172003) (l 0xf605f02dc164096) (l 0xe006e836819809c)) (n4 (l 0x6d82ec13a09b) (l 1859683) (l 0x6b82dc12e093) (l 0x5b827c132097)) (n4 (l 5436448781) (l 0x1bc0be050027c134096) (l 1105927) (l 1105927))) (n4 (n4 (l 16845856923) (l 68725718605909) (l 0x648264112085) (l 16040730801)) (n4 (l 97318390276241) (l 0x70837c1b609f) (l 15906218149) (l 0x1a40b204d0258128093)) (n4 (l 14698602707) (l 0x6b02400ac010) (l 3288702989) (l 13356032135)) (n4 (l 0x5f82dc15e09f) (l 0x7b82dc14e097) (l 1105927) (l 1105927))) (n4 (n4 (l 4228341787) (l 0x5b024006c010) (l 15033172052) (l 0x1e80bc05a82c8148094)) (n4 (l 0x5b027806c01e) (l 35737416572945) (l 0x70830414209f) (l 974951)) (n4 (l 68725718556749) (l 3391829) (l 0x4d007803801a80c8048014) (l 99516339626117)) (n4 (l 0x7002d80c0036) (l 0x60828413e091) (l 1105927) (l 1105927))) (n4 (n4 (l 3178833) (l 0x2a807402a8148088014) (l 0x2ac07602f015c0a4046) (l 18144022470681)) (n4 (l 9463472261) (l 0xfd07d03d01b80bc) (l 1007735) (l 14161191059)) (n4 (l 0x60828413a091) (l 1253401) (l 1728595) (l 92369177608216)) (n4 (l 3825639449) (l 10603487262) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 3277119) (l 12953575583) (l 1105927) (l 0x1a00b00488238118088)) (n4 (l 0x6d82ec136093) (l 0x6b03000ac040) (l 1679437) (l 3440961)) (n4 (l 87420906365063) (l 0x6082f81600a0) (l 88521223381137) (l 974905)) (n4 (l 35737416605713) (l 0x70837c1ba0d1) (l 0x6082fc1760b7) (l 1105927))) (n4 (n4 (l 0x1b00a004c8258128088) (l 0x5980ec06e033818808c026) (l 0x27c04001f80e805c01e) (l 10200834072)) (n4 (l 1613893) (l 0x7d03d81dc0be) (l 70376663973944) (l 11879702695)) (n4 (l 0x7e03000f8040) (l 0x640240090010) (l 0x1f80c005e82e815809c) (l 0x6b832418e087)) (n4 (l 86322065875085) (l 11208417415) (l 35736342749213) (l 1105927))) (n4 (n4 (l 10201096216) (l 0x76839418a0a5) (l 974899) (l 843849)) (n4 (l 0x70837c1b60d7) (l 0x708304142091) (l 12550824091) (l 15772074038)) (n4 (l 86321931657349) (l 0x70828413a091) (l 0x6082fc1620a1) (l 2007251)) (n4 (l 0x6082f416a09d) (l 974935) (l 16040583343) (l 1105927))) (n4 (n4 (l 92919001325703) (l 1958095) (l 0x6f82fc13e09b) (l 1105927)) (n4 (l 13422362691) (l 0x2c008003081780b8050) (l 0x7e830417a09d) (l 1105927)) (n4 (l 0x1900a8048022410c084) (l 7852564565) (l 0xd80680324188088) (l 1105927)) (n4 (l 16040452239) (l 87421711769747) (l 0x5180cc04e024011c084006) (l 1105927)))) (n4 (n4 (n4 (l 1859795) (l 12819325087) (l 0xda04f0270136092) (l 3178845)) (n4 (l 0x6082c415a091) (l 53330676293661) (l 16040714383) (l 0x2c006102f01700a0020)) (n4 (l 0x70828413a099) (l 974931) (l 13221601413) (l 1925222)) (n4 (l 16846135515) (l 16040960177) (l 47830433718279) (l 1105927))) (n4 (n4 (l 13355901063) (l 0x7003000c0040) (l 14967070935) (l 876646)) (n4 (l 876628) (l 581699) (l 12214648886) (l 0x1b80bc04e826812808c)) (n4 (l 3408215) (l 35736342749201) (l 12685107379) (l 4228243471)) (n4 (l 18143888220177) (l 0xf405a82c8148094) (l 0xb00548298148088) (l 1105927))) (n4 (n4 (l 10604077086) (l 53332689936415) (l 14027448519) (l 3195211)) (n4 (l 35737416605737) (l 4228259887) (l 0x60027808001e) (l 98965710602256)) (n4 (l 3375457) (l 92369446043676) (l 1925315) (l 15101206729)) (n4 (l 0x204042011004800c004) (l 0xd6067031c184086) (l 3391797) (l 1105927))) (n4 (n4 (l 0x6b82dc13e097) (l 2023669) (l 0x60828413a099) (l 1105927)) (n4 (l 92919001391241) (l 13422608456) (l 876611) (l 1105927)) (n4 (l 1794255) (l 3375445) (l 1368103) (l 1105927)) (n4 (l 12282405043) (l 68723839311931) (l 14362001492) (l 1105927)))) (n4 (n4 (n4 (l 0x1b80bc050027413408c) (l 0x6b82dc12e087) (l 18144022437905) (l 0x70837c1ae0cf)) (n4 (l 0x5e82ec16a09d) (l 0x4d00e803c01a80c8048014) (l 56628540137479) (l 1826911)) (n4 (l 0x70837c1ba0d9) (l 10603888670) (l 53332690001951) (l 0xd8050026412c088)) (n4 (l 0x1f80c005e82e81680ac) (l 88521357631633) (l 47832447000599) (l 1105927))) (n4 (n4 (l 0x6b826412e093) (l 15101321435) (l 3293521) (l 0x5b827c12e093)) (n4 (l 1482805) (l 0x25406a01d00b8058022) (l 13422362659) (l 1941739)) (n4 (l 46730922074131) (l 1024117) (l 6375989319) (l 3506497)) (n4 (l 0x70837c1ae09f) (l 0x7083741b20d1) (l 1695939) (l 1105927))) (n4 (n4 (l 0xf605f02dc1640a6) (l 0x2a807402e01540a4014) (l 0x66832418a085) (l 3277149)) (n4 (l 1543675923) (l 0x5b827c12e087) (l 12550840499) (l 3350935)) (n4 (l 0x6482a4132089) (l 15101321375) (l 15101321431) (l 1269787)) (n4 (l 53328528777241) (l 0x5e828413a09b) (l 0x7e830417a0ad) (l 1105927))) (n4 (n4 (l 3408225) (l 1302559) (l 16980598971) (l 1105927)) (n4 (l 0x7e83841ba09d) (l 1187857) (l 0x7083741a20a1) (l 1105927)) (n4 (l 1630403) (l 15772221512) (l 13422649416) (l 1105927)) (n4 (l 4899528713) (l 15973613744) (l 10403094675) (l 1105927)))) (n4 (n4 (n4 (l 0x7282b41520a5) (l 1876069) (l 35736342732825) (l 0x70837c1a20a1)) (n4 (l 70926889492541) (l 7315693605) (l 12282388627) (l 0xea06d03381980c2)) (n4 (l 11611185293) (l 11275165736) (l 11274616867) (l 2056371)) (n4 (l 0x7e03d41c80b4) (l 0xe405a02b014a084) (l 1105927) (l 1105927))) (n4 (n4 (l 3506557) (l 3359063) (l 16845873339) (l 680003)) (n4 (l 96217938911367) (l 6912794663) (l 11274977320) (l 0x1bc0d806b834818c096)) (n4 (l 14362001475) (l 0x4d00e803c01c00d4064024) (l 11208351879) (l 0x1f80ed07503901980ac)) (n4 (l 8389566565) (l 3691405331) (l 1105927) (l 1105927))) (n4 (n4 (l 2023651) (l 2023607) (l 0x6082fc17a0a1) (l 3691421747)) (n4 (l 811075) (l 1450033) (l 1417261) (l 52232641437727)) (n4 (l 0xd8068032418c0c4) (l 0x7083741b609d) (l 5436416071) (l 70926889607229)) (n4 (l 88521223397525) (l 12819226767) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6b02a00ac028) (l 68725987057755) (l 0x6c832418a089) (l 4094009381)) (n4 (l 84122371432581) (l 0x1ec0de06b834818c096) (l 0xf605b82c814c096) (l 14832853147)) (n4 (l 0xd6064031c184086) (l 1761367) (l 0x6c8284132097) (l 12080431156)) (n4 (l 0x6b02d80ac036) (l 11274838056) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 0x5f82ec16e09f) (l 10134659219) (l 9664512016) (l 13087719478)) (n4 (l 53332690034775) (l 14698569875) (l 0x7d03b81bc0be) (l 0x70837c1ba0a1)) (n4 (l 53328528793625) (l 0x688334192091) (l 2007157) (l 14698569883)) (n4 (l 0x6482a4112087) (l 2007219) (l 0x7e830417a0b5) (l 1105927))) (n4 (n4 (l 0x7e02d00f8034) (l 0xcc056024011a084) (l 16443547829) (l 0x7e02a00f8028)) (n4 (l 14967070931) (l 0x6b02d00ac034) (l 15301640259) (l 0x2ac07602f015c0a4016)) (n4 (l 4630683653) (l 1843297) (l 3825606697) (l 5436416069)) (n4 (l 3457383) (l 14966972615) (l 0xd00648318188088) (l 1105927))) (n4 (n4 (l 3260741) (l 876591) (l 0x50010004101e00e0060020) (l 15772450916)) (n4 (l 0x7083641ae0c9) (l 12819325107) (l 53328528793617) (l 3162411)) (n4 (l 0x5e82d414a095) (l 2751782921) (l 12885450816) (l 15301640276)) (n4 (l 0x708364192099) (l 15301656676) (l 0x5b02d006c034) (l 1105927))) (n4 (n4 (l 3441021) (l 0xe106e03601a00a0) (l 11879702673) (l 1105927)) (n4 (l 12885590080) (l 0x1c00a104f0270130090) (l 92368640737296) (l 1105927)) (n4 (l 88521357615247) (l 15839396016) (l 16040468655) (l 1105927)) (n4 (l 745539) (l 958549) (l 0x4700b803c00e806802800c) (l 1105927)))) (n4 (n4 (n4 (l 0xc105f02f01600a0) (l 0xf407283881880a4) (l 0x7683941c60c5) (l 0x2a00510270130090010)) (n4 (l 0x1b80bc0500274134094) (l 0x4700b803c010007402800c) (l 4630814725) (l 0x6082fc16e09f)) (n4 (l 679987) (l 10469670940) (l 0x7202a00c8028) (l 1318945)) (n4 (l 3359023) (l 12080021539) (l 43432789811215) (l 1105927))) (n4 (n4 (l 12685107355) (l 24740957921293) (l 0x600240080010) (l 53328528777233)) (n4 (l 0xce057024011e086) (l 53332690034719) (l 3211615) (l 3408201)) (n4 (l 30239724216359) (l 56630687899719) (l 0x7e03200f8048) (l 88520954929301)) (n4 (l 0x72832418a085) (l 12953460911) (l 86321931657363) (l 1105927))) (n4 (n4 (l 0x420090028008002400c004) (l 47830836387863) (l 15301640227) (l 0xce064031c184086)) (n4 (l 1712209) (l 0x70834419e0c9) (l 6913024071) (l 0x7e03580f8056)) (n4 (l 1548349) (l 31339772813337) (l 0x6c8284132095) (l 3375413)) (n4 (l 42333143965709) (l 0x608284132091) (l 1564735) (l 1105927))) (n4 (n4 (l 0xd80500264128088) (l 0xda05d0278136092) (l 6241755205) (l 1105927)) (n4 (l 1351717) (l 50029859676187) (l 1409359877) (l 1105927)) (n4 (l 35738221977629) (l 4228358203) (l 96768366002312) (l 1105927)) (n4 (l 0x1800b105702b0150090) (l 0xe106f03601a00a0) (l 0x60027008001c) (l 1105927)))) (n4 (n4 (n4 (l 0xfc06e836819809c) (l 0x7e83841ba0db) (l 46731190542357) (l 0x7203200c8048)) (n4 (l 53328528793629) (l 0x1ec0de06c035c1a4096) (l 12214362166) (l 0x6082f01600a0)) (n4 (l 15906480301) (l 12819226783) (l 15771959336) (l 22541666230281)) (n4 (l 0x5f010007d03d01d00d805c) (l 56630687948871) (l 0x6e82f413a09b) (l 1105927))) (n4 (n4 (l 16980599003) (l 835619) (l 10469859356) (l 96217938927759)) (n4 (l 0x60828413e099) (l 0x70837419a09d) (l 0xae04f024011e086) (l 0x7e02700f801c)) (n4 (l 0x29406a02d0138098042) (l 18144022470673) (l 5704933395) (l 13893165199)) (n4 (l 11879702697) (l 10201235480) (l 0x7d03d81dc0de) (l 1105927))) (n4 (n4 (l 0x6082f81780a0) (l 68723839311925) (l 319523) (l 0x648264122089)) (n4 (l 0x6082f415a09d) (l 0x4d80ec03e01c00dc064016) (l 0x6f828413e097) (l 3473751)) (n4 (l 0x1a00b00500244118088) (l 0xcc04e024011a084) (l 893035) (l 0xfd07d03d01d80bc)) (n4 (l 0x7e02600f8018) (l 0x6c8284132089) (l 0x6082c415e091) (l 1105927))) (n4 (n4 (l 8658067521) (l 16980484301) (l 0x7e82f41760b5) (l 1105927)) (n4 (l 0x5b027006c01c) (l 29139004497941) (l 0x6402d8090036) (l 1105927)) (n4 (l 16577847487) (l 53332555817045) (l 16845889723) (l 1105927)) (n4 (l 0x4d80ec03e01c00dc04c016) (l 96768365985928) (l 68723570810909) (l 1105927)))) (n4 (n4 (n4 (l 1958063) (l 35736342749209) (l 14027448521) (l 87421443301523)) (n4 (l 3211577) (l 3260753) (l 30238650343447) (l 12080283700)) (n4 (l 872488965) (l 95668787273862) (l 598057) (l 0x4700b803c0100074034014)) (n4 (l 0x1f40be05e02ec16409a) (l 1089541) (l 1105927) (l 1105927))) (n4 (n4 (l 16040960209) (l 14027432133) (l 0x7083741b20a1) (l 14832853203)) (n4 (l 1957999) (l 0x70830414209d) (l 12819292319) (l 12550856883)) (n4 (l 2056419) (l 0x2bc06002f816809c01e) (l 0x7e830417a0bb) (l 3154436111)) (n4 (l 12013707411) (l 52228882915351) (l 1105927) (l 1105927))) (n4 (n4 (l 0x23405a01d0078036012) (l 3539287) (l 15301697636) (l 0x70828413e09d)) (n4 (l 86871887822876) (l 97318524493969) (l 0x7003580c0056) (l 15906349229)) (n4 (l 811043) (l 0x5300d805c028013408800c) (l 12953460881) (l 0x4b80dc03e01800bc04c00e)) (n4 (l 70925010329693) (l 1106053) (l 1105927) (l 1105927))) (n4 (n4 (l 13355835527) (l 14967070875) (l 0x7e83741b609d) (l 16912449603)) (n4 (l 688195) (l 15033221216) (l 0x4d00e803c01c00d4048014) (l 15906480325)) (n4 (l 13221568645) (l 0x1c00d10670330190090) (l 10604036126) (l 35738356146207)) (n4 (l 13355786375) (l 0x6c835c192099) (l 1105927) (l 1105927)))))) (l 1105927))
set_option maxRecDepth 524288 in
private def pNeg : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xccc7b44613828a65945da460b87ca08acd2297153659180ea568e1d088637940bd45fbb91205ea2f9caad3a720fe22f5dd351921178e2de895d35b90c2e3ec830d03ba3c44bcc830a8bb737948e69468805725d401544abb20a12aa2e9c4ad23c9172e68691e48b8754348f245bbba4a47922d9d6d523c916aedaa914c8b47471486a459ba38a48322c9d1c52699156ea52855a8b17529453e4583a94a04722b9c1e50ae515ae0c2856a8aa706142a9457b894a15ea2b1d0250ac515eeaac8d7c8ae764d426e456ba84a13722b1c63d3af9156eb6c8ad48aa76c7456a402b87ca00aa269d3ed09a50f2e7b683ca87374ce41cd454b9eda6262065d65501950beec4682fa8007739400142c3b59a0b0a079c31d01e5150e92681408a772ad4bca4533a2ba2c32295d55d0159148e2ea85f480c70c74031451b9a5a1562289c5d53279142e2ea8f348a0753d40984343a9ea0d0a019d235006513eeafe988d256913ce90e8c8d10c913ae158812d106a6912021c04307a23582271c545311a3b92041c0830985136e3da9c6d0145134e5a28f8516ba5cf4d2244cb9e9a4d94a0644c390ca691403e82b089772964e3e44b3b8ea2a52255cb112b3a0c0a1edc3db22ca128ea829df4893725d418143db8d1a0f6a249c52d1efa6792245c2b115290f4e3da845388a60cc21edc3db07a5100ee428402890725d4e44801a88f768347be9ae487b70f6c346846a88e75554025446baa0a6962231cc8d23aa04b422dc7b500360de49fa445392ea0f941168a95089713340aa444392ea2a540aa843b80fa31f2219d8dd23f1010ed2e8c150b0a1882171d4ad136a0b8a1edc3db0085108e2c2801902a9010ea3886a9285a010cc0e9c191a42052484e9c19303a7434b82985909122d649d484511722108c310442baaaa016a1b1ccdd38fa28f445e836288473af460a8f752e2a106c2ca95851e1a1fe4e48441bba6a3f521f1d59d1529104e2fe883c80873a441edc3db031244440219d0d285a104cd8a83e28827104c62c9d0d1dda3054d4a862105622a9454a4413ba1a616438e840ba8fa54145da4043a22274340218e952bc254d41f1c0190c41010ee868c15352a1884a16840336290f4ee269705235a4594a169659068a0f4c02183e3027231f474a840392ea006a1fdd4ad06f50fceaaa800487d719f409643e3a2ca5964a16834507b71ed41b5c975390a0552021d1652cb250b41a287b50b0a0a2c4ba815487a74594b2c942d068a1ed40328a850a7a587438a8c590c421d74386858519aa25d41e9801b02aa15942669a95159a2a544328c1536da3e14d2a987500863554aaa9a1d06d638145e28edd061a3f14d4e88f5204a61946da9105180a1a9414a81c487a72c541a59d592242188411a9a5c8797626462c86211cc21844bae98dd31090f0e0aa926d352a379463e43bb862a35d411243b3894a1a721d5db5122090e8e3e497a4873748940dd926d06f231f21c9c0b539da4fd21c5cafd34b9032e2b2893d0195042e0859d048197032c99a43839aaa69121bdd7b9390a5554d224373af7251b4a4286ac86d768347be9b4486c762945de920086b763747224353a0ba0f721a5cc1502ba5d743104343875a0ee219dcfd502f21c92199d3691659092e12597a486575f74bde4323875a31e203dce8509ba01ec95e431b87da1112185c4c501ea3c141854313885a3c32185cb2d168a41e2181c3e515290beeac6838d0fb90bced7e867c85d70e142e242e3b90a2a5216dca4d12a90b4e67c8d6d12a90b2e5ec87552f790b0e372878485772eb47ee42b3ae6a33e484642abb5b21372151d5dd3ac90a6ea26865c85271c947ea82c885170de4d4a928485073034602427b87f209ace7a42739a7a3da2135cfd5130a0fe205dcb2d01760a12111c22320f1098e29e9b3884b71c44a3c425381ba7592125d74d0201090e3c691fd151908eed528fdc8467137439a890935b108ae1f296dc84470a14008421b898a2f7401297dd20f22cb47f44213af724fd2105c0251479080e102924d02823ee4cba973516ba33e453c41fbac9a07ced568d9c83d76ab47ee41e3943a4ab4546402b8056387490241db887a27b20e9c97527e9072e0d689788387037454641bba67248949fa41b3a04a74120d5c31501d5064eaec81928337066c6bc41a3839a002a0cdc71134f1064e4f680cd10a1014e50280528317587430291212509060ee76914482f725d4936417395aa6d5446c416bb8b244c20b1cba502b701f439241538c0a28c20a5d0e527e9050eeae872529fa5d5409dcaa5026701f4096412b9c3a71d4eae41239a8a1c74426411bb96a73f4e624113b88a5832061c0c30e5a6134d0a87a927f9042e8129864820707940fc40fbb2ca0962079d55501d7725402d40e38bf21c746a640db9f3a35e43889a3481a71b5452e40cb81464f32061d56d0e5a02eed04973481670d140518d6481572e944e640a392ea4bf4936409ba5fa002a049c8153489022ee4a934481073174096407b83ca64d2039c09d174a37e2035cbdd1659018ec2a8b2500b76bd499c90cc80a74c34025c20d14b9010e8d288d534e900ee99c978d2db900ce3ca82bc805756046dc9a85025a08b454a84cd11c9008e1068cad0009006e3da926c802775b471691d91461002e0229c453189000e72e8cc523d9) (q (ReplayFast.packedGroup 6 0x17343cc9051180a255414a83550a826444b4e925904fa68b43d2915936321fcc95843cba1da1fcc7fe81f525ea1eec4d2945d201a15941e58c190aca1fcc7fe81f51e2a4bd47e287bb26a10f2e3f98ffd03ea1eec4d29455129a136c90492e5102a05743f98ffd0f7626940fa9455129a136ccb44823a5ca136c9044813b0b22d640de47f3a5ea1eec4d287f32e1a204c69a8a2910464b94b608a4d079642a4d3c880301d61e8a401c803096a71043dd89a50fe65c3441192e52d82204c69a8a2925ea0f2c85495e9313a3e7452687d328c1200e3dd89a50fe65c3441192e52d824bd44098d35145229341e59a792152200c3d1845319422f9478087bb134a4bd441192e50fe65c34b6088131a6a28a41e590a9149a69e440187a308a6328419e8f3d33f24e74082924519221f4a3d1cb011a0a1e8c96048038ff603ae5289a5538aa1da479e894d273a515408281f501d649121e5c7bb0fe65c34409882325ca2694af4989d25ea34d40ea85350f3241441e58f2517ca34142989861194207d4af687fb041a1ab4e4a87e287971eec4d287f32e1a4bd4409882325ca14d482883cb10061fec53290590fc51fee2b28ea515f21fea1e5c1d538821eec40987f32e1a208c97289a52d8257a4c4e92f51f3a34d452687d30451200e650957908a6100cc2c850d05ba25343d1859903ea0834a429aed14ba42d43bc8ff932ca1b34a1e909d2c19114e2b2987d01aa1fee4a6902890471eec4d2834d10261eec97a87f32e1a482426d8975031a269469a8a4d1c422b844a687b51f3a28d4a2e93f508b6208c85481d50f321fec6508d0530b229940b08fad32ba114c36047fb8ff60e4c79289552bda3f144014823b4aa515441187a303ea50c41c9805a8f4751543d188232611204e3f9970d10264274bc492e51d8a51741e592090f6a2aa424143cb90261fcc3a048138fe65c34bc492e51d8a4bd43dd89a50bc24bd440987f31401208ed2a945514ba07d2409d43d1b2a1fccb86978925ca3b143dd89a518ea3fd4a3a945d136a745470e9c59313a42b4cbc92091c42616493693f508b62994e1e9739282a5cf4c668801129a4e741f48a31102665c23f9c7f33a2120ae82c94308fe76c24e4287bb134a1fcca2e882b32f262744ba86038c06206a3f9dc3d2b227154c2c9b610016633465096bd2faa34d412e98bd129a4e7463e98dd2c8920ae97a87bb134a20ac9ce8f3d0fe607d45b8989d104651544a69c6d0146026c8a4482ba5ea1eeca2e882b313a12ac4d283cb236a34d485481d50f325b24af68fc503ea5ee4be286ad00160c0c21ddced08750f2ed2a83cb05ba25343d1862a87975174255482ba5ea1eec4d290ad104620ac3cc81d534f2041492283cb0fe61f0cca443cbb4aa0b744a694550f4607d440997c506960f2c02d482ba15a576441591b505ba34d44a68f110f4657b4409482b8fe622a2411d0ad2bb251e40ea85350f3241448b495311a6a44a49228a710fe75ee4be287f338a9206e181807d16224a1471a93c090276954a2a81f510175f1452e48038d5a07d23fdc8c927ea77c23f9d7c536c249b40058c6881a7363498680d28fd7176488247bb8f761f8e92299150ef1114e84e87b503421944464801a895772144ba84aa8f771eece8692e524123f6438e970d08a61f6c3da945d12ea17ec55490f91a0a2f9465083930a91114e3ed87b5086a7434e5e8de51552583422981a1292a44b44ba8c7d02a9114ee5e87b50fb65834a2e84528fb742743e9d43d0f9765943bc47c3b8da6d84c2c9c5528724164cae970d19423f64bea92e5347a591400587888f771c74a2e94190f766274c3492e502ba3054588961d2b3a5c347dc849b0a191eeea0c871d0f760b547dc8fd90a1a4b9489482cd28ba057460a8dc9029a04b4a5a897507851eee9408f2528321c74a2e970d25ea67c4a1c8ec51a0a23242b28d3519421434904830d15f2081497281f522026954279815d182a567431047b39d3a142a3d5cf0d1c8a0fb421247a3a8aa08340fa479bb40a1e4edb692948f1742d40024783839a05523bdc5791c99164e29593910b2619623b9d0ad25e91dae93e952c8ec701f462e8a948eb701f454a427b932a09ea3a9c7b50ea50d2ee4a885500b50f2e822839a8a3764b428d454b9eda152c1e5834b2e2a18823a9c1b50145088e172802526ca088a3a5cc5d09851d0e9a4864b04565c54275448ba80a3af4890848a8e774484261473387ca4d24e449a448e570054a6246c392ea7214361940509851c8ec7295051e391c6e40a8c4509865014d9c471384da1634474470b84ca69b2371c9950455024e2a286e301251c0ebdc801a8df771e4b4e46f3b8b2587428846ebb8b258749e046e3940a151236dc3e525fa08345029a448da7721494246cbb8b25874238469baaba1a6a361dc85250a316426146bb954a133419846b3a5fa18aa355d83d0ad607b2351c96500b51a6e8c2865c8d275cf4d9c468b9b7a42542ad80148d0742b4d3c467bb49a03aa339c415274a31e2335c7cd12a9198e39c84248cb7281440a864a8ca7377431d464b841a18aa321c20d140a18aa121c0dd3bca13b4121463b957a51e2319d78d0d5918ae1f29a4483b734043cc81db1659188ea668ea884675374dbc82328c3752347ba8c788957057458884ab01310cce1c6926532ea) (ReplayFast.packedGroup 6 0x226cd10925d10b65474e08889b01a613d44c4885b24ba0814e08951d01a613d4038889bbaa2034e6c686e91b1a75241068d8d01a6226c21a9035190a11ca44dc20d01a63634aaa8473000a2482449d505340905ae1f29cf91066572242dc85b2a3a05ac0ee8cd5186249720b5c85b2a3a4974cfe9411171a05ac4da941d359a71641fe929d115a21ae92e9b0d13fa6fd4808811510d649e4112871d319121ae92e9b0d13fa6fd4808811532ea54741928205383a5394c7a8a2510d629e43cc89ed0fb27534236860a90d70e348348b5d09ea15946c68a5c908756147d2416b909667f2019d0c532d9212edfa9b0d10f748145d2888a90b76fd44fe9b0d39f2216c5c6887b32f220eccfe8b1117da56044da884a90f721ec08a885b171a4974dfa8033115a1084654403390f6045492e8c2090b721ec08a925d040a216c456924124ba21ec08a885b115a6fd44fe9b0d006667f41fe90108067497443d811510b622b49269975040a0dd4a7298f507fa46344f68da51b6a2ba48e49d7511e1216e1fe885b20a2012427a9bf513fa6c340199d4d0f8605accfe47c3a0ba3e748bc830d041a69149944033b7ea27f4e7c92ad0e2a2bf4ea09d6d088a1d34106873a90b73e74dfa89fd29ca63d4e7c8db513da3c9482e9d4d255a11b438a8afd3a8211143a6885a90f7497443d8b8d006622b4e869bf513fa5394c7a8ab51f4a089419e8d8d0e3a13d41fe83951f3a0ec4d5e8bb90f3241444f682091e4a2894584878d33fa1f0cea64033a4ba27f4dfa887b171a743410294e531ea2ad492682251b1a1c7427a83fd072a3e9419e8033177236d446289ed29b23c943ec9d4d0f1a4ab4d72900c806763d455a90512f4a08242b28a25356220542799585006521ee43d88ad13fa210c435888b07fa65e466a82051c3242b47d89799285a1fcc07a8d513a825f54d18488ba53a220ecb29a0490f7218c421486b840a21ac439c7b1115921ae4da820539f2427494e8fb1285a1fcc0a283950aaa64a439d4863840a1ec2421dbf513fa67f442189b5283a71641fe88ad32ea3ee44298f250fb275348da92ad08da4e542229d410e9a73e442dc83b0259214ea7298f539f227b46d28ae9165a14f4ac0884bac9a1cea421d9fd37ea6c3442191311159210ecfe9bf539423ee4cba98f507e120eeeac883380fa13ca3e1c62d061a2642411cf391811114e1a698e881371fccef6809b36910b8eeb686508ff74764c98409b8fe677b404d955087f76a5463e409b81360fec3f99ded136272144ba87fa813751743f99ded22f214343da961d313a335438a8d3518b2026c4d2840312ea1dcc2b2877934aa5554db681f525ea0c3482e8ba087f71fccef6945d136a38748bc850d07f6188422582e287f71fccef691790a1a4bd4e2c989d01362694a2e8d6115fa4db469a894d061a41741fd81f51e2a24f4229910087f7026c4d287f33bda45e41fd850c8ff71ed418887fb08e1026e3f99ded0fda5c3404d91790a1a208c229da550d85026e3f99b493bd91dcee4484f3348a112c15847fba4da0554b20482390464b943f99ded28ba1fecc4e87ed22f25c342869c590f9772144ba881a8ff71fec41192e50fe677b43e5943d0fda45e4b86850d213a100c3da836b1d2a4bd43b98d350e2a11c4188809a8ee71dcc3f99ded0fda5c348bc850d0f6a33543aa90a920ba07543cc853112aa07d42ec946d3892328429e83108f473a5463e40eb8b12206a3fdc7f33bda07c4aa848238fe62b64ef6409b855a3282225d7150895180e28a83f520190a0e6ca8282879720540ae47f38fc61fcc3dd89a525ea0f2cb868fd91f724b942868603013634c2301d45d32f262744ba9c850c05026e286970d25ea3ff40fa8fc5134a026c954970d1ffa07d478a92f51f8a3e7441187fb0de24bd47fe81f510461fec4648ca124ea0dac650927528ba31f422685fa8fb7721493648239ffa07d478a92f51f8a3e74a2e8f252f0a4f144aa8db50f3241440ea91ed28f22e54ae2833d2d3a243441196910fb6253498e939d09a253d4282800b34d11f6ea2e9a3d00164e02411cca12d7a5f5469a825d129a68f400588232c89026e2868ffd03ea2694d2a94551c22253416e9c6d0136200e8fc94f510470eb463e43cb8fe63ff40fa8f1525ea3f147ce87bb134a51740f883cb1e4a54f4bc293c517ca3b146828d35194229344aa8db50f3241440ea84b90fe60f2c79292f51ffa07d47e28f9d0f7626947628d35149a25543cc81d503e2482451a882328f10f2e1e5880325ca482446487b528ba120c3ed8aa8904707d4a2a84db1299200e40187bb134a1fcc0f882d51ffa07d478a92f51f8a3e746f68ff528ea06341cc880307961eec4d287f303e23ff40fa92f50ff6328441191cd0805208e3dd87f310060f2c28687d3134a4bd47fe81f503e21fec65095792372517443a909d2c1a43845548d3510466954a2a92212242253480691f932ba00cc2794823ac3a627429e81f11f8a3e74be68ff528ea0f240f88f151f8a5174950825d317a25342a5939c8ff73f147ce9059201a3a9405a87fb2b51200e3dd9d6087974bd43dd89a51d421fcc7fe81f50f7626941e5880328aa253416e882290070f2ce1e90ed1cfa1eec4d287f303e20b547fe81f51e2a4bd47e28f9d1bda3fd4a3a92a128f200040ea85352b8a))) (q (ReplayFast.packedGroup 6 0x522233dd25d113624ac5c688c333fa21aca8e88cb022a45e4296867b0106289493e852115fa40e44de8e4909ea55541068852810714b49b68083207244346aa881509e602f47de98ed3671020e036936d39f230a48e0965d0ad119ee44d892b171a21aca8e867b15fa01a444d925d12562e3446199fd10d6547433d80831196098247dd465384a1192041cafd1196045429694091fc226f472480f309e919ee92e889b12562e3446199fd10d6547446581150a5a7534a049035114213d4928867a91977434069839520b21c741fe90c107fa034c1ca871d3a1a73e481c98e10f9a2b7446597c890d7497446198b892373c9448d48c392562e3444d88c309ea21ac6c68af92aaa020c6c6852d39f2532447d822490d7230c27a892b171a55544958b8d24ba226c46184f50be204542969cf912d24944435887b09f20ff480888ad126708343a14083b83a11ca43dc52d24a21694325486b8a5a4944dfa88fb21fa06b481a910d3a5269342d2866523f1230e4958b8d24ba230c04883fd12562e34461843507aa60c44958b8d11860f5443583e510f521ae92e818d1f3a24ac5c688c3086a226c29689b5295a7164d6688ad253a21ac19283d50072214cb6e8fa5137a020c07e9a852b01230e4958b8d24ba081444d94e531ea73e455a9d4d07fa3e741c0811536d25474461893313da19246da9a5520a2694451292791f4a7334e9a9d39072a74a40a2884b359a4a72499cb8d07fa75347ce8381022a6da4a8e900911870c947ce820537ea230a495c89b24ba24ace8c811522f208147d899fd12666b344454933a2f208141fe8fb133fa32742969d5529ca52a429484f522f208147d899fd272a73e42549ca1041a4f04dfa964d3a5232b439d44d3932a13ca495d25d113624ac1fe8f9d09ea081426999fd32f23ec419289232a39134e7ce852d09a61f34dfa87c1144a24cc05e965d221924ce1028933252a0d341e54933864a0f2ea8e9bf10795134e102990109a6426410283a909a75604c7a9cf9156a0d34a8e93a12c9a728425a89b523da695439d492ba4ba081444d892b04e1248e1029295285a3ee47fa88ad032a20947ee90c5111524ae1fe820d040a63d4495997933fa0f9449184d31dd224cc67844d3b9f26fd406984d331e124ce57c8f3117da5604e8a8aa10d5a0322495cf9d041a081476099fd252a248ee7c8fb9115a03aee2c80ea923719241fe4913832a56f2485ce950d59240e3b8883c91f714b41ea81ad206a74a4d269d4500b523ce00280b514b905ae429978d09da69143b0485b95fa3e92429c0ed0b4a6912041dcf9010522ee706968891a7297474e86ac9137497444d88d321e222ecea0885311a6547492e889b022a45e442d9cf907fa05ac30c8ab53a9a443481a907520ba16946aa94290c9613d20b5cf9d040a5394c7a8ab507ca1b8418e88a29177234ca8e925d113604548bc82051b62216c469951d10a6226c41c895138b273e41a68b8d07ca22ece968d552b9231740b548bb9ff222ec44048eb87ca1642429d9fd24ba081444d811522f2234c50c456399aa077420848d3a4ba226c08a820511a622b4920888b11a622b4926925d32ea226c08a820506ea63d455a8563048120ee37291d08ac7216c44584d3171a234c456924d24ba65d444d811522f208141ba98f539f20834aaa873b37ca50149d691d133fa3e44aaa820d348a5b7440a89951ff226f49248afd0a722fd4460851289a773e4cbc99fd359a0f9410697d1017a4e5458887631ff11fce4ca8d5909e5234e42d88d32faa75040449d6d221a4c54188909d1115234e42d9cf911a6222cd9848d3817267f492e885b11360454c0c90c51125226e420889b10b64974469942d0fe63782469c8d311364974102885b09a613d41fe92950ac62e34cbc99fd0b8222b4cba883b0fb275349ca8bc1111520eecbc99fd0b8222b4a729cf9156a1924d2a883b10a62c44471c9b53941158ea728ab53a1a7204e869cf90e3a0e54a3e81451fea4a744128c153602169473291951b3a3f544de8aad2e8a1e82269c89b09a60b7442d91b51ff2169405e80b11125134e469889b24ba081442d972082e70ff4e8691b5171a753446dca4d0081234e44d925d10b6234c46d9d4127620ff47ce87cd171a26446da90511b4a2ba4108820506ea63d4e7c99751f7205cc8e48fb133fa034c1ca822121da0814e7c8d1909ea3ff410680950aca4c3426991f091b70ff47ce87cd11a62e344c88db520a20814c7a9cf9156a5f5464288db115a3ee47d899fd01a60e540b9856309ea1f048f68a2534aa74b441d8f888ac73ff404a811b8aaa224e4498ff482e72e3410283fd1f3a1f344c88fb91f6236d41ba98f532ea47246d282110f3a4ed49fc91b505ba7534d368a251ff25c244c680590c9a15346ce83f936422dd441282fd02e63fd408d8ce5097a158a46dce25190a5f541fe8f9d0f9a5264469c3fd0382234c64288ab2001234e0e087cd040a73e4ea0975115ba4fc489c9ccd1195226e420885b24ba0814a8e83253822226c461c8ab11864a52465dc39144a1f0427a9555041a3ef4a648539190a297245dc3d5035a22ea461dcf903ba67f41ea81ad01a60e54e9a9c39117740d47fc87a10b4a22ce4ca91a509e522ae38e88a3872a034ec8a9a049137704492e951d064a081442d94e531ea) (q (ReplayFast.packedGroup 6 0x3e74a828ff50aaa1eec25a8799008227b470c8a4d1e4a67f4ea6900d2a5205cc45698e92a391eee04198f5156a47b4d2a945512ea289497e80a338ea6912465d51d218a3f6445640abb59a02aa08dc95b1e2a13d47fe88a29297020cbe284f51e2a256c4a580831082159455a97c509ea63d4bd284b50f3257d4bc29cf9301a034c1ca871d171a0ff40208e19149a67f4ea69529115a63a4255951c9297210494a892b01a62e3438e839492b721044ad894b010673e408d9d0d2a3a0774cfe8975359a0f945d29ae91f522734902938d2d9a68743b9411b823654740ee99fd359a2e9446581ad10ba74241e582388237020ce7c8975390a30548e0882535fa0f0a4a5c94b12b6046c27a8f15252a0f6c3dd85551145252e4ad811b09ea3c544a59c553a1a54740419cf9252a63a41ed87bb115a1ed484e90c530da120cdbe8fa89297020c6f291cd3a826814c8a85eb0729256e4ad83fc9257020c4ba892a92b763d408d84f5171a2ad478a895b2a3a252c8f684b50f32258c456808329ca236cea691b50c923c94c2c81bd180a38645ac91cd0f9a67f4ea093950635252e08d84f501064014a2a8a251c2225d4e36894a91b7046c27a8f1501065394c7a8ab52d921f646da864912ea721482894552f4a28942b2894b92961da24b1cb8d023613d404198f5156a1ed484e90e112c675348f688db0969256e08d84f51e2a020ca728ab5069a256c45687b5213a258c94a868d1fea431448d8eb492c7020ca2a84db1449256e1a6811b09ea0142491d27527e9252e041926d00163874b669275319a20f437c9d409257020ce7c892a8237046c45140db87ca0dea495c34d32f25474cfe9c85359a206a08dc0832f725f14a72811b21da5654652833d226a24ac5c69c5514ca70f47928515254a75341fe8fa9149a05e406d823934aa24ea495c0832f72519411c892b127713b452e411b823624ec43dd68d2b29254e03a85fa9277020cbe297b91276226e27690b514b924ee0419cf9204208e41b9893b1949020e420808311360782041c08311162e944a9962890e708343ad48db8f32236c1fe408381062e34cfe925d040a21cccfe925d040a020c5c683c133fa49741028083171a6b4443d811539f2252c310954d1246222c030494b9296248e43d811501062e34cfe997919aa49746828be51245254e43d811524ba081404183fd1f3a226c94a942d064a3ee47fa951d115a254c3a487151d8a252e094888a92a7497410283fd1f3a226c94a8fb9115a0c94a8e887b022a7164b0e895338ea4d544a5938892a7497410283fd1f3a226c94a8fb9115a0c94a8e961d38b221ec08a960d06223414491c9233a81252e92e820501060ff47ce87cd11364a547dc88ad064a5474b0e9c59285a3fd443d811539f24f04140898d072a69b42aa826532524484325815d09ea0b74560489b87fa020c5c6925d069a65e4a8e99fd2e02020c5c69979113667f24a1c513000924ee82c85b2879726541fc484b810a1c9243dc87b07f923ee83e8fd490f721ec47d951c90f7020c66448fb81062e3492e9179040a3ec4cfe88fb115a7164e7c852909ea16243e1c20d103523ee0418b8d24ba45e41028fb133fa3e74cba918d07ca77a429e88fa90a713b4479416b87ca3732455cf2114f1230e86c835909e50fae46a9b4d151924ae18a98550471020e92e8083115a49347dc8205252a0ff404188ad249a49747dc9975125608141ba94e531ea1d441fe8083115a493492e8fb932ea24ac5d8889b87ca23eed74888a83870c540e141aba0b22be4e4a88fb0355224e87685ea910752343fc4083810624ac92e88833532224c041925d040a226ca8e83250e527424420888312560fac4618fbc87d74974192909d040a73e4d5686dd025a0fac94a81dd33fa23421f5dcf90662604244dc883125673e4e5480831c2a226c461c26539f236747ea898d2e8a07a244dc89b1e11220e041889b27aa6874441929d1186547484e832139f236747ea93ad22421cec03e8c8d388a18841f548c3a4ba48a442082053022020c9ea8883253a4274e7c8ba51b3a0fe4ace83312781020e041888a90d755544bc41ab80c606ace94408387fa4974495909d010604544359c3d22f2230cd0296cd156a3e74c8a83953a6a54144bc8ff5218a22aca1490d109ea49f436a8a2491573c9475a4083b40a020c33dd9150729020e461892b07fa226ce9a80830aea56543fe90ed0aaa19ec455850b1d3a1032041c8c3207a226c4959d350d7a19ece1283fd39f226744bc83f911562354ba285550a9274a4285467b8cf6750482c9c95034919ee01a96cd01aa3414d7648c39256230cc1448cbb9f22e94902899d01ba74e4e66979090d70814c7a8ab5133a1a845dc9051035213d4aaa82249187427492e88c3022a34247fa90c50f0a2e94cfe93ad0d4a20f41fe8cd524ba45e410285a919aa49748bc9c3d113635c2461c92b02a20ff4455cff5198273e4e9a989133fa2f045d2833137c256741fc492b925622ac08a492b914649741029b4111374974c7a8ab5113614b4102892b171a230ccfe8cd510d6547446581150cf6020c9b699210a5a67f4465808313aa28b46d09a4d041a6ac40b581fd17e9020e08a99fd2312020cea69035361a335408a885307fa1f0c5164853863a284427a4083822a46245128afd1146) (ReplayFast.packedGroup 6 0x266e4cd93b9136625ec2dc8a031c7a0ce4c7c915d14364c84b9e87c294372094bd082c5140638f46c0499b91ba266c1514a139eca280c71e924d067233d429e80cd12f616e462689ab0fb23234bc682c514ba0f5421a985510c2284a4ddc97b0c7128ae5018e3d1f724ee48b294751fb223344bd85b92f8a266a4d9dacd1365284e4bd9518941742b46d4497b9e2a25ea4fdc85112a925ee4bd8c4c8f9763e41a687cb11990d6e5be835a81a763e41f280d335d21fae03e8b109357280c334497b940638f4aec8fc512f62d342be83391eca26ac6d28db50f32084457491c903aa3e143f5929531d21fb4466989513f65ca45018e3d0fda62547dc93b922ca51d4c7c89fb15e11fae5018e3d2bb20ce47b287eb22ca3ee47ec87ed141611023f5ca031ee126ae5018e3d2bb23f144bd8b4d06723d944d59d3d0fd6284c71c80cd19ea62543ec853d058a28ac79289bb119928ae1a68a6d07ca6ba451584e0937763e48da89bb14da28acb5449bb943626ea509ca031c7a1fb450998948fd7280c71e95d91f8a25ec5a6929531d21fb4c4a87eb0fb227ec16247eb940638f43f698951f724ee48b29475119a57645a683391eca1fac52a49ab940638f4aec8fc512f62d344d598951306288c53696c9058a27ec94a4a33b0b240342aa860c93f7280c1c84a2392f62d347e28a2b130626ac5018e3d2bb215f47b291c912f62d347c28a23312928ae501929094471a645019480930726acc4a8fc5140638f4aec857d1eca4724a68897b169a260ca3a8a23119a0d345368a2b0fb20b1421a83d5102227ea515ca033971288e5a68a13140638f4aec98b11437280c5444a13940638f47ec88cd2102282e5018e3d1fb223347dc93b931f212aa3f5ca03327126ae7e28a031c7a57642be8f65239225ec8c689550f9a26ac35c497b940638f42be8f65098a31347e2897b1561188e5018e6892f725ec9dc8c4d140638f431191651fb251d44669a012082188c4bd93b9140638f47ec88cd189a3f14c7c890112f64ee45018e3d0c463f644669c8512ea4594a3a8c4d31f212d44cd85650e42695460a9a451821188e626897b27723f145018e3d098a63e4ad0897b2772280c7384413b5fa05524bdcc4d140638f426283391eca1ac44fd8f6522ba280c71e8fb90f7262347f68c7114064f424cddc8531f205ec0059a4091f7265447d4a0391ba280c4f9d9652279280e4dd909d11ba280c46689f3169a33544cd93b931f2431454087d11fba4b14a6c98cd12f662548bc84131e4a2eb46449579189a0ab4c3682c50a7a0c34c8a92d5018a3e3435a94cd0c46423414a879938823ea4c3086a50fd5104e8628a03119a63e454087d1258a3f74c66909d346273042098c8892f742740ca98d112f5280e4cd93b9064a27cc6f8474385fa225446e49d396f25e345fa49f393364ee4a0088cd064a27cc536834d13a505ce7b2915d02e5274e4cd92d082e718c45988fed2e7a190a4f1c2dd02b927ce4f9989513364ee48bc89e3119a58746268f9d02e61f341ea82c520ba27844e992d513c603020b9c9e3119a5874ac08c8113c62334e2c913123aa5874ac089d325aa63e4c7294750fa274d4b26928502e63f524f1cc4d13364ee44f9989513c65d34c10917931f20f942c882c520ea41740ac82a924fa16e47f6820d2aaa1d0a4f1d179040a3d948ae89e30b4127ee4e992d493e726ec4d5913d218a7164c7c8ba513a637424f5d2251d69278e192820516625cf44edc20d2aaa18aa4e9d91511b9272ee2e94cc938756142468e449377260ca3a499b91ba266c151d50528e9260ea8288dc9337266c4c188dc933725d44cd98950f6a0a8c40e9ce902aa3a5464488dd1a4a24345d68c4d1fba3e744dd8825119926eedb68ad932ca44f47d49295174a07745a642a3933662543da98f927ea116c00d90e5054632246929d6d175a31347ee8c25025a05344dd831085471ed446e9b6d0036116c4cd989531f26fb41568c4d1f3a0a8c612812d137661b41228621169a233456c81d093770b14b9e909d38b244f45a6954908062332151d8f92d0a1814862812d0a360a8a4cdc975133626ce89e89abb2ca23724d1d0e51bca4fd24cdc7b51642544438c93f517ca04224b9d55512e5052e42a814a93275f14356498b8b0a1e0a4c1d50532ca51d4a88913c92f7065479c9a31191125cebe28d8d00b525ae806985932ba183248dcf9d1e2a1a0218dcbe515511e2e10684ed0f15126ee44849a87075e3499c83828387217427681c291b74db41a8425b949a5b2412e825a8f3715d4aca96050ffa142a069cba535d21c944d4427bb5f2733413d4963a31a0aa233dc57524e26ff47cc411b92ea4bf447246e3a34a1b8a445c88b0236020ce7c9a052a0a3fd433d860912c643940ca800b228a01d4e44467bb40a046c35e867a92c7258c5c69a052a0a3fd408d808339f21824ea0927501a617ec1ca8953a75a6ab4df048cb829a3f72495c71d11471554e2a4963b40a54147fa89631146155408d86bd1256020ce7c88cb21ca750493a8719115a3f64a8e882512a63f72465d14528a2232a4b1c11b0106258c304492b92560ff47ce879a92c71af44514173ae2a04b23ddd48508e5256e2fe890d14c9252e2aa95948237222cd02811b1296256c04194e531ea64541ca871d1ffa2e3427a83fd1256)))) (q (q (ReplayFast.packedGroup 6 0x160a60dc71d0da104ce58d83e535d22e94d668c0b139a4e340ba84c3045651140994c138eb277f452d4c0b974a3ea2601d32d07aa35125fdcb1b3911126e58d849a8b0710d4408456ba37a0294c1a99550ad6160cc0293908fb725d43ed4bf38e3a2f2a5f5c7b503a52f8e58d926d2c2a161409644639636118a5edc4031dc92f4e04e8fc11bf12a8eb2c8aa30eb92f2ee9a857497872c6c2414bbba7e274a45dd471b8e360d742614bbb8f4258624f9c0a33809292ea6a8a4b13e52ece9e686b326692eae57e83d51375294e78a96550e423f1467494d51f3a25544f682a903023d048de8c0d2d8a0a246c484912da2294c4984ba39d2a0daa379c6cb0de64a94cf248039aaa200a50dc67904b254e4e2c897514352e6e5fe940d11d63d32401d97d02364bf44014b839706294c4d697a4972735543594b8b869a0142451cffd1145140e28191f897073364b1a8a528aa7154cca64b7b95b21e4a58dcb1b35aa2a943924b73b9da144a485dced12152dae4da9c4530d92c2e986805a96a72c14476865c96372c6c5a94a63a05a298a5b1c8f312852c6ee1a8b1b3bf22d8c1a692f9161664546ea4b63b86a2d8c0929965323a42746304b63b86a6db458d98e93bf106ee0dd8a5c96b7505404a85152d7a37025a9cb1b26f211e43de945d35aa2a946689c7907f12d2e1ed809a968714548064b1b963670d259dcf05304270823d1c1550f4649b2599c9c12e592cae8c6972c96474154bac4b1baa0a0c02589dc55103a06f2585dad5154a74d41fc4b03b2ea563469e965516b92beee448b7895e7002c2fd8f1895d7489499c97c524d9022e57c8a231476022a571cbdd18792b6e4cc809a95a756f437c92c48fd71fac1814acbbaba560406e9a6c958774d455dcba51b392acea4297b928da2972555c5ed36712a8eb0e83e535d22a6ed82996515990e2ead8838a95272774b4683f8951708746ee8e28950752f40828b8494f71aac30a8a6294e719e4cb292b48d176db43bc49b393661a2a535c9b32431298e4d992008ab726cc2ad45539366154a52dc9b33a61294e4d98f80846726cc1194a4b936615021b1c9b306c5290e49e9879353928ee5ac87fd00b5288e74a9ced00b51d0e8169078942774e456e8fa48f971f2c12e931d1eb11f2e17c98bd06f91f0e5f29540853771043cc856d05363012321c3a51dea1ee2515c9b31f0228ac6c488ed1809276e10684ed17e9266ee728cbd2f4926ae2b989f3a57a33f24bdc52d1efa4c92151d5551b1a0a8a50dc3e5323a1b8c50d9ca1240a2774e6888d5045601f4dbe81190985286e42e81ad39a1280e1f289753ac91ace4ba86b2937708947d29d351459168e2d18658945726ccd1447e388161f8a4c1c6050de51c4e2b6871286173f6418541b38d1a026a3b9c9750ee51c4e316871286175f741854223946a088a399c9750e65076eaec81da84f7636413d49639a7a258a0d5cffd0355030e84e846082975ee40a548938e3a224a3fdd09d0ff5222e4458114936726cc0619895036629b4cbc8983145506ce0d988cd31f226cc06198951376280c50d845923826d344bd85b9041a555439d84f3132a12c4e9c845d1b39280e50183e09437280c71e80c3312a1fb44bd85b9041a26cc9269a452aaa286a4ddca031c7a030cc4a87ed136649344dd8a1b94da65e43c988dc9377280c71e80c3312a06cc466897b0b720ce48ae955511824b54626918d028a44f44dd94ad09fa06c40d988cd12f616e410698f90e7607224ddc97b0b7255541068a031c7a0ce48ae837b348a4a62061c97b0b7208340d988cd1366030ccbc8a6d2aaa74346c688c11f7a1b24e9c84b10c471e2c4298512818706cc46689b3018646d416286231899030e4bd85b9041a06cc46698f901864ee4e4297c5182a49b4b4040c394065ae20d9c9b303ba280c71e898331d126ce4d98b4c81a74e5425442a3891a56147de49b3936662541518a6d140638f492687ed11ba6db4cb29295227a0d3406988cc85470f944bd85b9041a0ce45018e3d1eca49344d998950fda0a8c1628bdd019a3c14c109d3d036615f4c7c915d2aaa18acb6e973d05fa4c849dc837b391223342de9075299a030c5ba964d11ba6f84db688950faa4b520b9c9dd3a723672151ca031c7a26ccc4a87ed12f616e415193b9040a05cc9b489ba85470a8c50d8a6d069a233446e80d313e5286e4bd85b931f20f54aaa864b38d10a8e4c182a29377280ce7042a393666254515ca03359126ce5018e3d249a26cc4c18a2b252926ce4bd85b913663ff496a8d8d14da0d3446680d3090126ce5018e3d249a25ec2dc83391eca26cc51582a32f8a4c344dd93b914f2081468080cd19ea3c9429e9295143629b462689ab1031286e4bd85b931f20d34466820d2212286a151c97b0b720a8cb9e864b13362334151973d145626ccd2a89db140638f4926897b0b720ce4c7c8f65041a190c1819555195a42d47f6807d14da12c485289dd278214f44048cf5058a313478280a12151276e4bd85b9069a276c53642a39336233451589b312f616e42be915d05464ee4bdc89830f861f2c53683e5142610acaaa9d3d2b8a5b740d9874293076db446e47c394564602151ca031c7a49348ae8205046229e46808a131681266e46e899b0545286e4bd85b931f20c0c325807d132a42d458884b10ce1) (q (ReplayFast.packedGroup 6 0x14f4b9e8af502ba70f4a1450a385665cb284dcf992d39424e5749cc8a117055414587a296672ccc39049cb908a272a841c3e5152a5d14315483b9076316a75dce791d7541ee42e81ad1a9541ce52687552421390e70983e51c85098eb9e826292c765d4ad690751c620acc4b14c4bb59a0034e128c4b24093beeae090631a823bec06e9ccd3a72348a425cdb918f639ec4254dbbb59a71b46dd80a300ea5b34c44506b8fb227ec7185063b59a570427e98888ad74994ac69879071a65d4aec8fc516ba29e4ba68d010f32040471880cd13da2554bd2923d0ad5416eae2829529e126ce3dc804d33ea26ca825d1b5033246d48255053a36a324cd2e504b992677826fdcafd1bf5410e9d68d9ca07721f41c68b289fb74634aec8fdaa0675364ae2969c84e724f48c695d91f8a25545d092111b4a01e41088272a0575a346ce5023861a406ecf69210a02774e44ce500b92aa1c445ca5003ba6a45c463598388aa7154c2954ffb9fba45147f9da950af13fae1c98dc09fc726d40ba883c9fb759544788fd3ba7a3c1482898212f3264627e5d19118093f0ee12969c9f77559435e8fa89f673294aca91350a153eae42e81ad1a653e8e5628cc29f37324c1ae807d052513ae41a8e7a88f701f436e841a92b711ec4ad42c3a18a6fa416198891e7206548cc43a3874630127a5dccd1e951d2e3a584ea99474db4651938d34b93e4e31690ad242119ce17686729f1705d4e228eb52e213e0e82e862520ea3d0a599cb3312f90b0e86282c29ef73b146418a309ee73ce40ca83189ed743142aa82c3a28a3f74d4a8cb3018610e41614f63b0723b0c7cc41838aaa060c8b842c38586318a7adc6e518c519ce3e28672933729e4ba6879930420404c8c42839f8a266c1414f539e4a48427a5ccb302ca1b7404287f89ad720946b584f29e873f144f6864105513cee6318be09e67142cb4e4f2b8f6a262c6454f23909a417477c4f1b92ea3c4e0aa96b5029a2fea1d5cf11061a5f741d54f0b95ca52f44108d449e072b4c73a92c49df757045d29acd18953bce75191a918c53bae37681a298e763545aa83889db7161476d49e393c669744f28c729a3761f468d4bab97565962771c8250f36106a529d17914a514ce02685329db758546314d4b9986352a6f9ccc31be5074e3da81d29da71c341569d6d2981346e7ca8d1a8197159420191ad0aca1ed4065435386a60d12765c02d05ea4d12761dc5907ca27749029d5d00b247746598e7b00fa1fe2549dc5913ba5a345499d5d1b3a5674659402bac9a00aa75dd1fd35512c6e5fd8b1a9d675814b6e4bdb97b60272721dc85250a55344f28e428197100c0654eab954646b2751c6ed003a318a74dd89d0a1a308c9724e9398f6111411e93a51d1701b46314a539e2a3e7452984289d07393473dc6dd355a318a739cb7d18f137eeef0852506ba37ea735c5550e3a29920e9d0e503a5054e1168bfb1906054a3c1cbfb0f05398e0ee80289cb72bf46c54e239c4617a2729cdf90521392e77c918d2bf1354e65d8cc31aa5390e4ba8b1b18c66bf433e815518ca69c209ddc7526aa04ec5bc4113936a044a71ddc4526aa182a719cc5d18c538aeab291449c4732cc70dcc5d1065384e70994fd1956344c4b04e13b4ba0574b0a8d129c1774347014debac3a37aa701dde12eaa53f46fdcc5b1a2630526f9ccbb199632826f5ccf30161378e16e82513bc253f4689418bb8b25874518960d03164d546894bababf22eac5244ddbb7d2431484e8dc317ca51a40ca91451fba00b4d568c630562030ca229a4509e605d471a87849ba725d46e5cbfb0985370e862909d02522d2475a8c83388a71d403e96dc9b7771b497e8b1a9b676f845724daba18a46c46454da3bab272144128df918b601d47ee92c5032a15e2699cccb198634ca6cdc815104a13cc2b4807d1925364e862909d2471266e3e4899a9b17362caa689e51916316c0ae4d8b982a697462c8c5a9ad735ac9424d8395fa35eee428c1502ba55346494d2ba35a35946958d73902a30540ae86cd1a2535ae03e8c8a9ac721740d68d5b9976332c66185ca9aa7332c18c4d4b9976332c0b84d4387ba136c1be4d3ba13a4382699ccbb2c31108e3da8975390a108c3d14d2baca23be49b68d6495e74e14579469b854a65e434d4af3851a472258dcb1b15e51fae58d87ea95f72c6c57d438b96360e2a691cb1b3281346e58d96109a272c6c3e84d0b963604620d5cb1b03551dce58d87729a072c6c8104cfb96364782255cb1b095533ce58d858899d72c6ca844ce3963647022a5cb1b0a95206e58d881a81d72c6c0754cdb96366b0239dcb1b0e75122e58d848a92672c6c499473396361cca669cb1b3421332e58d87a099872c6ce944cbb96364fc22fdcb1b0bf50f4e58d83d289d72c6c2754cb396360cc2655cb1b1621328e58d884899372c6ce3840439636010a649cb1b2b61322e58d862099072c6c4004c7b96362022149cb1b0525062e58d818a98e72c6c3084c6b963670c2015cb1b0055318e58d812c98b72c6c8904c5396364462625c4fd1399310eb8e8c2301f12eeeb0283f897a72c6cafc8bd310ba06b43718bba89072c6c04e875d2a723b9484e87b50ca22aa424191cd15a130ee4ba9c85348930ce8d697bd116a2b94d788c1a985719e47968c2392ea7214315458387aa) (ReplayFast.packedGroup 6 0x232c0d98f9d0fc23d4a549cba507ca2a4cd749d35196601f41fc50abbbda54145664f53934a062ea828bfc8fa71c8c3e94f0b959a4174a064e039bf241ce3ec92d8a16777d4139c7d928193f4e6a287d935892ccecbe8fa495270f94d748cb300fa1584ae08ba515261c94d36948d04ca13ca4adca3517b21c327b1cf6b1ec52eee2a49d35174a2eec2854f639ec6256cc1c4433a0ea0562779cea308663bca231c7b538b26ba4c3689c508c5436e4ba86e33a6a45c40fd850b016a2c6a82dcfc522e2416cc1c44eb932a23ec27584f294571e6c1fc507b8dc641ec7e042c3a0fa02147ea42338c5a08ca6e1c2c31b85376e1618dda9f374e547cd4d1bad7a346a6b9d36d1ae50b0ed6682c28ce739543394a4b956a292a119c23314552eceaec88e0970773945c1471b902a1c6a545d525151540ee93e903a9f1726d47c549e385ba278a1d5c4c5075534ae6959dec8277711409d4e3b8f6a38ea5e9cbd301390a6e316829a9eb76b347ad46b397261aca801c71d20053cee6418f3a83775ee40dd4afb92ea2bea521d525148524ce5028932846763d4119484bb59a212a045cffd0115190eac6864293b742d44ed4663a86a198a7adc3d518f62fb47ad95809097003473c92048d6710043594f5ba3aa3d6a625d5d918960034c1289e911c13a0ee369c548d773c0cd244e33906a38ca3b1cba5359a0f949e0876318f5302e83a884c88d713342354f0398f66a14781446bb52a1c92349dd15295a11b45464e9b80ea07aa465c8cb38b23a6c3498f2d174a11ac97290c518161e1427e9ae934b232cc8ee99150dba2b943928d9d0d762fe474148cb9d3613ec1f28ae508d64b9407c8f9d059a3f1446587ed231a1a4c7968021359a2e94d7487cd11c214f44258955077a294cbde8da50f0227044f893352b122eca349ce9b32ca6962465ce9b09f60f94572846b25ca03e47ce82cd1f8a46b42aa9a5932ca3cb40108ba535d21f347dd853d10965ef43ec89551b4a2ba4c8493cd0bb62c6c9c688ca9097212c75d44fbb22a69620edc97d096a2ba40ed9b2539913a6e74d97cd0fc637ac74d97cd28fa1f8cc8a84fb3bea4634349853d2eaa32ac52990db2569294e8c690050106294a349ce9b2f9a1f8cc8a84fb1bda37d434984fb1d360514c8a9df5231a1fb47ce8f15200a5954599808334aa62d47e9899b04e5434e9448ce2966759548bc8b33344a1f543244e9b89f63a6cb0e9395149253f4baa853d21a632ac85990731c06344c0b18f0aa1b73c543f690db34aa308a701c50d1e0701f424d50738a7a58749ca8a4919563e747e2900522f259540418a532e1a6b14452907308f657e2859c87532ca42cc6898f030106438c95a8a539f3a3c547e2997511e274f478294d120a23a24c10979914a5438ecb29df4a1b73b6c86d4fdba00a020c8be8fdb1bf13c2e33c8f03839a3c0a74dc4fb21a63a6c7858deb21c53c2ecb28f0b1c0602c44c192b49c073e747e291792caa1704701818b0f9a70f47a94e9b9d3613ec6f68df52156442c721888a84e70f9458182732e7a1f344719a449fa777d4cba9005010659548bc8f9d1e2a3f4c4cd8fdb289226cc581510b89f637d48859a551b362eac98c9005010659548bc90ab1d363e7478a82cd104a01cc89283e511b641b4d7490eb22fa37e4dba987904e6266c2b98b03237a01e47a14d9b89f659548bc90ab1d36442cd2a8f9d1f8a515464e882521d6366c5658a4920e64b62855ce9b09f637b46fa996521561a4e72192b4a157659474d84fb22163c548bc90ab34aa77d434982730f9a5604b269ca1136a1cea349c82517fa236cafe50abacaa45e47ce8fc53bea463498c877d305a484274dc4fb221669548698f15059a31d47fa90b32e1a3a6ccb290aa975737b48c68baaa217434c7858deb104a3c546f68df522160f947219ae9111637e472991792caa65d45208b69387a1a4a885c8251e2a6594efa87ed231a142495a8e13250a70f4c388e109e17438ccb290b2a207332c65d8cc325c143ce4ee8df280e74cb4691825891174f746918678a1b7384c0d19c3d0aca75c24c1c9831db513ee27d991509f66594a8290db2c3a53f4166888b358a5964b8680730aaa32ac68990f2911713eccb2950521b6222c8818f0b272a53f429e8cab32ca5414671910b1bc6000c87d8e0b2659000ee1687d932ca3f1452696c91b4a36d45749d6920a2000c86183b50aaa1f2c64a95d50bf228f439e8362a187430c7ee84cd039a0ef43928543174a19e2885c1632879440ea7e9ded360a32ac6898162a1f7155486184cd08361c945d282589e174e54a7e82cd1a6a3c2c96c8d130aaa32ac5d290f3a186133439250db89f65414cb290db21c62094bd09a5d250a7434b9e8acb30ba4b646799c8520ca15546d1867921863f743ec95b5077a4c82565dacd174a2f045659740a1d717e469185aca1c74914691943ca1b73f346919b0489f713ec8598deb3be942ce869877889f73f1456690d30ef2412c7018de3281a70f4e8695fd0fb22ff452696c928aa1e6445c81d50aca13ecd1a90b31635434e1f2872302b72e94d7494fd1956338c0ad50cba8aa096a691cba5359a6ba494484fd1a45430e68995bca177459404d4d238f0a273406e8ce3384a348c07450b3867a07ea855d18d2bb25954cba8d3d13363f4c5968b030f72))) (q (ReplayFast.packedGroup 6 0x1fec6ec87ed04466b34229881b89ca721440d422391c66db417082a48ff746142018bc30036427427287fb138a5cf456c90dd0a22088c12282a497572eac18e843a97575554db696252f722acc5d5978d3a2a4894276837b056a13947ce8ad9072610ac42a85bb252a0774b6e9a45054a112c4ca8d0b035a32ea1c9c2b51f3a5e341bd84e5244a6db4bdc9045072617ec1cd9295322a07740fd95d497572eac21dd9152ba92eaeaaa8ab32f7223cc2dd8005175671d41f282a5087613940ee8b7a887772141b584f30ee610ec4f28a03b08a2e025bdc3e5054a33545bd4bab88e6555455997b911e616ec002837b09ca2eac5018bab36da69145fd96ad3aca63a428d8dd934ca1af41504a0383ba69141528bfb2d5a59345019d5d0a364e3410085ea97572b64db68e1d283a4a54a8281dd18ea1dcc0fdc1fb0549238e7ce82b49e47324c942506b854a1a6c3b1d0ad05692e2eaaa831d00091aee1da9415351a34947bd8b7d06465ad286dca3536b23d62179d61505e51e0e3c195d0980741f4b468cba919759548bc81588707232c1c14c4b959a41eec8a8fcc9f4777d45ddd9153589048ed2c8dbbb2ca3cb25d9d0512ad22bd49f04983ac3a260c058478392ea1ed412287831965166e2cd93588f5763743d549bba81a1d5456647ab889a46743d54ac3a2162b0c4dd8bb31b75400ee869002976721d416690891f8274d41fc89952571050ecb29d1c95872b0c885916d028636ee8858efbba3a6594aa24ac3a216246e97a83cbaa0a55125cdd2f5216126ee4dd8b9b10ea442c16690891f824ae4e6683ca89376b345d2882502e63674e6692b919c203749024e239436308c95c88d5240a003467049bb9736442c8b689bb02876b3443a82cd069a0e74844882507ca050a4ddd10b25ea442c4144f8392ea20943f586d29737442c1a048eb967a25e23f9c8150fe53d8e06e95c091970f9462e8d0a8fd75d5462d87ea943725d450d4e939caa3a4a7a5cf030951078e0f18cca83f774d40fd472ba91a318a2adc55b0e55418e56d8f1522164a547704a1bb90a420a761dc09252926ce94a9330a217442c4d98ec31436431483191e910ba06b427e9ae91e96330c6658cbb2331286e76189b3221637d450d88cb0d661c744b18f6291973b0c4d98a9b1196417464e82cd11d62e6a465ca9b143629ccb2a86b311965f047618c9d1366442c0c68f9d1f8a0b346fa83e50b222e6c83a8f83148250a4908829534aa57143e689bb2f02388c0629cac9737126c5cd4163999673c2359c61330ba645478e4a1ba00a3b0c64e89b322160b3450d99650f6a716428d86b314053b0e8858ec3136643148f484fd35d2477473d81631965126ecb292d89d8726cc88588cb1f3a3b0c07d9a9114e53b0ee2c87b50a36280c9a486b332ca1ccc761849b2e8a0a74e6846b3a6921ccc761849b2e8a0a746ad49b3a216232c0c689b3174a1acc48d9df5322a6b14e9a8ac307f21b747ad8efb132a3eaa48dc8cb1fb21acc64e89b322163e747e28df5123636ecc8a8fc110ba06b41ea8bb30fb269247e9812322e215547d18bba97672e94d6693c10a7a3f043e683e51f3a2ecc4aa83bd1b4a47a457481750e1241ea6ddcba5359a4ad47e093c132ea1f3442e81ad0a7a36ec6ad81750dc5246e3598c9d221626cc5d29acd1bea246cc8a8c4b0fb23f049e08c0321b61aea625c8cb1fb21acc4d98ba5359a3f141f28fc112ea2ecc42e81ad0dc60ef465d8cc3199646648f4491b9f8225d442e81ad0dc6356a359d10b13662e944658f9d0d6677d4afc9915069a6b147dd891b0aaa3a6ce0487e09d37260474d8b1a9237246cb2c46b393662e94d6688cb031a3e747e28fd90d66312c5c5876d1a9a3f049e0997501021f3429e8dbb34aa05d430594450c55312e35988cb1fb2442c4d98ba5359a3e747e28b8b17fa3534c8a83e51f824f044ba8f03265a1f3442687d912aa2ecc6258da5077a69b44e0826513e218ac77c8bfb03d715540f546b391963f644d98ba5359a3e747e286b317161db47e093c132ea1f3429e8dbb02ea1d8c835884c9b772e94d6691e9139a0ef414a8cf510a23012359c8cb1fb2442c4d98ba5359a3f145c58bfd322a0f949e086b31e064cb46dd8f2318952e2e5c588ca9367232c78a82cd21c626cc64e88e31756020c0ed8f1d22fa16b433c9915311a40ec040985d360a15ac2c18e0283b7232c7ec8f15028a659495a8bb52bfa0e34cba903b1ed22b3453c85831a0238c4a064bab91c626cc46590e31fb2442c7ce8f1512ea2eac37181db1e3a16b4c8a985d3a6a07ec5fd849b098601f4d2a88d539a206b44ee958118f6380c82d95f13609076e4ba86e3028a65945da9d3503f62fec24d84c300fa23546ad81ad13ba560429e8c7b2166076a471c8e31366232c8718fd922163e7478a8b930106358c78e8679322a61747ed9b0512c749e48014fdbb2ea45f48c696551fb6266c5b28b5c9ac735545c9910b11960514cb292b5176a74d42758d631f4a49e4cbe8acd12c650325d5d10b1e2a3f144ba8bab1e3a64546cd985c975725d48858f151f8a0514cb28bb51b3774d40fd8bfb09866954d4e8565163526ce46588e3069a03ee07d8bfc91c7232c02890e3a1c637e2885d10b0fa62e943f19d351f820fe442e81ad132a356ca828df2911705d4b66926ca217) (q (ReplayFast.packedGroup 6 0x45e4b8e99e115b6000c02c945931fa6fd42da85832f72388c7d588550b86438cab2823b1bfa2094c228fdc8337000c04e95f932f269f419e87cd34f20754e20879900b25164c7e8cd50b06066c4aa82950bb23f1432e8a9d0d4a0b64bdc8df91f5255947d5885528da170a7d5c93b17ea0c14c92400380b2160c3e6833d0ec6000c6998fab23fa63f4d3e88692bf222946f1965934921d547d18c4334f207543cc8955186a71e494a917933c25c74bdc84ab173a3d0c0da83051275310e3b1834d188603e4106862b0cb645e4b9e8c493809378e7d18de300060164699886931fa1d8c2c18ffd10165c7451182051d8603e2405d7b91015288e3b18ffd2e3a081494a85012e1a2f4451190e30af22e942354de380063eacafc80591a6618d43b18583069a378c07c98ed00fa08343f58c3b0cb6128cb869a5d1e7a37f442c808b0af22f42001d07d1f45378ecbc822b01392b2ee9a8fa29e8706d4bdc8bf480970dec02550d39d7a32ac8694573ad1a0da2875c62d114a0094d2486610bb238a2829d1b50132414a039c69b2509366e502871a9fb7324cd9c4d63a15a18b47e28e288477023411d50b3a88a36747ea9b7d21652e4e42a946d2c31404e57586c91f56404c69950b3ae2a318a455cef50c8675e4455505b95f20354b0c458384ca436402c8d329a07340c5928cba89370354356502b88ba40aa389d0ad0c5a1c4cd3c849b289a4a549f6865c8cc710943319c8d1f5110ee3f683ab11c6176421d43ab968a10f41d54dab9b5629a2701c3151275346eb9c8d1a8ad76fd44de503b903a3214ad24b3b97ba1fb42a1927d1675076e2ae93d918f1238ebee88e283f7065479c90a096f72b640d983251fb238143fa8a9d16f6074c0fd90a113463414df48e6b32a1268e8e68de521412dee7ec8a9d064a1fd456c8e05036606345bd81fb9fb22a7456c8e0517ca07ea0e9cde503a52dee3da897516f6268c8504b7b89b625d43da91cd1a0a17ec22d8a330c0a6ab47bd8fad076a3f720fdc1b3064a1fd47ec8a9d1ef254441cdd96503712e8e3da8ba30805112e87296b4a0d751142269d5929291e0e18a88f288a761544794223a2f271343f68171194258647b5cf2b2ba11feec6e8c929de706d4779442b836a046a18dc20d348a13ccbc689950a262fd24e9c96523f20834e6e923513a50b6e7ce82da9717555401d8b8a86f732b485a8d328727442c8b6469bb5fa338a085c7f5221627e22ddcdc128620012711d48524ea51b4d76449b83aa1e646028c352529118ee3286aa8de7559441e85fd1c993a8ebdc8ea3036a49b2365d759277a0562831c6b337d243148a88f2925c118ce6468632971708345c5481b936a206a575c31515d50fce6e0943107e5036e89a8cc30a2508ae106822a93275ee44c94b6396c674342554b6381b62d8a591dc5d1645384e5d281b896c72d8c709910b1c8707d44c1d5051ef1384e5b1910b01b638146c18e131b8a70f482e8983153a390c29e8bcd1956418c0e685650fda05648468d0139920ef49624e4381b6390a831d175034632aa475d85511d52d8e5b180db2f692d8e5b18afd1df6418c36586f32c3a20742315063a0c6126c77d4b6387ca2d8cd668e2296c7384c5a59d1d1e2a2b0c5c441c391aa30ea831cac320c506ee3f68e048ec769f48858a9c87075934baa958092176594ae09d1c95d721744bc9d3515d6242c885885d01ba57041c1995110ba089457e876301ba16d40dd438390ba25e4ac280dd2b820e0c4858763044a72b40e1910b32a1070e42e80dd044a16d427681c31eaa2d8a1c1c90b2216217406e95c132a2242c42e80dd0b6a089421a8763037713b40e181bb16c72fb44da8b6296e723cc28941bb817a06ec27c805b0a5a144a3b1c85d044a25e406e936d24f21d8c5b989b53a2a6b345468c6514ba74d4ca84b7390ba03745b9838315192dce06e885d240a2fb4dbe8979044a4db493c8763259a3194072859d12165704dfc80fd32a216d402d8b73310a318a485c85d12512bae42e80dd2b820d023b1c85d01ba3c548858ac31dba0e7456c95c133d106ee6328c85017a3d5427c48e38c5a1f641608f1088775f7426287d9061a2cb47f4910488e74a1433e8ce29e4707344128f22903774540024babb15a5894c5a8bab103611cc7fe843a88e711ccca282a52f8a5ee48c288e332f206ecd2a8a05026a1d8c2729c850fb61c0c0058aeb24ea37644859a610b7643748da9b608ec765e48c2955d214a1d8c33041bbb6da0a94be28a4512b2016c0dd82b52b8a56d4856889502161a6a239d7c52aaa36344b98ab308e606ece76978d3a2a48941c985bb06f617ec18d84e51fb2376240dd6252f8a206cca28d8d0855206eb1297b92f8a206c1a696252f725f1440d9b6d0ff663a40d99965322a37648be8f6b2ba91feedb688e32529342edb698e89037139440d8e1d0fb52eae5d58e58885710acaaa97b90456192cb02822d2aaa192c1f297b9156611cc49d9d151a1606b46618cbb0b752eaec5a98ad2c4a2eacca287fb044651b442a85bb2f72114c6ec87b5213a0c443c19c4d15b231d479584e48f0751b442a85bb0f6a194415a8f9d1e4a06d409a841d0aca0564a82908d18ea71043c1906a88a76db492687ed252a0d34cbc950509ca0a947c18c748ff71fec111d96522f91fee4719b6d2f72) (ReplayFast.packedGroup 6 0x59547e2908d096a06046748de91a3a535429d446b805225ee5a5897b08d6400c7358b4b3a1a36ac7358b4b3a1a209460a9a5d216674e4d448fa31f723b6c5114e6b8d66400c5a5446b92f611ac5a58fc51f3a442c78a8c9d092a39ac89193cd2c42448c86284fb0aaa060a27dc4fb15c9448e16a90050246448c8314e6b88d625ec5a5910b1bea327407c8fb9279a048cd2c991506e22b942a88fc90d7a1a149889c55086a39ac791497b88d625ec488897b169637ec8bc87ed2e3a070c8718fa31596209447d83691a6537ee5a5897b301a3f147ce910b0eba59646fd996134921c34e42897530c20c34bee8db52f326ca482880f52e3241e453a8f85360a6914d2a8de90aca2c6c0bd888b30a125ee2358b4b1bea25ec6d98b6b1d5534ae4ba8f6a96d702c44ba8f2a9d5737d4235897b1d5645e45b58a729d5737d4235897b1696396c6d982d507b632747558d2b068a1c34c46830d04463c9454d8b4b218a2a040948d1321f64b12111c8b934aa35aa6d9cb4b1bea11ac4bd9c851b16316ceac95150c0a64a49628afbb19a15e24bdcb4b235a72c44bd8afb17f66ab4d2c8123322a4eb46d94afb92ea1ed40bd81550246439428c951092f71ed46aa80a331aa2d54a3481230ca225ec486858309fa2c6457d4b6b969643148bc8a811a264b147ee98cd16d6322c0e684cd256a645420d93dc96d74274518986d16d60fa437e8222a1f72a046898c8b099a2b34c8a841b1f9911ae5a58ad908d643ec7058a9b2f824cc43da9d3516961dcc9d681f29c172d2c87d8fd91c16444c88d912390e245c288dc55511263a6a889cdf522162d2c87d8e0b0e3a15547ec90e32842074c79143639e9a6594a9c50c3abfa65942d64e0b969643ec7ec83252e3a29cc5a58555218a060e8a28fdd352a060c2bc50fb9fb20c948318ad9189511ae56c846b189611ac99891a515b22d2c46a89a1153643143c0446ba34a69547ec8325301a2d2c7e2910b1e2a418c2aa871d08d63b94b8e94212ae20f7418688d51a963102235cdf522162d2c1928fd920c611ac0e994210e3a1554791446b96960c947ec91a520c61c742aa88d521c634cca329c252b29418e8318a23a7ba645495a5063a0c66454efa86b337d245448628f290b95118ea5e99151e99418e8319ac494f7118c53d4713b2f21c4a231c91d08c522aeac688aa8a77036429d4023995a008a859c72b21652d4e3168b529f5716147d5449ba90a126a3c1c4ed0f0523ae18e88ea83876d340e1462b8b0a068a4d1d7c513453d0e6aa840084973f14b2a824b2c712cae3f68b2a8b37144c356453395ea58e2421cd15108514ee29d859b0a65326ed7e8c9a895700240e2432ba49a33d42f1832b0929310e97a910b03e9378e3da8aa90bf508ee0d991ac9f57427476d8c8b3261094e276825292f74274d3298492e221942735c0b512f639aa395d445029a1caa38dcfd52dba116473d45839a4a54445d6890d1fba38d47d45013a86a1ce43b84f5b85ba28ca485c1dd069a24b48b68ac307ca5ed411592b912153c8ee9a81a50a166be42da805d043138ae2d2872a9d1707543cc928d15d21f6438096c894c70b945ec8c011d624474efe8a629d973954d2684150ce63b2c74596a495b759648bc971d33c22b6cc069c151f462bf4afc8c45380a348c04e8e2b21ca438c4128f231fba6114b0c927534fa0d8454e97b928da2f8c58c93ad17f23672791c0751db63c8a715cc45380a2bf4afc90e31c561874a284e2b9a46027471596191d462a74451d5011da23d22715d8451c553a8ebdc927528da4fd2761c20d12561fac44c492b841a1cea001cfbd000608927ddc19528a23eec82588a49f773eec4959c049f770b747dd492b92564394b8e82052b6a09747618a9d0ec65154c46809d19aa65e401287e928f210f42ec928d3892084429e97ad2e7a02c2761d1591d2a3df42968fa3264a4d82711cd231f453eee74a8195201a3df4296904b264924ae74a818d2bf24b244958fa29de739547794f639bf2348c0c8422b932a32b41154aabaafa2aaa415d0ed105522ee98688ba9a471d8c4348d2301f23d8c7dd82c3355a1f9473d9df51c466db464e8ec335fa3a8c14c93310296416c45193612c325af47d64e239ec61d8c8718ba5058639ec8ea86dd0fca3eec69195f91c4674d418e8f5b2b820fe480981ad063a74d46818d33034a45c4ba28063395a28ec36c96189d870d34b8e82051d85388e3b195f9063a2baa7ddd0e3174a3eec161c4a32e193d8e8718ba50ae63674001907d1ec5348e8718ba521a6348c2b98d9d0586000c7b1cf631a65348e6558d22804700ec011419b92ea1cea001cacb0006027466a80592bf251643a4863531fa066c711971d0b062a74d4880f90946412cb86458380060164a2c863531fa066c2c18fa3041a3ff452e905b3bea438ca82970d1f7603f4b6e4e238b063e8c3fd8e2321c677d4a82970d0aaa3a6c7be86bd1f65388e87181d9080a77d4a82970d16323a6c57d80fd1f751fee7fe880a8337066cdb69df4833757e4001809d32f233542c1874900b25164dfa819b387a59644229b3517b203e420e9c05252a59648bc8adb2e3a0234d1e803d0ff61d920cdd659000669f4afc809d32f21d2466a85830f9a4a548bc8adb33c25c740cd8f251c462a747e28ed1380a25d438d4e23acb2))))) (q (q (q (ReplayFast.packedGroup 6 0x5ea29dd5051ba614cee9a93ad04d66f844ca9aad381a1e046f94b238106372ce9a897b159a2c8c7318dd31cd66962591cdcb15e674d44bd8f9d1e2a37d4d2a8d55234a57f46ad893d384a2ab46f483f912fa12d43cd89c10f3211549349295038a50340ee922d34b240746c18b230ef1020e6e588753a6a5f344bd8fc51f3a020c29997052a0a62d456692b50a7677d4b2a846b03ba190c6fd8acd281a3c2c18687aa9bf72bf467545338106372c57988753a6a5f344bd8fc51f3a3c54299850d3bda1de4b2a802903ba4b946fd88ed160a0eccae28af5267a26b4455823312aa22e46d29879138225340c087f329b23f0c6f94233999a1794ef6965518ea52841268afd046636d48288bb3148669544a68a130fe637ca1d9cdcb1bf623b466685e512f65f3443a877918ea00a40ee92e52caa2bcc7e28f9d1e2a5e944be84b536ba0ba43cc83b324d25d244aa8d35093a3c948c684d515fa5c3411988cb24aa284c1258df32e7a134a6fdcdcb12f621d43bc802903ba4b947ce8f151bf62bf4275896310b5232e84e8c7510ea74d4be69a551aaa46944a68df3242a7094556857315ba27341fc957d1d3231b417e939d3aaa225482a892524aa58f4119485bacaa3c547e297a5096a1e644be89c11b9621d4e9a97cd12f63e746fa9429030225544f694d90f9a15b414a9ca510b65a749c88d550f6634e44a690152da2415409e44eb95fa595463a9d351f8a2bd44b1899b2c721ee4b9e99752e1a1c54d9c8ebd280a55f479d939d129a415490887f10f9a695442d4963a31a33acb86453392f63e7478a8533252a25ece9a8dcb12c61f94d5686dd104a020c5798f1503ba46b4d5493cd34b226548d29655056239ec279871b09d65cf48598b1d136a43a44658b291e4a00cc07c453395e615cc299846b1b960774e9a8d9d275a15cc5798fc51f3a11ec47d8d4b199632ec6619aa918c659545308a811a66294c8c68b2b1d5a0b4a299c8fb1341258e3c090c5077a7094412888d2d3a57144b18e632799258e78a89632cb240ce77891ac92c73f14674802912fa0774574944901f1372e579887512f63e748858f15054a67f47a69505313a372c772847b12c61d74819965513364a542998d530f0215cc8628825013a12545298b65160514ceb2a88fb132a469441287e509e613ac874973d0a6650a24b1cdf522e260e44b187b3384a334a6e5d10b1e9a5414c4e8af33a6a25d46e591a51aa670943c08573163239eca7c8b8397f6104a6e5c9750e3626546a99c251632372a579c97b1f3a442c78a8af312ea070cda688d51706691280dc93d20352e0e5fd93ad37c26ab432181d120c5190ed2c950525c92bce4bd8fc51f3a442c78a8af31dca190c6ed8b828c87442c5798ee511aa74d44bd8f9d1e2a3274321856508324a540ee93cd128220547d29bf51cd9190e6f68af3256a5414286910b1dca2354e9a897b1f8a3e7478a86432b8a4a540ee93cd1e460d4c1d582950cd52e0e0e893cc8c87442c7729d3512f63f1478a80292f4a077425a93cd0f323c8c93483dc8757442c77288d53a6a25ec7e28f9d13da00a46d281dd13824f340ac8f23104a70f41ee8d9d1b161a941d5971c8cd711ece9a8b192d3a318ca6c98450c3a5cb40b8908d143a08543cc866b07d52bce46a9b4d01063b3443a9d3512f63f147ce910b1e2a327457982a51e9a5414c4e847b12c61d74b2a86432066266c4aa89ed0f9a0a547d29c3d17062bd4a144b83ac721ee4b9e9975348a02748628fe2a0671d74792905d01e240cc84e90c51705190eb2a9505313a3c546d28db5042227048288bb319d24a5457a89ad2c721ee4321973d32ea02746b5849505f625143658a4a92c774d47e2910b0e3a45c4c1c896312f2571414a84e30f9a0e8a579c8d52f9a25ec7e28f9d1e2a32745798ddb03a230ca6edc8d53a6a36ac7918acd0e1a5414ef6847b104a367435293ad0756318c5409658986746b4d2c8c332a0a4b946ed912301f12bce46a9b4d010674d44bd846b03ba2bccd2c950525ca11ec33191591aea3e94e1e88cb1e4a463407c909d218a0c245c1d96d2d9a4d5480c8c6291970774a8292e509ca595443a8fc51f3a3c544cd9211119650a4756908d15ea294c3cc963901f227b4b9e90c5052a3f8cd224663acaa3f147ce97bd061a49a482e92111b4a36d4e1e86b515d2414485e8ec919d21f9406280f92b8a3674b4e855d218a4eb435e866295e711acb2a8ded11aa020c76688753a6a5f344bd8fc51f3a3c8c6fd98b5281a3c2c29d830d3bea1eae9089c3d0d6a67b480e95fd102a1eaa6fdc1dd2caa74d4be6897b1f8a3e7478a8c9d2a0a37ec186926920ba22e49088da51b6a6d9435a99ed04222704eb49051030233a4a6c95c529aa2bd499e969d19fa58e43218af3052a4af419697d91706040c2c585ab08fa05f41b290952f3a247413a857b135537eeb2a8ded3a6a25ec7e28f9d1a6a11ec4128d9d275a318c62d8a8134922294529853d1d5a6ce4e1e92109e4735d442d5063b13a060ea828f4c966735d45768b3287570eac4715123b2ea238a3d5d57d193215cc64587150f5536aee868c1a9cd7501482144ab955a12ac3c05033b5ba11ec6414b2b896a42347e28f15165640ccbd2453bacaa3f147ce8f15231a65d44cd87b916ba14ec680879911e225547568d988a77) (q (ReplayFast.packedGroup 6 0xa2a0f5c1eb163647341b18f7313c62094241d5651fb90b6e70d8f6b1e2a35cc26c84951f420b6c7a6996531d2120a0f5c1eb00ea0d8a0f5c1eb08c50b6e6b988889c373dac3ae8d7309b23f146fa8e1b05b602747d991cd24ea5af405187db35ba15147d090ca9f673dcc4f18f7d254a24347ee84631f666ab4bc28b1a93c7401418c82691e523d84e068b1a85b7074c5f28d050631386e7ce8d7309b23b9470d88253522125270dcee51e4a3dac3ae8f9d1ae613647e28e1b35ba293416d8da504222ba4d48849513c6244c56992c506320ef468285430139278e79295b513c602746828f731fba43141b149e39dca3c547dc99750e121ee429e89e309c5386e762809d1b32414c7d04f6b9ae613647b5841d0a8a1d54d6e8bd9092a21145c28815193255f43f98c9300fa386c19d88851aa53dae78a8f9d1ae613647b58d5b1f421decb4c85652caa24f47728e110a8a25d47a683632a0a62740518e1d03451dee7b58ded1ae613648c6905d01e26b745f4877b17b637a44be89c12eb2536483180b13252316a5edc5652caa2f6a3bdda5528aa151470d8569280a3cea6adc0291ed771348bc8ad90fda026c7728495013a25d47b5836291773ff445d4b7396e6206a349d73d1891068e9369afd0345178eb669afd0bc5068e44581a30bc738046314dc39ef2442caa248f3841a555447950bba1762522035c4c52fba01aa4bdc39d1ae6285213dcedb02a900eecba8d3d098a2cb24c9cdc12862264c0b84d7395e63f147ce8d730fc61acc511803b155a09ec3e68add304a360c7d483bd218a3e8c3ec854284f72bcc13d87e300761acce9c8369104a35cc511897b1bea3e944bc8a2d2a7a370c21a92790bc63e8a01dc03b00fa2bcc801827b0d661f8c6b98693098626d40ba8d5b1fc61e143b885fd1c6a3df43bd4d5b95e609ec801869309864ce40ba89b5007626546ad807d18c635cc51186b30fc63f147ce83bd218a55947d18771139a03f419583eb0f9a35d42a187d91b050cae579897b1bea6fd4966846d1f4a25e42f19d0d14591a4e579900304f600ec4ca8d5b00fa0ac46318d7314461acc3f1897b2e7a316c71985a5288a1a4c1de90c52aca0cac7d1852d0bc6240c421889d00aa6ad421a88048d272bcc801803b00fa318ca228e3318b609ec4ca8d5b1ae6288c35987e312f61a4c2f180c31f451a4ea2285a51aea1a4c1f580352e2220f48099ab48bc765d47e2910b1b06178c47184948bc71f647e28f9d2216178c18583330a89360e6a29915281900ee5798d73200609ec51186b30fc625ec7e28f9d22163c546fa84f300765cf462d8e331b06000c29185f32206356cda696dd136a05d41959c45107a5c4414a87710de61cac715996d07d63e8c3e68d7532ea30146d2821113f50cae5798d5b14461acc3f1897b077a4314ab28fa30b860cac48181e2865765d47e2910b1e2a0caa881dccd0e8a3f547ba87e525b9356e6ad99152205000e579900304f613cc7198c5b2e7a00ec6b98a230d661f8c4bd8fc51f3a442c78a8df51efa000c1fc8fd50e3642cc55687e51c5626d40ba8771113a20f41de90c51f4665d47318cc3206608647d28a2d086a0cae1959d3d29a227ee5ae8f6909c64cd4185837ca0671f3402e85431e4a463481995a48a8727ec2a14e6392060faa001cf7d0a5a2bcc801827b09e638cc62d973d007635cc51186b30fc625ec8858f15399a74e4ac28cc30ee22274da696dd1fc60ef48628fa312060fac2d2865509f2000c10184e3311a398c99a40039e4a46342229033886a40cc3ae4903b2ea25ec7e28f9d22161f346ba832b3a7a3c14a6897991ed225543ec837c9b0713ccb9e803b2b6a0de42bc8c6305623df4c668e9539da53d42d296dd136a05d46c189033a72330c3b883eb107a3b549ea8d75077a43140019c5534924c82481c3f91faa2ab4a7c89029b0773343a2427ba34a2354579897b1f3a442c78a87e30d6609ec579897b1f3a442c78a8d829ae72bcc801897b1f3a442c78a8dd3234a23543f186b31ae6360ec8a94bd220674e41b4882503a22b926b9c7e30d6609ee7a68d5b3a720da441281d134b1400e3f186b3355a4eb458c80751b3a74e43b885fd1fb92bce579897b1f3a442c78a836320060744091500395e61f4c391897b1f3a3c548018825153609eccb2917d253a35cc96c8afd1b06396c5398e531bf25954cba8a531336098c5ae4d7384f66594e9a8af30fa620946ce86a520062a6c885836312f63f147ce830d20ba10ec8718d73203616b213dcaf30fa62094e9a8d9d20062a6c885836312f63f147ce827b1f36356c1789b7d0da6236c46a84192bfa3c8ca068f0b20453e6ee9a8af30fa620946ce86a50836400c54d910b06c6117403e8c5b1f36503421d9df5191602c27cdcafd1f366ce213dcaf3221609ea579dd351bea2bcc591871d08d6372cd2c8dab145646946ad4dcb9b9625ec731446b96461c746e58af33a6a25ec7e28df52a0a11ac0ee8c33145614ec80191711d3a6aa229dd1a51be528aee128aad145530ce6f697cd193a36ac619853b27992c8e59195050106372c5799d3512f63e7478a8df50a6614ec8d28bfb19a637cce128aad07f21e6c22a87ad252a12ac21181dd25c9334e23d853b2a0a14cc4ba8cd30f0215cca7c84131cf5334e8d28d5519a6332c6319b4535fa) (ReplayFast.packedGroup 6 0x1eea579ce231635018ed7c9d350f76018c2858af3104a0da4d509be11c4619ec3d6819a95e72d8c0f58cd51696246a031cb6303d633546f280b51d2a2d642f180630086128c3f6945112376db494a891b15e6056a031cd290f5a388c6e947bb9ef235ccaa240f3863a03cc8a0946d0f7503ce42a80f283870eec0e180632f720c7474d83f280c75ee418e88550f06018c6614e9baf720c74a3683731c06340a0e1dc85038622cc451c4c91ae633825cdcdc51ae630f21ddc3bb390a070c4598cba9e672bec94a45e39dba2bcc70243bb877674d42f1915535f23df4c228f328bc7178c3c080d11ae62e6a2f1d1551efa1be4d7c9d351e6534ce78a854a877774d45b1831d077623ac0e187f31976388ea02902a95c7128c5248ae291d76be42da88ea80e71a949b843bb95fa0eec364899d15ba32ea475c05d11d5422e039908a8fe755546e9476384b6412e61a8cb09b472e8c2514fbb8aaa30e2691cc6318b60ac433e489b841a226a41dd44d0b2511eee42908a8f670de42bc4c6bba6a31ac3d987fd1391282e8c68a0a92a742b44aa4ee3a15a69e40ea87990c5a5f74b6485d91231114e3c184531985438eb0e84a295f7056c50a834d26fa07744159b3c82b73de45198b93367a65e49be815b0fea070c57d90e3104a6f8436988fb36fa13246e99bfd0f5a74d4771415b97266cf457d818d32f24244702937d26da54b4519815b24fa45e457e8dc5387a0564a829965211a07d40dc8d0112a611ec7648c631c272a042514a33b22a0f620adcafb031a2e4cd9e9979212238149be8afd1b8a4174bda4b9387ca2e4c0ad81b895f72bec9be834d32f22854d9e8a331ef2390c4129b39195601f4cb28e130e4928ce41d8a328587322c2514afb90566cf40ee8a1514662bec3fa9aa11c851a6e60a869b07852bee802898303ea5104eac8afb18b53d8ea3e81f4946706e45c9d9651ef12f4e67584a290573de41f29965322a06e41ec95c1174a74d442e81ad07f2265426450e3aa0a07d22a5db6d1ef135ae8a889a300353b0e29e8c8b00fa1c947ea86a5067a40c20fdc1fb1fb93e8e6758fa305163b0c64587151b8a14f4412818d3a1a42448ba802532f25ed46b5807d34aa152c39292309d8702c4ef0882518b628227d1d61d21a633cc94250d3904a5874e2c90d33852338a2a5d37d1b8a2934050959928f22854c5e825d19da152ca9644a389465c347d19a7d1ae62a74aaa8ec31256400c4a990e29d873e8c7619df501f208344159c091f463274b8e820510d24a54cb281dd17a52beed568075258a2bec7ee4fa3abf220ac7d192e9172603e4d3e834d105655825c9c82b1f464ba4434971d040a4a545c98a9d2bf265e404e8a331ec53e8e7d182c31a461554161882b2e3a0274afc997911620c9407c8fbb3bea65946d18825209651449428dc90af12e4e5c995f91bea1d8c04e997910565c743f983292bf21fcc415971d311a2e4c7118df50ec60274cbc82c3040a412c27447f39c460b0ce4c95f91bea1d8c04e8cd5105654825c9cdf50ec65ea2711cdf50ec60274415844894676b34519482b905603e47118b932bf265e404e8f830585388e71195f9172725d4efa95052e1a438c41580f9104a3e8c4a98edb090618ac5c98ec29c4720ac07c9df51c467014d1e9915358a5414871970d104a25d43f98e1b0ae634ca241d845090518ae31585e324d9388e7118bd5114620ac07c8e9b153a21a4bdc89d5193a77d4db69915252a6b14a8290e315b65c34be28555104a18ac7ee85e300ea2f8a711db351c4677d4c8a9a551d362a74d9a97b9358a20ac07c957d0e7671e482190e29c4720ac07c9a7d114617b47118f3d387a77d487586a5322a55f4d629c791b39228e41580f93bea5414d50970c9d3777d4db68df50ec60274c8a9ac51d36228cb2c4e9b905603e4efa95052e1a209487185551fba559474d4adb95b62e72415da7d105624ece029df538da5414871970d1dd6178c4f9505b9ffa416a49dc93b3bea6db45dd8a9d0ec635cc7b58fc51f46541487195f9215a5c341b082b92cb215942aa8b1b1d366ab45014bbbbbea2eec7ce893b3bea6db44d997b92f8a3ff45659a5500b52b2ebe28acb2bf2348c04e90ad1f3a24ecefa9b6d0c0207543cc92950366438c9b08f2514420a5458c8b1a95972b2c415cf9d127677d4db689b292770774711ce230139178e70e85e286274e94189405b94ba016c49d94851056725468196192d1a53a282dc05b16b77254cae8b5a92971af4c22959496e774545b94acbbbea3e8c56590e32a0a224cd3e871d2e1a35cc4a59171153a7094e4a8ffb20b650c40254ec3953a35ccd3e4a33841a28cc10687eb1d864f044c6837a94670f943f58bec85170a2c8314ffb9b1a03543dd42ab926a0aaa109c7b504250a2e145846293d774544f5428b925a3dacd9e855505164d84be28af90b9234947fd428b925a3dacd9e85551ffa2f946828319392a18a44968f6b367a2f942e48ffd1a0a0c64e4a805b17913fae3da8be51a0a3faa0f5db3d1ed624b216dd18d30e1386eda6888534893dae8318f6b0eba3c547ce8d7309b23f146fa8e1b05b607ac772828b14663d6c8da854509c66b74a2a8a4d0b322e8425a87d90f32027460282951b260d8a145c2db1ed61d740f5846306c615545e88c39104a3a542bc90531b92))) (q (ReplayFast.packedGroup 6 0x7ea2c9cf33142a066c7d5859302f53cce5bd854b1e650c0e181872b0e49164e7d989a296a733342c98b528da72094369456b8ad61112805d7cd144664546b98bfd322a51f4be68d731e2a3e747b58fc532f20d84a2a90ad20163c9412d8df50c1a3c546c188131599096e7b590ad28aa65e478a8fc504b6100c3f44813a8aa37d48da9859102625ac2b291cd25424c742e988232739402e7b590ad32f23f148059c9d2aea19224b5c96b037a204c8e683b52c110dae4da9c4521e53dae8858f6a88a7711491281cb08a5362ecba8fb90f713d8e1069b4d216a5b72159cf3d17a52cce5998d55056535ee0318fd2942765f4509506390ba06b4681494b86c6252c8314453863a114c4dc8e031a061ab2021c81d13712c2e5028b0a936726cc41e43f39d360fcc22141bb88b23a6ceb24b4b9f7258c20b1ccc31976058a0d1caad1b3a23f47d4482bb22a3de20adc15b2f6a20ac0f581a3169606ec1dd804312922e6c6bd8f6283772d2cbda8f9d02b643225a5c1a3169606ec3fa8fb91b1506ee5a59aa10347743470281a3169645e40dd87f5033672144ba8da306d63cac1fd41a3af6a20ac0f58afd17360c34e868e0520ba70f47ce815b1292068c7998c352422100e2b284029e675ed47ce8f32865745e40d14bdb9b1a188a0d1cafb2191128e97884a29f773eec251477b9122128a7d1cfa3094514ae29584a29a5734ac2514d6b9ad6128a7f5cfeb094527ae4f584a29ab71024251428b8516128a109c2130945378e6f184a29f573eac25145838b06128a0e9c1d309451aee35d84a28a8738242514a939526128a7c5cf8b09453dee7bd84a29bd737ac25141138226128a6a1cd430945054e0a984a28087010c2514d8b9b16128a569d5d109453cee79d84a29da73b4c25140cb8196128a489c2d53491432e61c84a29a7734ec2514f2b9e56128a09dc13b094538ee71d84a29c970b547254beb97d6128a629cc5309453ece8a884a28f871f0c25149e39ad2128a7b9dbe90945364e49c84a289c754442514f5b8ac2128a171c2e309450dee54884a28ea71d4c2514cf399e6128a075c0eb0945336e66d84a2926724cc251404ba692128a399c73309451c0e38184a283670484251405bb182128a565c0a9094526cee6084a2940719442514bbb8ba2128a22dc45b09452f0e5e184a287a70f4c2514cb39966128a26dc4db094527ce1f484a28807100c2514c839906128a775c511094524ee28e84a2a1d769942515043938a128a5f1d0c509452b6e8ee84a287e709542514e9ba6aa128a0cdc7b5094519ee69284a2923742742514b6385aa19d2579dc590945018e5f284a29637341425150bb855a128a761dd6d094511eed8884a29fa728c42514443b2da128a361cc59094533ae36684a299175834251401b8036128a009c013094543ce75a84a28dd761b42514c438c0a128a611d1d909451a2e1868b933ad228f25c9c62d1b4a23e4b2442b3942633820e5d5790945188e2da90b50c452bae322877523f100ee76284a28e9728143a5488380fa220c54a4df39be626941a6803a9be737ccc4e8ac315d607d26f9c1dd00752bae575831d0fc52bae575803b80764b92575c1dd313a2bacaaa822b1be674e40e546a3964a1a8a01dd2f5007626941599d351ae607d4aaa892b1cd61f4a159c03b134a4bd46b981f500d75554801892a807700ec03582b332f22e4cc4e42b3856607d250dc31109450ace78a809b252a3e7497a406b8a1a01ac1598d3514361a2cc4e4a1b8136286c6118c4334aa42d44a68df30dd61704251876325e91bae621894d0136263497a86eb0ec6128a159c50d12ea65e4159406b8a1a01accbc90f3313a39e48fe8a1b1be501ae286868b313a286c6119395216a12a46f9468b99aa026c3459294a1e725d4cbc989d0fd6286c6118b932b0242d48794c438cb6310a01dd2f5007607d4106806b056762741f287eb35d21f4a035c09b268100ee04d910b2c623daa5b9c71509453ace2da9af912f23ef421a805c903752b440d8eb316e52b8e16a8ae3187a3154bee99ed0075428e5ee90a300d500ee69e8159056600ea5d1c39d221628523b5d6550ed51a8e98686a29f07442c7b58348a1a72b746ba8cba8ad715acad2439387264df25c9cac3172503ce25180f32c3a434c36940f389461ed407983bb1f0672145d183fb06d53e0e3da836b1f06322c2669959039a1b346718c591db61c5429e87b519d61b0c201844334aa4d747c28fd3173a71e47ea4fd3b87a0a2c66a997918a271227c1c7b512ea72145d1836b07f63cac7a943fba50a02c41fd452b85161d722d1c58d307a168c29540f3877603cce428f8309463f4c4ba8ceb0d86100c9ae8b9d2afa4a1479587e29fa71ed4e4287151fa625d423d4fd38e2a02c210dc7ed32f2394488a93ed04353e0e07983bb265a3e0ca5e99791f9a1fb46589b6d17693e0e7c18bb52a0a4912079c82d07764cb40798cfba36a33ea079c0f31db63f4c05887e29fa73f4ca5e910b07b25ee43f54fd38a7a35145268f9d32f23f4c0219c3d179a3b0a7e9d97901e63b6c6a28a4d09463f4c85d9b29104a51041de8fdd33f22c6a079cd45280a1b4cbaa8c5936fa52f4251997921761acc6ce8b1911fa6a221ddc3bb105a35cc1ec81c3a0061fca1ddc3bb038603cc0318af316962d8c0f58cd51236) (q (ReplayFast.packedGroup 6 0x54c5cd860c9e37174c65a9cf09af7136c4ba9c3d0336018c33d8f391af6403478d97c51672286c5cd87caa157052c0e984db1a8625d40cd90ab17f61f8c5e18155239a016c35d83b5071216cc3f2834313851aee35d8b9b1099016e0a58d4309b642ac5e191cd0aca1f8c0e98975387a5a54789952d39e2016c7d987c30a5616b40718c55061a0a0a855c3b505da310c7ee414b92ea70f40cd814b1aca5a5465a990d21563b4c87287c502aa2fec1768c4308953b4e38689751da6054c059801b1436073481d847b13d6318ca608c85195540eedf28c23274a40ec2b5414b92ea4bf400d8d431df206d40a58e049a8770f451a90a536b2350cd70895b0336028c5aa98d529820b8c54d4d43a00a350c01d84db05f2066c0898c8b1236430a089c4db12ea066c6118c8317f62f0c50d83c302aa37948e683ad39e26a341fa8c789e272b3426d95fc9437066c0aa81cd1905016e33d819b15e6016c50d8bad19660734789493b84ca263426450cb98b66ce23f1d7c517853caee6c8df299d7305493697c517392f8e8a28df29f773eec5f19544947706546f94be397c628ec6b980f31f8a3dac7dd8ceb00762ff4a0692b518a265e48248f2b2bf92f8e6758b1b00c60514a3e8d5b1be606547dd94b117c63c727ddd9151f7633ac58d806325c21acc3f1819521950daec8a882c9f77336c7dd855506d633ac01d8a3b296224ec089910b0fa5044e66d8fbb02853cae16e8bd299b754146f94ceb99d6336c6f9947d01e5336e6758cdb12ea3caa695cf531a5603ea3e5c7cb1a9a213466e95e499d7336c6758ce302260dac66d90e305161b0c1618c5b056601f4149833b1faa230c6fe8fbb18a637ca089c36b19b6438c1458ceb0c5a044c67186c318b63054e1e90e305162dcc29e82c300fa0a4c3928fd51f761a9419e8f5318a265e4818411386d6336c67586c318b60b0c1598ce300fa0cec7ea88c31bf9314e8b69c0113f1336e66d8e9b1fa6314c4f5811301d62f4c8da83e320861f4a1f1cc5b18c60f8c9424cdb9916246c66d8fd318a61dec3e9c7d31c862e623e9c28b14760b44cbc87d33a3a4b647e28bd305ba16b48248679201603ca3e9d8e51be6390e6218e428ef746d45e949eba95a71d4645459b80c63df453286f921da27ac2cd4cab9d3619f251dca3b195619ecb504cab995628ec3bd820d0fa6065438180d5290a2f4c7ae849b11a6144a381cd5b25c11f4e51d8cab29621dec5f186b28ef71dec7fe85552962432c33d98a0947732ac51d828b041a03aa83dc61b18c528ee51d8df320f665e43e98d10947728ec6f9907b0e0670046f98fabaa0a4ad2381ccab1ffa5ee4be2870314ca3eac7f5c0631fd62d423e9d47d01e64f7251dcdf31956102c51d86f91be654147fe90590fa6172c48d89e301aa2c6c0e5837b1a76322c6758372947737cca82840b21da41643e985cb123618ce58d81cb21e5278e7fe82dd13c6172a83dccab20f62be43199d0d1b1a7154aaa8a3a8c6741ec65586330575128e5f18df285776ae423946338c660aec5f84633995641ec3199c9508e74cb415dd91517f918ce2968af911366fc410686330d5a745491282bb08e6316c2518543173141ee83d8cab06d60e2458d81cb06f606340d99af105ba27cc7e98c8b123643ac6218b98a1d709647e998a893e71b0c6758ff913fa24aa0d9ccab20f60dac1c48b1b13c606cc5f84cdb95e6438c64541b3a8fa05146f981b304b10daee868bd29ab764542e5507b9956018c83d9d0d1b1a06f437c8d5b06d6555466d9a44a0f732ac83d8bf113e6018c7e990eb04b23e8cc728df293e7083403186c30586316c4f9867b1e725534b5a8d5b099a2a524f9d47d1be541ee031907b0df227cc87689eb1ab60dac36182c318b62a54482959d0a263054cfc86aca0f7018c0de907b140643ace229c751fa60aee16191750eb521ce7ee8df2a0f7018c0de907b1fa6356c161917510e541ee33d8b98995706344154e73b1ba39ca2c1c76d13f235cc3fa44e3b17a3b8a0a5cd731db92b4e5698df2847746b47ec823b2f82052c54d891b09c62f8c40e98092982160c4868b19107a3f8c27e8caa8167066c4ba815302a9052e8d6823b0296381454d8fd92f82138c7928edd2f823f640cd83251f3a3dac6b981dd1df242b4838879903aa6004059414ba35a5f047ec819b04765ee40a5926d20f6530433d8a9b15a6138c39582ba86e7226c7fc507ba35a5f0411d8fd92f72116c0cd926d159a2a6c5698be3288a1cac7ee8c6316324eb483d820123ea0dca7d1c67b1fa5298e79284428047340c4ca802294f729ec5314df39be61de204dc80d15f240326f9d2f51be6026c7ce87928657410c221498b98b62a52655cbfb152937aeadc8f251b2508ee6f5823a8da74eb48218fa8891726540ee88fb091622d2721cc5b01611dae20c876b0fe937aee26809a905720ac7028a151bd6056ce42897526fa390c3698f2b195601f4259898a995732ac6499b3d043637126f5ce43105638143fa91792e622bec50a8cb11c0a37acd9e8cd506561fd2415ca151056390c3fa8fa32e622bec4e8482b942a72144ba882b35421a6a415ca15390a25d48458f79179a5414415996503ea0f640dc862b0906268a845c0b12115164e2c987f51e662854bda8f9d0a962bec94a942d03ea384c5f18f731a26) (ReplayFast.packedGroup 6 0x2ff4c8a932d2a0a03ec106830309b2077424588b506b615cc278908389da42d449581d3275a3ea48418d9c86073f04181968d384a15cc3c081330136248eaca8c7b90f25a72181d881041a2e94181807d18f608ac278870b09da192c09990b3210742140ec800490c7420c431472b82aa1cac8694d5b9086302c64d8be2a12737d41c984d9212622d40ee8cd51e2a1304271c4e3011616ec6ad8df50726136484988b503ba248c5c1c9751705356e84988b51bea0e4c26c8f151ab61db42fd8843239a416c7788fb301f5356e6fa839309b2424c45a81dd1ab5138e6fa839309b2424c45a81dd09c6248e3b68d5b9ab622c2271c97509c6248c50944e390862ff407d9915265a05ac43981d31d86138c2fd47dba39a1f6a849cbfd322a4cb40c5816b1f7637d41c984d906b645b482988731f8a21341de8f112fba1f6484947dba4ea1f6a849c30d36523694c0690928b67186c8064923947624ec82d91cd1245364e2518d929ab70c947dc8fbb1169002e04588728bf717ec5fd9afd001631cc6314c9b80164fd464d8a129fe721cc7f98be2829752147e8487bb84a21ea431c0db10e505ee60e9af901b6284caca83430e72605208dca0502353a8ebe28a6521da05ac82c905b24ea3a8c0bd822d1ea5138e8e6905a97e7210c42a800a96272c4c51d905a96272c4ce2a8de520b5172ee9c8aad1fc70d6c6ce40ab82d606922ddc08b0c06318a281ce5136da3d324e9c84320b5046e0da811b25fa274c281498b8116074c6f9505ba0b6174c8cc8a611316286a381c703041a555418e85ba8ba7160400d90a10ba6530405587ed1ae658c41c4401b9316006a2e9c5d31fc602ac00d90a11e2a3bc4a34835b17e6172a00dd0bb003652e22e9d47d0ba53f8e7f1898baa0a172a7f1ca612332286c23481450ba71bec97044b392ea12cc0aa508bb90a422a37dc6fb0ba646646e085cb36da298405599652a0a11a40b58ef1107a3ea47f1969d28d252b49d680fd13151bee8cc85cb14c26594a828a1b08d1174e2e585d30df6541425145d3b6da02aca828ef128d20d6c5f946fbb2ca11a25f9db6d0b0237048cc8a6101566594c8a846925c2286c0b5969d17e61bec4398a13067a0e242e981d332f2138cdb8886302e231cc0a591b51db63f6a431c86301551bee79586faa17729846e092e1217653046ad91410b66170c5e584f1015665e400d84690dea054a6adcad90fda45e4a3480f302e1004ecbc90ad00621a0a00dcdc114c2006c0098d5b25c242ee7fe899382d63292009c01328fa4b82009c013003616cc2e191411b8202ac5308bcb1ffa13c49a089928027006c00991650d1a3eeca344013803629848cc8a1b1f72264c7fe8702803753042d985c3228237040558a612332335400d8d5b25c22f2c278997902a71e4c2e5401bb89a1fb450d480383a60a820a5cef128d111ee1ad8a129437246c251883c97970c745e5463b93ea18ea7a9d70518f937ce7268df2942756f46f950d3a58a37ca421d0e51be540eec228df29d8755946f941d380ea37ca599c02d1be531ce0e68df28cf719ec6f94c0b8c3a37ca841daa51be524ee79c8df282d715546f94f2b818a37ca30dc3b51be5026e4468df28c071b746f9507ba9f237ca06dc7e51be50d6e4128df29887310c6f94ecb9e8a37ca045daad1be5090e1768df2903726d440d4b5b9ffa2d6a745d5d91d1526ce48d89b28aa755742a9474b841a1d2a5edc20d17b5254e316895284f7066c13d4e73869a56626b1cd631ed53a4e2b88f6a8eb775643ad4d8b840a362a311c20d0c451a8e7fe86a295473eec55140ab863229848cc80ab20b711a4cb285ca9a3742b43cc8111144214f45314d4b9cf247f46a54673a82a19cc0858a051a36416c0b883b50a2a6a347398e928ce7042c3398e93082a2034a0a8243140a022c82d8ecb1ce60d6c91680da8ce710544068ea5282a042c502905b1fe247e4339806d0d2a41ea82dd30d20b64f7468d94150c0605c4406841501363fc48fc86951db201b430d8f2b18f2318c33c8985359a05aa399caf312ea2fece5087332782420c49d495b92b6302c77c50ab946a42941be4d439a862f6443e9075215631cc599837d036a2e6a599dc3d1a862f6443e9075215631cc59980e103a651b442a9cf11d8640ec5fd88431166434a421d55510852cce97e9c3d1a861c145ec887d20ea42ac6398975036a2d54c6a8b331aaa22cc5098e1b19752cce97e85d3214222ccac28d73166531ce4ba884d1a9a31cc97e8f53143611ea855cd4310fa2f644ba90ab02963532855cd4310fa25d40cd90ab1006006c05193f51786054c8728013217673c2401cd4310fa42ac0cd880319b657f2855cd4320ea21f44ba837d02974bf400d4d4392ea70f46a1814b215635ec789845b17d631f4c669ced201a00ec426897317353c4ee1e8d43029642ac6bd8f13196a136c4ba819b1bca47343f1884d2bca0e2401d9a8d20760fd45fd83c302aa0c8c3d147e3829642ac6f997c51e3754143dd4f139be6136c7894d7ba15637cc0a584db1a865a54789cd4d1e2635ec6f291cd39e23ecc82685ac9af7136c4ba845b17d631f4e76897303a754b46b98c54a157052c26d90ab03a636b4b4a82f883a7074c26d8975387a35ec78d91cd00362c6cc2c81530fc636343e547e392ea006c80698590aaa)))) (q (q (ReplayFast.packedGroup 6 0x60c1c98c1b15fa74342e597cd077674d49b69555041a0c7449588eb10d65014711826b37c2426c02e93ad369a13b47018b630a3675941e289b888770e4c0c18c1b3a1a4db457e85cb2f9a2b0c1ad83bb37c21a9421d8fdb15f607ac2f1876b1ae62b8a7eddd3506b63f5403e88fb37c255544958e2325da426c2bc90d288773b941a289f908760f7260dc5cb0726418478d85cb0726418457d8c1b1ae65f340c18ac3193a24b41ad83bb0b0659547ed8b9b15c6328c8514fdb8b960e4c8309d351faa01f447d818319263f6c86593051c463c8c4514c1b8726306c2e590611e35306e1c985cb20c22bec6b98edd3a6a306c38e8c6b0155428ecba87ed1d92428ce9e94d929a237ccada8d8a8347068c6654edb86b609ec9428eeb18863b6a665cccb198632ec82d4b339666434a7edcafd1fb50dae3dd8d7306d5172e20581830726172c4168d7300d62bea2e5c18307261accc8a90030b9655143dd892b1ae646820c1cac30726060c0f581dd12f5060e56183932aaa08340c19d3520c21264e1e87cd1ff6242c1ce849534b246b43168693301a541409184a31b76246c3c087f30e96130c9e68453266a5cf48598a6318911a4ed2c8ac3092a18b41c9955509321f348309c3d3a6a08343f6918d2a0a048c6dd87f30e96130c9e686932669242e7fd8393158655540c184990f9a4184e1e9d35041a07744858f4d0eba3e7456c8d5335ba4174a8283631b761fcc3a584c31dca1a4c2a24d53aaaa126456e8d751aa6340c4ca8b8a9ff70e4c0c18ffb1126048c1c98ac303060c747fd9d3503ba252a289c4351ff674d418e80ab02d672547e889c922c2455402e85131fe5224e44981ab20b5252e7a695050156252c7e848f3841a555447989429d6773347594183830613ea61dcdbb1ba5060e56181dd08c536ee9d6808b1b392b0e1c98ac315f655546dd49dba602374a0b9dacd174a2f04ae090f509fa16ec4e691e902e668e26ddc22b0e0612647e086b29217242caa24703835a217465d8cc319961c0a1c9c39332f236ec7d089db03060d6c61d8aa30eba414c49681eb05a2316c1ad905327d2118c1ad816b11f640ac5098d530a2615e262dc20d06b6414cd6e93e904a2151412e8c5b18c624ac9428c15296a695485a8cad0a7a3cf46758d531dca3ee47459a3515060d8c0b58ffd10f51b0eafa85fa98770e4c6dd8fa10306276ccbc8c3b12593f4e9428fe31fa512ce03e8c730965206e1068995195a5b74495881b38ea1b0c62186ea987707ac106835b08c623ec61d875b00fa3d8c4c54c3b86b623ec7a69b6d18760e0c6a94c3b83d6083485a9b4d187669140498ee52e7a107493e8b2887070d6c2b983628eb70d6c161908b250a15e462d8c4321a5060e1c98dbb32f2060a4c5c33b1aa52cce59998cd18c6310c439447b9816210c23d49db9efa14b41c98dbb1f4265e40f584631fa2060c1ad8c0b11f60d8c2b98cc3216a276c4958e9513152fcee428bf2a13703f42968f7d1fa2330c85a89db12562d649d6909a9fc7310c62d4dbb87260d345618afb1b760e4c1a68ac315f63aec7f1852d04561d6c66190b512560e0c8fe87cd0c9633cc926820d10a65cf432d8efb137616b4615907325b23ee412e8c49360a3ff435949bba16a24ac1c191fd0f9a0834429864b19e65cf41f28c3b0cb629cc9268fb90d66430ccb28ffd04e62b344dd8c488eb706ec10683e50eb6196c9f289dd01a65604095903500b2348ca028d9c9fc70e4c1a68ac315f63f8cd068ebb04560f9460187b3197627747a581230cb606ec81a958105e601646718d9c8f670f9485a8c3b0245144e85a84ed0ff65f1428989da98070e4c1a68ac315f63f8c75d8c030c961ecc39186b302460d6c81d892b1d9637ca601cebb045642d465d87230d66300c8aa903b12453f8e75d822b07ca416c6dd865b03763f8c66590b50c9624ac61d973d19e60e0ca02964d23fa1c2c6ce9c791aba25c41de81330aca03541018c3d18aa27e459d8edc8407244c1018a728267226c18289da9fc736ec0dd8ebb13ba560402c87231fc536eed2c8ebb1b751c2e3118513324a03544ed4ebbb1023f0411581bb1d766964a82991515ca1c2c32581332166709484281d90f166aa2385c70b304a01642b98781013631ec43d43fbb102146a441caf307ca2774338920519660164441427b8d860b0c639827a9b4772140cd8da307f605526cdc20d1b3506ee10687ea872711cc1c988b5185a60340dd968d38f25794279818b06b60c0c07d937d22da424c4018e4b1df269547a185831a9a34ac82a82da89e7062c0dd9c792bca5a341c988b5185a603418180fb26fa45b4279909334aa3d0c77c8d4d127a4154eb882db1e4a128c4d941bb872622d40c5835b03763f54181937d0f36424c43641bb872622d41ad81bb0727077426c8303072506ee6ce8fd5116a06ec1818afa83776ff4616980d1bea424c77c88fb00fa03ec27886c5275a40f48b684f3369a318cd2a8f43053a3f940dd8d4d3aca0b6ca5a9c3d219513ce1ad88fb0ae613c4da6937d212621b41c9916d10063f546ce807d0f364eb448a8c630d7a1cec4399339388a302c82d82151a462a34292874890070d6c47d857309e26d3461d876d1c96200c39d8c5b136a05d427980fd1399392e8498fc5052a2fe443983bd094665d472581928607) (q (ReplayFast.packedGroup 6 0x3ec1b190ad0f26681478e80310026194c30083cd252a4fb461a8af31d1a300453d848513b228e2579cf9d072671823c9cad91f3a0e4c3c94b0b95b20e4c11d88b115b23e741c98793256908ee56c8f9d07261e4c7a64c839ab60fcc7ce8393190608ec0b58ffd0d463fac5858af311363eb4e3c817b1a0602aa641cd5b07e63e741c9803b047708ec3c98acc807705ac7fe8feb00762bcc532472b8336128c569872b18e6320a421d55510861d4c3f98ab3395a310c43190ba8047555424c831d15ba35d40118cca80a7356c49983f2835705ac6f184a303563fca68dc2951a352c2e0b58ffd15e67152351cffd041a1a8c9868b0b00a6166c0a5451b879a29ea005cc4300153fae106816b1ffa378c7f58ea295e72be406a8ff30cf6416a499c20d12662bcc1158a931106146c66590b51c76094a6adcd5b1a66276c8314dd3ba6a36ec5fd8dd31166235445185730f0216ec83d8b8297d738340b492611995276e6ad8d33249a0fcc1c989db34b225ec5d18a15116a048ccb281eb17d60e4c92697cd252a0e4c7dc93cd10763a4ce3692fd0bf6028c44593ad03a638743c2483b8f3220ec0868f829d274cd4a2a8fc5096a0754d4e8e930aca70f498e85fb048642f241dd0ad0f3271040888f832e320a5424e86a510763ea49ba8ec30bb617ea4edcd5b1a66276a781c1b91b8a1fd477881eb1e0662026adcd5b2a8a6db4831c9db0739356e92683931ab66964db6906317d72fac94a4d5b87e6356c1c990631b32555424c87cd3a6a0e4c2818cb9068a2a6c6dd87f28a07555424c85030e0708ac381506387e6356c289c31d2aaa74d424c8fbd01562c9483185129ab70e4c6cc8d5b0726174c5fe8d0b1169174e5f5924d0726174c3c99a588ba713ec5f585d31c821bec1c98f052f32394461a9b6d2d92126a37dc9db222a6db4045ce3109373d347a5940c93b70e4cc744f4b84563d2c7818ccb216a47f44ed45d38726342c5664d5b872636641f98ffd02d6083427d97c51ab63a8c2fd889b0ba6126cb00808b2056340a24dcffd041a074c7d49c250d7a340c24d86fa89f749341c993cd256a3f643c943f387e613ec2718fbb00d634cc1c98f9d0d66312c251891b1f163b6ce808a2289c701ac27d84e306d6056a271c3f300d634cc27d818d072620ac2718e511895138e7b5835b0726138c82990ad1b061f645a597dd14466ca43ed83bd147621ca035c3f309f601ac23984fb168664941c981bb06362ed47e69b6d08424f7472880f2863713ec5a1992503760c6c6d181450842188c1ad9b051036128c0d14da389f62d0cc9281bb063609ee1c98d988637083418d9915256a09ec6d1431b841a0e4cc8a92b5159a422c3f6853d1415352e1a2870d390a422c2598c92837706340dd94bd1d761aca0ddc39303760814c8a8f4d159a39446a541bb841a06ea5a1c473168613ec7dd83931b320d6c1288fbb07260c6cc8a93dd00362fcc2fc431b86b6414c1288fbb256a57f4a068bf3b90a2fccbe2825d2a62695418d4c9b8bf6326c4394b4389f63eec1c98d9909f608345a181bbb22a3d340dd92b496870834a5e93dd037706ec845401ba7ba35148da8fbb17e61f6cbe2801b14762d0a27dc4fb07e6012c1c98d731f3a118c6998b7b2529118e1c9846302e6084c458804b20061fcc511417388c60b34025955502e636345ed8eb311e6332c01a9d3910d6609450d86b282e73e741c98fd902e6012c3718b3303864f72599cfd907262a62371cfd900960e4c80199150fe62a6495a41739a664a52231c20d00961acc23181730dc61c0a281c3930a061d72025c47309f6012c1f9c82d322a5512319c4a3123618cc01d8f7b07e6180c59988731276416a025c04b0426212c105cd330c273e741c99294909764944258393041a352c23186131162288a309d0ad0d66128c30983931a86066c569872b1b2614f46398f2519062e4ce288d830e6275a41058285223a71f4a7695cd166a05b42a9484b9ce6118c7b5884b14663de2425c623109539ce7208ef136da2b32425c20d0d660f947e098810456332c42580591b0636ec85984a11ce669542614d4b841a08ac31188831995012e7ce839318620e4c3598a231bc63f640259c3d36b2352c23190ad1de25ec4db68d331e4a4074be285b29a97442c6a5404b8d66288c6f18f9d0726012c23190ad1de225749f68c3536da41e448c8bb5033a72747e54de39236364c6f18b1b2f0a72f45dd404b94461acc1c9910b00963f04c408fd90f9a3c0c6c184a11ce669e4d2a833d1875352e8529b59387a352c306810b19da54b430d8e829a97429451a9b590456352cbe286db0bf642ac7a5802b23fa058a6a5c3dd12da0db46a586728097012c659810b07a61cca659c20d07ca08ac5798cb31266220c66590b509da38ec3059d6515b60fea4e9cc431ef5084e56c823aa127424c9be4843908621541094beb8fda08ea6f1cb1b1bc62fac03189d29777066c5dd8b129637473458d8de299672bcc10697c508b62f0c6598c431dd5326e64d8ecb13a5090e30d824310e6284c23a81db068631e22e9c98525da21ca51dca3b1276174a1c9c3930876060c57d8d730795060e0c1843b0726172caaa9d350e4639ac495443b830610ec7dd85cb072674d41ad8fd500fa0b0c1c592851fa61774249875a887710ec1c98f1b1586) (ReplayFast.packedGroup 6 0x192c11588831905062e1f9818b1d460fcc155882b2a0a51f431d8f1518450aae75183f305563dac7518fab07e60e4c8b289492a0a57f4d2c8d9b28193eae1f98fab05575414a3e863ba56a03ccd2c47139c320e4c20e8a6b0ae21c4c31d82aa9f573e741f9839322ca25247d5950519f64634825841d215a3e4cb168e2899f769645668cfb28193a8e1f9818b07e63a8c4c14fab9f560fca665cf511995260e3468f9d0fc2260a751cf6b215a3a8c1f9868d059a5cf47ce8df51756304ca8292b50336350c3fd8723205a3ed4afe84cb0ab628140da842b385a3d4c79d94f515d60caa609cdf5175642b41f9868d2e7a3e741c98759214a5414a3e92b51ad668143fd902d182629ac846982113821e64e209cd5251a1c4c300863b0a3669e23fdc393223a092494a4d6b87e608346fa9505159a35ac3914ea39d46062c1f94ea39d463dac4ae839307e61a344a4973d1f3a42b46d48f250ff670f4dac84fb28fa63946ad87e11c8242b44ae83f30d1a06341668f9d072633b47028dc52a5a0f640dc8f0338da657488a93ed17d642e227dcf6b07e61a34856839312ba36a47928e411d4625240c688bb09f51fee4ae83932d6122eea828acd2bfa102ca068a052e7222ec3fd922502353a8e7b583f30d1a062c4ae8f9d072652427b5cf6b1d4620ac139c3f32a0a09cc75d8f4c9d470fcc7518f4b031a1b6e7b583f32a0a3de47a684fb0db657f27a5d73d07e63d2c751d5051d4609cc5498f4c9e970fcc346818d1ed60e4ca828bfd1ef213ec7a68f4b0c961d8ca0642738e460fca01ddb6d007609cc7a58f4c9d47102c1f94c2387262b22195c91b18460caa405cffd10163a8c559834b00c650c23b1da550ec5356e1c98b6087e70fcc6ad8a7306b6434c5b990e31f7623ec5e982c320d601f4419833b1faa106c6659c79110a2e72869d7cd01e60d6c9428fe321a529ce6ad83f306b623ecbe68a7304f625d4e42847b0776422c3f584b322da324c4968c3d04363b7464d850b02d509ee539827b13f129ce6ad83f32f9a29cc0ad83bb1fb529ce6ad835b07e60e4c5398975390a11ec84584b3182a1fac6498e1b1bda1d2c6998e508e970d6c47d874b0ae60ee45ce9c791e566054c208d9c9c37356c539835b390a3054e1e8975211612cc64987eb07e611ec80288fb031a0e4c70d882b0a1607ac0b589131a962a6c77c8d631dc6695419e8dbb0e7505ae1ad9c85182a11ec0b587db10e645849c686c31325386e1ad85731536326e4ba816b0fb65f1464d4a73872600ec7288a728e97083447d88150e96386c8158ccaa1a70d6c1d0887321a6302c2bc4a739ab60d6c1f9818d072629cc4158f6b221636641a2876d279205ac82988733a4129ce1c98d9914e515ce106835b11f615cc8418cca94e7356c1ad83f3068a05ac7fe887314e608341ad88fb10f6074c66590b50e7500eedb682052569056e6b9815a990742d46654d5b87e6356c641839d2a8a00ec1099b6d02860e4c54988308077320caa28d5b0076378c0a1403b9ab60fcc0b58c832a8a00ece9a871d01562f8c251814297c72f8ce768ff28077320c1ce89f9064a00ecbda95451ab60fcc8b699653a3a2a4c2d887e08077320caa28d5b07e65f34499803b063a144c01190611086130c0a1403b99060fcc6ad89330b625514db6839d07266594e8e84a30076114c0b586a31fd621cc7f980db1f5a6ae201dcc832a8a6594e8e83f31ab624cc496820d073a00ec3958edd0ac627e2641cd5b07e6320c7ad8c9d1ae625ec3dd99650372370c6e9859303d6160c2b185e29eb7320c6998f9d1ab60fccbe683931eb654742728ba3142a22d424a81231f8a42b4251891b0f0218ccbde800b1bc62b4c6c980cb235a14f47928ba105962a2c585868b1b2233140ea86830cda3614355400b9f8a0e4c9e68d49209246b499a816b1fe656240058be310e63a5471994f50b76191409d80bd0dd518ce31991ad00a6256a7adcc831a663e746ad83f307263d6c6e181ab212603ec16884531a663e741c9816b09b6430c00585fb0aca4a545bd8fc50571424e7ce83931bc6114a0d5c1eb035634cc7ce839308a6246c25181eb072605ac849859317c621cc7f994f501b616ec74a90db1d3643cc3758f25288a02f46b194e134aa5154322836c9b87442c6e18a9307353d6e6418d331f3a356c1f983931eb607ac1b1845302d6116c6f291cd20b619ec7bd860310e5116e4ba845b13a62f0a1b1cd3306c606aa229c213252906ae1c99a1914e50d8e31982130c253d6e8858dc31eb60e6a029c9750e55320e6ad83f32f9a320c18e805306c6048c0d584c30046210c83043639906014c1f9831d1ab65f341c985130046084c830884309860d8c4588a728987555424c80233a6a0c7410684a3123636ec3c0874b0986114c02e90b30f06226c0218442990708347ce8d5b07e65f341c98c831266004ca8e84e5116a125409190ad0946256c3a9872b15a6364c99a97bd059614f4792868b17262704eb49c7d177a2c2c0ea85710d0624d477e866d0d5636146f54b0ba15a1e64e20939912a5256e1c9879080270fcc6ad8c83126637b41c98ad90026256c585875304761e4c5fe940d09963c2cafe90ad17261cc44e09d691d0212ec219401399062b641f98d5b041a37d47ce97cd072624cc58590050ea6350c3958bab2186))) (q (q (ReplayFast.packedGroup 4 0x9e4d0298b516ea0e4c746908d03aa69e4a3c83cd34aa168c4059c51159a3c2c52d8acb2bf90a6e61a93ed38820a6c34885530cb939ce1c989491ce62d6ca064a5b980229ac52d4acbb8f22b2c72a8ef306262ae420a905a96b75f145ad9a80916722cc1028bab07e60f6c30948b3975622cc1f9947d2a0a1eec391840b256a5554011831d20c20eec97e834b1566224c82d9cad141a17aa5d5c3f31f3a0e4c5d48bab04e709cc4158f1507e651f4a828393256a696456480f284e70fcca3e95051f3a0e4c5fe92b534b27214079827322ca2524a068cfb231a282c29e8aab252a407461a89cb0c82254a5d5c3f317561a341054bab87e6541495a8bab25fa2fec1f9868d031a54140c58f9d07261c8c2058bfd2bfa4294b9292951d1a4454680808b1266066c48d90430da6346c7a6408b9d72022a5d5c3f30d1a3e741c9929507e65414d028bfd1bea2eaca3e98e5256a1a340c58f9d07264fb461a86db1ad6192c6a18eb11e9a3a34d0a9cd5215a1e64e20829b05d602843a19479180a1c4c2189a79079a2d4c03d46dba22a0fcca828bfd0e461a340c6818b1f3a0e4c75c86db1e9a00ec85298810a7a02ea0c5d73d031622ce1f995050f7622cc1f9820d2aaa6914391840b295a13f4da68cca8317062c10283931f3a1a241f9464b841a) (ReplayFast.packedGroup 2 0x8c24c9be11e161f340394703a75a6f823ddc27307e65414c728f4d0f763c743818fc084e73e741f98393175222cc5ba8f9d07e60e4ca82947d31ca5274391840b04e62ff495a8b6d04f20cd480e9c7915763d3414d92951a6639cc6a1429ba15a3e741c9829b2529350e6a190ad11660fcc5b6901d066a)) (q (ReplayFast.packedGroup 1 0xfcc4598b7504e635cc78d882b2aaa5414391840b34b21c0c4954f1b84e60fcc78d88b307e62db43dd827307b62dd41c995552a0a51f480e8bb50546) (ReplayFast.packedGroup 0 0x116722cc1e583f29167))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okNeg : (runProg 6 (evenMask 217) (sNeg,get4 sNeg 0) pNeg).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def sPos : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 0x8003b01840bc05c02b814808c020) (l 0xea05e82d415c09d) (l 0x1c20d8060826412c094) (l 1089541)) (n4 (l 0x58010006102e015c08201f) (l 0x1d80e5064831c148089) (l 0x1e80e406c02a013a09904b00e4068028) (l 1089541)) (n4 (l 0x30416e0a904c82040fa023) (l 0xe006f833013e060) (l 0xa002000fa04101d80e004001f) (l 1089541)) (n4 (l 0x7e830416a023) (l 68725986746409) (l 0x5800fa06102f015408201f) (l 1089541))) (n4 (n4 (l 0x1780ae05502080dc06a01f) (l 0xfd07a037017609b) (l 0xaa030414209902a814806a023) (l 1089541)) (n4 (l 16980418748) (l 0xfd07d02f0092043) (l 0xe506082ec16a0a9) (l 1089541)) (n4 (l 0x7083241500a004c8250072028) (l 0x1ae0d00648318132091) (l 15301419043) (l 1089541)) (n4 (l 0xea06082f01580a0) (l 0x7e83b40c8023) (l 0x3841680a104c82000ec023) (l 1089541))) (n4 (n4 (l 0x1c20dc06d03601820a004d826410c05702a8118088043) (l 0x8003b01d0082019) (l 0xa002000c204101f00f007001d) (l 1089541)) (n4 (l 0xea06082dc1660b1) (l 3514711) (l 0x3420ea06082dc14007d02a814806a023) (l 1089541)) (n4 (l 0x1d80bc05c02b815402c014) (l 0x1fa0bd0308154086037) (l 0x460070029010007c032007) (l 1089541)) (n4 (l 0x758304162028) (l 0x3601820b5054026412c09204301840a2028) (l 0x7503841bc0dc06d028010c043) (l 1089541))) (n4 (n4 (l 0x5b02d0072029) (l 3416373) (l 0x8003b01d006e019) (l 1089541)) (n4 (l 0x4d00e805301e00e006a014) (l 0x1b00b5054028013209404281840a2028) (l 0x3f41820bd0308154086037) (l 1089541)) (n4 (l 0x23005701b8064028008) (l 0x16e0b404c825c108034) (l 70376663482403) (l 1089541)) (l 0x1d00ae05502180dc03a019))) (n4 (n4 (n4 (l 0x3a81820be05b829c14009f04e826412c087) (l 80273342496852) (l 29139407183893) (l 1089541)) (n4 (l 0x7e83b01b80bc) (l 0x7283341920a4) (l 0x332042011004800c004) (l 1089541)) (n4 (l 0x1ac0c90630310130088) (l 0xdc06001f00c8040) (l 0x3a81b40d7066032418e084) (l 1089541)) (n4 (l 3514649) (l 0x13407503741b40c1050026c12a09203a00e006a032) (l 0x7d03a0104070037) (l 1089541))) (n4 (n4 (l 0x2ae0e106e036814009b04c82180ec052022010c082038) (l 68725986746393) (l 0x8002180dc06a019) (l 1089541)) (n4 (l 0x1c20c905a82a413a099) (l 0xea06082f416a0ae) (l 0x1b00b7054026412e08003081700aa028) (l 1089541)) (n4 (l 0xfd07d037016a09d) (l 0x3901c20c005a82a413207d03b01d00c005702a8148080037) (l 3514721) (l 1089541)) (n4 (l 0xfa05702180dc03a019) (l 0xd60490218108056) (l 0x3901b00d70648248110084) (l 1089541))) (n4 (n4 (l 0x7e83b4092043) (l 0x8003b01840bc05c02b8148040016) (l 70376529256501) (l 1089541)) (n4 (l 0x5840c205502080e006a01d) (l 0xa80490218108028) (l 0x15009c04c0154050015) (l 1089541)) (n4 (l 0x7e83d01b80bc) (l 0x1480708344086019) (l 0x16a0a804c825010a06102e8154072028) (l 1089541)) (n4 (l 0xc10548290132085) (l 0xe505a82a4128093) (l 0xe106e03681b00d7063828013c09b04b825010c043) (l 1089541))) (n4 (n4 (l 0x75030417e0ac) (l 0xc90610264124089) (l 0x7083641920a004f81d80e8052023010c06e019) (l 1089541)) (n4 (l 0x3d01820b50588284134043) (l 0x1ca0b705a826412e023) (l 0x7c03701a8098048014) (l 1089541)) (n4 (l 0x19803e01ec0b403a) (l 0x7083601900c104f027013609202180e0032016) (l 0x6102d816a09904a822406c029) (l 1089541)) (l 0x2d8168074030815c082034))) (n4 (n4 (n4 (l 0x1f80b6052827010007d02e015406c035) (l 0x2ac07602f015c0aa016) (l 0xe106f8358198056) (l 1089541)) (n4 (l 0x6840f407603a01880a4032) (l 0x3701b40d7060828013609904301d8086038) (l 0x7e03d01800bf05a82c8138094) (l 1089541)) (n4 (l 0xda0670330130018) (l 0x70837c198056) (l 0x3b01d00bc05c02b815402c014) (l 1089541)) (n4 (l 0x68418209904081840aa043) (l 0x13606b01d80700370190098046019) (l 0x6f835c08601e) (l 1089541))) (n4 (n4 (l 0x9a83a816e09903e81d80e805502900e006a023) (l 0xfd06e0304086034) (l 0xea06d0338198093) (l 1089541)) (n4 (l 0x7e0300102061) (l 0xfd06082c013a099) (l 0xaa01d00b8043) (l 1089541)) (n4 (l 958531) (l 0xc1050826410007d02b815406a023) (l 0x7e03b41c808d) (l 1089541)) (n4 (l 0x5f82a014e097) (l 0xe506b02040ec074031014808c04301b80d4064019) (l 0x2f015c0aa03801b8080032014) (l 1089541))) (n4 (n4 (l 0x8003b010c06a019) (l 0x75030416e0b3054829c132023) (l 0x9a02840e805502000d806a0320140090046018) (l 1089541)) (n4 (l 0x1c20d8066832411008003e81d80bc05c02b81540a403c) (l 3416445) (l 0xfa06102a810406a019) (l 1089541)) (n4 (l 0x1500a704b8254108028) (l 0x3f41ca0e106482d4080023) (l 0xe106f035c1920a0) (l 1089541)) (n4 (l 0x1b00a004e026411008703e8154086037) (l 0x8003b015406a019) (l 0x1fa0b705a82a4128085) (l 1089541))) (n4 (n4 (l 0x6c030415009904b025005001e) (l 0x1d40c105f82d4140094) (l 0x8003b01d0082029) (l 1089541)) (n4 (l 13422321705) (l 0x980490218108018) (l 0x7182d4148094) (l 1089541)) (n4 (l 0x1b00c105a8274132088) (l 0x720320150028) (l 0x30413208703e8184086037) (l 1089541)) (l 0x1820b505402040c2028))) (n4 (n4 (n4 (l 0x30416c0a1030015c032017) (l 0x66824810c084) (l 0x1d40da067033018a0a5) (l 1089541)) (n4 (l 15302459476) (l 0x1c007603a0104070023) (l 68725986754615) (l 1089541)) (n4 (l 0x70836419209a03b010c06e019) (l 70376663572536) (l 0x312042011004800c004) (l 1089541)) (n4 (l 0x7e83941b80d006002d015209c) (l 80273342496835) (l 1089541) (l 1089541))) (n4 (n4 (l 0xe506c02a013a09904b80e4068028) (l 0x2a807402f816c0aa014) (l 0x76037419a0b0) (l 1089541)) (n4 (l 0x3841ba0da060826c132095) (l 3547417) (l 0x7503041740b1) (l 1089541)) (n4 (l 0x15007d03b0184086037) (l 0x7e83d01d80bc) (l 0x7e83701820b5) (l 1089541)) (n4 (l 0x63824810c084) (l 0x7e83e81ca0dc) (l 1089541) (l 1089541))) (n4 (n4 (l 0xb805702a810c06e01f) (l 16980418780) (l 0x5b0260082039) (l 1089541)) (n4 (l 0x39416a0b00548264128043) (l 0x3f41c20dc06c03341780a0) (l 0x1840aa04401c0074032016) (l 1089541)) (n4 (l 0x2a807d02a814803a014) (l 0x7083241820b604f0274130097) (l 0x62824810c084) (l 1089541)) (n4 (l 0x19e0be050027c12c091) (l 0x1e80e505e02ec16a0a9) (l 1089541) (l 1089541))) (n4 (n4 (l 0xf407582d4152064) (l 0x17c07282d415009904b82000fa074030817c0b8028) (l 0x8003e81e80e806c03081780b8020) (l 1089541)) (n4 (l 0x3a81820bd05a829c14009f) (l 0x3f41f40f407601d00aa05201c00d4048014) (l 0x1e80c105a82c813a099) (l 1089541)) (n4 (l 0x3a81c20dc06c0324140087) (l 0x7d03b01d00c2038) (l 0xe006c030016a09e04e026412c085) (l 1089541)) (l 0x3f41d40e406082d41500a0)))) (n4 (n4 (n4 (n4 (l 0xc80490218108048) (l 0x9e04c0184082021) (l 0x1c80e106e0274132023) (l 1089541)) (n4 (l 0x6d0338198054) (l 8389140535) (l 0x9a02d0046019) (l 1089541)) (n4 (l 0xfd07d03841ac07603a01540a4046022010c06e019) (l 0xea05b82cc15c0ac) (l 0x7e83a816a0ae054029c128086) (l 1089541)) (n4 (l 0x628294124086) (l 0xea06082f81780ba) (l 0x5b0260072035) (l 1089541))) (n4 (n4 (l 0x16c09c02a80d806a015) (l 0x4001f40ec06102b815403e019) (l 0xd605b0200082035) (l 1089541)) (n4 (l 0x1ae0c9054826412c094) (l 0xd8050026412c085) (l 0x7e839416a09d) (l 1089541)) (n4 (l 0x8003a015c06e019) (l 0x16c0b40400154070034) (l 0x38016a0a804a0174072028) (l 1089541)) (n4 (l 0x1b40c105f82e8136092) (l 0xb705802a4132087) (l 0xb604001d0086038) (l 1089541))) (n4 (n4 (l 0x7203841820bc03a01700aa03801b808c032014) (l 0x6002d0072019) (l 0x30417e0b405081f4046019) (l 1089541)) (n4 (l 0x2f01760b505702b013e09d) (l 0x15602f015c08c016) (l 0x7603841920b0) (l 1089541)) (n4 (l 0x6c02d415009d04c825c12806102a8104072028) (l 0xda06082a4136099043010c072037) (l 0xc205a826412a086) (l 1089541)) (n4 (l 0x6082f01520a0) (l 0x74030815c082038) (l 0x1c20da06c032414009f04e826c10e043) (l 1089541))) (n4 (n4 (l 0x8003b01d0082037) (l 98967322140813) (l 0xfd07502f415c09d) (l 1089541)) (n4 (l 0x3f41c20dc04e026c13208702a810c03a015) (l 0xb7054829012e087) (l 0x2ac05702a811806e01f) (l 1089541)) (n4 (l 0x2f016a0b005682a4142099) (l 0x5b02a0082039) (l 0x7d82d4148094) (l 1089541)) (l 0xe106d836019209b))) (n4 (n4 (n4 (l 0x5b02d0082039) (l 0x1e80c105a82c815a0a9) (l 0x2a0132092048822410c028) (l 1089541)) (n4 (l 0x1b40c105e82d4136092) (l 0x3f01c00c003e015c0aa037) (l 0x7681f00c8054) (l 1089541)) (n4 (l 0xfd07a03941c40a4) (l 0x15609b01d80ae03801b8064012007) (l 0x2a80fd06082d015209903081540a4023) (l 1089541)) (n4 (l 0x7e83941780bb) (l 0x3941980c805802b4152099) (l 0x1e80c105a82b4140094) (l 1089541))) (n4 (n4 (l 80273342496803) (l 0x7083781b20c9050010c06e01f) (l 0x7502fc16e0ac) (l 1089541)) (n4 (l 0x8003b01d006e029) (l 0x33a07603a01ac0a4032) (l 0x3601920a004c8258128091) (l 1089541)) (n4 (l 0x16e0a90538248108023) (l 0x3f41c20bc04e8268132094) (l 3252483) (l 1089541)) (n4 (l 0x1fa0f4075030417e0bc) (l 0x1800bd05a82b808001c) (l 0xd083940fa06102a8104070035) (l 1089541))) (n4 (n4 (l 0xd3054024c0ac028) (l 0xc005400e406a028) (l 0x3b01940bc05702a80dc06a019) (l 1089541)) (n4 (l 0xf407283841b80a102180dc052019) (l 0x75030416a0a0) (l 0xe106e83681a2043) (l 1089541)) (n4 (l 0xc105a82c4134043) (l 0x3841820bf0538264072029) (l 0x2ac0e106e0368140086042015c086037) (l 1089541)) (n4 (l 0x1c20df06c830413c09b049010c06e019) (l 0xe00490218108060) (l 70376663851064) (l 1089541))) (n4 (n4 (l 0x17a03e01ec0b403a) (l 0xfd07d03d01820bc05d0274132043) (l 0xfd075030417e0b5) (l 1089541)) (n4 (l 0x33006a02d0138098042) (l 0xdf066030013e040) (l 0xbe053828013e09a04b024011e086) (l 1089541)) (n4 (l 0x3f41d40c105d02b814009f) (l 0x3601820b50540274132028) (l 70374583345208) (l 1089541)) (l 13422460969))) (n4 (n4 (n4 (l 0xab035815006102a80a003e016) (l 0xe106e0360140043) (l 0x17c07282d412808504001f40e805c) (l 1089541)) (n4 (l 0x6c02d415009903080a004201d) (l 0xe1050810c072037) (l 0x2ac15408c01d80e806a032015c0aa04201c00dc032014) (l 1089541)) (n4 (l 0x2b815408c03801b8080032014) (l 0x6c032418c0b5054829412a088) (l 0x8003a01840bc05c02a8148040014) (l 1089541)) (n4 (l 0x1fa0ec06e02d8086039) (l 0xd705a827c13a093) (l 0x15406c035816e0a805002640e806102f81700aa028) (l 1089541))) (n4 (n4 (l 0x58010006102f015404001d) (l 0x1c80e006b82b014a09904a02100ca060) (l 0x4600ae03801b8080032014) (l 1089541)) (n4 (l 0xf405a82c815a094) (l 0x7202a0092028) (l 0x6082a014209904001840bc05c02a814806a028) (l 1089541)) (n4 (l 0xda0670330180040) (l 0x7e833417809d) (l 0x7e83d01c009c04d82480c2055022010c034019) (l 1089541)) (n4 (l 0xea07283841bc0d806082d4140043) (l 0x7582d8072029) (l 0x15402a810c06a019) (l 1089541))) (n4 (n4 (l 0x3f41d40e106e03041780a004e8264128023) (l 0xe505e02d4152094) (l 0x6c032416e0a80500274132028) (l 1089541)) (n4 (l 0xc105a82b4152088) (l 0x1800b605a02000c205c02b80dc06801f) (l 0x3b015407c03701a8080032016) (l 1089541)) (n4 (l 0x30417e07402e015408603801b8074032014) (l 0x4001f40b805501e00d4048014) (l 0x7a03040c205702a810c06e019) (l 1089541)) (n4 (l 0xea06d0338198087) (l 0x3841ba0db03b010c082038) (l 0xb70548290132087) (l 1089541))) (n4 (n4 (l 0x13405e82700e805501a80c8048023) (l 0x5580ec057029011806e019) (l 0xfd075030417a0b1) (l 1089541)) (n4 (l 0x37817c0bb050027c13a096) (l 0x7e837018208003b0154086037) (l 70376529256489) (l 1089541)) (n4 (l 0x7a03601840c105a8274132097) (l 0x7082840fa07603a010c07001e) (l 0x4001f40b805501e00e006a014) (l 1089541)) (l 0x2ae0c906302a013c08804001d00c205c02b81540a4028))) (n4 (n4 (n4 (l 0x7603941880a4) (l 0xfc07002d00ba034) (l 0x15602b810c06e019) (l 1089541)) (n4 (l 0x4001840b805702900dc03e01d) (l 0x4600aa038010007c032013) (l 0xe5071032416a085) (l 1089541)) (n4 (l 0xb404e02600aa015) (l 0x1c00b605a02600fa034) (l 0x26805501b80d4048019) (l 1089541)) (n4 (l 0xbc05702a8118088014) (l 0xc105d828013a09b02b810c06e019) (l 1089541) (l 1089541))) (n4 (n4 (l 0xd7063821c090043) (l 0x4d80ec03e01c00dc06a016) (l 0x16e0a804c825c108028) (l 1089541)) (n4 (l 0xd605b02000e8038) (l 13422600259) (l 0x1f80ed07503901a20ac) (l 1089541)) (n4 (l 70376663457833) (l 0x1680a104c8180080034) (l 0xb404001d8046019) (l 1089541)) (n4 (l 0xda06b0338198056) (l 0x1c00b602a810c082019) (l 1089541) (l 1089541))) (n4 (n4 (l 0x1c20da050826c132092) (l 0xe106c035c19e0a0) (l 0x26807d01b80d403a019) (l 1089541)) (n4 (l 11274887235) (l 0x2a806102a814806a01d) (l 0x7202d806c029) (l 1089541)) (n4 (l 0x10007d02a80e006a01d) (l 0xd805b82cc1500a7050026412c028) (l 0x1ac0a804f01840be028) (l 1089541)) (n4 (l 0x2a807d030815c0aa014) (l 0x3f01ca0c005a82a4138094) (l 1089541) (l 1089541))) (n4 (n4 (l 16980025517) (l 0xa0020008203c01c00dc04001f) (l 0xc005400e4050019) (l 1089541)) (n4 (l 0xe106c032418c088) (l 70374448881689) (l 0x1f40ca05502080f803a019) (l 1089541)) (n4 (l 0x3841b80da06c035c1a609b04c825010c043) (l 3481929) (l 0x7e03801ba09c) (l 1089541)) (l 0x3d01ca0e206082f815a0a0)))) (n4 (n4 (n4 (n4 (l 0x3d01780b5054825010c043) (l 0x1fa0e106c03341920a0) (l 0x6740f407603a01880a4032) (l 1089541)) (n4 (l 0x6482a014009904a02000fa07403201840bc05c02b81540a404802100f006e028011007402e012) (l 0x7e037c1b00c906302d41520a404c82540f8055) (l 0xfc05b01840ba036) (l 1089541)) (n4 (l 0x1f80d704c825c10807c) (l 0xfc05e82d015e09c) (l 0x3f41f40f407502e816a0ae) (l 1089541)) (n4 (l 0x38418c0c00548264090040) (l 0x3a81c20da0688330192087) (l 0xe106c032414009f04e826c10e043) (l 1089541))) (n4 (n4 (l 1474677) (l 0x3f013209704902100f8036) (l 0xe506402f016a0a9) (l 1089541)) (n4 (l 0x2a807d02b815403a019) (l 0x1d40d006082fc16e0ae0500274122088) (l 0xe40490218108064) (l 1089541)) (n4 (l 0x2dc1660a80538224108028) (l 0xc00490218108040) (l 0x1fa0ea06e02fc16e09d) (l 1089541)) (n4 (l 0xfc06e03001680ac050027412808c) (l 0x13407e83e81e80e105a0154070023) (l 0x16808003e815404601d) (l 1089541))) (n4 (n4 (l 0x76033c1920b0) (l 0xc004f0240042019) (l 70376663556149) (l 1089541)) (n4 (l 3547445) (l 0x5b02d0130039) (l 0x7e83e81ca0bc) (l 1089541)) (n4 (l 0x16809c04001d80c205c02b80d003e016) (l 0x2ac057029011806e019) (l 0x1b00d00668324110085) (l 1089541)) (n4 (l 0x2fc16e0b5054825c12a023) (l 0x1c20dc06d03601ae09b04c825410c043) (l 0x1b80c105a82040c2043) (l 1089541))) (n4 (n4 (l 0x1b60be04f8274132096) (l 0xaa03041500a104c82000fa06102f015406a028) (l 0x5e82d816a0a804f8264072028) (l 1089541)) (n4 (l 0x72834019a0b0) (l 0x7602f015c0aa03e01c00dc064016) (l 2548021) (l 1089541)) (n4 (l 0x1fa0e1060827013608702b8154086037) (l 0xc105e02c013e09d) (l 0x1b00d705a8280132093) (l 1089541)) (l 0x1b00c104f826412c088))) (n4 (n4 (n4 (l 0x7e83941c40a4) (l 0x7202000ec038) (l 0x5e02d4112085) (l 1089541)) (n4 (l 0xc105e82d40f801c) (l 0xfc06082bc138035) (l 0xe505a82a4132093) (l 1089541)) (n4 (l 0x7e83701780b5) (l 0x15602f015c0aa016) (l 0xfd06082d4150028) (l 1089541)) (n4 (l 0x3a015408603c01c00d4064014) (l 3121461) (l 0xe106e0324140099) (l 1089541))) (n4 (n4 (l 0x1f807603a010c082038) (l 0x36015009f04c8250122028) (l 3547447) (l 1089541)) (n4 (l 0xea070837c198087) (l 0xfb07503041620a9) (l 0x70030016c043) (l 1089541)) (n4 (l 0xea06082fc15809f) (l 0x6082fc06c01e) (l 0x1d40de06e028013e09d04d026412c094) (l 1089541)) (n4 (l 0x3f41c209d04c015c086037) (l 0x1ae0c905a82a4132093) (l 0x1ac0a104c81800ac040) (l 1089541))) (n4 (n4 (l 0x38416c0a104c81f40aa043) (l 0x1c8098032015406a015) (l 0xd705a8268132093) (l 1089541)) (n4 (l 0xaa03f41c20dd05a01540a4023) (l 0x74030815c082037) (l 3350811) (l 1089541)) (n4 (l 0x1ca0d80680324110085) (l 0x2000fa074030815408203c01c00d406001f) (l 0xed056027011a084) (l 1089541)) (n4 (l 0x1c20d905b0264072029) (l 0x2c015606483041500a004e022010e08404001d80c205e02e015c0a4028) (l 0xc005a0260080039) (l 1089541))) (n4 (n4 (l 0xe106082f8178099) (l 0x30a042011004800c004) (l 0xf405e02d4164085) (l 1089541)) (n4 (l 0xfd075030417a0ae) (l 0x3601920b704c825c110084) (l 0xbc05a82a413a085) (l 1089541)) (n4 (l 0xf405e02dc16a0a4) (l 70377133236265) (l 0xe505b82d4152094) (l 1089541)) (l 0xb605400e406a028))) (n4 (n4 (n4 (l 0x2a807d02a814806a01d) (l 0x1e80e50710320148095) (l 0x6402d00ca034) (l 1089541)) (n4 (l 0x15403a01700aa043) (l 3449173) (l 0x1fa0b404e8264072023) (l 1089541)) (n4 (l 0x3d01840bc05a8250112086) (l 0x7003200ca060) (l 0xfd07d038416a09d) (l 1089541)) (n4 (l 0x7402e01540a402000c8058028008) (l 0x6c02dc15009904b8184050021) (l 0x1800b604001f4080019) (l 1089541))) (n4 (n4 (l 0x1f60e106d03041740b605a02c015a09b04c02040fa07603a01880a404301c00d4064019) (l 70376529264695) (l 0x58410007d03281700aa038) (l 1089541)) (n4 (l 0x7e02000ec038) (l 0x8003e81d00d806102e0140078020) (l 0x3f41b80a004e826c086040) (l 1089541)) (n4 (l 0x4d80ec04101f00dc06a026) (l 0x5e02d4148094) (l 0x3580ed04001f40b803c) (l 1089541)) (n4 (l 0x4600aa0380148080032005) (l 0x69824810c084) (l 0x3a81c20d8068031c18a0a0) (l 1089541))) (n4 (n4 (l 0x9b01d8070037019009803e019) (l 68725987008568) (l 0x6082f81780a9) (l 1089541)) (n4 (l 70377133244471) (l 15301509161) (l 0xaa04d81fa0c105482640f807b03b01d00c005502900e006a023) (l 1089541)) (n4 (l 16845750444) (l 0x13007d03b01d00c405502900d4064023) (l 0xab04e01b20c906082a014209902f00e4068028) (l 1089541)) (n4 (l 0xe1060827c12c08e) (l 0x6d0338198023) (l 70376663482421) (l 1089541))) (n4 (n4 (l 0x6082a4148088) (l 0x6002d8072019) (l 0x4dc0fa07603a015c0aa03701a80c8048023) (l 1089541)) (n4 (l 0xa002000c204101f00e0060019) (l 0x10007d03a017008203c01c00d4060020) (l 0x6b426c11a08401d80b405202400e006e028010806402c014009802400c004) (l 1089541)) (n4 (l 0x1fa0fa07a03701820b5) (l 0x1e80e505e02dc16a0ad) (l 0xfd07502f416a0ae) (l 1089541)) (l 0x26c07601f00e006e023))) (n4 (n4 (n4 (l 98966247579705) (l 0x7503941b40c105a8290136094) (l 0x2a807d02b815403a014) (l 1089541)) (n4 (l 0x6082dc15009903081740aa028) (l 0x15602f015c066016) (l 0x4001f40c205e02a80d404001d) (l 1089541)) (n4 (l 0x31806a01d00b8058022) (l 3547457) (l 0x3701b20d704c81d8086038) (l 1089541)) (n4 (l 14362787959) (l 0x30417e0350130090046014) (l 1089541) (l 1089541))) (n4 (n4 (l 0xb605400e4050019) (l 0x3f41c20d805e81d00aa04301c00dc06a032) (l 0x6d03041360990490214086034) (l 1089541)) (n4 (l 0xd082000fa07402e015408803c) (l 2064501) (l 0xb404d824c0ec04302080e006e019) (l 1089541)) (n4 (l 0xea06082f415c09d) (l 0x7d03b018406e035) (l 68727396376632) (l 1089541)) (n4 (l 68727396114488) (l 0x4001f40b805502080e006a014) (l 1089541) (l 1089541))) (n4 (n4 (l 70374583181365) (l 3383639) (l 0xe507102cc15a0a9) (l 1089541)) (n4 (l 0x6082c013e099) (l 0x2a013208904381840a2028) (l 0x1c20df06b8270136092) (l 1089541)) (n4 (l 0x2ac07602b810c06e01f) (l 0xe505a8250112085) (l 2547993) (l 1089541)) (n4 (l 85770296369245) (l 0x6082a414c088) (l 1089541) (l 1089541))) (n4 (n4 (l 0xfa06c0308154070014) (l 0xe505a82c8128085) (l 70376663457817) (l 1089541)) (n4 (l 0x7a03a81c80c105f02f016a0a8) (l 0x720358150056) (l 0xfd07a03941780bb) (l 1089541)) (n4 (l 0x7e83941820bf05a82a0140028) (l 0x3a0154086038010006402c014) (l 0xb504c825410c023) (l 1089541)) (l 0x7e02700c205d)))) (n4 (n4 (n4 (n4 (l 0x7203580ac029) (l 0x5b0200070023) (l 0x18007d03b0184086037) (l 1089541)) (n4 (l 0x1a00c1050024411c088) (l 15772221481) (l 3383607) (l 1089541)) (n4 (l 0xe406d0338198064) (l 0x4001d80c205c02b814803e019) (l 3350793) (l 1089541)) (n4 (l 0xe507103841b00b50548284132043) (l 0x5b0260100043) (l 0x720358190056) (l 1089541))) (n4 (n4 (l 0x1c80d80648318110084) (l 0xe0054026412e07602f01700ae05202080e4050016) (l 0x1b20c004c8180090040) (l 1089541)) (n4 (l 0xea06082f016a0a0) (l 0xb405400e4050019) (l 0x1c20dc06d035814209b04c810c082037) (l 1089541)) (n4 (l 0x3f01c20d804081d80e806202a814808804301c00dc06a032) (l 0xf4072838819a0c9) (l 0x3841b40c104e026c132092) (l 1089541)) (n4 (l 0x7d03b01d0082038) (l 70376663474229) (l 0xfd07603941820ad) (l 1089541))) (n4 (n4 (l 0xc906082a414c099) (l 0x16808003e81d8070023) (l 0x3d01b00b50590280132085) (l 1089541)) (n4 (l 0x3f41e80ec075039416a0a90520264090023) (l 0xe505e02dc16a0a9) (l 0xea06082e81620a9) (l 1089541)) (n4 (l 0x7e83d01ca0bc) (l 0x15607083701b40a004281d80ae043) (l 0x1ca0c705b82d4152099) (l 1089541)) (n4 (l 0xc003b0184086037) (l 0x2ac15406b02a00e805e02e0154092028) (l 0xd8068032418c085) (l 1089541))) (n4 (n4 (l 0x6b02dc1520a704f026c130097) (l 0xf405e02dc16a094) (l 0x19a0b00500274122088) (l 1089541)) (n4 (l 0x19209f04c82040fa023) (l 0x70830416c0b504c81f0072029) (l 0xea05f82e81620a5) (l 1089541)) (n4 (l 0x7e83d019a0bc) (l 0x9a02dc16809903e81d8070023) (l 0x1f80b404c01f00aa015) (l 1089541)) (l 0x26805501e00dc06a019))) (n4 (n4 (n4 (l 0xe00600260086037) (l 0x7503901b40d704c821c090043) (l 0xd605b0278130097) (l 1089541)) (n4 (l 0xfc07683901980ac) (l 0xb003a81820bc05b82a4138099040015c0aa023) (l 15301419075) (l 1089541)) (n4 (l 0x1e80e506082d41640ad) (l 0xa104e82640c0040) (l 0xe006d0338198060) (l 1089541)) (n4 (l 0x1fa0c105e82d00c2055029010c070037) (l 0x9e049021810801e) (l 0x64830416e0a8050026412808604282000ec07403081780b805702a814806a028) (l 1089541))) (n4 (n4 (l 68727396114485) (l 0xb60490218108036) (l 0x1d80c105e02b414808c) (l 1089541)) (n4 (l 0xa904c8248112043) (l 0xe10648318152099) (l 0x1c80d205902a014a09604a021810808003e81d00d406503081780b8055021010407c028011008003e011) (l 1089541)) (n4 (l 0x3841880c00548264090040) (l 0x3f41820b70540264122028) (l 0x9c049021810801c) (l 1089541)) (n4 (l 0x2a80740290110086014) (l 0x58010007d03081780aa020) (l 0x70837018a0ac05082680fa074036015408603801b808003e019) (l 1089541))) (n4 (n4 (l 0x1f80b604e010407a036) (l 0x7602f015c0aa038010006402c014) (l 0x66032018a084) (l 1089541)) (n4 (l 0x26c13407e83e816808103b0154070023) (l 0xb505402040c2028) (l 0x4600ae03801a807c03a019) (l 1089541)) (n4 (l 0x1fa0ea06f83741b40d704f026c124085) (l 0x1b00c905a8280132085) (l 0xfd06082f40c205202180e006a032) (l 1089541)) (n4 (l 0xd904c81800ac048) (l 0xea06d0338198085) (l 0x1b40c1050826c132092) (l 1089541))) (n4 (n4 (l 0x3f41c20de04e8260086037) (l 0xfc02080e006e023) (l 0x7602f015c0aa04101c007c032014) (l 1089541)) (n4 (l 0x1b00a704c8258128087) (l 0x2f015c0700370130080032014) (l 0x7e83ec1c20bc04f026412e09402a80d4046015) (l 1089541)) (n4 (l 0x72838816a0ad) (l 0x1c80da06082d413609403e810c06e019) (l 0xc003e81d8086038) (l 1089541)) (l 0x31a11802a8108070029011008003e019))) (n4 (n4 (n4 (l 0x3801a20c9060028413c09c) (l 0xb604f015c032017) (l 0x1d40b5054028012808503081780b805702a8100050016) (l 1089541)) (n4 (l 0x70832417e0a80500264072028) (l 0x1c20d806082d816a09904401f406c029) (l 0x7e83a81c20da06c0274136085) (l 1089541)) (n4 (l 0xb40490218108034) (l 0x6082c015e0a0) (l 0x7e83d01780ad) (l 1089541)) (n4 (l 0x18008002b8154086037) (l 0x1d40c105e028013e091) (l 0x7603a0184082038) (l 1089541))) (n4 (n4 (l 70374448889911) (l 0x2fc16c0350130090046014) (l 0x7203841ba0d805a8280086037) (l 1089541)) (n4 (l 0xc105f02f013e091) (l 0xe006e83681820b5059026c13209604a024c10c07402e0154086037) (l 0x1680a904c810006801e) (l 1089541)) (n4 (l 0x3f41f40e106e0280132023) (l 0x3841b80c105a8274134094) (l 0x2040ec074030815c0aa038010006402c014) (l 1089541)) (n4 (l 0x3f41f40f4075037017e0ae) (l 0x8003e81e80e806102e0140078020) (l 0x3a81c20c105e02d4132094) (l 1089541))) (n4 (n4 (l 0xfc049021810807c) (l 0x72831015a0a9) (l 0x8002b815406e019) (l 1089541)) (n4 (l 0x22c0e006883241800a8050827007202800c005c024006) (l 0x1ac09e04c025c12a086) (l 0xab028013209404401d80ae043) (l 1089541)) (n4 (l 0x7e83841be0d8067033017809d04c82580ac023) (l 0xc005b02600c2043) (l 0x1d40b705982b01520a7) (l 1089541)) (n4 (l 0x2f808003e81b00b803c) (l 0x6082bc1520a0) (l 98966247514153) (l 1089541))) (n4 (n4 (l 0x71824810c084) (l 0x3041500a104c82000ec07403081700ae055029010808003901a00a0044018) (l 0x720380150060) (l 1089541)) (n4 (l 0x2ac05e02b815406e01f) (l 8590385205) (l 0x58010006102f015408201d) (l 1089541)) (n4 (l 3416405) (l 0x72033018a084) (l 3514709) (l 1089541)) (l 0x3841be04302080e006e035))) (n4 (n4 (n4 (l 0xfd05a8274136093) (l 0xe106d836014009b) (l 0xe10648310152099) (l 1089541)) (n4 (l 0x6d0338198043) (l 0x2000fa07703601700aa044) (l 0x66032018a0a5) (l 1089541)) (n4 (l 0xe506082d4152088) (l 0x6c032416a0a8050026412c028) (l 0xe106c034013e099) (l 1089541)) (n4 (l 0x26c09904b8158070023) (l 0x26805501c00d4046019) (l 1089541) (l 1089541))) (n4 (n4 (l 0x26c03e01c00dc04c016) (l 0x9a01d00aa03c01c00d406401d) (l 0x3f41820b504d825010c043) (l 1089541)) (n4 (l 0xbc05c02b815402c014) (l 0x1f80e5066830014009d04a024411008003e81e80e805c01e00e006a032) (l 0x7e010c082037) (l 1089541)) (n4 (l 0x8003b01840b8057029010403e016) (l 0x3401920b00500274122085) (l 0xfd070837419c054) (l 1089541)) (n4 (l 0xd70648280132087) (l 0xb005581d40c905a82a014009c04b022010e08404001d80c205c02b8148080028) (l 1089541) (l 1089541))) (n4 (n4 (l 0x2000fa05c02a810406a019) (l 11275116611) (l 0xe40490218108049) (l 1089541)) (n4 (l 0x5501c20b405482640f807b02a8148046014) (l 0xdc03e01ec0c8023) (l 0x1ca08003e81840aa04101f00e006a030) (l 1089541)) (n4 (l 98964636885027) (l 0x1820bf04c00e4052018) (l 0x1c20d9060826412808503b01700aa043) (l 1089541)) (n4 (l 0xaa03f41820b705a02a413205502900f4072023) (l 0xde06c035c1a40c6) (l 1089541) (l 1089541))) (n4 (n4 (l 0x190098048022410c084) (l 303139) (l 0xc105f02f01600a0) (l 1089541)) (n4 (l 14161240211) (l 0x7e03900f8064) (l 15101206733) (l 1089541)) (n4 (l 92919001325701) (l 88521357631641) (l 0x7203580c8056) (l 1089541)) (l 1204243))))) (l 1089541) (n4 (n4 (n4 (n4 (n4 (l 0xce057027811e086) (l 12214255651) (l 14362001443) (l 1089541)) (n4 (l 0x7e82f417609d) (l 0x4d80ec03801b80c804c016) (l 3825655861) (l 1089541)) (n4 (l 14832771277) (l 0x648264112087) (l 0xd8050026412c094) (l 1089541)) (n4 (l 0x7203800c8060) (l 1704112) (l 3211543) (l 1089541))) (n4 (n4 (l 2056379) (l 0x6082f416a0ad) (l 0xfc07003741b40cc) (l 1089541)) (n4 (l 16980549813) (l 3162491) (l 98966247473176) (l 1089541)) (n4 (l 14966989007) (l 1925327) (l 7315693637) (l 1089541)) (n4 (l 4362543129) (l 0x7202700c801c) (l 0x7e03800f8060) (l 1089541))) (n4 (n4 (l 1122313) (l 6778593321) (l 1286173) (l 1089541)) (n4 (l 1466419) (l 15906218125) (l 10134560903) (l 1089541)) (n4 (l 3375425) (l 53330676293649) (l 0x6c832418e089) (l 1089541)) (n4 (l 14966972575) (l 12953575599) (l 35738356244511) (l 1089541))) (n4 (n4 (l 0x230038010006402c008) (l 0x6b03200ac048) (l 53330676293657) (l 1089541)) (n4 (l 1007699) (l 12080472116) (l 7852433461) (l 1089541)) (n4 (l 46732801187861) (l 4362543157) (l 31339772715033) (l 1089541)) (l 0x6f83641ae0c7))) (n4 (n4 (n4 (l 15839396016) (l 0x5f010007d03d01d00b803c) (l 35737416622121) (l 1089541)) (n4 (l 3408183) (l 0x70828413e099) (l 0x2c008003081700a0020) (l 1089541)) (n4 (l 1925293) (l 0x2c008003081780b8020) (l 0xfa07a03881a40b2) (l 1089541)) (n4 (l 1622182) (l 14027399313) (l 0x7202d80c8036) (l 1089541))) (n4 (n4 (l 0x7e837419a09d) (l 0x6002d0080034) (l 3539325) (l 1089541)) (n4 (l 88520954912905) (l 1925155) (l 86871082516496) (l 1089541)) (n4 (l 0x6b826412e087) (l 15772418144) (l 0x4f00f804001e80e805801c) (l 1089541)) (n4 (l 0x50010004101f00f0070030) (l 97318121824421) (l 1925187) (l 1089541))) (n4 (n4 (l 11074084997) (l 0x7002600c0018) (l 15906513101) (l 1089541)) (n4 (l 0xe106f03701b00d0) (l 3825655833) (l 8658067553) (l 1089541)) (n4 (l 12819226791) (l 1925295) (l 11745435815) (l 1089541)) (n4 (l 12148170899) (l 12214501430) (l 0x1bc0be050027c12c08e) (l 1089541))) (n4 (n4 (l 88520954929289) (l 14430101703) (l 0x64027809001e) (l 1089541)) (n4 (l 0x7202d00c8034) (l 0x7002d00c0034) (l 15772155968) (l 1089541)) (n4 (l 0xda05d027813809b) (l 3288670245) (l 1499191) (l 1089541)) (l 0xde06b834818c096))) (n4 (n4 (n4 (l 974903) (l 14967038111) (l 33537319477269) (l 1089541)) (n4 (l 0xfd07d03d01d80dc) (l 0x6882c4142091) (l 0x2a807402e01540a4044) (l 1089541)) (n4 (l 12953460909) (l 98966650126366) (l 99517413531813) (l 1089541)) (n4 (l 0x6b02600ac018) (l 14967070879) (l 0xde06c035c18c096) (l 1089541))) (n4 (n4 (l 0x68832418e0c5) (l 13087473688) (l 0x6082f81780b0) (l 1089541)) (n4 (l 12282306727) (l 12282355879) (l 0x7e82f415a09d) (l 1089541)) (n4 (l 10403111059) (l 14430134419) (l 12953575607) (l 1089541)) (n4 (l 53331750363153) (l 0x6082fc17a0b1) (l 0x6c83441920c7) (l 1089541))) (n4 (n4 (l 0x7202600c8018) (l 96216999387271) (l 99516071190675) (l 1089541)) (n4 (l 3506485) (l 1384489) (l 3187075) (l 1089541)) (n4 (l 15906250925) (l 0x7e02400f8010) (l 0x5b82c814c096) (l 1089541)) (n4 (l 0x6082fc16e0af) (l 15101206673) (l 0xf407603941c40a4) (l 1089541))) (n4 (n4 (l 2056315) (l 40133852274697) (l 0x6c826412e095) (l 1089541)) (n4 (l 68725987057693) (l 12953460905) (l 14832738501) (l 1089541)) (n4 (l 0xe106f03701b00a0) (l 10603749406) (l 1728691) (l 1089541)) (l 12819325111))) (n4 (n4 (n4 (l 0x7283341920c5) (l 35737953558553) (l 12013756563) (l 1089541)) (n4 (l 98966515908636) (l 53330676293663) (l 0xe405a02a014a084) (l 1089541)) (n4 (l 11074183301) (l 0xd80648318188088) (l 1941613) (l 1089541)) (n4 (l 87421443301511) (l 0x5d8274136093) (l 1089541) (l 1089541))) (n4 (n4 (l 4094042157) (l 15772057652) (l 0x700364190098) (l 1089541)) (n4 (l 4362543159) (l 0x6b833c1920c7) (l 0x6082f417609d) (l 1089541)) (n4 (l 99517145063557) (l 1220629) (l 0x50010004101f00e0060020) (l 1089541)) (n4 (l 0xd8068032418c088) (l 0x7002a00c0028) (l 1089541) (l 1089541))) (n4 (n4 (l 15101321423) (l 16980484325) (l 95118293082253) (l 1089541)) (n4 (l 12819325083) (l 3539285) (l 0x1780a004e826812808c) (l 1089541)) (n4 (l 0x45006801c00c0054024004) (l 0xe106f03701a00a0) (l 0x2ac07602b814808c016) (l 1089541)) (n4 (l 3375385) (l 0x5f02dc1640a6) (l 1089541) (l 1089541))) (n4 (n4 (l 53328528744465) (l 0x6482a4112085) (l 0x7e82f416a0ad) (l 1089541)) (n4 (l 0x6402a0090028) (l 0x1b80bc050027412808c) (l 0xb605702a014e086) (l 1089541)) (n4 (l 12819341499) (l 0x1a00b0050024411c088) (l 0x17c0a004f826812c08e) (l 1089541)) (l 0x7282d41520a5)))) (n4 (n4 (n4 (n4 (l 10469269532) (l 96768366002340) (l 0x6402d0090034) (l 1089541)) (n4 (l 8389566517) (l 99516339658901) (l 55531042021381) (l 1089541)) (n4 (l 827465) (l 92919873962120) (l 0x5b026006c018) (l 1089541)) (n4 (l 1007667) (l 0x7e02780f801e) (l 0x64027009001c) (l 1089541))) (n4 (n4 (l 0x6b833c18e087) (l 95119098552453) (l 0x7282d415a0a5) (l 1089541)) (n4 (l 0x6c826412a089) (l 0x6b02700ac01c) (l 1630279) (l 1089541)) (n4 (l 5839167571) (l 0x6b82dc132097) (l 15771828248) (l 1089541)) (n4 (l 12953575611) (l 14967087323) (l 0xd804c8258128088) (l 1089541))) (n4 (n4 (l 0x7282d414a085) (l 88521357615255) (l 0x70834419a0c9) (l 1089541)) (n4 (l 0x70837c1b20d1) (l 11342766215) (l 55528894341157) (l 1089541)) (n4 (l 0x5b82a414e087) (l 827433) (l 70926889394241) (l 1089541)) (n4 (l 0x640300090040) (l 16846119099) (l 0x6002a0080028) (l 1089541))) (n4 (n4 (l 565315) (l 0x7e02d80f8036) (l 3825639465) (l 1089541)) (n4 (l 958565) (l 68723839311901) (l 3473749) (l 1089541)) (n4 (l 1237015) (l 86871619387416) (l 0x7282a414a085) (l 1089541)) (l 417827))) (n4 (n4 (n4 (l 0x6082c415a0a9) (l 0xda06b034c184092) (l 0x61024810c084) (l 1089541)) (n4 (l 2072827) (l 99516071190661) (l 1532077) (l 1089541)) (n4 (l 0x5b826412e087) (l 0x7002400c0010) (l 11879653521) (l 1089541)) (n4 (l 84122371432583) (l 0xa004c8258128088) (l 1056825) (l 1089541))) (n4 (n4 (l 0x7202400c8010) (l 1204357) (l 55531042054213) (l 1089541)) (n4 (l 11879686309) (l 0x7003641ac0c8) (l 88521357598865) (l 1089541)) (n4 (l 0xf405e02d4164094) (l 47832447049751) (l 0x1f40de06e036c1a409a) (l 1089541)) (n4 (l 3539297) (l 86321394720901) (l 0x708284132091) (l 1089541))) (n4 (n4 (l 12819243183) (l 15906480269) (l 4362543145) (l 1089541)) (n4 (l 3408193) (l 14027432137) (l 13221666949) (l 1089541)) (n4 (l 0xda05d0270136092) (l 68725718556701) (l 0x7282b414a085) (l 1089541)) (n4 (l 0x6b827c132097) (l 16846119067) (l 0x5b02a006c028) (l 1089541))) (n4 (n4 (l 0x708304142099) (l 85772107743256) (l 0x1a00b0050024411c08c) (l 1089541)) (n4 (l 98967321215016) (l 1581121) (l 15906611405) (l 1089541)) (n4 (l 46732801155093) (l 35738356211743) (l 15033172035) (l 1089541)) (l 0xcc056027012008d))) (n4 (n4 (n4 (l 12684992677) (l 0x50010004101f00f0060020) (l 0x7083641ae099) (l 1089541)) (n4 (l 7986667575) (l 1933488) (l 9663963152) (l 1089541)) (n4 (l 2056403) (l 12550824083) (l 13422461000) (l 1089541)) (n4 (l 68723839311917) (l 13087801408) (l 12819292335) (l 1089541))) (n4 (n4 (l 0x6c8358190098) (l 3178773) (l 15772336214) (l 1089541)) (n4 (l 0xbe05802bc14c08e) (l 11879686289) (l 14430052551) (l 1089541)) (n4 (l 3825655849) (l 8389566549) (l 12080144436) (l 1089541)) (n4 (l 68725987057749) (l 99516339626131) (l 3178813) (l 1089541))) (n4 (n4 (l 15906676941) (l 0x6d8274136093) (l 11879686313) (l 1089541)) (n4 (l 14967038159) (l 2056437) (l 0x5f82dc166097) (l 1089541)) (n4 (l 0x7502e815c0ac) (l 16912449620) (l 1532079) (l 1089541)) (n4 (l 3326269) (l 0xb405602a014a084) (l 1925347) (l 1089541))) (n4 (n4 (l 0x4d00e803c01c00d4064014) (l 0x7003200c0048) (l 0x7e82f416a09d) (l 1089541)) (n4 (l 0x1800bf05d02d815c09e) (l 1204359) (l 0x6b02780ac01e) (l 1089541)) (n4 (l 0x5d827c136093) (l 0x50008203e01e00e0060020) (l 0x7203000c8040) (l 1089541)) (l 0x7e83841ba0cd))) (n4 (n4 (n4 (l 0x600260080018) (l 11745419407) (l 10000343173) (l 1089541)) (n4 (l 15906676909) (l 0x7202780c801e) (l 0x1c00c00508278138090) (l 1089541)) (n4 (l 0x7002700c001c) (l 53332555767837) (l 958517) (l 1089541)) (n4 (l 0x6b827c12e087) (l 1433773) (l 1089541) (l 1089541))) (n4 (n4 (l 688163) (l 0x6f835c18e097) (l 3825541145) (l 1089541)) (n4 (l 16980484269) (l 0x4d00e803801a80c8048014) (l 12885426211) (l 1089541)) (n4 (l 11208302727) (l 2072701) (l 16980549861) (l 1089541)) (n4 (l 0x2300380100064028008) (l 14832738445) (l 1089541) (l 1089541))) (n4 (n4 (l 0x1e80ec07283881880a4) (l 15101206735) (l 0x6082f41760b5) (l 1089541)) (n4 (l 1859763) (l 12685025453) (l 92369580261406) (l 1089541)) (n4 (l 8657838145) (l 16912449571) (l 2056411) (l 1089541)) (n4 (l 0x7002780c001e) (l 0x6082c415e0a9) (l 1089541) (l 1089541))) (n4 (n4 (l 10469531676) (l 3506487) (l 0x5b82bc1520a7) (l 1089541)) (n4 (l 0xf407603941c40c4) (l 35738222010401) (l 0x5b826412e093) (l 1089541)) (n4 (l 1728707) (l 0x6082f41620a1) (l 0x6002d8080036) (l 1089541)) (l 4764917767)))) (n4 (n4 (n4 (n4 (l 1810525) (l 0x640260090018) (l 1646665) (l 1089541)) (n4 (l 1925307) (l 9664364560) (l 0xf405e02d41640a4) (l 1089541)) (n4 (l 15033172003) (l 0xe006e836819809c) (l 0x6b82dc12e093) (l 1089541)) (n4 (l 0x5b827c132097) (l 0x1c00df06d035819c09e) (l 16845856923) (l 1089541))) (n4 (n4 (l 0x648264112085) (l 1818814) (l 97318390276241) (l 1089541)) (n4 (l 15906218149) (l 0x1a40b204d0258128093) (l 14698602707) (l 1089541)) (n4 (l 0x6b02400ac010) (l 13356032135) (l 0x5f82dc15e09f) (l 1089541)) (n4 (l 1925204) (l 0x5b024006c010) (l 15033172052) (l 1089541))) (n4 (n4 (l 0x1e80bc05a82c8148094) (l 0x5b027806c01e) (l 35737416572945) (l 1089541)) (n4 (l 0x70830414209f) (l 99516339626117) (l 0x7002d80c0036) (l 1089541)) (n4 (l 0x60828413e091) (l 0x2a807402a8148088014) (l 0x2ac07602f015c0a4046) (l 1089541)) (n4 (l 1925325) (l 0xfd07d03d01b80bc) (l 1007735) (l 1089541))) (n4 (n4 (l 14161191059) (l 0x60828413a091) (l 1253401) (l 1089541)) (n4 (l 1728595) (l 92369177608216) (l 3825639449) (l 1089541)) (n4 (l 10603487262) (l 12953575583) (l 0x6b03000ac040) (l 1089541)) (l 87420906365063))) (n4 (n4 (n4 (l 14430036103) (l 0x6082f81600a0) (l 88521223381137) (l 1089541)) (n4 (l 0x70837c1ba0d1) (l 0x6082fc1760b7) (l 0x1b00a004c8258128088) (l 1089541)) (n4 (l 10200834072) (l 1613893) (l 70376663973944) (l 1089541)) (n4 (l 11879702695) (l 0x7e03000f8040) (l 0x640240090010) (l 1089541))) (n4 (n4 (l 0x1f80c005e82e815809c) (l 0x6b832418e087) (l 11208417415) (l 1089541)) (n4 (l 8254890043) (l 10201096216) (l 974899) (l 1089541)) (n4 (l 12550824091) (l 15772074038) (l 13221798021) (l 1089541)) (n4 (l 40134926082057) (l 0x6082fc1620a1) (l 2007251) (l 1089541))) (n4 (n4 (l 0x6082f416a09d) (l 974935) (l 92919001325703) (l 1089541)) (n4 (l 13422362691) (l 0x2c008003081780b8050) (l 0x7e830417a09d) (l 1089541)) (n4 (l 2048190) (l 0x1900a8048022410c084) (l 7852564565) (l 1089541)) (n4 (l 0xd80680324188088) (l 87421711769747) (l 1925339) (l 1089541))) (n4 (n4 (l 1859795) (l 12819325087) (l 0xda04f0270136092) (l 1089541)) (n4 (l 53330676293661) (l 0x2c006102f01700a0020) (l 0x70828413a099) (l 1089541)) (n4 (l 974931) (l 0xd806b834818c096) (l 1876195) (l 1089541)) (l 13355901063))) (n4 (n4 (n4 (l 0x7003000c0040) (l 14967070935) (l 581699) (l 1089541)) (n4 (l 0x1b80bc04e826812808c) (l 3408215) (l 35736342749201) (l 1089541)) (n4 (l 0xf405a82c8148094) (l 1851590) (l 14027448519) (l 1089541)) (n4 (l 16779034814) (l 0xde06c035c1a4096) (l 0x60027808001e) (l 1089541))) (n4 (n4 (l 3375457) (l 92369446043676) (l 1925315) (l 1089541)) (n4 (l 15101206729) (l 0x204042011004800c004) (l 0x6b82dc13e097) (l 1089541)) (n4 (l 0x60828413a099) (l 92919001391241) (l 1794255) (l 1089541)) (n4 (l 3375445) (l 1368103) (l 12282405043) (l 1089541))) (n4 (n4 (l 14362001492) (l 0x6b82dc12e087) (l 18144022437905) (l 1089541)) (n4 (l 0x70837c1ae0cf) (l 0xe405602a014a084) (l 0x4d00e803c01a80c8048014) (l 1089541)) (n4 (l 1826911) (l 0x70837c1ba0d9) (l 14161207443) (l 1089541)) (n4 (l 53332690001951) (l 0xd8050026412c088) (l 47832447000599) (l 1089541))) (n4 (n4 (l 0x6b826412e093) (l 15101321435) (l 0x5b827c12e093) (l 1089541)) (n4 (l 1482805) (l 0x25406a01d00b8058022) (l 13422362659) (l 1089541)) (n4 (l 1941739) (l 1024117) (l 6375989319) (l 1089541)) (l 0x648244112087))) (n4 (n4 (n4 (l 0x70837c1ae09f) (l 0x72833418a085) (l 0x7083741b20d1) (l 1089541)) (n4 (l 0x2a807402e01540a4014) (l 1543675923) (l 0x5b827c12e087) (l 1089541)) (n4 (l 12550840499) (l 3350935) (l 0x6482a4132089) (l 1089541)) (n4 (l 15101321375) (l 15101321431) (l 1089541) (l 1089541))) (n4 (n4 (l 1269787) (l 53328528777241) (l 0x7e830417a0ad) (l 1089541)) (n4 (l 3408225) (l 1302559) (l 0x1ac0ce064031c184086) (l 1089541)) (n4 (l 16980598971) (l 0x7e83841ba09d) (l 0x7083741a20a1) (l 1089541)) (n4 (l 1630403) (l 15772221512) (l 1089541) (l 1089541))) (n4 (n4 (l 10403094675) (l 0x7282b41520a5) (l 1876069) (l 1089541)) (n4 (l 35736342732825) (l 7315693605) (l 12282388627) (l 1089541)) (n4 (l 0xea06d03381980c2) (l 11611185293) (l 11275165736) (l 1089541)) (n4 (l 11274616867) (l 2056371) (l 1089541) (l 1089541))) (n4 (n4 (l 0xe405a02b014a084) (l 3506557) (l 16845873339) (l 1089541)) (n4 (l 680003) (l 96217938911367) (l 11274977320) (l 1089541)) (n4 (l 14362001475) (l 0x4d00e803c01c00d4064024) (l 11208351879) (l 1089541)) (l 0x1f80ed07503901980ac)))) (n4 (n4 (n4 (n4 (l 11879686285) (l 0xb404e026012a084) (l 0x6082fc17a0a1) (l 1089541)) (n4 (l 3691421747) (l 811075) (l 1450033) (l 1089541)) (n4 (l 0xd8068032418c0c4) (l 0x7083741b609d) (l 70926889607229) (l 1089541)) (n4 (l 12819226767) (l 0x6b02a00ac028) (l 0x5f010007d03a01b00b803c) (l 1089541))) (n4 (n4 (l 3244331) (l 4094009381) (l 84122371432581) (l 1089541)) (n4 (l 0x1880a404a0230110085) (l 14832853147) (l 1761367) (l 1089541)) (n4 (l 0x6b02d80ac036) (l 11274838056) (l 0x5f82ec16e09f) (l 1089541)) (n4 (l 12282290311) (l 10134659219) (l 13087719478) (l 1089541))) (n4 (n4 (l 14698569875) (l 53328528793625) (l 2007157) (l 1089541)) (n4 (l 14698569883) (l 0x6482a4112087) (l 2007219) (l 1089541)) (n4 (l 0x7e830417a0b5) (l 0x7e02d00f8034) (l 0xcc056024011a084) (l 1089541)) (n4 (l 16443547829) (l 0x7e02a00f8028) (l 0x1a00a00488238118088) (l 1089541))) (n4 (n4 (l 0x6b02d00ac034) (l 0x5f02dc164096) (l 15301640259) (l 1089541)) (n4 (l 0x2ac07602f015c0a4016) (l 4630683653) (l 1843297) (l 1089541)) (n4 (l 3825606697) (l 5436416069) (l 14966972615) (l 1089541)) (l 0xd00648318188088))) (n4 (n4 (n4 (l 0x50010004101e00e0060020) (l 15772450916) (l 0x7083641ae0c9) (l 1089541)) (n4 (l 53328528793617) (l 0x5e82d414a095) (l 12885450816) (l 1089541)) (n4 (l 15301640276) (l 0x708364192099) (l 0x45806c01e00c005c024006) (l 1089541)) (n4 (l 0x5b02d006c034) (l 3441021) (l 11879702673) (l 1089541))) (n4 (n4 (l 12885590080) (l 92368640737296) (l 1851558) (l 1089541)) (n4 (l 1933520) (l 15839396016) (l 745539) (l 1089541)) (n4 (l 958549) (l 0xc105f02f01600a0) (l 0xf407283881880a4) (l 1089541)) (n4 (l 0x1b80bc0500274134094) (l 0x6082fc16e09f) (l 679987) (l 1089541))) (n4 (n4 (l 0x7202a00c8028) (l 1318945) (l 12080021539) (l 1089541)) (n4 (l 12685107355) (l 53328528777233) (l 0x5f02dc14c096) (l 1089541)) (n4 (l 0x7e03200f8048) (l 88520954929301) (l 0x72832418a085) (l 1089541)) (n4 (l 12953460911) (l 86321931657363) (l 15301640227) (l 1089541))) (n4 (n4 (l 1712209) (l 0x7e03580f8056) (l 1548349) (l 1089541)) (n4 (l 31339772813337) (l 0x6c8284132095) (l 3375413) (l 1089541)) (n4 (l 0x608284132091) (l 1564735) (l 0xd80500264128088) (l 1089541)) (l 0xda05d0278136092))) (n4 (n4 (n4 (l 6241755205) (l 1351717) (l 35738221977629) (l 1089541)) (n4 (l 96768366002312) (l 0x1800b105702b0150090) (l 0xe106f03601a00a0) (l 1089541)) (n4 (l 0x60027008001c) (l 0xfc06e836819809c) (l 46731190542357) (l 1089541)) (n4 (l 0x7203200c8048) (l 53328528793629) (l 0x1800bd05d02d015809c) (l 1089541))) (n4 (n4 (l 16913358972) (l 12214362166) (l 0x6082f01600a0) (l 1089541)) (n4 (l 15906480301) (l 12819226783) (l 15771959336) (l 1089541)) (n4 (l 22541666230281) (l 13893181639) (l 16980599003) (l 1089541)) (n4 (l 96217938927759) (l 0x60828413e099) (l 0x70837419a09d) (l 1089541))) (n4 (n4 (l 0x7e02700f801c) (l 11879702697) (l 10201235480) (l 1089541)) (n4 (l 0x6082f81780a0) (l 68723839311925) (l 319523) (l 1089541)) (n4 (l 0x648264122089) (l 0x6082f415a09d) (l 0x4d80ec03e01c00dc064016) (l 1089541)) (n4 (l 0x1a00b00500244118088) (l 0x2c008003081780a0020) (l 0xfd07d03d01d80bc) (l 1089541))) (n4 (n4 (l 11745419399) (l 0x7e02600f8018) (l 0x6c8284132089) (l 1089541)) (n4 (l 0x6082c415e091) (l 8658067521) (l 16980484301) (l 1089541)) (n4 (l 0x7e82f41760b5) (l 7315267629) (l 0x5b027006c01c) (l 1089541)) (l 29139004497941))) (n4 (n4 (n4 (l 0x6402d8090036) (l 96768365985928) (l 68723570810909) (l 1089541)) (n4 (l 35736342749209) (l 14027448521) (l 87421443301523) (l 1089541)) (n4 (l 3211577) (l 30238650343447) (l 12080283700) (l 1089541)) (n4 (l 13490512007) (l 598057) (l 1089541) (l 1089541))) (n4 (n4 (l 2007267) (l 0x1f40be05e02ec16409a) (l 1089541) (l 1089541)) (n4 (l 14027432133) (l 16779034814) (l 0x70830414209d) (l 1089541)) (n4 (l 12819292319) (l 12550856883) (l 2056419) (l 1089541)) (n4 (l 12013707411) (l 3539287) (l 1089541) (l 1089541))) (n4 (n4 (l 15301697636) (l 2048222) (l 0x7003580c0056) (l 1089541)) (n4 (l 15906349229) (l 811043) (l 12953460881) (l 1089541)) (n4 (l 2056427) (l 1106053) (l 13355835527) (l 1089541)) (n4 (l 14967070875) (l 0x7e83741b609d) (l 1089541) (l 1089541))) (n4 (n4 (l 16912449603) (l 688195) (l 15906480325) (l 1089541)) (n4 (l 13221568645) (l 0x1c00d10670330190090) (l 35738356146207) (l 1089541)) (n4 (l 13355786375) (l 0x6c835c192099) (l 15168225446) (l 1089541)) (l 15839396016))))) (l 1089541))
set_option maxRecDepth 524288 in
private def pPos : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb24256845b2482086c05a445b9a7a5b5407584ad25ba08aa075c93d276a23540d6970d169a4474142871d1e3a04f49fa8bdd171a03ac22d884d243a082a22dd3b511aa34b40d6970d171a2f741968b412c3a521417844538c2a2a24a028f5518f230142ae83ad164236140ba970d1d7a579499e93a888870964221844b82b63c72221c259187a110c1ea92051b0a5cb4b86914919da4b741ae883518222db410d854c888712046728259187a0eb49fa8d3918f228348a290e90b1a2354590972d1a5a12940228e1d0a02155444a443b8f6a5674476826a886721547bc442ba59a026a211d1ed1ec9106e8f6964d1ec9104e012818b229a25742a6440b95ba14d2201c01518da1284aee43fb9bb210721f9d2cd2c890fae2be897c87c70f1461243db830a55c407c43d3a59a1b921e5c1930787111439e83bb834207aa1d9c1a111290eae96686250726315436083a3a9fa2bf21c9d2cd0f4a06d462a439b87360062109cac521790e6e1518d0d073624f447a9185123a079474295cd14da02b4724937d04250e6e1518d0d259a20f49ce839b07263154a7e853512fa0684746844503d2064c8424393907a2d14966839318aa1114a7e81a10a690e4e966862529c2293462a8e050326046ca7e80fd036a29f47368885052a0e2c2d888550e924f921cdc2a31a1a4b34ae6856d073600541c98b450c4a3154a7e81b50716155461286ad18e25394075cdbd0a690e4e1518d0d07250e6e68695cd0ada0a8c966843d07364674b9e817d107a2d143128c5529fa06d41c58555108a29b40758bf90862056c29295d081d71b3461286ad18e22b84a72803d28021b44a808a6927fa1934075439b9a1a0a8cae68393a22a02b4712921d1c090e2e57e86c10f49084e7128cf904264a421c1cd9511290dee2b680bc86e74b3431243539bba0d4a1b5d2cd18a90d8e14281151eea3c521add3251a990d4e072961c869713f419143438cda018a109c7d504250ceeb5e955c86672114191432b889a36d2191c22d0ca90a6e1ae83b10536316218dd5b506270b1485e430bab6a293429a90bd04da54942a84303858a006c12e8c0d1eca1f149cc42fb97f2103429e42f3a01a10341d242eb871a51b41d242e39baa0e345fc42dbac4a103403e4143ab4a1034004937502865512169ca6d081a4692165cb4d0a690b0e854899c85772c3413d8c0d055a07d2159c14d05574fe415e42a39cfa343432e4243980a090a0d5cd5d03550a6e762815a826704cc99e4293a1aa40b2145cc750e990a0e9a28a85035106ae91681aa84475c5411141cb8a2a072a049c6f5012503ee21280fa81674534059427b963a028a035d03d00d509ce2f6882c84d71bd497a416b8aa205ac2a64263adaa185402142238c1a0714aae8dbd0ca9074e0e9975903a6088c0c041e3ab6a3152041cf750a69088e11181d3231a44b49ce8ce901062292111c1d3231a2394896939d19d22294a62883516da1cf4111854c83a744b40e9422b845657420e9c1e303a502eea62800a83c744b40f180bb273a39f484c425badaa0a1411595d1095a485467091c5052a070e854800a849744b426695ec800747d4a1240bb83c62d1489684cd1c9a57b4b6a80bb0006092ca028f55228a26840e1424b8176078c89684cd2bda092c38e823a84a739d472a424ba74a002c85496d51c9a0b2415295091cfa1c34121c2d50cfa1b9205dc1e3225a1334af696d51c9a10b405d950913e208ee68695cc84675b5400585252a8908ae116964d0a69088e3e2821ba3ea14d2109c7951bc9080e34e954480572d3401541e383c62e6476484cd04065a7452c95a126d21c7452c969d035a2d14a029629260a17246b8845115421cf441a861d041634d47a291ad0ffa54c2105c2d51c09080e0f1873083f72fd4b9241f38bfa57f20f1c1e31a5206c444281ad106a18d40f5c5510a69074e87688c500da46342669285281a5b540e981eb1af207cc2d884ad08ca07ec85a800a83f740b474e800a83e74634942871d1a1a05120f5d18d250a1334a0681e3adaa076ea628f6483a7463494284cd281a5b54a468aa10e8a2b147b241cb9cb2221455083e109620f7436e82cc80075ab47aa9405228a000a0e1cf55280a5514276906d1a6906eeada90bc83671ed464a954483574bf486e801d26ca2f9460e87bc8347155432a419ba98a39d432a41939c0a4494526417ba85a05ea0c5c08502d5060eaa6808527ca1f1457e417b99aa37920b9d5ed058a5c320b5c9b515f9058e63695dc82b708b429a4153986a49120a5d56d1c8a2bf20a1c3e5058a01f2075c0eb17a904eea92854c82672b14604899c82574a54069412389ba061208dca4d1c0a4ba2089cce504a9042e15e87f5020738142a282bc81f71bd47028a4d28aa0b742ba40f3891a0934a8a40eb95aa0274a5440e3845a25f206dc20d20fa0f14065c0cb1be9034e78694248197209471840c3934a33744c240bb885a4fb481640b390fa0a545264093858a19f40499544815747f415e40a3961a097204dc2c50c49024e9ba902c811736f4a724083a98a0d7203dc965149901ce286954480d739d4031c8b52c89016e03a8e5480a74b346da404b858a57f2021c4fd133900ee27e933c806708b4015d4c50a69008e226897c80370db485e4013869a3de2005d6d51339000e316909d2059) (ReplayFast.packedGroup 6 0x110c612414381d63b9410d8b3907aa37f470e93f5091a050c01d84832e1a362417290e90886112c23d8e2d0aba22f468296d525ba070c11995450592502407e84931e39112e6fe8e1d27ea46548ee844a888738743aa826326d9112e49e8935091a12f47728c9d0eea2484612800105ea4a343f685d9248a09d461a8b9d14ea51844d8879d2c0a2334a1e856515ea441402c4483807603ac772821b16720f546fe8e1d126a4fd424684bd232a32743ba8bad13b200ec0a180eb1dca086c59c8dfd1c3a4fd423d8b2109064fb405d4483828603ac772821b27ea37f470e8b39007611ec59087252e5a120c225845505922d52225c21b01fa112c2218e2c8897541462a44839dca4fd46fe8e1d167211ec59087250ff24b748ba871d095a4f8416488d50906018e2aa83b28907147478e91bd1672123425e9015193a1dd41088b39126a123496e89211cba2cf49b681cb117911ee24684bd180a38b433287b508f61f2201dc0eb2911050e9fa80eb1dca548410d8dfd1c3a03ac772814300761d549b68edd090500ee0a1893d012a43f40758ee504362ce41ea8dfd1c3a24d49fa848d097a465464e87751242309400082f501aa4a343f685d912e2491413a8c3514ea51844d8879d2c0a11f44668565220a0d6410d95508287025410d8dfd1c3a4fd40758ee525ba38b42c6814320b2163410d8dfd1c3a24d49fa848d01d622620a1c21b1bfa38740758ee50eaa4db41318d892e1a36541ae821b1bfa03ac7728e1d0eaa4db4131919089274c9449a8001251a3152241d70d04c6362210dd3f501d63b9410d83ad0906235412484932e1a1f0463681430192489401d8063089500ee01d8a55168203ac772821b075a124cb8687c10906235412493f502860324a188f1d097a31b422d89e0807703ac772821b075a124cb8687c127ea120c46a824918da050c91280c90076112c2318b21145a2e040758ee527ea124cb86821b075a1f0424188d50492050c0648c6d244a00ec2258463164206f4a1885bd034a22f436283e50a6211ca225cf01228a112c0e0403b88f6018e5b885551eaa1e442de936d117a1d543628e1d00c60f920a1c0eb04360eb424184932e1a3b94a188f1d27ea235417a80d50bb225c40a18ce5145a45148388561164238741ca847b093700d46da414381d63b9410d83ad27ea120c46a84932e1a1f04a188f1d028603544b8849b007611ecb46845b2b6a07ca23dc58d0cca129423d449b85ea2d04075848304360eb4249970d1dca1f04a188f1d27ea12f446a8c6d08b6412201dcb2108c602ecb4694052e5a34d476e936d08960f6470e848b998a014a231c58d24fa075423dc04926d9050e06a897105ea17642de8143280a56f4458858d260a42749b68b2103aa01220a1cce5145a45148388b211c3a18b42528f5488b70eb4239c0eb1dca4b742398aa1110a1cf408d4473a5ba0a64239845b1d6a293222dd2dd07864312239d4651e3a12f463692dd127a11cc2aa80c923c20bd41c285d904ea33946688295079608e2239c473169a25f2239d2dd07e2068414a92151eea25f2249c0eb1dca15b424180eb27ea086c1d68d8904c62eb477288d518da4a84af0936d2daa12f41da92dd2a8a08cc24980c905ea17642398b21228a5014b46940924da157422d8143027911ce23981b319ca09d41ca848d08f5124e2aa87550926112c70e8ed103665912225c755092604a2241c21b075a120c38e8da92e1a283496e844b1b125b5416481c28897120c10d80e08907086c1d68da92e1a28349fa80eb1dca14249fa848304364802249c5550eaa395470e4483827a54d410d83ad1b525c3450680eb1dca55d464e877525ba5ad498e82851e3a1b349928d89254250144ce954504665a3449e8df9206a36f4276880126da22f48188cd109064ae210dc7b1125253140758ee50436124c992844a843724f4728821b1ea9124e9fa80eb1dca124c45e85bd08c6387465c8f1d09161d549b68615008600ec6b4449388964fd40758ee50d9a122c24985d905ea489436283e50936118c22995688937155476e936d0eaa0eac70e44938d9a4e1424984d51dba23549b68051072a120a249c4632c91122e3669385184a0bd406a85d912e2264493888d522920f9478c8463991a118c7aa44838aaa1d5470e8c8d1ca911ee6da8e1c88e743a4aa283b888d74b7423541f389da07ca231cc8d04372a244ce933d0921016e826872d00b503ae075970d04364b74231846b906a4374a628f051542096cb964463a5ba03ac1e1970c8457293441a826d0341110e96e83c3217a1b0441a40eb975a03ac2218d851b120eb4b6a8dc10456116c8a28a2d164243a4101422b875a1c74b6a92dd141a08aa10dc0eb276a06b4b86844307ca36146c483ad2daa103409e845b228a34f451682031641116e38e96d5248227c4874800a84570b244f890e9058503ae075822b035a116a115c0eb0456116e6c4970c845703acb96822b04b748141d6422ba5ba14743f085f106b903ae96e80eb075a3614b8681ad0537531414d40eba5ba5b5414280eb045643a412d911884574b74115845a81d74b7411582852daa4b742568d3d08b70a142d896d505860a546704443888606b4b868d891b0a30f41d6845b01d65b5496e82c305920a948a28a2d164206cc1f4445b81d65b549da81ad1a7a)) (q (ReplayFast.packedGroup 6 0x112c03c8e19050a5a942b695ad045a114c2e686752822134e56e889488a71694229888084370e34468422383fa2374022844b156a2c94adc80eb91ba112c55a804501d653340a0822301d65334a3688dd043a112c55a8045143a0fd482a8ec10596088c1fd95ad01d65334a3688dd043a112c55a8b25008a28741fa96a51cea0ecc916844504da5a640fe80d1050739d44be43fbad4a4c940fe94ed045a146419e93350762102c2d2422381d65334a3688dd043a2eb42258ab5164a011495e8a1d031a0fd48ce822313fa16b468a8b650daa0c444b8901128d21e648348d0d261a0ad4a0e85f5193a10340fe8335178a4b341fd95ad05065b34221c4c326c25292261c58d18fa59041c943fba6120b5481e93dd2e320fea111c0eb299a237422590a1156911ee382889481d723742258ab50596130407581751cc208a458a852d236a12d41b291b106ba5ad4142871d121a11ea075c8dd0596112c55a96a521f203ac43884c104460fe4262847b83fa2c94b529239066a11ec2fa8489264a12ccad6447b83fa0114029903d08f5088e1148cd081d743e40fe88dd0596112c55a8db921f207f446e844b156a5a943f28c9d114256b473e833509670b541e18e048897130422582cb11ba12cc26680eb1a1112ce259844b11ba011416596a5044617d44fe9435098656b499281fd29c2533410e84430b0a07b426a933504420bb43404443a64a07f4a7094cd031a415433485550885130e0c69055035a04040d696a5187a0cd473e8c9d178a5c041868e048447112c1118edd059613542d28365067a454426142238966112c46e804505962902259c44b11ba0b2c25944c3993a39f46868335233a04ce96681e2896712cc0998e6121e227f425e80152b5a094436a897116ca0c448588045143a0fd4b52821d240a130c80894f103fa116c19a8e21012a0114b5293590bea37f491a858d0e5a088c29c413393fa12f400a84b32b5a094436a8971008a0fd4b52905507f2131409994cd240a53c40fe845b066a130c26585f502c254546e285550b9a086c2d444cb9bfa014a261c4d5182a4eb425dc405057904ce83284c502ea27f425e801515b212ce4fe80152d4a06b417084b3115a131409994cd1c5a501461e904d066a17d40b08dc50396103469a919d1e4104ce4fe84bd002a06341fa9245240a08744fe84bd16ca1b54188897102661f34b6e81fd03da41f447c4133898a27f48008c3d02660cd46e28f3508b63172259c2e1002a0114b528e6129325b7479c957912da12aa225c4c105962374022923d05ca4ac422584a38826128ca1a44aba8f237140b085f51cea49740b483f9098a3952229ccf50f9a114a251d6a517ba07f467a87cd08b60cd416a947908a746d42d290c106ca118e0b2889488b704842068e7d233a3274249d4ed2b6a2934ba2805b9d4a42f2209c01505ca0114b528c3d1aaa41d44fe8335097a094436a8971026650d46e28bdd1cfa07f464e81210825112e95888dd247a0b9402282cb031a0fd422580a111ba0b2c91e92b10896016c2fa95290596237402292b1247a016c2fa8d1908974a6402dd04d1e2241342f4904d00b6112c9da91b5098a094a225c05b209a39d41298f792e41120e66e8c5488f753c4ad64133a0aa41349c485f485971df41ddcf2d12f911cea2e84bd164a34b432a854888d753346784443831a0fd4b528d1516ca0c440e691bd04420bb41d9421b9e0a2252015ccd1095a1c9430443538c9a0d4c01e414381d62e548f480eb172a2a640a1802b01d62e5407894c50435050e96e8aa101d62e54592972d0e8a050a015c0eb172a2c94015972c84375b548d88999133a3d942a04143958a020c0ed4043a352056a075c0eb00865c340a183e5043636146c48443075a5b54119800b2a8a11ac239871d159111ceb6a84ad2362451434e8b2088d74b742f2854d06fa0134206813d0e3a096eada97448087010cb96825b08d6086c0a183e508e64b7414c8bbd081a334409e908d077511ce782954d25ba3822235c46b02860f940758ee5237a11cc49e84d50b7a37b446a88bd0d8a0b2c1d6851d1e3a0f145da82f516822ce46ea961d28ca2932165c0430f6111ce021972d04b645b444292dd03424b8441a446b8aaa010cb96821b01d63b9496e93f5076648147368445075a11ac59c8aa103d22ef426a8cd111aa4234239404382860f940218c8d298a2674165836d26ea4cf496e840d027a04cc34e826d164254b4ba2404381d6086c0a18aac888732345564143843603ac77293f502860eb46c292052e1a5cb4221804304e1110e99280331e39010eb9683ad27ea37f470e848d1dca010c96483ad1bfa387449a93f5091a12f4221847b2c724fd46fe8e1d088611ec8748b2126ea00eea62899c888737f470e893527ea123425e92dd19ca471414682750daa17644b882f52a2a309459a928d037a1e7499684431e6200ec9b6823d117a0864afa8945267a2a4201dd2dd1d7a4cf4010444396423cf437e88d51cba4db475e899c80875cb46fe8e1d1dca15543aa8cb126da18540218f7515f9050e10d8dfd1c3a24d49fa848d097a03ac77292dd1672050c6728bbd238a0a345168a0d228a23545908c6d04ea1b542ec897105ea3be410d814319ca4fd46fe8e1d091a12f40758ee5141a235463682750bb20bd459c8d89076a) (ReplayFast.packedGroup 6 0x110e2898ee88517144cad688dd164a0114a7881fd05165334b5280428517144cad688dd164a0114a7881fd097a4af450e818d07ea0874b6485ad1e8208b45b286d50c6215b41888971202246f4a349069056a2a0444e85f50b420cd41458442882751d4372445b890a2252289c8dd0a265334a369205008a50d44fe8513299a51b446e9205043a116c0228a1d031a0fd424c89fd0a265334a3688dd240a087422d88f111ba116c289841313fa5334a36844b031a0fd41a18d150daa25c411684a2868716b42c28ab503da32a2251ca81066a0b54988919d1a1a32744fe946d240a01140c683f520aa34545b28ae109462ad44e485f507a64b3408289e5083a1bb46ec893d1021104e4fe94cd28da481410e8045143a06341fa905519ca34545b286d5062225c480881cd038a50d48de941d03fa2a0419a931105aa128c55a89c90bea0f4c966906d083a20746648dd889472a0419a80452d4a4c4416a919d1a1a3274a3a83e907a61cd42fa84a32da1114eada94bc84a704b43fe45138a26116c46e825321b2144c26088dd008a114c91e82e51e924ca4a1a8bdd0825114e129845b2d4a1b2428982351c0a112c29442538a26112ca7a8253233a114c91e871d1c0a0e82229c8dd1492130402280b10a2653d4129822b2339094e46e851329ea005422d840d1a1a0cd464e8253247a114c55a8a2528ea37141e984c38bea05844fe445391ba2924260804501622374524893d0982415467a81ed13fa51742298df1098617d2129d4f507f5144e289919d15d22374289919d12f20e341058045178a094c0c4923c84a75a945e2895d247a2f740fe95d10861128e1fa9055139215c455a8a251b89144eada845b10921c7446e8513156a0ca464e87e52e8a25940fe826d28ca52f44fe8dd511ba2c940228dc91baa2374592893d08965ae2289c45b0c3227f464e83c105aa04c4209c1fd0457259415e445b91ba116c55a8c3d066a08ac91e840d233a104c4b081fd11ba116c55a89fd045648f417284bd2c4108ae61e8335035a103473e919d193a2f14b52822a88b7130422d923d0a260cd422584a3271a37a46908e7d193a0fee5e28e04894727f40c683f525823454b64801519ca5174a668cd903d9116e289833511ba2c940228c6117ba116c0fe451391ba0114230844b91ba0fd482a844b179a011428995ad094607f46ea83fb247a094c55a834309b60c548d08bcd03fa094c26d8af5019a5904336875109c655f43d244db956a07f439484db03da46d47968ab508e627f226dcab50e52371497e88a9156a1ca406684db07761ef21a1c8dd0896144cad684a303fa0fec91e8253156a2c945e683430706371463e8da125fa21e43de8e690bea136e73a84da870719d41c143438896144cad683fb247a0d0c97e96110896237428995ad094607f41fd923d068601ac1298d6080d74bf41298ab5179a1e24b8487bd1cd201ac2fa434391ba112c28995ad094607f41fd923d04a62ad45e681ed0f1246d435085f526e20d0a129c1ad04a60cd46028c3d13fa1d044fe8253066a30f40d696a510f2178400a96dd09563842129c1ad1baa06341fa825309d63d54ade80eb19ca29542ec86b889d7094c73e8c9d035a2f34b52904d0bea27f42758ce51c5a19946e281611a5a07b40d581a106ba20d47b684f089d727f482685f51baa39f464e8045031a0fd468a86d512e215c46e2840d178a46746ca830a81d7163425280eb0be9094e89a836887f7237497c84a38a2656b422584a30bea0fec82684a51cea094c8268bcd2d4a05a427585c487f7128c2fa85132b5a39d428995ad11ba112c25185f503722f349b880e284a70c7412944a38a2656b446e84a30d62144cad684a3276a33d41fd92d0859719f4ada8b0d2bf90fee46e82e50a2656b4251822d28a253343ec897c8947144cad688dd008a112c0c683f52d4a41540f689fd097a1e0455a8591247a128c1fd8d150cd21b542aa89710ae237145128d6512da4fe4165874887f756b44fe81ed097a1e0455a8591247a0e24251c2e5097a011454e84a28a27112c46e85131ab22ad4592804513fa53c40fe83fb01fa0a14a7694cd233a5b2436a897120d217d4206836b06690fee592804513fa53c40fe939d179a03d40c694c92a9217d4592804529e207f499a96a5199214846708a9d05da1d241a683b28a272374225851313fa12f42fa804507f607f499294f105ca142c91e43fb897a01141fa905507f6005496086d512e254542aa80e287f7011468080630cb201145e4806384420fd4b5290550ada48f432082ed14aa018ca8a451391ba011422585130e31142e0229435099a3274051d135178a028a289c9fd008a0fd4289932503fa08b428583fb2e22146c31c43fba64a07f4b528a9d08b60fec41c451b894a51c478a82212d6a04846da80e88a2712f402295c103fa50d4285d6a5240a010ca664503896232f227dd42d1c0913ce85a8db489d72f3467a87cd236a1d24336808d2c89138e26d844d252a195434444dbac2a0d9432a4223843a31f41de955c88a7517422440eb87ea415412695648897237422580eb0072114c730822311ba112c55a82cb2d4a27f426d92590a5a46d41b286750645136e25e8045031a0fd482a822d081240f422d833488a703ac91e88dd08962ad4592804525e20b2c075923d0446))) (q (q (ReplayFast.packedGroup 6 0x2a94060854b100a08cc6cc455b99fa3d922a5c0ed046644f410689f90f1a4744119913d240a152c3c6935d046644f49028a05195a16541cc82331231148e119913d0f1a4d741de85228a9708cc89e820d1bc2105494e8aa527aa39f420687752e7a50d4ada8bdd25da0f0c7028c55217a25b4586826a89675314552899d267a2502119c233100a12cc26687750a964bb42ad93d5164a10d4a3a834900562a945e281c30235140e76e85028967156c9ea854b25da00ac6b68dd5046620140228aa5286a4c94259456baa4a18922b1c6c52449070eada871d0fca5d142a592ed154a2f14136880d2a4a070a2adc54b25da2a942068e7d2e7a1dd45e2871d2b6a1f9440697452a4a09b40e1caa11ec215322a5c233100a0b9401589b88aa75114406402b8466201430092ed05ca00ac20a856d0aa50cce3c6935d0665154e1198818866705443e885951b7a0cca291d755140900ae015843504662014592852325da147407684bd0aa6005467a800d28ba04242a593d50a4635022a9c52325da14741108e810a464bb414285d109ea152c9ea8aa51a1a1dd498c820a8a4703b41198805005610d429189ed0c422c941169451001a0dd4a2e90c9200a08ae73a80e28a472c94022878d26ba148c720402b805630f49ea854b9cfa152c3ba402b80561dd473e8d0d27aa5cf416a822a805700acb9e87e5050a2a944b2854b063100ae1428aa5081a4f5416a94750986090c39a95d12be200aa291c2e5008a1f446de8e750645152e142840d2e7a1f944b2825a88371544a1242338466106c3ba96d5154a3434b9e871d0a96148c876912d086a4bb45d08aa11332551434e95f08a97106c3ba8e7d27aa2a942a58d6d17ba4c9497684b3896610522a5c41b0eea3434b9e95b50e3a08cc55295d112ca4fc4ba2908d0a99148e20d87751cfa4f54686973d2b6a560449a84e386d64012119c41b0eea3434b9e8543958a06ea20dd6d508364bb4211841b25da150cb6a8aa5154212b46688b4d09ca51142a68a3511fa002c7b284c50951106e20d9005058a08ccb6a851b0a862a94aa2941501521394ba084e3101908ceb6a851b23da08cc7b29415025a02a4272880c88375b5420d85230a964a742a196d5154a154c2568cd1169a51140e190a90a9a3d9447e81988aa7148c21a89350d0a150cad8973d071a2a94ae886991ad9152eb6a84fd0a75150eb6a85330e2214ee1628f648a675b542254523adaa112c291852b89ca17e42394523885a4fb4054451b92aa01ca0d5cc8d1b6903ae61a806888471d142114433a52a10ca275c97124325d541268a712ab912ae854815a80d7341453292a4870756d402543bba39a117226dd4b51e99130ea92895d04b909ee110918912ba2932271d6d519a22db44008aa1016a17947b24063a28a28b4410450ba29a42a40f5405392ca4c4452691c88437279460643d382ca038a225c2c52a89144ea62933c888724d4a1a4473858a30320bdd3752a89128e94a88551ca911ae260846b09465a22235c46b02f62594239864882f705ec2fa8443156a144cad6844b233a0e341e994cd226227f410d81ed18da4b046868c9d0572103419a8dfd00a628b473088b50131086e1e994cd08d611cc2218ab50896473410d850b2479014e28995ad08862ad40bd85f507a653342358285089644c446e8b6518e2343464e82b92b7a5a3449e84a50e5a00446e291bd0a3a48f4172856d13d1086e28995ad0ada2374172821a87a70e341e9805322422372029c46b08e6144cad696a50ada088491e90f50342056a1e9c3d3044a05ec2fa88dd240a08742218ab5008a103419a8dfd259a315431281b51daa014c2c68a0487a7237410e838d02f617d4235847308862ad4022844b143a0fd41208d0d038a3274206833527ba51d46fe83d314fa09e494a8855295905ee235847311ba144cad683f502f615b491e9711299a087490295390a2656b40bd846b08e6110c55a88dd008a018c4fe417b88d611cc46e817b05ca4814460923c82f71304b44446b8a2656b40fe88dd008a11ac0fe88dd008a144cad684e103fa237402285132b5a40642218ab52d4a05ec5508f6d09c60d848ce840d066a51d4a928f7082f7110c55a81fd08e6144cad6844b11ba142c0f683c509c633444a4817b09ca467476e840d1b8a0cd45e2827b1cc244c426144e388862ad428995ad03fa4c946ea88dd228a28b4271417b88862ad446e96a519a22524a22919d081a0cd45e29475197a56f42588dfd09863712285c4d5141a1af2239c443156a2374022851308965a944fe84bd094650d426682e5240a327491e94cd08e657a426a8135276228349b28cd112923bb46ba919d210a547420694d526fa335419a850b1ee232f47129525096200140bd447391ba01144fe84bd094650d490294cd05ca48f42218ab5050a14742398f7508ea136c4d4447391ba01144fe84bd094650d490294cd05ca48f428e828508862ad425691b1228a138e2858e6089b72374022851313fa12f42519435240a5334172923d0a3a0a142668c9d08862ad4b528ce115024eb419a8c1528ea3a341a481a10645128e4fe85132b5a23742b69325247a07f49c085132b5a4c940fe822d0ada48f4b529311233a343464e8bc5218a06841768a4c86871d540004443888627f2145ca7d1c09110e221828b2479) (ReplayFast.packedGroup 6 0x42f464a8c5480b75d3402d45a38bfa09aa2c1d735190a1c542c194390b4651b4762974d0ae60dac41e90cd0a1624d406e9325286a463490292dd063632d22c5d74d0baa1c542c545838b06168e77a8bc51cfa4b722c5c3ed24f25d12285c5d50afa53b4bae45838baa164e16a82bc8ae734343804523ab0a0e6a019cb050f590b0e99e82c32ab10a6e6fe92a8838754b4034457b827618922cdd48d00850f8e1da83e280574f7459682bc81b7006caa244b39d1a38520a9c1530f71152e0a9847089c7054c9104283a60a17f4b224233a78a49e20cdd4dd1efa12820d1cf750b1a4d340d1884087971c541e542bb963a0aea199d12d0285014e1429410857735f415d4243987a090a245cdfd0915054e0a992ed00a60ccc21a819b046614d4a7e8283082a4c94271854b200a0114402836b062612ca141c15325da014c1998435033608cc2a590051cea2252119c2332211066e0a992ed00a6066c20a932505062014a6285350a96401406d8855069a3d440a992ed154a0214970819281b7054c9768053033610549928283100a5314119913d066610d49ca89f9154a1e341d986551cda11140e291f901b613c4006419b846644f4199843502a64bb42a5900513f24d7473a954127aa03b42d6840d2e7a066c5a694fd1ce2054c9768aa507661fa20cdc54b200a39d4119913d13f24d740cd865511b10cce2a5900502a64bb40298333264a105473a81ad209a49744b493f91ea255b44be433382a64bb4029833309aa003401580ec8667152c802815325da2a941418805298a323441a899d06010a0e119857882a7014c5ee8233227a152c8029111008a20140a9973d063604cc259c7751cfa4f52029cd6d00a610d44fc8233227a12cc00687dd05064f542a5900526ba056c0998dbd2e7a4e840a988048507014c21a8283082a08cc89e84b3001a1f749ca89f90f1a51b457683450c4223d437689c50d6a49343ba942d081a01ecb9e4283845a152c1419004896708cc89e8053086a4e542a590050966201402283332722166a259c4b30af6070c20a457b8a9640145528cf51cea0c8ca4841538a9640142068d0d27aa10ac3ba44b380a610d425985b5008a2014116859b068a576407681530eea15ec07e83128af7014c21a8045100a08b42cd83452bb216d40768233227a51b42d68275002a091455282ed0955166e11992088967014c21a84e3846653a2029c233227a51b402984e3096650d2271c4e3045a0114402854b200a166c07e897d0f0a3152029c54b200a138c6fe93d5209a10542b692ed00a65202271c233227a51b42a5900513f21e3427184b30af63234396829b100a0894022898115da37d467291bd286a00cc20a80ed0a464ee2019caa50ada4bb4354815a8af715ec01992ed0966138c2b988050b37152c8028aa5045a056c255897d10aa040cb26834d0db210147a84573846644f4a36935d008a134411289810ae62982019c033100a08cc89e89f926ba166c3ba8bc5158200342bd9021274115ee6de815a8b37343473e973d0b364f522b9c78d046644f4a3689f91bea46f4576854b200a03b42918585089a003472a8cf5276a0d545b085728537152c33c459b8a9604cc802448b83aa122a259c233227a4814402918d0eea3614976854b200a323425944e3a9da5cf407e840d27aa152c27145738ab2152e49a854b01d9014e552822d00a5148e1198e908a9708cc89e9385091a152c6b68b7d13f21e342918b650daa1764858831120220bd40e28573286a44449ca92ed086a166c0e48233227a4e5421a9205100a46343ba8aa50b3628e22b9c233227a4e144fc878d0ae646349028d85272a0a6c8a0457384660ce2291c233227a4e14246854b1ada27e43c68523277a15cc2bd8e7915da37d421a8585237a00342c98ce50b064bb22c9c56d082a08b498885932011160e55284d50b0610542c981488b07160c3ba822d02a515ee119913d272a15ec21a4573846644f49c2848d0a9635b4a1a9111272a10d42b985850b3600322b9c233227a4e5421a9205100a46343ba92ed270a35b44fc878d0ae64d52291c233227a4e14246854b1ada148c21a850b0b1610545b4800d286a166e11992508b17152c6b6848d0b26142c2918233227a4e145be878d2022152c6b681c50b1610d22c9c2330661162e26c82332d01142e2918435091a08cc89e938516fa1e3480892190a9635b4552850b0eea162c976856d082a164c2c2800d276a33d4b1893d5081a5cf44b2827a8b2708cc1bc458b9ada15ec119913d270a4d442c1c233285115ee119913d1b0a4bb4840829b846644f46c292ed240a2014552829a8ae708cc3bc450b891a08cc89e938516fa1e3480881c50a9635b40a9c233227a4e14686973d29da2594ada824507da00540a94523891a08cc89e938516fa1e34808854b0b5a09d400a8b790a4634343ba4523846644f49c29395286a486429188050a9635b420693d50386105416a8aa502b659342858e04838715b401992ec8a9708cc89e8b7d0f1a0834076848d0a963542015c2332d21152e2a5880501da08cc89e802b231a36143ba92ed08023304015854b100a08cc89e8d8525da03b42468aa52602152c4028233227a00ac6c292ed298a46343ba80ed154a2954259858d1082155441a8655156100ae076854b100a1234119913d041a)) (q (ReplayFast.packedGroup 6 0x1c2c01447f38dc603ec271477b8ef61fcc26d85930555174e1b6899c8ef71fcc13d8333097a136c7848ee50ef639f44e644db89b61fca235d3692e591fce3f9846b045a25f401585d323b20f4c4ea84191a1a1b2a2e9c5d304f5164e4b285930ef51fce2068e7d02790d2e1518dc088d70a8c1f247338c661cca3bdc22d262218cc9448ee112ca00ac5268c15025a3a3444a40538a4a06ea1b1cc351bb24914a5a801506c51dce116877300a6056a155c965050a56d412d83ed021a0aac89c47e390ca1f8a3f5c7e50061014e4da80528fb7005463684a113591a4e79e86928e4709343914603987a180a38dc6130e350f8ea8683e2877721140714033925a00ca3c9c5e52cb91f8e8c296c08d67391436544aba58a12aa13dc27b050a1e0c35995cd12ca1f8cb8687e504b51f8e4b282851cfa1c34ada83ed00ca1f8c31982bd149a03143c947e392ca4c44a6e84c914fa0af2359c27b0f063434206970d0e1a1acc01581e912fa15545d484ab2caa57b465683d912e203543f18633077625741058e0500aa06f46368e5d17691f8eb8686b3050a1f8c78a87db002a0be2359d4dd09ea1b8c14584c9165a4f7455e47dba8ba11740cd8cc9099229f43ed8e052a4a3a9435947e3ae1a0a14036947509861ccc5169145192219f4586862489c704ec85e427b8f0609ec116870d09c65c3445284bd19da12343f193950b5a1facae68c2129da2594988801517c246f43bd827510ba11ac22e8b6514422b8499c965517520d2a3f5c7e30f0608b4271970d114a24d44be8555225257b4385c4ab05da1c2a3f1c78304f61c34271970d00da51d411688a512fa056c2aa802b1b7a2ea4b2a87a3060657b23d1c9350f4509ee271970d202a1034ae6896529da56d421483ed2b1a44e417e93c504f619823edccdd0c49138e5a28d0d2b9a136ea7689652b6a5d1426d82ad149911ae2d695a508d6138a3e9cbc51499138e25e8935091a08743cc93bd068a48644b88aa90c42576427147cb8c9618ec32180088f8743d43ddc5f302b5114ea9e958d08a51ece1d287ab9a1a0eb23d1d205043a32b45c8469b92ca53b4988862929fa5d141f694dd0cc6019434d81108f3751d41a447838786056c3c18a4c8f2718d4312478b82b60bb402d478385da17ca091c1e502451dee10286e314991dce56e815a8ed7006c7b2475b89aa3d6426a875a8ec7135431190dc8eb7188c38446d3a5fa1b4a3a9d3ed085a00223a5c9b50791180e16a8ab90c0641e20d9c1b30dc11d0e162801b08951cee45c8ecd2bb91cce2568cd108ea51142fd472b941a184c6684723995a13e22b1cd050ac51c6e2fd830888475b54211861a8127024c38d47138e8a1c4a349d27d0d25138e59284e28e37112c1b6804a8e2728d42fd46a38c861a8a365c6430d951c2e8a68a4c8e074dd4225408ba43a022a039d6d500e51a4e79a86928df7040c02d46f3850a08b49ee82452eba10142ee86e30ff915ce02d8572817702ec68e46eba92a52742fd44e3926a12f427192488dc725748a685fa8da71c249728d5d0da51b6e97e86c283f717ec56e81fa8d5718ec32186aa88173ab414e416b881605aa339c51d0ce51b4e2f9868b10691b2e31d864b164119ce33991508587192c32182c28d871b0c7b6802d0c3617cc1ae46c3906a437444285f28d774bf4a62883506ba3db431146b399ca51747548cd08d57192c0ac46a38c76192c45c42c38c7611622b9c573058504ee2b9813a8af715cc2bd469b8ae64182281c5730a051a4e2b994b084f715cc13d468b8ae64c62341c5730db119ee2b994208ce715cc8d4466b8ae62ca2331c57325c1072e2b981ca808715cc021465b8ae627021d9c5730765014e2b98052878715cc1e146538ae60ac2325c5732181190e2b987488c7715cc79c43038ae60c0a0b5c57302d518ce2b995d08c5715cc9cc410b8ae6042a311c57309e1186e2b98aa08c2715cc400460b8ae6462208dc5730235180e2b996d08bf715cc2a645f38ae606822f5d5b507d9178e2b996d88bb706ec1d245d3897a0ccc78445cbae0a4ff42a5405b8ae642a2255c573095516aeb6a95448b871a74afe40bb817626322d9c9d50881166e942859b13b90d2eaf6834b2ca9138e49a97551082123468895d5097a09d468a90c90b02238402e90ad241a30a41d493312832138c9e8458babba02ec22e43bb8a3a0eea2c1c3fd227115ce2b985d5149913ce64a84f287d717e42728c0c86275b547b245738ae60c4c1f58583274a0854692857d0b1615b42d985348b17160c9d285730b16170c1898cb5259a0b94866824d0b55162eba68c548b8715cc64285c304d6162c0228583274a0b941f585731cea32942b6805a8b875d3464a90bc8b170c4c65a433b8676344202dd111286a5ca4472911d03c10c4eba683128b670f3433a8ca48ae7160c692842514ba4b742ea8a191c4a0af2149c1d30285136eba284db07d916aea1a84bd0d29160e2c1857d0a6916ee64695448b073b146de974d1a4a160c47286950b760c1439296d5196a16ac1498573219a16cca468a2d19a2016c9f290bc8b67011459297552aba27b458085b3186115ce2dd931d2e9a15cc1b5858b107916ee2c188e51d8a16ac2dd8c850e2a5cd42c188e50e3a15cc20c45bbae9a15f48d884ad284a065414945b38aaa0faa2d5d74d0a17) (ReplayFast.packedGroup 6 0x1b6c2d9842322a116ce149826b0aa616cc592809305b6162e5e2820a8b6709ac2a98293078616ca36dc293253a09ac2a9939d298a1b6c36185f31b2a407475a9445069240e4668810519ca162c2d9c7f30b6638122c5c93d091a12f43d18b2500c219444c68d2d0b15154e14981d300da2744592831300b651148a6817310191c4e1628313146a1c4c345855281270a4c3f292810d16203443e84ed01261c74668921520621bf44394093910a04ea229cab92a3109ae149826b0fe50b2e165845311c509ae342826b00e245840498815081a09cc0a2409384d605948b080712daa1a1414989d508820c0c58e89e510c2024c162877b1d3a236c164426b82ca15545d68d8505ca58b4149848d0f4624d494e826b28ea30f4315898d0c7a0a8409c95dd1a5a275435183408c574a743d18293175a0b946c2816504d630f4a3a89d50c5618ec88695108c5751d45d8862a84d71d4c13585a308762c3460687430c7a1f9416d47538ea618f416d871d0fca15acada872b10a23da23a9c753081a0e0c162870305e60fac03992908ea71d4c806457b9cda15ea43dd58510f5004e1a6801291e71bcc702441b8e8a106a011c34d0045000e3f9970c89c753f404284e2846756d438e87e510a225247b490bd2a4a184a2f5c9650bd608cc201462b858a18aa471c6e12ac23192315c85328ea112c99e825d19fa18aa109cd1d28fa4a141488264825730b492a876c840710b410148eb866601b220dc71d0e26186c6e845c38e3a043443a816c84e709cc0f189a52b6a170c20d871d2daa23ac370810d297a21d431d812b0425170e01a85c291d7106c38e96d52b6a423447594bd265a2144471956084e7106cb6a95b5217a31542a1869d0dc21c746be810d24d25d14135885104da535408a85fb04e6000a475c71d211a5d141be8114883756d485e841b0e3a5b54ada8ac50bf64234a5e974523fa0df408a819510a25094241956d0c95106e916954d0e3a56d4b6a841b0e3a06544759555001523aeb6a85e50959034e08e80d291c719f42e148db81fa42f2379c5e516da1bca469c72d0f21228e6fe848b259a228a465d00d2c1a283440a48c3a6ea5054aa248bb87661f0ca2c48b3874a00ac82847338c5a1cca455c34d01c513ee71284fa91471824632402b907608b4015886312f9008ea2a80138046004a44dca090c79224e0f1884b04d5172e0a685ea8bb739f480647b3968a34343d98e7d201a56d43fd85db0786212c241819327ca0b0c2a5cf0502a755b429a476389aa31643b1467b8cf62b9431d43538d9a54348c28b85299a15544228eb9188a1ab417a8c7115c22d04a00835302a6152c2e5902507a1222e5e2880c8d2737e43494883934a078a039c42d00e514ae19986850c8a0b9424e8d85033a14cc381842d0a563a8243dcc7d024516ce24293f90b651fce4be94fd2ada02143f98c5490e72c94876939511722c8422c842316310e6e876839a90d72424a1a44f3a40a23a2201c9650805200e966848b1bfa1074279880290c70d3442a82c290b71e8cb4a42ab8bf20aaa429c703058a3034ba485f90095212e0f18c9503751d4e29982c507d61d4a421c9a518a920eea3e87a3033920ce20689849057205420681448427084c2fd4823a17a315464a93e4903734147ae4813a18a23f4331480b870209d2401d7192ac11feea6283c30a6a53f4ab680850426315407d85fa8997323426542aba26a3ca2189c2c50625164e53e8b2d0c751a0eae6840d0e191f4e89282fd07d91f8e20695cc867758f42fd4603835a180a1bdc7a306f60cec11683d312fa2754015820886f71e8cb4a878306f50cee19d87e322ea1e8c676922912c253e44b682bc86771f8c3d19695067645d4676856d017a48a43e9433b8f464fd43d187a887b75d5412683db030a3b543b28625243225c4946833a8fc71e8c13043639cfa4fd223dcd9508f5066e4ea897c89d739b491683cc8e4757b482e95dc8fb756741354403a9da096a399c7952e391c0e9f6870284f724d48f84653a4ea475402586eb111a11ca025c1d90dc2012a379c12d0bf51dee162805b1eca0db467e84e289b7190c325863b03b115eeaa684c30b4615ea3d1c7a309b61dec116897d0de627540b286530c961dce31d807b83b21b8462a47a38ef61e8c26d87e5006253f498885dd0dc601ea3d1c77b0e161e8c0ad8dbd045a25f467284db0ef64a74379877304f61ccc261856b28ea56742d14733850a1cca13dc4db04f6123420189250fb650346c6856d0e45100e13d91610aaa339426d84bd091a4a74a2e84030ada181498a876d08da1034275975504fa47340cd89cd0eca1b540c283631c2a041466e8420880724d42469159262a24542018c188f471dec38584db0ef61e8c116897d0aaa056c142827b097a24d424687730fc615b430293150eda103465689cd288251d400a84c30d051f8e25e943505ca4c5448a840314ca51223d1c22d09b609ec24691610f4624943ed940d0ada1c8c3b98d8c8f4708b44be855509b609ec49a91b90f461f8c3b9876c8f471dcc48a44db8ef6136c249c9650925136e3bd84db045a056c4be83d31b7a1c2c3d193f927ba0af23d1c9d50cea155435186530c76192c71c87a308b1136e13d877b09b656a42b68ba50c0a1034116897d0e1627342aa931500560204600876c89b7)))) (q (q (q (ReplayFast.packedGroup 6 0x226e9a0940c90b7216c8be47ab8af627723f9c83b04e65732015c9352bf1072eada85b88fb70dec1ad48338a3a20ea369c2d50da50f4e1e9917d0ada4c94aca87831379186e30d883a87a70f4c4de8bdd2b2a20cc3ed87fb09391f6e3ed830b1c391f6ead28b450fb63c14411d5b510451f6e1e181e31096225410587da90670f4c4de8bdd2b2a57e45f883fb05aa20ca335c66b10750f4e0ad819b07a61ba49fc87cd27ba088437987fc8f6719ac021857b0f6604d454691bd178a2eb40d696b1203a0f149928155112a15540e58a4d29a11ece8a88709178a17cc2c441cba2fa2a3463694a127b23094aca8b3d1cba12540e593cc907720ec3d983ad005651f42a9819d1cea1fca41dc83b0f56347241dc02b045620ea3d5c7ab11362292015cba50f5600ac5888353114a51f42b687ab19110d4e3d5802b1622024431e8045286a0d4c0ce8ba5264a08ca015c353033a2e94015856d264a2294119cd1d046622ca015c02b0e861eac31e82f30616124c4528d1d00520d42015c353033a1d0c5d287ab0c7a00aca3a8d1d264a0d4417288a50146228c0e8435386a62e9494e883b1a3a4c943d5863d05862d245d282c30f5618f465683530bb64a7441d8d1d264a1d0c022875b0a210b0e2ed874325b22e9494e883b1a3a37543d587a086a74a7441d88688bb74a7441d8d1d0f5631a2119d4ed04651d0e04887ab075a06045d2863d008a1d0cb2c88a48e871ecc1d647ab8f561d0c1d685db00563474048947d0e860eb41d5836b1cea1fec0da8ba5114a132c896835325091eae3a195a50f560e9402987ab074a56d441d8d1d1baa06743a183ad09061fec16188a5174a44b478442c383360acc16147ab8f561d0e162874307060bac429802b057634743bd88bb1b021164942941526ea06740ed8935114a2f7443548538e860bcc1c1c2c507061ed43bd897510a6203423990950a8a28040fc83fd0385214e4ba88529177223410d433b959a0cea119c2330f8622ec67093ad10c508ce11687c31e2915ee2bd82331a9a11ec4de8dfd28ea1c4c14495bd0e5a104427184e507d621f466892cd2a4a104c6f6872b148a49b2389cd4d08f626f4a3a8dfd145a45140ac88b51892353423d89bd145a10446fe914502b222d4b228a10846708cc17d41b3adaa28b48a281b2866726f423d8d4c85274b34640457b8af656d41498d4d08f60dac4de454b9cca4d9223dc5532d0a12f449a847b0af60a4cada884b0376120c2a58e3505820ccca1a454b8ff60f2c9f2854b0d5511ee23d871313ba15cc17d8bc528ea02cc08d457388f60c2e5e28a4d061609b42f9447b8e26277423d898d0ef6214c44687030ae511ee2a98a288ae756940ac88912e923a2415685728e27154cb428713123a383447a815d230a38d40f28d451b2a0b649be847b0c46134c0c98e450d551c4e49a84bd0aa65a1438988f3058202aca6c975501771fec4c640ab8e2646542a9968519ca16b4a2e959902ba08c405580bb18623bf45708185020a0b2c78e857b02461c746a28999132a4df43718de51c4a0a4a165d151069217ca05dc58d2eaa02ea055c5550eaa38342698d91088a1c6a479d5a90e2743b45928685272a050c4c68e350e2634721f9c8450e5a37f41f944e389c628b4ade81ad1c6a289470696ad1a8a24f42c68553137a32344c688f31e3a4454055810d0af502ae6d682e5008a33448de8dcd0a0a4864aae830513e215ea479ce35131a36b41728a2d09ca0fac6688ed5237a03e490c85051b9a487443e44e3a09a35342a989bc8dc72d142bd95b5037621b441144fb9b0a2f742b4410b929a075454a458baa7a52f211dc0bd0aa656520d5c6e11da206ac45c4233911608ca029c0531cfa180eb9682730759014e03e827320190a4e29e8e7d1e39154e2a987cb05261fcc4be88950696014c2a842938aa61f2c14984bd0f4624d494e816511260bec08d83c3286a2f7434147cb8336040c4b693f90f96180c20684188aa70a4c49a84bd0aa650d235dd4fd0aa218d485e45538aa61aec16a82930f4624d411d858b1c0a1fcc08584fb057a040c37185550cea24b49d6891109c614d402d88f306ca216449c8ce528ba09540ae8bdd08b9154e35d82d50f46154c05589dd17ba01b4369c3c31c0902ae16a823b20f202ac085423b8af62f7470283c304765c322bdcbf91a1a3c722adc05b0ab51aee35d819baada066a35dd5b505aa120c301814d0579180e32586430c7604ee37081e28b9701942e5488bab6a16e43f292810276222a135c9890d2201345f24553ab520a4e94e82930aa609ac30186bb052606b45e2883521ba23cc2f2896d27f238a42bd85fa8d770a4c0d686bb178a20d486e88f30bca25b42bd861b0bf60bcc026920510a60b6a35dc603052509ae2a9826b0526123425e87a3126a4e7471a86bb0da657b465092310e3a08cca3a8c3d05951b4e1ea95a50da6114ca8c87528d7709ac2a98293114a4814af686d310a625d43bd46d3ab9a214c381840d09721c34308867d0c11154e13585532e62154c14987a3126a1b4c59293950c7a1aec10986d512e25314162853b0346144a369c2930aa658b424684bd0f46277494286d32c1211a44d694c50ac234b483e86d52bb235244b889f50eb220945ba81c5028a19542aa8c310b1a15cc4ce85d322e1154e13582930aa6) (ReplayFast.packedGroup 6 0x144c30246a3835a19aa445ce7d081a0e0c44592908b6714cc38985b3035a4134ade81250d4639d432d86548b6716cc39c87530e26070c2698605075634341c147538e2611cc2f9875308261a8c29a47539cfa0e0a2d9c7130b6604943a986a308e614ee2f985348b671c4cade85b30a76134c7ba851b0385086e43e83828b671c4cade85b303861a8c28dd01d0a6916ce20991d88a672eb41b1480b90160cb2001c0551cea000a225ce750475058e0b18f248ce701b46c2867322c2112c29983eb0b6602cc74e8b8917824cb44ac94bd29fa23aa299d15d0896163403691611b0a15cc33985330a56146ca0a8bc1082605142068815058a086a299c93508f6154c2468bdd124a1b3429984f91b19112e03691611b0a15cc22586728757104c0e1438387060eac772834b0bb2124a1a5c34b27ea1a4c70e88a311aa0bac17a873327b1124e1d58ee506964fd445188d518da1a4c70e8493027a54d41758143286a16d413a84db26410eae1a586931c3a39d41d546938d264fd2451d3f50286228c70e847b0586254477242c3a7ea0b0c451c8a30697124c1a548a391463b9481e82d51cea0c94b6e8c1d0d9619ec00948a389b62e544518f1d0d6621541d548a382860bac9fa88a32e1a4614249813d0d9a434475c87338aaa0eaa359c8ab045a1b2c305cb2d27ba3324129860a89b74b346fe83ab086618941b5834d036a136c59688028927124c9fa86b308f6387478e87331dca206c00a8603064623547be80a511561b2a191c8a32e1a4fd41758143076a161482e8321101630941968555220236f41914603a7ea0bac0a184bd0c051ace17593f5028633343598603a86a011430146b3a7ea0bac0a188a32e1a1acc66694348d67050c175881b002a1ccc77293f507ca2d7466692b52e2a16d441290a51c7a56d41888a511bea491442e8d9d186a52f476c8069169a29949d6826d0d65206e9fa81fb10351a4e23d8ccd05d6050c22141fb83f625844518f1d02660bac0a186932b6a5c3485e850b27ea3c7436683e5097a1d2c2aa82eb028609cc2a193412d5215a45ae8ef1172a0bd446a8ce50ac650d445e97150b6a40d4412818304d638f42fd8a5104da03ac922469386a25cb23a5c74b092704cc9fa881b897a0bac0a184431c391d2e3a593f5097a0bac0a188a312c21cccb868f1d1dca1b3440d88bd09265cb413996a90ad20bd446a9601166a3c2481a936d1c3a06f4349481ba7ea0f9417581431036498417a96a900a51d2e5ca89611e3a1d2c0fdcee50e674fd42a98e1d1106066c15986ca8e970e0c9fa86cd05d6050c0bc827324c25cb2349c8450e5a1a4c3a5833b0e663ab48b281fb16411cce39990290eb9206e362881a91d7016c29a46738ce623aa359d36d0d6605aa34dc5f322a119ce876814281872f644c6436386c6030caca86730d36381470e8645093a21ec78287a290f7225443d917d27f2410243dc45b07a621ec73e898490f715540de8e25165a125437481e51c8a3d749e686ad15c221ea339c0c30c8a1274592867107a65654ba886450ce626f46ea843b0939030eaca8363018612743d9867107a63a62061d5951c3a2fc43d18e7d03c63c1439e80c30a6a064cab686e886c71fecaca47eb8576076a34dc73d0f47208c5f8456b8ad6056a405d38513021764405439b84e60e6a23dc7a308f5170eab6803390aa25f20d1c5bd0cd5024e2698093012a54f40e1829d034613542de84730066170c3d64313808a20cc189944d0d3610f44188d0d0ce6050a189c4e3062653f4206843d0fd60d8a189cced2eba10349144533858a14cc18991d524ea1bac329804b06a61d4a039c15b044215ae3798a4c871742f40c984da813726941a68843013653f40da838b0c49162eada858a88772c941e982e8907710e441d41cb839620ea3cdc79b1075168e758883a8f671ecc41d47ab8f5620ea291c523107506ce0d9883a8d47562441d457b8af620ea2e1c5c31075222e445883a84d70f54135441b883620ea139c27310750e6e1cd883a86270c4c41d462b905220ea3c9c3d50f251fae3f5883a90e7424441d473b8e7620ea395c72b107519ce339883a8d871b0c41d471b8e3620ea299c53310751a2e23c883a8b5716ac41d45e38bc620ea049cd391075108eac8883a8b6756c441d406380c620ea36dd1311075010e021883a8cb7196c41d45d3a9c220ea005c00b1075144e790883a83474f0441d453b93e220ea319c6331075084e164883a84c7098c41d4753a06220ea309c6131075114e2d8883a8dc70d2441d41238b8220ea165d1e5107502ae51e883a91e70f5493244d3821a20ea311d08d107502ce3f2883a823711d441d4573adaa20ea209c4e510750fae38e883a89c70a1441d4713945a20ea431d1451075070e668883a88e7221441d486ba2da20ea0edc4ad107522ee22a883a8ef7511441d42bb8e4a20ea429ca0d1075094e129853485d70bac772856d07050bae1758f1d06f608ac70e42eb97ba0e0e451970c8587154c70e422384464e448b448a391463b9436988a31dca4fd42a98e1d1cea1f2c1d948a391460b0a2edd1b110751ace38286b285871fecb9648a389261e0c78e449382864982179c48d0d9a4912069cc4d01a51cce95687328e870df411c48b38f4611ec3b44233934a18921a9cb6d009a2032069c0d30c95)) (q (ReplayFast.packedGroup 6 0x22541a681930d5500ee19989dd00761f6c782820303760e2a3edc3330a6a53f41b587da80775314646808300750d6e281825306b5044e281825305824c94199811304661c0c14580328467212c1c541138a7a39f4089438b9a1a2fe2089c3330e06044c2e18233071500ce1e585c30c85216e3bd85f284a7140c2b6837b07a6094c42d88ab0b8600cc321485b8a0615b41bd83d304a622ac42d85c30c7600ce9ee80330f860f0c8708220806718cc2e183bb02b622acae6803309d61e4c05280728f274f743c984bb044100ce0ad95a50f8a34340b9868b0715216e455822d00f6216c019864a90b7216c3e1825327ba0884202879b27ba0884776883311e642e43dd485b90b601ce45585c309924f74039485b9156170c26493dd0975094e14089650ad5038e42a80e28c67138c11693dd0b320914319840504a5140e281968510b622ac116897d10aa0c2ca1c46f39eca1bcc42941a397ba05c20bdd29d10b65a141fd805517ba375449a91c102f610ac34581a3253a216cb4283fb00aa2f742ad85a28347068c361931483474a7442d968507f601545ee81a282f74a7442d968507f601545ee817b0b474c540d1c1a306a105ee361817b0705054e36180da88e71b0c85e46638d860e0a0bdc3130dc601ec9f6817a83470b9490286a300a921ae215821a8bc71c4c20981c28af70aac09545338cfa044c31248cb8d8616ea281cbdd01570fec02a479b8e062af2345c42b104617ea235c97d29fa31523edce7d0a79028e36180a306e60cca121c74304b5028e0dd82fa827704ec8bc488b8a4a080a479cb4511e5080e5a293e4870709741c14853901a0e0a1edc50d07051b0e162838282272c341c14223aa4a0e0a209c413070513ce58e83828dc717e41c14743a8ea0e0a259ccd50705208e4ae838286073a941c142aba85a0e0a381cbc507051dee3bd8382885745341c142e3911211ea2f5d4ed0bd501ae75c847a8b371a8c2cd454b9e7a152a095c06b02550c6e24a855314291c2e64692d510121db413e892488b7116cada91d8811714d4045819288b70fec02a845b0e160c6cb4282e317ba10ac8be89350e062404492470388b61c0c15583028857116c18d86050856314222dd31507f6015422d80e314125a1222dc3fb00aa116c42a834d2872208cb42830ba7ba12ec039482387f6282402a445b85ca011442d86f12d090fee1fd85352ada0f0c0c98e0508b650e21fdcf05298a0fec302830b10450fee20689cd07960f0c14594392ada25f43be83fb1b2a12cc2aa8e051c4a30b42f98a4d052a45d442d87432982531498a917d0eda32b46de89351a1a0e0c37184f313da2c04584928d0c4a3b54111892528ea0742111d20510b65a148be8935044645545dc811308d91b8ea6293150be636f435186e30d862494082893d164a0f6a1fdc3c307f6170c42991d887f7170c1e18a4d07f64494a1c8063869a210ca7e897c90a7220c0c994388917078c44983c328aa3812471cdfd0916238a12dcc0d07051a8e351825b10a6018c1018f251116028c12183830fb65a52445c85311165132101c5730405214e12d847b199a1234351886310a61c4c2a989350ff611ac79494b90d1622e43b8932504d238e4a1a84cd07062f143cd947510fa02ac281446b84b6154c44587fb126a11ec666848d0d46214c94e919508d62ab446589cd0a6601f49928269234a3b7433294351eaa1334189d135070511ae12d85530ff619f4051846b03c64762235c383126a11ec6669325286a13340f1846a81472c3408c488b8d46218c3898e7d1116028c1c147db8fb6133418992610af51a8e35185e310d6068c33184730be60a2c1b8825b253a22540a98e1483471a8c2f1886b08e617cc0d186630326381422d8bfc8bc7070c2f185a3008619ac26a853b0c46130c34d91d8898715ec12d87f1264a130c21e8e85091a19ac76e8a6d04d21fecb1244c39a1a0e0c34dc77b0d35168e5a68f7503b50bce179847a8fd7218c3f54533a89a31b4b06425b84b614cc20987208a6714cc12d85a3178a0dc426191350d16075436d866b0eb6477425185a50d1a021429a468b91160022261c25b03a21dec261869a8b47168c6fe947503a21a2c20996a084b7096c021857a84b7096c1c185b3264a160c6d8425b84b60e0c2d98533001638046fe88d30246375499295dd122a0f1472e849b03aa12940d58713012611aa24dcdfd2d1a339438988631e4a06ac45a96450aaa51241ca849a801714cc6fe8c8d00165a3420d8713036602622c1ce7d0ff601f212dc3830a66096c0928583054656d40f981a31a69160e12d81250b05096e1c1825b012a160e602848b259a076462a425b85460facada825b297a05342c145b38a6616cc252832b035a41347aa8e7505050cae2d98533065621ca059c0b3070521ce01a88730c36077431248738df221cc4e6432b8a660cac6fe873923ba39f443983830987130c30d451b81fa0db40ed48739cfa10341c188730c090cae29985b3006a0caa419c4e310650cae5e684a509465ce41958db52d6a571428d88130be620ec31591d8906720cc2e993ad19c116ce2d985330d463ca443182bb0db62eb42118c391dba144c0e181db07d6196c3bd91d88cb718140e188c88a2711cc43585a50efa0eca211c5330b661a8c794886308461ce473e840d0706) (ReplayFast.packedGroup 6 0x5540b880bc9107028c281888301460dcc0aa969528da1fec00d80bd08c63c221b9c0a30a06220c05186c303760dcc130488397b23c92051c0a30c86028c2a988830a0623ac35d8671047614ac0e5c831039622ea051c883097a140c0518bad0d46018c38183fb0cd6010c1b18e05149a24f414581bd28ca1b349128ad105ea46f42ec885b19ca22ca031c0a303271c0c0c98062814712f428180a302f6028c44184bd0a06138c1319595126a090caf687e30a6617cc0364533839614cc24686cd0e8621ac41185fb0d060bcc52a82f501e60e740358b35251a163449e81bd1c5a1e7438988632ac10bce34187432b9a14cc24686cd19da17645a082f3116652146728759237a178c3f581c30a3601ec46d8c5506064a34000893d208a56f422e96c50a96530401246838aaa1d540c59654848709cc121868284c7138c50484e30146220c25e850304c6090c338849d1126072cb1286cd097a140c3a1886b104617ec38d82f506f6434238dc6cd040224540c5871b0aaa0f8caee437b891a1b3467685d916820bcc459948519ca0dec3ac86130e362fb494683431229072e29995b5039602cc1f585cb0b16094c24185fb01a601ea131c8831176098c16d85730d86054c7b28625217a016c27e87b501fa2d64109426391061b3445d96190a0624d424682db02a6098c2c684f905a505ee02a817b22fa19cc22142438ae61b0c12195451eca016c27e877b0de6096c0e184f316b1138e0518883097a140c23d83332b2a14ac17485730d86138c02d8f64814712f428180a3008a1b4c46548239046088c1c146138c4a315411186130a351b4e05188830da61eac3f18803114201b23f1c70d11761f8a369c8ab2b4a1b4a465c18900a91eae02284bd0a060622369c6d30f55028e44185031156028c46588c32bda4c54a0683d30ce64614908853306e60dac099822329fa03f41b6962521a23ae42aa86551b7a4fa4aee861303b6176c39d48c38ae61b0c46183db217a01ec07e84130de6114a1e9d5ed262a19cc90883d305b5232e441880311960b6c45dd5b5039602cc1f5825310a217ec08d88ba8147028c4c648ab915618cc2e1864a87a712f428195b501660facba294bd28ca30d453c9434919715cc46548839106190c2818bd911060fec3818a4d28ca1e0c0c9806306660f4c3fd85030ec6122a1e9d3950b5a07c2245c48b05b5018e2e180630c95220e44186bb0476220c35d85530ee623ae36190bd29fa25f44758c4108560f4a35dc19b1cea25f4a7e86bb10864fe432548838a062f6444180c305f6565449a85032bda05cc12181bb08c620c2061c88301861cac071850322fa09ec10d40e39b0a4d043b9824312a21912395c5030666422436188db0f15030e44180c30e56038a061c9cd0436030c206860481c73614071850326821b34778889b05b6006c40a840d1261006e361801b01b63d949f687c506261a2c331489b837602e4361867081c711ec19985eb2c31220e441837301c61cac0b940e39106200c1b986c30a06361407180d911364c52401c36b036a4b341b985330e8637f440188e30866164a071cd8511060dcc361850317b2263498a80e307761c8c04481631015220e44182fb8e1a1f8c28181bb17b205ca441c5031b0a220c06182fb2682036416d845b08e50bee6c2850301b20b6c36190bd01fa0bec3c5c78b0ad63382061cd850a0606ec2f586c301864d0406c93149107220c41585030b762f6416d43bb845a22ac2e183bb0c96064c2bd808a8b771b0c00d85ba9107361428181bb0d8617ac44189dd06a25032441c5eb03761b0cada88831096140c0618bd916ba13ec6c284bd0a0601f498a95dd01724844b5492b52e2a16d477882f5104a33942b190a51c7a3a541888a5109660aac81a8df5248a466442e8c350c96102ca5e929502764c7408545eb8bd62582121c6c30e86090c1c182ad00b61daa3b9c5032111030e28180c2843705ec4924763a81a4c5490887430ec6086c02048938ce650d22f9c5032ca11b4e2818be913190dee09c95dd1a5a1d62435c77b10d516ae95681910ec2192a305d1bd16ba11ec19982812bf112aeafc8a8d093a02e419984ab0501038e11688ab01c6182c325472b8a062f6238dc72b0e350b2e25e86e38a0650d2395c77b0e5519ce342867282f705ec8be44e389c60b2c37143db87b625542d54463a72a19ca371c77b08a50c4e18986e300f5140e28184630da60dea231c50306f617cc231446b88d6269432583d3a7f20b743fe446b9cea11aa231c503112a118c73a83d31126154c130464383361c0c702819312da192e32586430ee517ce3e585f286f7140c1bd800305aa1aec225897c8d773814081c1030d75000e281837b04761c349ce8e7d00050dee1bd850317ba1aac16a820b02061aec4be8e7506651aae1bd850303362f7419982fb11060acc35547eb8bc61fac648437b8a060dec11583d284a7088c85e45038a064c9412982c102261c0c011859b13ba0ccc0f581930b8603ec355834d08d507ae3818763146217cc0f540238a06094c1608113264a008a42dd0c510b6070a011d1950515214e3bd885285170ccc3818e050b86064c355828b21ca008a089c1130a06094c160932506b600ec05d833308f601141e18dbd1b2a383473e891d18fa14f49a481330a450f0e19983c30b86))) (q (q (ReplayFast.packedGroup 5 0x11ee05181030b3a12f4281847b11a2028c68685eb093a0ccc3c595f88bd7028c6868e7d0bd6068a3c5d4ed0f15040e08180450c86028c0e982ca8207190c2a981030146343473e86bb00b6261416a86fa8c87028c25e85032792028c68686430ae715cc3f996250376222a2b9c3930ae60d8a02dc1bb2c49222eaf69625112a0f2c0f185352b3a222a321c0a31a1a12f4896864300b6182c2818273005650d2305c0a3225a4c54784849c80b7028c8968d0d00b612f4281860b0d4a0cb44c09435256a24d46fa917d2bf22174b5484030665190e0518d0d1cfa016c94e81a3118617ac32182730736132a2f5c0a31a1a39f42f582a317f20dac07e878a8bd704cc2f5853c8c871b348968d0d0a064de43218ef1054624c41f98a6c911755b432541bb8376212c445405b9b7a016c2a98103814639f435d898505aa14d4081820a8157028c2818e7d1a1a2734302813322fa456410d405b80b6011428184bd0552028a02dc05b0156016c0e58dbd0146052c1b18d0d05c6220c3f983ea910724d444142e39a1a24d428182e312a2463412587f38ff61fca0a5c05b0725092e12586a328190e4e05183931cfa34343fd95cd02661c321c9c0a31cfa34340d1405b8146016c1c993150f07343413986048727016c051878307250fae05189151cfa343403e962503c656d41f5814b19ba32643254393a25a12f4784849d1a1a09ccafc478380b64a740518e7d1a1a068c1cd80a31a1a09cc265c2a3028a0dac0da84ca80b7028c896850300b61e0cad4917c8f071e0c02d876d262a028c42292d51cfa0e4c4e6405b8f06072c5ae8503014644b42b48dbd097a1b34ae48ce500b624f4682809b1cfa34343b98f0926821b345ae80a3225a2eb467684bd0a0612543228a8d279a2614afc84ab0c2a157495a97150b562be204dc4bd0396028c89686cd00b634142818b5d2b9233949a087831b7a39f468681a301361c2c0c5812b1b19062e0518e7d108a052c1c9865503160e8c32582a32c6a2d3419d87d3072104ae49e812b0536469202dcb5d0a062f420d1c07d026658923c1c0a3225a072c3218783034645f23c1c1cb014644b43218e7d1a1a230e4e681330c09190e5ae84bd0a0634c20e5cdbd0396190c09988c28c87028c686815b17f1072e0518e7d02b614f2461c15b066515ce49a80a31107140c27440a38146220c2b98f251186055449a8503039602f435187830c85072e05188830ae63c944618155126a140c17281ca8d872bc459845738ae61b0c7b287c500b61a2c42948c38146220c4618f25008a064c05e82e511562bc4371464395e246048ae48838146140c44186bb0c86) (ReplayFast.packedGroup 3 0x56c361427388f6028c73e944d1a1a10f40998155126a44b4281975104e511ee23d85530d760d8c0518103243a082c1d98e7d0e190ece73a846b07651aee23d8103243a028c88a86bb06363d1470246bb8d7611ea235c19b08d511ee05185031cfa343423d80ab11864c548be821b04f61e0a23dc0a302061674281847b06a2028c68685730726028c081859d1a1a12f40658f092bf1032e1c9847b0146040c6d2859d097a032c139860a81971b3425e850301724ad4b8a80ca872711ec36680a3020636942ce8d0d1cfa12f4281929d0726068c88a9435256a5c54065827307360a8c05681451c4a0a4a065cb5d0195)) (q (ReplayFast.packedGroup 2 0x6ec0ad82d0837711ec05181bb16a1170e23d81e3017a1fec23d81e3017a028c2e1897d112a53f40dd836b087a2414a2645c38b860d341e5864a8d47463487686a322b9078e23d80a31cfa3434a26843d03c633740cd81332d29066e0cd82b30c9504ce23d80a31cfa5134686843d026605541398f250376) (ReplayFast.packedGroup 0 0x47b88f6078c05e87fb08f6170c0aa89350146078c05e86a30a06)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okPos : (runProg 6 (evenMask 217) (sPos,get4 sPos 0) pPos).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b

theorem readAllFits {f : Nat → Bool} {s : Store4} {a : List (Nat × Nat)}
    (valid : Good4 f s) (ok : fits4 s a = true) {d : Nat}
    (hd : Sat f (mkLits 64 d)) : ∀ i, Sat f (mkLits 64 ((a.getD i (0,d)).2)) := by
  induction a with
  | nil => intro i; exact hd
  | cons p tl ih =>
    rcases p with ⟨j,w⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    intro i
    cases i with
    | zero =>
      change Sat f (mkLits 64 w)
      rw [← ok.1]
      exact valid j
    | succ i => exact ih ok.2 i

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h44 h52 h60 h81 h92 h106 h120 h127 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have sharedGood : Claims4 f sShared := ⟨⟨⟨⟨⟨⟨(R u21 (R u1 Z836 1) 21),Z1384,Z406,Z406⟩,⟨(R Z1656 u128 128),Z3566,Z406,Z406⟩,⟨(R u120 Z2051 120),(R u101 Z1938 101),Z406,Z406⟩,Z406⟩,⟨⟨Z181,Z804,Z406,Z406⟩,⟨Z4125,(R Z2593 u116 116),Z406,Z406⟩,⟨Z406,(R Z352 u69 69),Z406,Z406⟩,Z406⟩,⟨⟨Z3985,Z3997,Z406,Z406⟩,⟨Z1536,(R Z587 u44 44),Z406,Z406⟩,⟨Z1365,(R u60 Z1398 60),Z406,Z406⟩,Z406⟩,⟨⟨(R u101 Z1933 101),Z176,Z406,Z406⟩,⟨(R Z614 u92 92),(R u120 Z2053 120),Z406,Z406⟩,Z4133,Z406⟩⟩,⟨⟨⟨(R u127 (R u121 Z3144 121) 127),Z1537,Z406,Z406⟩,⟨(R u121 Z2979 121),Z1582,Z406,Z406⟩,⟨Z3923,(R u101 Z1986 101),Z406,Z406⟩,Z406⟩,⟨⟨(R u57 Z2915 57),(R u52 Z2553 52),Z406,Z406⟩,⟨Z155,(R u60 Z1413 60),Z406,Z406⟩,⟨Z3665,Z4139,Z406,Z406⟩,Z406⟩,⟨⟨Z141,Z3670,Z406,Z406⟩,⟨Z551,(R Z588 u44 44),Z406,Z406⟩,⟨Z979,(R u85 Z1112 85),Z406,Z406⟩,Z406⟩,⟨⟨(R u65 Z116 65),(R u127 Z2428 127),Z406,Z406⟩,⟨(R u127 Z1588 127),Z429,Z406,Z406⟩,Z1556,Z406⟩⟩,⟨⟨⟨(R Z590 u44 44),Z2770,Z406,Z406⟩,⟨Z1543,Z4104,Z406,Z406⟩,⟨Z563,Z796,Z406,Z406⟩,Z406⟩,⟨⟨(R u57 Z2924 57),(R u57 Z2956 57),Z406,Z406⟩,⟨Z478,(R u60 Z1407 60),Z406,Z406⟩,⟨Z812,Z3181,Z406,Z406⟩,Z406⟩,⟨⟨Z3574,Z810,Z406,Z406⟩,⟨(R Z2461 u44 44),(R Z2458 u44 44),Z406,Z406⟩,⟨Z719,(R u120 Z2056 120),Z406,Z406⟩,Z406⟩,⟨⟨Z4057,Z2375,Z406,Z406⟩,⟨Z4035,Z602,Z406,Z406⟩,Z4006,Z406⟩⟩,⟨⟨⟨Z3897,Z547,Z406,Z406⟩,⟨Z4136,(R Z665 u69 69),Z406,Z406⟩,⟨(R u57 Z2929 57),Z1628,Z406,Z406⟩,Z406⟩,⟨⟨Z3875,Z4092,Z406,Z406⟩,⟨(R u65 Z23 65),(R u65 Z64 65),Z406,Z406⟩,⟨(R u101 Z1934 101),Z3948,Z406,Z406⟩,Z406⟩,⟨⟨(R Z2482 u128 128),(R u60 Z1404 60),Z406,Z406⟩,⟨(R u60 Z3276 60),(R u85 Z1166 85),Z406,Z406⟩,⟨(R u85 Z1068 85),(R u57 Z2070 57),Z406,Z406⟩,Z406⟩,⟨(R Z2143 u44 44),(R u121 Z1271 121),(R Z4054 u106 106),Z775⟩⟩⟩,⟨⟨⟨⟨Z704,(R u57 Z2917 57),Z406,Z406⟩,⟨Z4041,Z4074,Z406,Z406⟩,⟨(R Z668 u69 69),(R Z3210 u128 128),Z406,Z406⟩,Z406⟩,⟨⟨(R u60 (R u57 Z3003 57) 60),(R u127 Z2427 127),Z406,Z406⟩,⟨(R Z3205 u128 128),Z3990,Z406,Z406⟩,⟨(R Z2138 u44 44),(R u120 Z1223 120),Z406,Z406⟩,Z406⟩,⟨⟨Z3964,Z920,Z406,Z406⟩,⟨(R u127 Z2424 127),Z561,Z406,Z406⟩,⟨Z1629,Z3927,Z406,Z406⟩,Z406⟩,⟨⟨(R (R Z1654 u92 92) u128 128),Z1546,Z406,Z406⟩,⟨Z1729,Z4088,Z406,Z406⟩,(R u65 Z443 65),Z406⟩⟩,⟨⟨⟨(R u121 Z2106 121),(R u127 Z1586 127),Z406,Z406⟩,⟨Z1848,Z2029,Z406,Z406⟩,⟨Z3932,Z488,Z406,Z406⟩,Z406⟩,⟨⟨Z794,Z3569,Z406,Z406⟩,⟨Z989,Z3866,Z406,Z406⟩,⟨(R u85 Z1106 85),(R u37 (R u21 Z2720 21) 37),Z406,Z406⟩,Z406⟩,⟨⟨Z3861,(R u57 Z3112 57),Z406,Z406⟩,⟨Z1584,(R u120 Z2057 120),Z406,Z406⟩,⟨(R Z2589 u116 116),Z3105,Z406,Z406⟩,Z406⟩,⟨⟨Z159,Z2345,Z406,Z406⟩,⟨(R u120 Z1226 120),Z3881,Z406,Z406⟩,(R u101 Z1936 101),Z406⟩⟩,⟨⟨⟨(R Z2484 u128 128),Z3967,Z406,Z406⟩,⟨(R Z298 u69 69),(R u127 Z1592 127),Z406,Z406⟩,⟨Z1750,(R u65 Z449 65),Z406,Z406⟩,Z406⟩,⟨⟨Z3325,Z3944,Z406,Z406⟩,⟨Z787,(R u65 Z69 65),Z406,Z406⟩,⟨Z3830,(R Z1868 u116 116),Z406,Z406⟩,Z406⟩,⟨⟨(R u1 Z39 1),Z2753,Z406,Z406⟩,⟨Z543,Z3619,Z406,Z406⟩,⟨Z149,Z772,Z406,Z406⟩,Z406⟩,⟨⟨(R u60 Z1401 60),Z1796,Z406,Z406⟩,⟨Z3467,(R u52 Z2557 52),Z406,Z406⟩,Z1529,Z406⟩⟩,⟨⟨⟨Z923,Z459,Z406,Z406⟩,⟨Z3327,Z1631,Z406,Z406⟩,⟨(R Z1869 u116 116),Z4025,Z406,Z406⟩,Z406⟩,⟨⟨(R u127 Z2416 127),(R u120 Z2790 120),Z406,Z406⟩,⟨Z287,(R u65 Z32 65),Z406,Z406⟩,⟨(R u85 Z1487 85),Z3715,Z406,Z406⟩,Z406⟩,⟨⟨Z718,(R Z2485 u128 128),Z406,Z406⟩,⟨(R Z2194 u44 44),Z3432,Z406,Z406⟩,⟨Z1544,(R u37 (R u21 Z2719 21) 37),Z406,Z406⟩,Z406⟩,⟨Z4022,Z723,(R Z983 u81 81),Z806⟩⟩⟩,⟨⟨⟨⟨(R u85 Z1475 85),Z404,Z406,Z406⟩,⟨Z771,(R Z1840 u44 44),Z406,Z406⟩,⟨Z1735,Z924,Z406,Z406⟩,Z406⟩,⟨⟨Z3941,Z3408,Z406,Z406⟩,⟨(R (R Z1037 u92 92) u116 116),Z4038,Z406,Z406⟩,⟨(R u57 Z2953 57),(R u101 Z1999 101),Z406,Z406⟩,Z406⟩,⟨⟨Z1363,Z497,Z406,Z406⟩,⟨Z1732,(R u60 (R u52 Z2661 52) 60),Z406,Z406⟩,⟨(R (R Z1039 u92 92) u116 116),Z1822,Z406,Z406⟩,Z406⟩,⟨⟨Z3924,(R u57 Z2925 57),Z406,Z406⟩,⟨Z560,Z2135,Z406,Z406⟩,Z921,Z406⟩⟩,⟨⟨⟨Z927,Z3359,Z406,Z406⟩,⟨Z3756,(R Z1763 u106 106),Z406,Z406⟩,⟨Z593,Z1765,Z406,Z406⟩,Z406⟩,⟨⟨(R u57 Z2067 57),Z548,Z406,Z406⟩,⟨Z3935,(R u127 Z1583 127),Z406,Z406⟩,⟨(R u101 Z2304 101),(R Z615 u92 92),Z406,Z406⟩,Z406⟩,⟨⟨Z1395,Z929,Z406,Z406⟩,⟨Z1866,Z2048,Z406,Z406⟩,⟨Z344,(R u85 Z1110 85),Z406,Z406⟩,Z406⟩,⟨⟨Z2417,Z970,Z406,Z406⟩,⟨(R u60 (R u52 Z2662 52) 60),Z3280,Z406,Z406⟩,Z4067,Z406⟩⟩,⟨⟨⟨Z4019,(R u37 (R u1 Z1666 1) 37),Z406,Z406⟩,⟨Z2797,Z4063,Z406,Z406⟩,⟨(R u60 Z1409 60),(R u60 (R u57 Z2948 57) 60),Z406,Z406⟩,Z406⟩,⟨⟨Z1610,Z1516,Z406,Z406⟩,⟨Z4100,Z3712,Z406,Z406⟩,⟨Z512,Z3919,Z406,Z406⟩,Z406⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z3868,Z406,Z406⟩,⟨Z1219,(R (R (R u65 Z34 65) u69 69) u81 81),Z406,Z406⟩,⟨(R u127 (R u121 Z3132 121) 127),Z499,Z406,Z406⟩,Z406⟩,⟨⟨(R u101 Z1891 101),(R u85 Z1062 85),Z406,Z406⟩,⟨Z546,Z172,Z406,Z406⟩,(R Z612 u92 92),Z406⟩⟩,⟨⟨⟨(R Z2192 u44 44),Z180,Z406,Z406⟩,⟨Z335,Z2483,Z406,Z406⟩,⟨Z477,(R u85 Z1103 85),Z406,Z406⟩,Z406⟩,⟨⟨Z808,(R Z1337 u92 92),Z406,Z406⟩,⟨Z3433,Z531,Z406,Z406⟩,⟨Z1587,Z3764,Z406,Z406⟩,Z406⟩,⟨⟨Z284,(R u85 Z1157 85),Z406,Z406⟩,⟨(R u101 Z1941 101),(R u60 Z1412 60),Z406,Z406⟩,⟨Z3615,Z1300,Z406,Z406⟩,Z406⟩,⟨(R u65 Z70 65),(R Z669 u69 69),Z2348,Z3524⟩⟩⟩,⟨⟨⟨⟨Z545,(R u101 Z2322 101),Z406,Z406⟩,⟨(R u65 Z67 65),Z4018,Z406,Z406⟩,⟨Z822,Z3918,Z406,Z406⟩,Z406⟩,⟨⟨Z4017,Z1606,Z406,Z406⟩,⟨(R u101 Z1939 101),Z475,Z406,Z406⟩,⟨Z1559,Z4085,Z406,Z406⟩,Z406⟩,⟨⟨Z3762,(R u85 Z1107 85),Z406,Z406⟩,⟨(R Z3208 u128 128),Z1415,Z406,Z406⟩,⟨Z2256,(R u57 Z3015 57),Z406,Z406⟩,Z406⟩,⟨Z648,Z968,Z3968,(R Z4103 u106 106)⟩⟩,⟨⟨⟨Z4066,Z3713,Z406,Z406⟩,⟨(R u127 Z1597 127),Z288,Z406,Z406⟩,⟨Z4128,(R u120 Z1224 120),Z406,Z406⟩,Z406⟩,⟨⟨(R u60 Z1403 60),(R u57 Z2952 57),Z406,Z406⟩,⟨Z926,Z4036,Z406,Z406⟩,⟨Z2341,(R u1 Z91 1),Z406,Z406⟩,Z406⟩,⟨⟨Z491,(R u120 Z2791 120),Z406,Z406⟩,⟨(R u120 Z1221 120),(R u127 Z2425 127),Z406,Z406⟩,⟨(R u121 Z2931 121),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z406,Z406⟩,Z406⟩,⟨(R Z4122 u106 106),(R u85 Z1066 85),(R Z930 u81 81),(R u101 Z1890 101)⟩⟩,⟨⟨⟨(R u101 (R u85 Z2745 85) 101),Z1311,Z406,Z406⟩,⟨Z4105,Z1545,Z406,Z406⟩,⟨(R u65 Z25 65),(R u101 (R u65 Z1704 65) 101),Z406,Z406⟩,Z406⟩,⟨⟨Z4071,(R Z589 u44 44),Z406,Z406⟩,⟨Z2369,Z3925,Z406,Z406⟩,⟨(R u85 Z1167 85),(R u65 Z63 65),Z406,Z406⟩,Z406⟩,⟨⟨(R u120 Z2792 120),Z3710,Z406,Z406⟩,⟨Z1406,Z2468,Z406,Z406⟩,⟨Z827,Z4037,Z406,Z406⟩,Z406⟩,⟨(R u57 Z2918 57),Z474,Z2342,(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨⟨(R u85 Z1060 85),(R Z3995 u106 106),Z406,Z406⟩,⟨(R u37 Z1911 37),(R u60 Z1414 60),Z406,Z406⟩,⟨Z748,(R u120 Z2794 120),Z406,Z406⟩,Z406⟩,⟨⟨Z1312,Z3987,Z406,Z406⟩,⟨(R Z2378 u106 106),(R u65 Z117 65),Z406,Z406⟩,⟨Z3158,(R u121 Z2977 121),Z406,Z406⟩,Z406⟩,⟨⟨(R Z591 u44 44),(R u120 Z2045 120),Z406,Z406⟩,⟨Z1527,(R u121 Z2943 121),Z406,Z406⟩,⟨Z3963,(R u60 Z3283 60),Z406,Z406⟩,Z406⟩,⟨Z4013,Z3972,Z1213,Z3337⟩⟩⟩⟩,Z406,⟨⟨⟨⟨⟨Z3947,Z967,Z406,Z406⟩,⟨(R Z2588 u116 116),Z541,Z406,Z406⟩,⟨(R u101 (R u65 Z1703 65) 101),Z1646,Z406,Z406⟩,Z406⟩,⟨⟨Z4050,Z2329,Z406,Z406⟩,⟨Z647,(R (R Z2272 u106 106) u124 124),Z406,Z406⟩,⟨(R u85 Z1073 85),(R Z1336 u92 92),Z406,Z406⟩,Z406⟩,⟨⟨Z3999,(R Z2377 u106 106),Z406,Z406⟩,⟨Z308,Z2196,Z406,Z406⟩,⟨Z544,Z3436,Z406,Z406⟩,Z406⟩,⟨⟨Z3904,Z773,Z406,Z406⟩,⟨Z182,Z3668,Z406,Z406⟩,Z4084,Z406⟩⟩,⟨⟨⟨(R Z1760 u106 106),Z455,Z406,Z406⟩,⟨(R u65 Z130 65),(R Z4119 u106 106),Z406,Z406⟩,⟨(R u21 Z1461 21),Z3965,Z406,Z406⟩,Z406⟩,⟨⟨Z813,Z3708,Z406,Z406⟩,⟨Z1309,Z502,Z406,Z406⟩,⟨(R u37 Z2287 37),Z4056,Z406,Z406⟩,Z406⟩,⟨⟨Z811,(R Z2141 u44 44),Z406,Z406⟩,⟨(R Z3129 u63 63),(R Z2191 u44 44),Z406,Z406⟩,⟨Z778,(R Z1335 u92 92),Z406,Z406⟩,Z406⟩,⟨⟨(R u65 Z62 65),(R Z3207 u128 128),Z406,Z406⟩,⟨(R u57 Z2919 57),Z565,Z406,Z406⟩,Z3922,Z406⟩⟩,⟨⟨⟨(R u60 Z1410 60),Z3961,Z406,Z406⟩,⟨(R u127 Z1589 127),(R Z2195 u44 44),Z406,Z406⟩,⟨Z4069,Z331,Z406,Z406⟩,Z406⟩,⟨⟨(R (R Z1657 u92 92) u128 128),Z1580,Z406,Z406⟩,⟨Z613,Z3920,Z406,Z406⟩,⟨Z1712,(R (R u60 (R Z3075 u44 44) 60) u188 188),Z406,Z406⟩,Z406⟩,⟨⟨(R Z1340 u92 92),(R u85 Z1156 85),Z406,Z406⟩,⟨Z4077,Z1550,Z406,Z406⟩,⟨Z1800,(R u65 Z128 65),Z406,Z406⟩,Z406⟩,⟨⟨Z780,Z3926,Z406,Z406⟩,⟨(R u57 Z2922 57),Z2409,Z406,Z406⟩,Z823,Z406⟩⟩,⟨⟨⟨Z4060,(R u65 Z71 65),Z406,Z406⟩,⟨Z496,Z818,Z406,Z406⟩,⟨Z1640,Z1538,Z406,Z406⟩,Z406⟩,⟨⟨(R u60 (R u57 Z3002 57) 60),Z3635,Z406,Z406⟩,⟨Z175,Z4079,Z406,Z406⟩,⟨(R Z2456 u44 44),Z1542,Z406,Z406⟩,Z406⟩,⟨⟨Z3572,(R Z1870 u116 116),Z406,Z406⟩,⟨Z645,(R Z2381 u106 106),Z406,Z406⟩,⟨Z4021,(R u127 Z1595 127),Z406,Z406⟩,Z406⟩,⟨(R Z666 u69 69),Z1222,Z793,Z406⟩⟩⟩,⟨⟨⟨⟨Z816,(R u57 Z2921 57),Z406,Z406⟩,⟨(R u65 Z68 65),(R u65 Z129 65),Z406,Z406⟩,⟨Z4070,(R u37 (R u1 Z1672 1) 37),Z406,Z406⟩,Z406⟩,⟨⟨Z722,Z3718,Z406,Z406⟩,⟨Z3317,Z788,Z406,Z406⟩,⟨(R Z1338 u92 92),Z3319,Z406,Z406⟩,Z406⟩,⟨⟨(R u101 Z1985 101),Z3966,Z406,Z406⟩,⟨Z3758,Z3943,Z406,Z406⟩,⟨(R u120 Z2054 120),(R (R u1 Z18 1) u5 5),Z406,Z406⟩,Z406⟩,⟨⟨Z517,Z3564,Z406,Z406⟩,⟨Z815,Z184,Z406,Z406⟩,Z3458,Z406⟩⟩,⟨⟨⟨Z3707,(R u121 Z1265 121),Z406,Z406⟩,⟨Z1504,Z782,Z406,Z406⟩,⟨Z2413,(R Z932 u81 81),Z406,Z406⟩,Z406⟩,⟨⟨Z1532,Z1313,Z406,Z406⟩,⟨Z2382,Z2389,Z406,Z406⟩,⟨(R Z616 u92 92),Z1548,Z406,Z406⟩,Z406⟩,⟨⟨Z522,Z3180,Z406,Z406⟩,⟨Z542,(R u127 Z2411 127),Z406,Z406⟩,⟨Z1288,(R u21 (R Z1059 u5 5) 21),Z406,Z406⟩,Z406⟩,⟨⟨Z3872,Z3993,Z406,Z406⟩,⟨(R u101 (R u85 Z2736 85) 101),Z463,Z406,Z406⟩,Z1362,Z406⟩⟩,⟨⟨⟨(R u60 (R u57 Z2947 57) 60),(R u37 Z1969 37),Z406,Z406⟩,⟨Z2415,Z525,Z406,Z406⟩,⟨(R Z2140 u44 44),Z1751,Z406,Z406⟩,Z406⟩,⟨⟨(R u121 Z1268 121),Z3613,Z406,Z406⟩,⟨Z187,Z3656,Z406,Z406⟩,⟨(R u127 Z2418 127),(R u127 Z2414 127),Z406,Z406⟩,Z406⟩,⟨⟨Z618,Z790,Z406,Z406⟩,⟨Z700,Z1541,Z406,Z406⟩,⟨Z3759,Z724,Z406,Z406⟩,Z406⟩,⟨⟨(R u121 Z3138 121),Z2371,Z406,Z406⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4109,Z406,Z406⟩,(R u65 Z437 65),Z406⟩⟩,⟨⟨⟨Z922,Z789,Z406,Z406⟩,⟨(R u1 Z99 1),(R u121 Z1277 121),Z406,Z406⟩,⟨(R u101 (R Z1904 u69 69) 101),(R u85 Z1108 85),Z406,Z406⟩,Z406⟩,⟨⟨Z3981,(R u121 Z2941 121),Z406,Z406⟩,⟨Z3878,Z4086,Z406,Z406⟩,⟨Z3716,(R u37 (R u1 Z1677 1) 37),Z406,Z406⟩,Z406⟩,⟨⟨Z343,(R Z4023 u106 106),Z406,Z406⟩,⟨Z4083,Z1310,Z406,Z406⟩,⟨(R u65 Z126 65),Z2804,Z406,Z406⟩,Z406⟩,⟨(R u57 Z2951 57),(R u57 Z1251 57),(R u57 Z1239 57),Z406⟩⟩⟩,⟨⟨⟨⟨Z3182,Z3437,Z406,Z406⟩,⟨Z1076,(R Z1865 u116 116),Z406,Z406⟩,⟨Z2359,Z3620,Z406,Z406⟩,Z406⟩,⟨⟨Z3162,(R u85 Z1169 85),Z406,Z406⟩,⟨Z4024,Z3184,Z406,Z406⟩,⟨Z3521,Z178,Z406,Z406⟩,Z406⟩,⟨⟨(R u101 Z2311 101),Z3449,Z406,Z406⟩,⟨Z3579,Z4055,Z406,Z406⟩,⟨(R u52 Z1821 52),Z4020,Z406,Z406⟩,Z406⟩,⟨⟨(R u65 Z434 65),Z1128,Z406,Z406⟩,⟨Z4052,Z3570,Z406,Z406⟩,Z784,Z406⟩⟩,⟨⟨⟨(R u121 Z2934 121),Z1539,Z406,Z406⟩,⟨Z4048,(R Z296 u69 69),Z406,Z406⟩,⟨(R u121 Z2981 121),Z4032,Z406,Z406⟩,Z406⟩,⟨⟨(R Z642 u5 5),Z401,Z406,Z406⟩,⟨Z513,(R Z4082 u106 106),Z406,Z406⟩,⟨Z4087,(R Z2193 u44 44),Z406,Z406⟩,Z406⟩,⟨⟨(R u1 Z44 1),(R u101 Z1995 101),Z406,Z406⟩,⟨(R Z1867 u116 116),Z1632,Z406,Z406⟩,⟨Z4143,Z2254,Z406,Z406⟩,Z406⟩,⟨⟨Z786,Z1331,Z406,Z406⟩,⟨Z4065,(R Z4116 u106 106),Z406,Z406⟩,Z2267,Z406⟩⟩,⟨⟨⟨Z533,Z4034,Z406,Z406⟩,⟨Z3876,(R Z2487 u128 128),Z406,Z406⟩,⟨Z1551,Z3900,Z406,Z406⟩,Z406⟩,⟨⟨(R Z2139 u44 44),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z406,Z406⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z1653 u92 92),Z406,Z406⟩,⟨(R Z2591 u116 116),Z3835,Z406,Z406⟩,Z406⟩,⟨⟨Z720,(R u57 Z2928 57),Z406,Z406⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z3950 u106 106),Z406,Z406⟩,⟨Z4026,Z3321,Z406,Z406⟩,Z406⟩,⟨⟨Z515,Z777,Z406,Z406⟩,⟨(R u37 Z2278 37),Z3983,Z406,Z406⟩,Z309,Z406⟩⟩,⟨⟨⟨(R u85 Z1481 85),Z3903,Z406,Z406⟩,⟨Z3632,Z792,Z406,Z406⟩,⟨(R Z349 u69 69),Z1754,Z406,Z406⟩,Z406⟩,⟨⟨(R u120 Z1217 120),Z486,Z406,Z406⟩,⟨Z164,Z519,Z406,Z406⟩,⟨Z4001,Z2011,Z406,Z406⟩,Z406⟩,⟨⟨Z3161,Z2042,Z406,Z406⟩,⟨Z1500,Z1397,Z406,Z406⟩,⟨Z3563,Z820,Z406,Z406⟩,Z406⟩,⟨Z1553,(R Z617 u92 92),(R Z670 u69 69),Z406⟩⟩⟩,⟨⟨⟨⟨(R u37 Z1910 37),Z883,Z406,Z406⟩,⟨Z1512,(R (R Z1040 u92 92) u116 116),Z406,Z406⟩,⟨(R u65 Z27 65),(R u1 Z92 1),Z406,Z406⟩,Z406⟩,⟨⟨(R Z2486 u128 128),Z3946,Z406,Z406⟩,⟨(R Z2380 u106 106),Z2358,Z406,Z406⟩,⟨Z472,Z781,Z406,Z406⟩,Z406⟩,⟨⟨Z1547,Z2142,Z406,Z406⟩,⟨Z4051,(R (R Z1658 u92 92) u128 128),Z406,Z406⟩,⟨(R u127 Z1599 127),Z4029,Z406,Z406⟩,Z406⟩,⟨⟨Z158,Z3179,Z406,Z406⟩,⟨(R u121 Z3137 121),Z809,Z406,Z406⟩,Z2370,Z406⟩⟩,⟨⟨⟨Z3959,(R u37 (R Z1888 u5 5) 37),Z406,Z406⟩,⟨Z747,(R u101 Z1997 101),Z406,Z406⟩,⟨(R u120 Z1215 120),Z532,Z406,Z406⟩,Z406⟩,⟨⟨(R (R Z1655 u92 92) u128 128),Z1513,Z406,Z406⟩,⟨(R u21 (R u1 Z842 1) 21),Z185,Z406,Z406⟩,⟨Z1659,Z1540,Z406,Z406⟩,Z406⟩,⟨⟨Z1364,Z405,Z406,Z406⟩,⟨(R Z2590 u116 116),(R Z3206 u128 128),Z406,Z406⟩,⟨Z4080,Z3938,Z406,Z406⟩,Z406⟩,⟨⟨Z3439,Z1216,Z406,Z406⟩,⟨(R u60 Z3277 60),(R u120 Z2793 120),Z406,Z406⟩,Z1533,Z406⟩⟩,⟨⟨⟨Z3945,Z471,Z406,Z406⟩,⟨Z4053,(R u85 Z1488 85),Z406,Z406⟩,⟨Z1366,(R (R Z1041 u92 92) u116 116),Z406,Z406⟩,Z406⟩,⟨⟨Z3322,Z1519,Z406,Z406⟩,⟨Z783,(R u120 Z2043 120),Z406,Z406⟩,⟨Z539,Z3582,Z406,Z406⟩,Z406⟩,⟨⟨Z518,(R Z4039 u106 106),Z406,Z406⟩,⟨(R u60 (R u52 Z2667 52) 60),Z694,Z406,Z406⟩,⟨(R u121 Z2932 121),Z1496,Z406,Z406⟩,Z406⟩,⟨⟨(R u101 Z1932 101),Z819,Z406,Z406⟩,⟨(R u121 Z1274 121),(R u121 Z2939 121),Z406,Z406⟩,Z1530,Z406⟩⟩,⟨⟨⟨Z530,Z3724,Z406,Z406⟩,⟨Z807,Z4124,Z406,Z406⟩,⟨(R u85 Z1111 85),Z3722,Z406,Z406⟩,Z406⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z291,Z406,Z406⟩,⟨(R u120 Z1228 120),Z2438,Z406,Z406⟩,⟨(R u101 (R u85 Z2746 85) 101),(R u65 Z19 65),Z406,Z406⟩,Z406⟩,⟨⟨(R u101 Z2317 101),Z3833,Z406,Z406⟩,⟨Z4099,(R Z4081 u106 106),Z406,Z406⟩,⟨Z1314,(R u101 Z1937 101),Z406,Z406⟩,Z406⟩,⟨(R u65 Z65 65),Z2258,Z3874,Z406⟩⟩⟩⟩,Z406⟩
  have sharedFinal := (runProg_sound (st := (sShared, get4 sShared 0)) 6 217 (init4 sharedGood) ((init4 sharedGood) 0) pShared).1
  have defaultValid : Sat f (mkLits 64 303139) := (R u21 (R u1 Z836 1) 21)
  have B := readAllFits sharedFinal commonOk defaultValid
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h115 : occ 115
  · have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
    have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
    have u123 := (R u127 (R u121 (R u115 Z3036 115) 121) 127)
    have good : Claims4 f sPos := ⟨⟨⟨⟨⟨⟨(B 0),(B 1),(B 2),Z35⟩,⟨(B 3),(B 4),(B 5),Z35⟩,⟨(B 7),(B 8),(B 9),Z35⟩,⟨(B 10),(B 11),(B 12),Z35⟩⟩,⟨⟨(B 15),(B 16),(B 17),Z35⟩,⟨(B 18),(B 19),(B 20),Z35⟩,⟨(B 21),(B 22),(B 23),Z35⟩,⟨(B 24),(B 25),(B 26),Z35⟩⟩,⟨⟨(B 27),(B 28),(B 29),Z35⟩,⟨(B 30),(B 31),(B 32),Z35⟩,⟨(B 33),(B 34),(B 35),Z35⟩,⟨(B 36),(B 37),(B 39),Z35⟩⟩,⟨⟨(B 40),(B 41),(B 43),Z35⟩,⟨(B 44),(B 45),(B 46),Z35⟩,⟨(B 47),(B 48),(B 49),Z35⟩,(B 50)⟩⟩,⟨⟨⟨(B 52),(B 53),(B 54),Z35⟩,⟨(B 55),(B 56),(B 57),Z35⟩,⟨(B 58),(B 59),(B 61),Z35⟩,⟨(B 62),(B 63),(B 66),Z35⟩⟩,⟨⟨(B 67),(B 68),(B 69),Z35⟩,⟨(B 70),(B 72),(B 73),Z35⟩,⟨(B 74),(B 75),(B 76),Z35⟩,⟨(B 77),(B 78),(B 79),Z35⟩⟩,⟨⟨(B 81),(B 82),(B 83),Z35⟩,⟨(B 85),(B 86),(B 87),Z35⟩,⟨(B 88),(B 89),(B 90),Z35⟩,⟨(B 91),(B 92),(B 93),Z35⟩⟩,⟨⟨(B 94),(B 95),(B 96),Z35⟩,⟨(B 97),(B 98),(B 99),Z35⟩,⟨(B 100),(B 101),(B 102),Z35⟩,(B 103)⟩⟩,⟨⟨⟨(B 104),(B 105),(B 106),Z35⟩,⟨(B 107),(B 108),(B 109),Z35⟩,⟨(B 110),(B 111),(B 113),Z35⟩,⟨(B 114),(B 115),(B 116),Z35⟩⟩,⟨⟨(B 117),(B 118),(B 119),Z35⟩,⟨(B 120),(B 121),(B 122),Z35⟩,⟨(B 123),(B 124),(B 125),Z35⟩,⟨(B 126),(B 127),(B 128),Z35⟩⟩,⟨⟨(B 129),(B 130),(B 131),Z35⟩,⟨(B 132),(B 134),(B 136),Z35⟩,⟨(B 137),(B 138),(B 139),Z35⟩,⟨(B 140),(B 141),(B 142),Z35⟩⟩,⟨⟨(B 145),(B 146),(B 147),Z35⟩,⟨(B 148),(B 149),(B 150),Z35⟩,⟨(B 151),(B 152),(B 153),Z35⟩,(B 154)⟩⟩,⟨⟨⟨(B 156),(B 157),(B 158),Z35⟩,⟨(B 159),(B 160),(B 161),Z35⟩,⟨(B 162),(B 163),(B 164),Z35⟩,⟨(B 165),(B 167),Z35,Z35⟩⟩,⟨⟨(B 168),(B 169),(B 170),Z35⟩,⟨(B 171),(B 172),(B 173),Z35⟩,⟨(B 174),(B 176),(B 177),Z35⟩,⟨(B 178),(B 179),Z35,Z35⟩⟩,⟨⟨(B 180),(B 181),(B 182),Z35⟩,⟨(B 183),(B 184),(B 185),Z35⟩,⟨(B 187),(B 188),(B 189),Z35⟩,⟨(B 190),(B 192),Z35,Z35⟩⟩,⟨⟨(B 193),(B 194),(B 196),Z35⟩,⟨(B 197),(B 199),(B 200),Z35⟩,⟨(B 201),(B 202),(B 203),Z35⟩,(B 204)⟩⟩⟩,⟨⟨⟨⟨(B 205),(B 206),(B 207),Z35⟩,⟨(B 208),(B 209),(B 210),Z35⟩,⟨(B 211),(B 212),(B 214),Z35⟩,⟨(B 216),(B 217),(B 218),Z35⟩⟩,⟨⟨(B 219),(B 220),(B 221),Z35⟩,⟨(B 222),(B 223),(B 224),Z35⟩,⟨(B 226),(B 227),(B 228),Z35⟩,⟨(B 229),(B 230),(B 231),Z35⟩⟩,⟨⟨(B 232),(B 234),(B 235),Z35⟩,⟨(B 236),(B 237),(B 238),Z35⟩,⟨(B 239),(B 240),(B 241),Z35⟩,⟨(B 242),(B 243),(B 244),Z35⟩⟩,⟨⟨(B 245),(B 246),(B 247),Z35⟩,⟨(B 248),(B 249),(B 250),Z35⟩,⟨(B 251),(B 252),(B 254),Z35⟩,(B 256)⟩⟩,⟨⟨⟨(B 257),(B 259),(B 260),Z35⟩,⟨(B 261),(B 262),(B 263),Z35⟩,⟨(B 264),(B 265),(B 266),Z35⟩,⟨(B 267),(B 268),(B 269),Z35⟩⟩,⟨⟨(B 270),(B 271),(B 272),Z35⟩,⟨(B 273),(B 274),(B 275),Z35⟩,⟨(B 276),(B 277),(B 278),Z35⟩,⟨(B 279),(B 281),(B 283),Z35⟩⟩,⟨⟨(B 284),(B 285),(B 286),Z35⟩,⟨(B 287),(B 288),(B 289),Z35⟩,⟨(B 291),(B 293),(B 294),Z35⟩,⟨(B 295),(B 296),(B 297),Z35⟩⟩,⟨⟨(B 298),(B 299),(B 300),Z35⟩,⟨(B 301),(B 302),(B 303),Z35⟩,⟨(B 304),(B 305),(B 306),Z35⟩,(B 307)⟩⟩,⟨⟨⟨(B 308),(B 309),(B 310),Z35⟩,⟨(B 311),(B 312),(B 314),Z35⟩,⟨(B 316),(B 318),(B 319),Z35⟩,⟨(B 320),(B 321),(B 322),Z35⟩⟩,⟨⟨(B 323),(B 324),(B 325),Z35⟩,⟨(B 326),(B 327),(B 328),Z35⟩,⟨(B 329),(B 330),(B 332),Z35⟩,⟨(B 333),(B 334),(B 336),Z35⟩⟩,⟨⟨(B 337),(B 338),(B 340),Z35⟩,⟨(B 341),(B 342),(B 343),Z35⟩,⟨(B 344),(B 345),(B 346),Z35⟩,⟨(B 349),(B 350),(B 351),Z35⟩⟩,⟨⟨(B 352),(B 353),(B 354),Z35⟩,⟨(B 355),(B 356),(B 357),Z35⟩,⟨(B 358),(B 359),(B 360),Z35⟩,(B 361)⟩⟩,⟨⟨⟨(B 363),(B 364),(B 365),Z35⟩,⟨(B 367),(B 368),(B 369),Z35⟩,⟨(B 373),(B 374),(B 376),Z35⟩,⟨(B 378),(B 379),Z35,Z35⟩⟩,⟨⟨(B 381),(B 382),(B 383),Z35⟩,⟨(B 384),(B 385),(B 386),Z35⟩,⟨(B 387),(B 388),(B 389),Z35⟩,⟨(B 390),(B 391),Z35,Z35⟩⟩,⟨⟨(B 392),(B 394),(B 395),Z35⟩,⟨(B 396),(B 397),(B 398),Z35⟩,⟨(B 399),(B 400),(B 401),Z35⟩,⟨(B 402),(B 403),Z35,Z35⟩⟩,⟨⟨(B 404),(B 405),(B 406),Z35⟩,⟨(B 407),(B 408),(B 409),Z35⟩,⟨(B 410),(B 411),(B 412),Z35⟩,(B 415)⟩⟩⟩,⟨⟨⟨⟨(B 416),(B 417),(B 419),Z35⟩,⟨(B 420),(B 421),(B 422),Z35⟩,⟨(B 423),(B 424),(B 425),Z35⟩,⟨(B 427),(B 428),(B 429),Z35⟩⟩,⟨⟨(B 430),(B 433),(B 434),Z35⟩,⟨(B 435),(B 436),(B 437),Z35⟩,⟨(B 438),(B 439),(B 440),Z35⟩,⟨(B 441),(B 442),(B 443),Z35⟩⟩,⟨⟨(B 444),(B 446),(B 447),Z35⟩,⟨(B 449),(B 450),(B 451),Z35⟩,⟨(B 452),(B 453),(B 454),Z35⟩,⟨(B 455),(B 456),(B 457),Z35⟩⟩,⟨⟨(B 458),(B 460),(B 461),Z35⟩,⟨(B 462),(B 463),(B 464),Z35⟩,⟨(B 465),(B 466),(B 467),Z35⟩,(B 470)⟩⟩,⟨⟨⟨(B 474),(B 475),(B 476),Z35⟩,⟨(B 477),(B 478),(B 479),Z35⟩,⟨(B 480),(B 481),(B 482),Z35⟩,⟨(B 483),(B 485),(B 487),Z35⟩⟩,⟨⟨(B 489),(B 490),(B 491),Z35⟩,⟨(B 494),(B 496),(B 498),Z35⟩,⟨(B 499),(B 500),(B 501),Z35⟩,⟨(B 502),(B 503),(B 504),Z35⟩⟩,⟨⟨(B 505),(B 506),(B 507),Z35⟩,⟨(B 508),(B 509),(B 510),Z35⟩,⟨(B 511),(B 512),(B 513),Z35⟩,⟨(B 515),(B 516),(B 518),Z35⟩⟩,⟨⟨(B 519),(B 520),(B 521),Z35⟩,⟨(B 522),(B 523),(B 524),Z35⟩,⟨(B 525),(B 526),(B 527),Z35⟩,(B 528)⟩⟩,⟨⟨⟨(B 530),(B 531),(B 532),Z35⟩,⟨(B 533),(B 534),(B 535),Z35⟩,⟨(B 536),(B 538),(B 539),Z35⟩,⟨(B 540),(B 541),(B 542),Z35⟩⟩,⟨⟨(B 543),(B 544),(B 546),Z35⟩,⟨(B 547),(B 548),(B 549),Z35⟩,⟨(B 550),(B 551),(B 552),Z35⟩,⟨(B 554),(B 556),(B 557),Z35⟩⟩,⟨⟨(B 558),(B 560),(B 561),Z35⟩,⟨(B 562),(B 563),(B 564),Z35⟩,⟨(B 565),(B 566),(B 567),Z35⟩,⟨(B 568),(B 569),(B 570),Z35⟩⟩,⟨⟨(B 571),(B 572),(B 573),Z35⟩,⟨(B 574),(B 575),(B 577),Z35⟩,⟨(B 578),(B 579),(B 580),Z35⟩,(B 581)⟩⟩,⟨⟨⟨(B 582),(B 583),(B 584),Z35⟩,⟨(B 585),(B 586),(B 587),Z35⟩,⟨(B 588),(B 589),(B 590),Z35⟩,⟨(B 591),(B 592),Z35,Z35⟩⟩,⟨⟨(B 593),(B 596),(B 597),Z35⟩,⟨(B 598),(B 599),(B 600),Z35⟩,⟨(B 601),(B 602),(B 603),Z35⟩,⟨(B 604),(B 605),Z35,Z35⟩⟩,⟨⟨(B 606),(B 608),(B 609),Z35⟩,⟨(B 610),(B 611),(B 612),Z35⟩,⟨(B 613),(B 614),(B 615),Z35⟩,⟨(B 616),(B 617),Z35,Z35⟩⟩,⟨⟨(B 618),(B 619),(B 620),Z35⟩,⟨(B 622),(B 623),(B 624),Z35⟩,⟨(B 625),(B 626),(B 627),Z35⟩,(B 628)⟩⟩⟩,⟨⟨⟨⟨(B 630),(B 631),(B 632),Z35⟩,⟨(B 633),(B 634),(B 635),Z35⟩,⟨(B 636),(B 638),(B 639),Z35⟩,⟨(B 640),(B 641),(B 643),Z35⟩⟩,⟨⟨(B 645),(B 646),(B 648),Z35⟩,⟨(B 650),(B 651),(B 652),Z35⟩,⟨(B 653),(B 654),(B 655),Z35⟩,⟨(B 656),(B 657),(B 658),Z35⟩⟩,⟨⟨(B 660),(B 661),(B 662),Z35⟩,⟨(B 663),(B 664),(B 665),Z35⟩,⟨(B 667),(B 668),(B 669),Z35⟩,⟨(B 672),(B 673),(B 674),Z35⟩⟩,⟨⟨(B 675),(B 676),(B 677),Z35⟩,⟨(B 678),(B 679),(B 680),Z35⟩,⟨(B 681),(B 682),(B 683),Z35⟩,(B 684)⟩⟩,⟨⟨⟨(B 685),(B 686),(B 687),Z35⟩,⟨(B 688),(B 689),(B 690),Z35⟩,⟨(B 691),(B 692),(B 693),Z35⟩,⟨(B 694),(B 696),(B 697),Z35⟩⟩,⟨⟨(B 698),(B 699),(B 700),Z35⟩,⟨(B 701),(B 702),(B 703),Z35⟩,⟨(B 704),(B 705),(B 707),Z35⟩,⟨(B 708),(B 709),(B 710),Z35⟩⟩,⟨⟨(B 711),(B 712),(B 713),Z35⟩,⟨(B 714),(B 715),(B 716),Z35⟩,⟨(B 717),(B 718),(B 719),Z35⟩,⟨(B 720),(B 721),(B 722),Z35⟩⟩,⟨⟨(B 723),(B 724),(B 725),Z35⟩,⟨(B 726),(B 727),(B 730),Z35⟩,⟨(B 731),(B 732),(B 734),Z35⟩,(B 735)⟩⟩,⟨⟨⟨(B 736),(B 738),(B 739),Z35⟩,⟨(B 740),(B 741),(B 742),Z35⟩,⟨(B 744),(B 745),(B 746),Z35⟩,⟨(B 747),(B 748),(B 749),Z35⟩⟩,⟨⟨(B 750),(B 751),(B 752),Z35⟩,⟨(B 754),(B 755),(B 756),Z35⟩,⟨(B 757),(B 758),(B 759),Z35⟩,⟨(B 760),(B 761),(B 762),Z35⟩⟩,⟨⟨(B 764),(B 765),(B 766),Z35⟩,⟨(B 767),(B 768),(B 769),Z35⟩,⟨(B 770),(B 771),(B 773),Z35⟩,⟨(B 774),(B 775),(B 776),Z35⟩⟩,⟨⟨(B 777),(B 778),(B 779),Z35⟩,⟨(B 781),(B 782),(B 783),Z35⟩,⟨(B 784),(B 785),(B 786),Z35⟩,(B 787)⟩⟩,⟨⟨⟨(B 788),(B 789),(B 790),Z35⟩,⟨(B 791),(B 792),(B 794),Z35⟩,⟨(B 796),(B 797),(B 798),Z35⟩,⟨(B 799),(B 800),Z35,Z35⟩⟩,⟨⟨(B 801),(B 802),(B 803),Z35⟩,⟨(B 804),(B 805),(B 806),Z35⟩,⟨(B 807),(B 808),(B 809),Z35⟩,⟨(B 810),(B 811),Z35,Z35⟩⟩,⟨⟨(B 812),(B 813),(B 814),Z35⟩,⟨(B 815),(B 816),(B 817),Z35⟩,⟨(B 818),(B 819),(B 821),Z35⟩,⟨(B 822),(R Z2217 u123 123),Z35,Z35⟩⟩,⟨⟨Z189,(R u21 (R u1 Z836 1) 21),(R Z1656 u128 128),Z35⟩,⟨(R u65 Z450 65),Z4146,(R u120 Z2051 120),Z35⟩,⟨Z181,Z804,Z4125,Z35⟩,Z406⟩⟩⟩⟩,Z35,⟨⟨⟨⟨⟨(R Z352 u69 69),Z3985,Z3997,Z35⟩,⟨Z1536,Z1365,(R u60 Z1398 60),Z35⟩,⟨(R u101 Z1933 101),Z176,(R Z614 u92 92),Z35⟩,⟨Z4133,(R (R u120 (R (R Z2910 u116 116) u119 119) 120) u128 128),Z3424,Z35⟩⟩,⟨⟨(R u127 (R u121 Z3144 121) 127),Z1537,(R Z2376 u106 106),Z35⟩,⟨(R u121 Z2979 121),Z3865,Z3923,Z35⟩,⟨(R u101 Z1986 101),(R u101 Z1896 101),(R u52 Z2553 52),Z35⟩,⟨(R u60 Z1413 60),Z3953,Z4139,Z35⟩⟩,⟨⟨Z141,(R u52 Z2663 52),Z671,Z35⟩,⟨Z1235,(R u85 Z1112 85),(R u65 Z116 65),Z35⟩,⟨Z3614,Z797,Z1853,Z35⟩,⟨(R u127 Z2428 127),(R u127 Z1588 127),Z1556,Z35⟩⟩,⟨⟨(R Z590 u44 44),Z4104,Z796,Z35⟩,⟨(R u57 Z2924 57),Z4044,(R u57 Z2956 57),Z35⟩,⟨Z478,(R u60 Z1407 60),Z1402,Z35⟩,Z2201⟩⟩,⟨⟨⟨(R u120 (R (R Z2908 u116 116) u119 119) 120),Z3181,Z1187,Z35⟩,⟨Z3574,Z810,(R Z2461 u44 44),Z35⟩,⟨(R u85 Z1064 85),(R Z2458 u44 44),(R (R u121 Z2945 121) u123 123),Z35⟩,⟨(R (R (R (R u115 Z2645 115) u116 116) u119 119) u123 123),(R u120 Z2056 120),Z4057,Z35⟩⟩,⟨⟨Z2375,Z4035,Z3879,Z35⟩,⟨Z602,Z4006,Z3897,Z35⟩,⟨Z547,Z4136,Z1524,Z35⟩,⟨Z1628,Z1016,Z4092,Z35⟩⟩,⟨⟨(R u65 Z64 65),Z3931,(R u101 Z1934 101),Z35⟩,⟨(R Z2482 u128 128),(R u60 Z1404 60),(R u60 Z3276 60),Z35⟩,⟨(R u85 Z1166 85),(R u85 Z1068 85),(R u115 Z969 115),Z35⟩,⟨(R u121 Z1271 121),(R Z4054 u106 106),Z775,Z35⟩⟩,⟨⟨Z596,(R u115 Z1808 115),Z3969,Z35⟩,⟨Z4042,Z4041,Z4074,Z35⟩,⟨(R Z668 u69 69),(R u52 Z1002 52),Z1341,Z35⟩,(R Z2222 u123 123)⟩⟩,⟨⟨⟨(R u60 (R u57 Z3003 57) 60),(R u127 Z2427 127),Z683,Z35⟩,⟨(R Z3205 u128 128),Z399,(R Z2138 u44 44),Z35⟩,⟨(R u120 Z1223 120),Z3964,Z920,Z35⟩,⟨Z3930,(R u127 Z2424 127),(R Z2221 u123 123),Z35⟩⟩,⟨⟨Z1845,Z3927,(R (R Z1654 u92 92) u128 128),Z35⟩,⟨(R u115 Z971 115),(R u115 Z980 115),Z1546,Z35⟩,⟨(R u65 Z443 65),(R u121 Z2106 121),(R u127 Z1586 127),Z35⟩,⟨Z2029,Z1634,Z1849,Z35⟩⟩,⟨⟨Z3932,Z332,Z488,Z35⟩,⟨Z3569,Z989,Z3866,Z35⟩,⟨(R u85 Z1106 85),Z3916,(R (R Z1391 u92 92) u123 123),Z35⟩,⟨Z1584,(R u120 Z2057 120),(R Z2589 u116 116),Z35⟩⟩,⟨⟨Z3105,Z159,Z595,Z35⟩,⟨Z2345,(R u120 Z1226 120),(R u101 Z1936 101),Z35⟩,⟨(R Z2484 u128 128),Z3967,(R u121 Z2944 121),Z35⟩,(R u127 Z1592 127)⟩⟩,⟨⟨⟨Z1750,Z1400,(R u65 Z449 65),Z35⟩,⟨Z3944,Z787,(R Z933 u81 81),Z35⟩,⟨(R u65 Z69 65),(R Z1868 u116 116),Z2753,Z35⟩,⟨Z543,Z650,Z35,Z35⟩⟩,⟨⟨(R u21 Z1078 21),Z4045,(R (R Z2275 u106 106) u124 124),Z35⟩,⟨(R u60 Z1401 60),Z1796,Z1529,Z35⟩,⟨Z923,Z459,Z1631,Z35⟩,⟨(R Z1869 u116 116),Z4025,Z35,Z35⟩⟩,⟨⟨(R u127 Z2416 127),(R u120 Z2790 120),Z287,Z35⟩,⟨(R u85 Z1487 85),Z3715,Z718,Z35⟩,⟨Z480,(R Z2485 u128 128),(R Z2194 u44 44),Z35⟩,⟨Z3432,(R (R Z1389 u92 92) u123 123),Z35,Z35⟩⟩,⟨⟨Z795,Z183,Z1544,Z35⟩,⟨Z4022,Z723,(R Z983 u81 81),Z35⟩,⟨(R u85 Z1475 85),Z404,Z771,Z35⟩,Z924⟩⟩⟩,⟨⟨⟨⟨Z3941,(R (R Z1037 u92 92) u116 116),Z4038,Z35⟩,⟨(R u57 Z2953 57),Z497,Z1732,Z35⟩,⟨(R u60 (R u52 Z2661 52) 60),(R (R Z1039 u92 92) u116 116),Z3924,Z35⟩,⟨(R u57 Z2925 57),Z3979,Z3949,Z35⟩⟩,⟨⟨Z1809,Z921,Z927,Z35⟩,⟨Z606,Z3951,Z1765,Z35⟩,⟨(R u57 Z2067 57),Z548,Z3935,Z35⟩,⟨(R u127 Z1583 127),(R u101 Z2304 101),(R Z615 u92 92),Z35⟩⟩,⟨⟨Z929,Z751,Z2048,Z35⟩,⟨Z2466,(R u115 Z972 115),Z901,Z35⟩,⟨Z970,(R u60 (R u52 Z2662 52) 60),Z3280,Z35⟩,⟨Z4067,(R u121 Z3150 121),Z4019,Z35⟩⟩,⟨⟨(R u37 (R u1 Z1666 1) 37),Z4063,(R u60 Z1409 60),Z35⟩,⟨(R u60 (R u57 Z2948 57) 60),Z1516,Z3712,Z35⟩,⟨Z512,Z3919,Z925,Z35⟩,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨⟨Z1219,(R Z2112 u106 106),(R (R (R u65 Z34 65) u69 69) u81 81),Z35⟩,⟨(R u127 (R u121 Z3132 121) 127),Z499,(R u85 Z1062 85),Z35⟩,⟨Z546,Z3909,(R u120 Z1227 120),Z35⟩,⟨Z172,(R Z612 u92 92),(R u60 (R u52 Z3070 52) 60),Z35⟩⟩,⟨⟨Z3910,(R u65 Z21 65),Z1726,Z35⟩,⟨(R u85 Z1103 85),(R (R Z2270 u106 106) u124 124),Z808,Z35⟩,⟨(R Z1337 u92 92),Z531,Z2325,Z35⟩,⟨Z3764,Z284,Z821,Z35⟩⟩,⟨⟨(R u85 Z1157 85),(R u101 Z1941 101),(R u60 Z1412 60),Z35⟩,⟨Z3615,(R u120 Z2049 120),(R u65 Z70 65),Z35⟩,⟨(R Z669 u69 69),Z2348,Z928,Z35⟩,⟨Z545,(R u101 Z2322 101),Z4018,Z35⟩⟩,⟨⟨Z822,Z3918,Z403,Z35⟩,⟨Z4017,Z1606,(R u101 Z1939 101),Z35⟩,⟨Z475,Z1559,Z4085,Z35⟩,(R Z297 u69 69)⟩⟩,⟨⟨⟨(R u85 Z1107 85),Z1630,Z2256,Z35⟩,⟨(R u57 Z3015 57),(R (R u120 (R (R Z2907 u116 116) u119 119) 120) u128 128),Z3898,Z35⟩,⟨(R u121 Z2940 121),(R u121 Z1280 121),(R Z4103 u106 106),Z35⟩,⟨Z1515,Z4066,(R u127 Z1597 127),Z35⟩⟩,⟨⟨(R (R Z2273 u106 106) u124 124),Z3412,Z4128,Z35⟩,⟨(R Z1180 u119 119),(R u120 Z1224 120),(R u115 Z1799 115),Z35⟩,⟨(R u60 Z1403 60),(R u57 Z2952 57),Z4036,Z35⟩,⟨Z2341,Z491,Z3598,Z35⟩⟩,⟨⟨(R u120 Z2791 120),Z651,(R u120 Z1221 120),Z35⟩,⟨(R u127 Z2425 127),(R u121 Z2931 121),Z1379,Z35⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z4122 u106 106),(R u85 Z1066 85),Z35⟩,⟨Z3604,(R Z930 u81 81),(R u101 (R u85 Z2745 85) 101),Z35⟩⟩,⟨⟨Z1311,Z4105,Z1545,Z35⟩,⟨Z1600,(R u65 Z25 65),Z3971,Z35⟩,⟨Z656,Z1627,Z4071,Z35⟩,Z2369⟩⟩,⟨⟨⟨Z3925,(R u85 Z1167 85),(R u65 Z63 65),Z35⟩,⟨(R u120 Z2792 120),Z3973,Z827,Z35⟩,⟨Z3952,Z2342,(R u60 (R u57 Z2950 57) 60),Z35⟩,⟨Z556,(R u85 Z1060 85),Z35,Z35⟩⟩,⟨⟨(R Z3995 u106 106),Z2214,(R u60 Z1414 60),Z35⟩,⟨(R u120 Z2794 120),Z1312,Z3987,Z35⟩,⟨(R u65 Z117 65),Z3158,(R u121 Z2977 121),Z35⟩,⟨(R Z591 u44 44),(R u101 Z1940 101),Z35,Z35⟩⟩,⟨⟨Z2592,(R u120 Z2045 120),Z1527,Z35⟩,⟨(R u121 Z2943 121),(R u85 Z1104 85),Z3963,Z35⟩,⟨(R u60 Z3283 60),Z4013,(R u127 (R u121 Z3143 121) 127),Z35⟩,⟨Z3972,Z1213,Z35,Z35⟩⟩,⟨⟨Z3947,Z3578,Z967,Z35⟩,⟨(R Z2588 u116 116),Z1618,Z541,Z35⟩,⟨(R u101 (R u65 Z1703 65) 101),Z1646,Z4050,Z35⟩,(R u1 Z103 1)⟩⟩⟩,⟨⟨⟨⟨Z2329,Z3928,Z1818,Z35⟩,⟨(R u85 Z1073 85),(R Z3907 u106 106),(R Z1336 u92 92),Z35⟩,⟨Z3999,(R Z2377 u106 106),Z554,Z35⟩,⟨Z544,Z2430,(R u85 Z1493 85),Z35⟩⟩,⟨⟨Z182,(R (R u127 (R (R Z3262 u119 119) u123 123) 127) u128 128),Z1220,Z35⟩,⟨(R u85 Z1109 85),Z455,(R u121 Z2102 121),Z35⟩,⟨Z3908,(R u65 Z130 65),Z1596,Z35⟩,⟨(R Z4119 u106 106),Z3902,(R Z4115 u106 106),Z35⟩⟩,⟨⟨Z1339,Z3965,Z1199,Z35⟩,⟨Z813,Z502,Z4056,Z35⟩,⟨Z811,(R Z2141 u44 44),(R Z2191 u44 44),Z35⟩,⟨(R u101 Z1892 101),(R Z3207 u128 128),(R u57 Z2919 57),Z35⟩⟩,⟨⟨(R u65 Z441 65),Z817,Z565,Z35⟩,⟨Z2064,Z3922,(R u60 Z1410 60),Z35⟩,⟨Z3961,(R u127 Z1589 127),Z4069,Z35⟩,Z331⟩⟩,⟨⟨⟨(R u115 Z1811 115),(R (R Z1657 u92 92) u128 128),Z814,Z35⟩,⟨Z2463,Z1580,Z613,Z35⟩,⟨Z3920,Z1712,(R (R u60 (R Z3075 u44 44) 60) u188 188),Z35⟩,⟨(R u85 Z1156 85),Z4077,Z3906,Z35⟩⟩,⟨⟨Z1550,Z1800,(R u65 Z128 65),Z35⟩,⟨(R u21 Z1456 21),Z3926,(R u57 Z2922 57),Z35⟩,⟨(R u85 Z1490 85),Z4060,(R u65 Z71 65),Z35⟩,⟨Z161,Z1640,(R u121 Z2933 121),Z35⟩⟩,⟨⟨Z1538,(R u60 (R u57 Z3002 57) 60),Z175,Z35⟩,⟨Z4079,(R Z2456 u44 44),Z1542,Z35⟩,⟨(R (R u127 (R (R Z3259 u119 119) u123 123) 127) u128 128),Z190,(R u57 Z2954 57),Z35⟩,⟨(R Z1870 u116 116),Z645,(R u101 Z1901 101),Z35⟩⟩,⟨⟨(R u121 Z2942 121),(R u127 Z1595 127),(R Z666 u69 69),Z35⟩,⟨Z793,(R Z2457 u44 44),Z816,Z35⟩,⟨(R u57 Z2921 57),(R Z2220 u123 123),(R u121 (R u115 Z2516 115) 121),Z35⟩,(R u65 Z129 65)⟩⟩,⟨⟨⟨Z4070,(R u127 Z2420 127),(R u37 (R u1 Z1672 1) 37),Z35⟩,⟨Z722,Z3718,Z785,Z35⟩,⟨(R Z1338 u92 92),(R (R (R (R u115 Z2641 115) u116 116) u119 119) u123 123),(R u101 Z1985 101),Z35⟩,⟨(R (R u127 (R Z3260 u123 123) 127) u128 128),(R Z2219 u123 123),Z3966,Z35⟩⟩,⟨⟨Z3758,Z3943,Z4094,Z35⟩,⟨(R u120 Z2054 120),(R (R u1 Z18 1) u5 5),Z557,Z35⟩,⟨Z815,Z184,(R u101 Z1895 101),Z35⟩,⟨Z3707,Z936,(R u121 Z1265 121),Z35⟩⟩,⟨⟨(R Z4114 u106 106),Z558,Z782,Z35⟩,⟨Z2413,(R Z932 u81 81),Z1313,Z35⟩,⟨Z2382,Z2462,(R u65 Z447 65),Z35⟩,⟨Z2389,(R Z616 u92 92),Z522,Z35⟩⟩,⟨⟨Z542,(R u127 Z2411 127),Z550,Z35⟩,⟨Z1288,(R u21 (R Z1059 u5 5) 21),Z3993,Z35⟩,⟨(R u101 (R u85 Z2736 85) 101),(R u60 (R u57 Z2947 57) 60),(R u37 Z1969 37),Z35⟩,Z174⟩⟩,⟨⟨⟨Z2415,Z1757,Z2472,Z35⟩,⟨(R Z2140 u44 44),(R u1 Z408 1),Z555,Z35⟩,⟨(R u121 Z1268 121),Z3613,Z187,Z35⟩,⟨(R u127 Z2418 127),(R u127 Z2414 127),Z35,Z35⟩⟩,⟨⟨Z618,Z790,Z1541,Z35⟩,⟨Z3759,Z724,Z1813,Z35⟩,⟨(R u121 Z3138 121),Z2371,Z2476,Z35⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4109,Z35,Z35⟩⟩,⟨⟨(R u65 Z437 65),Z922,Z2541,Z35⟩,⟨Z789,(R u52 Z2554 52),(R u121 Z1277 121),Z35⟩,⟨(R u101 (R Z1904 u69 69) 101),(R u85 Z1108 85),Z4028,Z35⟩,⟨Z3981,(R u121 Z2941 121),Z35,Z35⟩⟩,⟨⟨(R Z934 u81 81),Z3878,(R u85 Z1482 85),Z35⟩,⟨(R u37 (R u1 Z1677 1) 37),Z343,(R Z4023 u106 106),Z35⟩,⟨Z4083,Z1310,(R u65 Z126 65),Z35⟩,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u85 Z1105 85),(R Z511 u106 106),Z1635,Z35⟩,⟨(R u57 Z1239 57),(R u37 (R u1 Z1678 1) 37),Z1182,Z35⟩,⟨(R Z1865 u116 116),Z2359,Z3162,Z35⟩,⟨(R u85 Z1169 85),Z4024,Z3184,Z35⟩⟩,⟨⟨Z3521,(R u21 Z1081 21),Z178,Z35⟩,⟨Z87,(R u101 Z2311 101),Z2170,Z35⟩,⟨Z4055,Z4020,Z1591,Z35⟩,⟨(R u115 Z982 115),(R u65 Z434 65),Z4052,Z35⟩⟩,⟨⟨(R u121 Z2109 121),Z784,Z2946,Z35⟩,⟨(R u101 Z2320 101),Z177,(R u121 Z2934 121),Z35⟩,⟨Z1539,Z4048,(R Z296 u69 69),Z35⟩,⟨(R u121 Z2981 121),Z4032,Z401,Z35⟩⟩,⟨⟨Z4040,(R (R Z1390 u92 92) u123 123),Z4087,Z35⟩,⟨(R Z2193 u44 44),(R u1 Z44 1),Z2435,Z35⟩,⟨(R u52 Z1007 52),(R u52 Z1830 52),(R u101 Z1995 101),Z35⟩,(R Z1867 u116 116)⟩⟩,⟨⟨⟨Z1632,Z4143,Z2254,Z35⟩,⟨Z786,Z1331,Z4065,Z35⟩,⟨(R Z4116 u106 106),Z2267,Z533,Z35⟩,⟨Z4034,Z3876,(R u120 Z1218 120),Z35⟩⟩,⟨⟨(R Z4068 u106 106),Z3900,(R (R (R (R u115 Z2642 115) u116 116) u119 119) u123 123),Z35⟩,⟨(R (R u120 (R (R Z2906 u116 116) u119 119) 120) u128 128),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u37 Z1882 37),Z35⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z1653 u92 92),(R Z2591 u116 116),Z35⟩,⟨Z720,Z1585,(R u57 Z2928 57),Z35⟩⟩,⟨⟨Z4026,Z777,Z3983,Z35⟩,⟨(R u85 Z1481 85),Z792,(R (R Z1392 u92 92) u123 123),Z35⟩,⟨Z4112,Z592,Z1754,Z35⟩,⟨(R u120 Z1217 120),Z486,Z4001,Z35⟩⟩,⟨⟨Z2011,Z4131,Z1500,Z35⟩,⟨Z1397,Z604,Z3563,Z35⟩,⟨Z820,Z1553,(R Z617 u92 92),Z35⟩,(R Z670 u69 69)⟩⟩,⟨⟨⟨(R u37 Z1910 37),Z883,Z1512,Z35⟩,⟨(R (R Z1040 u92 92) u116 116),Z1229,(R Z2486 u128 128),Z35⟩,⟨Z3946,(R Z2380 u106 106),Z472,Z35⟩,⟨Z4106,Z781,Z1547,Z35⟩⟩,⟨⟨Z4159,Z4051,(R (R Z1658 u92 92) u128 128),Z35⟩,⟨(R u120 Z2795 120),(R u127 Z1599 127),Z4029,Z35⟩,⟨Z158,(R u115 Z1797 115),(R u121 Z3137 121),Z35⟩,⟨Z334,Z809,Z2370,Z35⟩⟩,⟨⟨Z3959,(R u120 Z1215 120),(R Z3929 u106 106),Z35⟩,⟨(R (R Z1655 u92 92) u128 128),Z1513,(R u21 (R u1 Z842 1) 21),Z35⟩,⟨Z185,Z1540,Z1364,Z35⟩,⟨Z405,(R Z2460 u44 44),(R Z3206 u128 128),Z35⟩⟩,⟨⟨(R u115 Z981 115),Z3938,Z609,Z35⟩,⟨Z1216,(R u60 Z3277 60),(R u120 Z2793 120),Z35⟩,⟨Z1533,(R u21 Z1080 21),Z3945,Z35⟩,Z471⟩⟩,⟨⟨⟨Z4053,(R (R Z1041 u92 92) u116 116),Z1519,Z35⟩,⟨Z783,(R u120 Z2043 120),Z539,Z35⟩,⟨Z3582,Z518,(R Z4039 u106 106),Z35⟩,⟨(R u115 Z1801 115),(R u60 (R u52 Z2667 52) 60),Z35,Z35⟩⟩,⟨⟨(R u121 Z2932 121),Z1496,Z35,Z35⟩,⟨(R u101 Z1932 101),(R u127 (R (R Z3263 u119 119) u123 123) 127),Z819,Z35⟩,⟨(R u127 Z1598 127),(R u121 Z1274 121),(R u121 Z2939 121),Z35⟩,⟨(R u65 Z440 65),Z3724,Z35,Z35⟩⟩,⟨⟨Z4142,(R (R u127 (R (R Z3258 u119 119) u123 123) 127) u128 128),Z4124,Z35⟩,⟨(R u85 Z1111 85),(R u21 (R u1 Z849 1) 21),(R u120 Z1228 120),Z35⟩,⟨(R u101 (R u85 Z2746 85) 101),(R u65 Z19 65),(R u65 Z127 65),Z35⟩,⟨(R u101 Z2317 101),Z2365,Z35,Z35⟩⟩,⟨⟨Z4099,(R Z4081 u106 106),(R u101 Z1937 101),Z35⟩,⟨(R u65 Z65 65),Z2059,Z1561,Z35⟩,⟨(R u65 Z118 65),Z2258,(R (R (R u115 Z2644 115) u116 116) u123 123),Z35⟩,(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩⟩⟩⟩,Z35⟩
    exact refute (finish_target 6 217 (init4 good) pPos okPos)
  · have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
    have u56 := (R u120 Z2859 120)
    have good : Claims4 f sNeg := ⟨⟨⟨⟨⟨⟨(B 0),(B 1),(B 2),(B 3)⟩,⟨(B 4),(B 5),(B 6),(B 7)⟩,⟨(B 8),(B 9),(B 10),(B 11)⟩,⟨(B 12),(B 13),(B 14),Z88⟩⟩,⟨⟨(B 15),(B 16),(B 17),(B 18)⟩,⟨(B 19),(B 20),(B 21),(B 22)⟩,⟨(B 23),(B 25),(B 26),(B 27)⟩,⟨(B 28),(B 29),(B 30),Z88⟩⟩,⟨⟨(B 31),(B 32),(B 33),(B 34)⟩,⟨(B 36),(B 37),(B 38),(B 39)⟩,⟨(B 40),(B 41),(B 42),(B 43)⟩,⟨(B 44),(B 45),(B 46),Z88⟩⟩,⟨⟨(B 47),(B 48),(B 49),Z88⟩,⟨(B 50),(B 51),(B 52),Z88⟩,⟨(B 53),(B 54),(B 55),Z88⟩,⟨(B 56),(B 57),(B 58),Z88⟩⟩⟩,⟨⟨⟨(B 59),(B 60),(B 61),(B 62)⟩,⟨(B 63),(B 64),(B 65),(B 67)⟩,⟨(B 68),(B 69),(B 70),(B 71)⟩,⟨(B 72),(B 73),(B 75),Z88⟩⟩,⟨⟨(B 76),(B 77),(B 78),(B 79)⟩,⟨(B 80),(B 81),(B 82),(B 84)⟩,⟨(B 85),(B 86),(B 87),(B 88)⟩,⟨(B 89),(B 90),(B 91),Z88⟩⟩,⟨⟨(B 92),(B 93),(B 94),(B 96)⟩,⟨(B 97),(B 98),(B 99),(B 100)⟩,⟨(B 101),(B 102),(B 103),(B 104)⟩,⟨(B 105),(B 107),(B 108),Z88⟩⟩,⟨⟨(B 109),(B 110),(B 111),Z88⟩,⟨(B 112),(B 113),(B 114),Z88⟩,⟨(B 115),(B 116),(B 117),Z88⟩,⟨(B 119),(B 120),(B 121),Z88⟩⟩⟩,⟨⟨⟨(B 122),(B 123),(B 124),(B 125)⟩,⟨(B 127),(B 128),(B 129),(B 130)⟩,⟨(B 131),(B 132),(B 133),(B 134)⟩,⟨(B 135),(B 136),(B 137),Z88⟩⟩,⟨⟨(B 138),(B 139),(B 140),(B 142)⟩,⟨(B 143),(B 144),(B 145),(B 146)⟩,⟨(B 147),(B 148),(B 149),(B 150)⟩,⟨(B 152),(B 153),(B 154),Z88⟩⟩,⟨⟨(B 155),(B 156),(B 157),(B 158)⟩,⟨(B 159),(B 160),(B 161),(B 162)⟩,⟨(B 164),(B 165),(B 166),(B 167)⟩,⟨(B 168),(B 169),(B 170),Z88⟩⟩,⟨⟨(B 171),(B 172),(B 173),Z88⟩,⟨(B 174),(B 175),(B 176),Z88⟩,⟨(B 177),(B 178),(B 179),Z88⟩,⟨(B 180),(B 181),(B 182),Z88⟩⟩⟩,⟨⟨⟨(B 183),(B 184),(B 186),(B 187)⟩,⟨(B 188),(B 189),(B 190),(B 191)⟩,⟨(B 192),(B 193),(B 194),(B 195)⟩,⟨(B 196),(B 197),Z88,Z88⟩⟩,⟨⟨(B 198),(B 199),(B 200),(B 201)⟩,⟨(B 202),(B 203),(B 205),(B 206)⟩,⟨(B 207),(B 208),(B 209),(B 210)⟩,⟨(B 211),(B 213),Z88,Z88⟩⟩,⟨⟨(B 214),(B 215),(B 216),(B 218)⟩,⟨(B 220),(B 221),(B 222),(B 223)⟩,⟨(B 224),(B 225),(B 227),(B 228)⟩,⟨(B 229),(B 230),Z88,Z88⟩⟩,⟨⟨(B 231),(B 232),(B 233),(B 234)⟩,⟨(B 235),(B 236),(B 237),(B 238)⟩,⟨(B 239),(B 240),(B 241),(B 242)⟩,⟨(B 243),(B 244),Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨(B 246),(B 247),(B 248),(B 249)⟩,⟨(B 250),(B 251),(B 252),(B 253)⟩,⟨(B 254),(B 255),(B 256),(B 257)⟩,⟨(B 258),(B 259),(B 260),Z88⟩⟩,⟨⟨(B 261),(B 262),(B 263),(B 264)⟩,⟨(B 265),(B 266),(B 267),(B 268)⟩,⟨(B 269),(B 270),(B 271),(B 272)⟩,⟨(B 273),(B 274),(B 275),Z88⟩⟩,⟨⟨(B 276),(B 278),(B 279),(B 280)⟩,⟨(B 281),(B 282),(B 284),(B 285)⟩,⟨(B 286),(B 287),(B 288),(B 289)⟩,⟨(B 290),(B 291),(B 292),Z88⟩⟩,⟨⟨(B 293),(B 294),(B 295),Z88⟩,⟨(B 296),(B 297),(B 299),Z88⟩,⟨(B 300),(B 301),(B 302),Z88⟩,⟨(B 303),(B 304),(B 305),Z88⟩⟩⟩,⟨⟨⟨(B 306),(B 307),(B 308),(B 309)⟩,⟨(B 310),(B 311),(B 312),(B 313)⟩,⟨(B 314),(B 315),(B 316),(B 317)⟩,⟨(B 318),(B 319),(B 320),Z88⟩⟩,⟨⟨(B 321),(B 322),(B 323),(B 324)⟩,⟨(B 325),(B 326),(B 328),(B 329)⟩,⟨(B 330),(B 331),(B 332),(B 333)⟩,⟨(B 334),(B 335),(B 337),Z88⟩⟩,⟨⟨(B 338),(B 339),(B 340),(B 341)⟩,⟨(B 342),(B 343),(B 344),(B 345)⟩,⟨(B 346),(B 347),(B 348),(B 349)⟩,⟨(B 350),(B 351),(B 352),Z88⟩⟩,⟨⟨(B 353),(B 354),(B 355),Z88⟩,⟨(B 356),(B 357),(B 358),Z88⟩,⟨(B 359),(B 360),(B 361),Z88⟩,⟨(B 362),(B 363),(B 364),Z88⟩⟩⟩,⟨⟨⟨(B 365),(B 366),(B 367),(B 369)⟩,⟨(B 370),(B 371),(B 372),(B 373)⟩,⟨(B 374),(B 375),(B 376),(B 377)⟩,⟨(B 378),(B 379),(B 380),Z88⟩⟩,⟨⟨(B 381),(B 383),(B 384),(B 385)⟩,⟨(B 386),(B 387),(B 388),(B 389)⟩,⟨(B 390),(B 391),(B 392),(B 393)⟩,⟨(B 394),(B 395),(B 397),Z88⟩⟩,⟨⟨(B 398),(B 399),(B 400),(B 401)⟩,⟨(B 402),(B 403),(B 404),(B 406)⟩,⟨(B 407),(B 408),(B 409),(B 410)⟩,⟨(B 412),(B 413),(B 414),Z88⟩⟩,⟨⟨(B 415),(B 418),(B 419),Z88⟩,⟨(B 420),(B 421),(B 422),Z88⟩,⟨(B 423),(B 424),(B 425),Z88⟩,⟨(B 426),(B 427),(B 428),Z88⟩⟩⟩,⟨⟨⟨(B 429),(B 430),(B 431),(B 432)⟩,⟨(B 433),(B 434),(B 435),(B 436)⟩,⟨(B 437),(B 438),(B 439),(B 440)⟩,⟨(B 442),(B 443),Z88,Z88⟩⟩,⟨⟨(B 444),(B 445),(B 446),(B 447)⟩,⟨(B 448),(B 449),(B 450),(B 451)⟩,⟨(B 452),(B 453),(B 454),(B 455)⟩,⟨(B 456),(B 457),Z88,Z88⟩⟩,⟨⟨(B 458),(B 459),(B 460),(B 461)⟩,⟨(B 462),(B 463),(B 464),(B 465)⟩,⟨(B 466),(B 467),(B 468),(B 469)⟩,⟨(B 470),(B 471),Z88,Z88⟩⟩,⟨⟨(B 472),(B 473),(B 474),(B 475)⟩,⟨(B 476),(B 477),(B 478),(B 479)⟩,⟨(B 480),(B 481),(B 482),(B 483)⟩,⟨(B 484),(B 485),Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨(B 486),(B 487),(B 488),(B 489)⟩,⟨(B 491),(B 492),(B 493),(B 494)⟩,⟨(B 495),(B 496),(B 497),(B 498)⟩,⟨(B 499),(B 500),(B 501),Z88⟩⟩,⟨⟨(B 502),(B 503),(B 504),(B 505)⟩,⟨(B 506),(B 507),(B 508),(B 509)⟩,⟨(B 510),(B 511),(B 512),(B 513)⟩,⟨(B 514),(B 515),(B 516),Z88⟩⟩,⟨⟨(B 517),(B 518),(B 519),(B 520)⟩,⟨(B 521),(B 522),(B 523),(B 524)⟩,⟨(B 525),(B 526),(B 527),(B 528)⟩,⟨(B 529),(B 530),(B 531),Z88⟩⟩,⟨⟨(B 532),(B 533),(B 534),Z88⟩,⟨(B 535),(B 536),(B 537),Z88⟩,⟨(B 539),(B 540),(B 541),Z88⟩,⟨(B 542),(B 543),(B 545),Z88⟩⟩⟩,⟨⟨⟨(B 546),(B 547),(B 548),(B 549)⟩,⟨(B 550),(B 551),(B 552),(B 553)⟩,⟨(B 554),(B 555),(B 556),(B 557)⟩,⟨(B 558),(B 559),(B 560),Z88⟩⟩,⟨⟨(B 561),(B 562),(B 563),(B 564)⟩,⟨(B 565),(B 566),(B 567),(B 568)⟩,⟨(B 569),(B 570),(B 571),(B 572)⟩,⟨(B 573),(B 574),(B 575),Z88⟩⟩,⟨⟨(B 576),(B 577),(B 578),(B 579)⟩,⟨(B 580),(B 581),(B 582),(B 583)⟩,⟨(B 584),(B 585),(B 587),(B 588)⟩,⟨(B 589),(B 590),(B 591),Z88⟩⟩,⟨⟨(B 592),(B 593),(B 594),Z88⟩,⟨(B 595),(B 596),(B 597),Z88⟩,⟨(B 599),(B 600),(B 601),Z88⟩,⟨(B 602),(B 603),(B 605),Z88⟩⟩⟩,⟨⟨⟨(B 606),(B 607),(B 608),(B 609)⟩,⟨(B 610),(B 611),(B 612),(B 613)⟩,⟨(B 614),(B 616),(B 617),(B 618)⟩,⟨(B 619),(B 620),(B 621),Z88⟩⟩,⟨⟨(B 623),(B 624),(B 626),(B 627)⟩,⟨(B 628),(B 629),(B 631),(B 632)⟩,⟨(B 633),(B 634),(B 635),(B 636)⟩,⟨(B 637),(B 638),(B 639),Z88⟩⟩,⟨⟨(B 640),(B 641),(B 642),(B 643)⟩,⟨(B 644),(B 645),(B 646),(B 647)⟩,⟨(B 648),(B 649),(B 651),(B 652)⟩,⟨(B 653),(B 654),(B 655),Z88⟩⟩,⟨⟨(B 656),(B 657),(B 658),Z88⟩,⟨(B 659),(B 660),(B 661),Z88⟩,⟨(B 662),(B 663),(B 664),Z88⟩,⟨(B 665),(B 666),(B 667),Z88⟩⟩⟩,⟨⟨⟨(B 668),(B 669),(B 670),(B 671)⟩,⟨(B 672),(B 673),(B 674),(B 675)⟩,⟨(B 676),(B 678),(B 679),(B 680)⟩,⟨(B 681),(B 682),Z88,Z88⟩⟩,⟨⟨(B 683),(B 684),(B 685),(B 686)⟩,⟨(B 688),(B 689),(B 691),(B 692)⟩,⟨(B 693),(B 694),(B 695),(B 696)⟩,⟨(B 697),(B 698),Z88,Z88⟩⟩,⟨⟨(B 699),(B 700),(B 702),(B 703)⟩,⟨(B 704),(B 705),(B 706),(B 707)⟩,⟨(B 709),(B 710),(B 711),(B 712)⟩,⟨(B 713),(B 714),Z88,Z88⟩⟩,⟨⟨(B 715),(B 716),(B 717),(B 718)⟩,⟨(B 719),(B 720),(B 721),(B 722)⟩,⟨(B 723),(B 724),(B 725),(B 726)⟩,⟨(B 727),(B 728),Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨(B 729),(B 730),(B 731),(B 732)⟩,⟨(B 733),(B 734),(B 735),(B 737)⟩,⟨(B 738),(B 739),(B 740),(B 741)⟩,⟨(B 742),(B 743),(B 744),Z88⟩⟩,⟨⟨(B 745),(B 746),(B 747),(B 748)⟩,⟨(B 749),(B 750),(B 751),(B 752)⟩,⟨(B 753),(B 754),(B 755),(B 756)⟩,⟨(B 757),(B 758),(B 759),Z88⟩⟩,⟨⟨(B 760),(B 761),(B 762),(B 763)⟩,⟨(B 764),(B 765),(B 766),(B 767)⟩,⟨(B 768),(B 769),(B 770),(B 771)⟩,⟨(B 772),(B 773),(B 774),Z88⟩⟩,⟨⟨(B 775),(B 776),(B 777),Z88⟩,⟨(B 778),(B 779),(B 780),Z88⟩,⟨(B 781),(B 782),(B 783),Z88⟩,⟨(B 784),(B 785),(B 786),Z88⟩⟩⟩,⟨⟨⟨(B 787),(B 788),(B 789),(B 790)⟩,⟨(B 791),(B 792),(B 793),(B 794)⟩,⟨(B 795),(B 796),(B 797),(B 798)⟩,⟨(B 799),(B 800),(B 801),Z88⟩⟩,⟨⟨(B 803),(B 804),(B 805),(B 806)⟩,⟨(B 807),(B 808),(B 809),(B 810)⟩,⟨(B 811),(B 812),(B 814),(B 815)⟩,⟨(B 816),(B 817),(B 818),Z88⟩⟩,⟨⟨(B 819),(B 820),(B 821),(B 822)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1384,(R u121 Z2937 121),(R Z1656 u128 128)⟩,⟨(R u65 Z450 65),Z3641,Z4146,(R u120 Z2051 120)⟩,⟨(R u101 Z1938 101),Z181,Z804,Z88⟩⟩,⟨⟨Z4125,Z559,Z406,Z88⟩,⟨(R Z352 u69 69),Z3652,Z3985,Z88⟩,⟨Z3997,Z1536,(R Z587 u44 44),Z88⟩,⟨Z1365,(R u60 Z1398 60),(R u121 Z3041 121),Z88⟩⟩⟩,⟨⟨⟨(R u101 Z1933 101),(R Z350 u69 69),Z176,(R Z614 u92 92)⟩,⟨Z4133,Z736,Z3424,(R Z4072 u115 115)⟩,⟨(R u127 (R u121 Z3144 121) 127),Z1537,(R Z2376 u106 106),(R u121 Z2979 121)⟩,⟨Z3816,Z3934,Z3923,Z88⟩⟩,⟨⟨(R u1 Z104 1),Z3525,(R u101 Z1986 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2553 52),(R u60 Z1413 60),Z3953,Z3665⟩,⟨Z4139,Z516,Z141,(R u52 Z2663 52)⟩,⟨Z551,Z703,Z3522,Z88⟩⟩,⟨⟨(R Z588 u44 44),(R u37 (R u21 Z2716 21) 37),Z671,Z979⟩,⟨(R u101 Z1987 101),(R u65 Z116 65),Z3505,Z797⟩,⟨(R (R Z2537 u81 81) u115 115),(R u127 Z2428 127),Z3675,(R u127 Z1588 127)⟩,⟨Z1556,Z3896,(R Z590 u44 44),Z88⟩⟩,⟨⟨Z1855,Z2770,Z1543,Z88⟩,⟨Z4104,Z796,(R u101 Z1988 101),Z88⟩,⟨(R u57 Z2924 57),Z4044,(R u57 Z2956 57),Z88⟩,⟨Z478,(R u60 Z1407 60),Z3757,Z88⟩⟩⟩,⟨⟨⟨Z734,Z2201,Z3181,Z2395⟩,⟨Z1187,Z3574,Z810,(R Z2461 u44 44)⟩,⟨(R u85 Z1064 85),Z400,(R Z2458 u44 44),(R u120 Z2056 120)⟩,⟨Z4057,Z2375,Z88,Z88⟩⟩,⟨⟨Z4035,Z3879,Z602,Z4006⟩,⟨Z3897,Z547,Z4136,(R u101 Z1889 101)⟩,⟨(R Z665 u69 69),Z3875,Z1016,Z4092⟩,⟨(R u65 Z64 65),Z3931,Z88,Z88⟩⟩,⟨⟨(R u101 Z1934 101),(R Z2482 u128 128),(R u60 Z1404 60),(R u60 Z3276 60)⟩,⟨(R u85 Z1166 85),(R u127 Z3263 127),(R u85 Z1068 85),(R u57 Z2070 57)⟩,⟨(R (R Z988 u81 81) u115 115),(R Z2143 u44 44),(R u121 Z1271 121),(R u57 Z2080 57)⟩,⟨(R Z4027 u115 115),(R Z4126 u115 115),Z88,Z88⟩⟩,⟨⟨Z3443,(R Z4054 u106 106),Z775,Z596⟩,⟨(R (R u120 (R Z2906 u116 116) 120) u128 128),Z1857,Z3989,(R u120 Z2901 120)⟩,⟨Z3969,Z4042,Z4041,Z4074⟩,⟨(R (R u120 Z2909 120) u128 128),(R Z668 u69 69),Z88,Z88⟩⟩⟩⟩⟩,Z88,⟨⟨⟨⟨⟨Z2217,(R Z509 u106 106),Z1341,Z1770⟩,⟨(R u60 (R u57 Z3003 57) 60),(R u127 Z2427 127),(R Z3205 u128 128),(R Z4089 u115 115)⟩,⟨Z1862,(R Z2138 u44 44),(R u120 Z1223 120),Z3964⟩,⟨Z920,Z3930,(R u101 Z1996 101),Z88⟩⟩,⟨⟨(R u120 Z2842 120),(R u127 Z2424 127),Z1845,Z1180⟩,⟨Z1629,Z3927,(R (R Z1654 u92 92) u128 128),Z1546⟩,⟨Z1729,(R u65 Z443 65),(R u121 Z2106 121),(R u127 Z1586 127)⟩,⟨Z1848,(R Z2408 u63 63),Z1334,Z88⟩⟩,⟨⟨Z2029,(R u127 Z2852 127),Z3183,Z1634⟩,⟨Z1849,(R u57 Z3111 57),(R u127 Z3257 127),Z3932⟩,⟨Z332,Z488,(R u60 (R u52 Z2656 52) 60),Z3784⟩,⟨Z794,Z3569,Z989,Z88⟩⟩,⟨⟨Z3866,(R u85 Z1106 85),(R u37 (R u21 Z2720 21) 37),Z88⟩,⟨Z3861,Z3916,(R u57 Z3112 57),Z88⟩,⟨Z1584,Z366,(R u120 Z2057 120),Z88⟩,⟨(R Z2589 u116 116),Z3105,Z595,Z88⟩⟩⟩,⟨⟨⟨Z2345,(R u120 Z1226 120),Z3881,(R u101 Z1936 101)⟩,⟨(R Z2484 u128 128),Z3967,(R u121 Z2944 121),(R u52 Z1834 52)⟩,⟨(R Z298 u69 69),(R u127 Z1592 127),Z3661,Z1750⟩,⟨Z1400,(R u65 Z449 65),Z4059,Z88⟩⟩,⟨⟨Z2353,Z3944,Z787,Z621⟩,⟨Z4158,(R u101 (R u85 Z2742 85) 101),(R u65 Z69 65),Z179⟩,⟨Z3830,(R Z1868 u116 116),Z3823,(R u1 Z39 1)⟩,⟨Z2753,Z543,Z772,Z88⟩⟩,⟨⟨Z4045,Z746,(R (R Z3288 u56 56) u63 63),(R (R Z2275 u106 106) u124 124)⟩,⟨(R u60 Z1401 60),Z1796,(R Z510 u106 106),(R u52 Z2557 52)⟩,⟨Z1529,Z923,(R u57 Z2076 57),Z4093⟩,⟨(R (R u120 (R Z2907 u116 116) 120) u128 128),Z459,Z1631,Z88⟩⟩,⟨⟨(R Z1869 u116 116),Z4025,(R u127 Z2416 127),Z88⟩,⟨Z528,(R u120 Z2790 120),Z287,Z88⟩,⟨(R u85 Z1487 85),Z3715,Z718,Z88⟩,⟨Z480,(R Z2485 u128 128),(R Z2194 u44 44),Z88⟩⟩⟩,⟨⟨⟨(R Z1388 u92 92),Z795,Z2211,Z183⟩,⟨Z1544,(R u37 (R u21 Z2719 21) 37),Z4022,(R (R u127 Z3260 127) u128 128)⟩,⟨Z723,Z806,(R u85 Z1475 85),(R u121 Z2938 121)⟩,⟨Z776,Z404,Z771,Z88⟩⟩,⟨⟨Z186,(R Z1840 u44 44),Z924,(R Z1392 u92 92)⟩,⟨Z3941,Z1798,(R (R Z1037 u92 92) u116 116),Z4038⟩,⟨(R u57 Z2953 57),Z2387,(R Z1579 u63 63),Z1363⟩,⟨Z2584,Z497,Z1732,Z88⟩⟩,⟨⟨(R u60 (R u52 Z2661 52) 60),Z1616,(R (R Z1039 u92 92) u116 116),Z4135⟩,⟨Z3924,(R u57 Z2925 57),Z139,Z560⟩,⟨Z3979,Z3949,(R (R Z4117 u106 106) u115 115),Z1809⟩,⟨Z2009,Z921,(R u101 Z1998 101),Z88⟩⟩,⟨⟨Z1957,Z927,Z3756,Z88⟩,⟨(R u65 Z446 65),(R Z294 u69 69),Z606,Z88⟩,⟨Z3434,Z3951,Z1765,Z88⟩,⟨Z173,(R u57 Z2067 57),Z548,Z88⟩⟩⟩,⟨⟨⟨Z3935,(R (R u127 Z3262 127) u128 128),(R u127 Z1583 127),Z3873⟩,⟨(R u101 Z2304 101),(R Z615 u92 92),Z1395,Z929⟩,⟨Z1866,Z751,Z2048,Z1190⟩,⟨Z344,Z2466,Z88,Z88⟩⟩,⟨⟨Z753,Z1393,Z970,(R u60 (R u52 Z2662 52) 60)⟩,⟨Z3280,Z4067,Z4019,Z564⟩,⟨Z4073,Z1570,(R u37 (R u1 Z1666 1) 37),(R u57 Z3013 57)⟩,⟨Z2797,Z4063,Z88,Z88⟩⟩,⟨⟨Z3204,Z2426,(R u60 Z1409 60),(R u60 (R u52 Z2649 52) 60)⟩,⟨(R Z2036 u56 56),Z1610,Z1516,Z3712⟩,⟨Z512,Z3919,Z925,(R u121 Z2945 121)⟩,⟨Z774,(R u21 (R u1 Z847 1) 21),Z88,Z88⟩⟩,⟨⟨Z3868,Z1219,(R (R (R u65 Z34 65) u69 69) u81 81),(R Z507 u106 106)⟩,⟨(R u127 (R u121 Z3132 121) 127),Z499,(R u101 Z1891 101),(R u85 Z1062 85)⟩,⟨(R u37 Z1879 37),Z546,Z3909,Z2421⟩,⟨(R u120 Z1227 120),(R u127 Z3254 127),Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨Z2796,Z172,(R Z612 u92 92),(R u60 (R u52 Z3070 52) 60)⟩,⟨(R u127 (R u121 Z3037 121) 127),Z180,Z3649,(R u65 Z21 65)⟩,⟨Z2483,Z1726,(R Z3954 u115 115),(R u85 Z1103 85)⟩,⟨(R (R Z2270 u106 106) u124 124),Z808,(R Z1337 u92 92),Z88⟩⟩,⟨⟨Z1225,Z1027,Z3433,Z531⟩,⟨(R u57 Z1248 57),Z2325,Z3764,Z284⟩,⟨Z821,(R u121 Z2935 121),(R u85 Z1157 85),(R u101 Z1941 101)⟩,⟨(R u60 Z1412 60),Z3615,(R u120 Z2049 120),Z88⟩⟩,⟨⟨Z1300,(R u65 Z70 65),(R Z669 u69 69),Z3895⟩,⟨Z2348,Z959,Z545,(R u101 Z2322 101)⟩,⟨Z4018,(R Z4090 u115 115),(R u101 Z1898 101),Z822⟩,⟨Z3918,Z403,Z4017,Z88⟩⟩,⟨⟨Z1606,(R u101 Z1939 101),Z475,Z88⟩,⟨Z1559,Z4085,(R u85 Z1107 85),Z88⟩,⟨(R u37 Z1908 37),Z2256,(R u57 Z3015 57),Z88⟩,⟨Z648,Z3898,(R u121 Z2940 121),Z88⟩⟩⟩,⟨⟨⟨Z968,(R Z4103 u106 106),Z1515,Z2445⟩,⟨(R u127 Z1597 127),(R (R Z2273 u106 106) u124 124),Z288,Z3412⟩,⟨(R u120 Z1224 120),(R u60 (R u52 Z3057 52) 60),(R u60 Z1403 60),Z1129⟩,⟨(R u57 Z2952 57),Z926,Z743,Z88⟩⟩,⟨⟨(R Z2776 u56 56),Z4036,Z2341,Z4127⟩,⟨Z491,(R u120 Z2791 120),Z651,(R u120 Z1221 120)⟩,⟨Z3905,(R u127 Z2425 127),(R u121 Z2931 121),Z824⟩,⟨Z2220,Z3174,Z1379,Z88⟩⟩,⟨⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z4122 u106 106),(R u85 Z1066 85),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3754,Z1311,Z4105,Z1600⟩,⟨(R u65 Z25 65),(R u101 (R u65 Z1704 65) 101),Z3971,Z656⟩,⟨Z1627,Z4071,(R Z589 u44 44),Z88⟩⟩,⟨⟨Z2369,Z1785,Z3925,Z88⟩,⟨(R u85 Z1167 85),(R u65 Z63 65),(R u120 Z2792 120),Z88⟩,⟨Z3973,Z791,Z1406,Z88⟩,⟨Z2468,Z827,Z1367,Z88⟩⟩⟩,⟨⟨⟨(R u21 Z1140 21),Z3952,(R u52 Z2651 52),(R u57 Z2918 57)⟩,⟨Z474,Z2342,(R u60 (R u57 Z2950 57) 60),Z556⟩,⟨(R u85 Z1060 85),(R Z3995 u106 106),(R u37 Z1911 37),(R u60 Z1414 60)⟩,⟨Z1447,(R Z1038 u116 116),(R u120 Z2794 120),Z88⟩⟩,⟨⟨Z1312,Z3987,Z2221,(R u65 Z117 65)⟩,⟨Z3158,(R Z3933 u115 115),Z660,(R u121 Z2977 121)⟩,⟨(R u85 Z1168 85),(R u37 Z1875 37),(R Z591 u44 44),(R u120 Z2045 120)⟩,⟨Z1527,Z2276,(R u121 Z2943 121),Z88⟩⟩,⟨⟨(R u85 Z1104 85),Z3963,Z3612,Z3810⟩,⟨(R u60 Z3283 60),Z4013,Z3639,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z1517,Z3972,Z1213,Z3947⟩,⟨Z290,(R Z4152 u115 115),Z3578,Z88⟩⟩,⟨⟨Z967,(R Z2588 u116 116),Z541,Z88⟩,⟨(R u37 Z1960 37),Z1646,Z4050,Z88⟩,⟨(R u1 Z103 1),Z3209,(R u37 Z1915 37),Z88⟩,⟨Z2329,Z3928,Z1818,Z88⟩⟩⟩,⟨⟨⟨Z647,(R (R Z2272 u106 106) u124 124),Z3888,(R Z1336 u92 92)⟩,⟨(R u37 Z1906 37),Z3999,(R Z1390 u92 92),(R Z2377 u106 106)⟩,⟨Z654,Z2488,Z554,Z544⟩,⟨(R u37 Z1909 37),Z773,Z88,Z88⟩⟩,⟨⟨(R u85 Z1493 85),Z2335,Z182,(R u120 Z2895 120)⟩,⟨Z1220,Z2412,(R u85 Z1109 85),Z455⟩,⟨(R u121 Z2102 121),Z3908,(R u21 Z1079 21),(R u65 Z130 65)⟩,⟨Z1596,Z1387,Z88,Z88⟩⟩,⟨⟨(R u21 Z1461 21),Z3902,(R Z4115 u106 106),Z1339⟩,⟨Z3965,Z1199,Z813,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z2346,Z3708,Z1309,Z502⟩,⟨Z4056,Z811,Z88,Z88⟩⟩,⟨⟨Z3689,(R Z2141 u44 44),(R Z2191 u44 44),Z778⟩,⟨(R u65 Z62 65),(R Z3207 u128 128),(R u57 Z2919 57),(R u65 Z441 65)⟩,⟨Z817,Z565,Z2064,Z3922⟩,⟨(R u60 Z1410 60),Z3961,Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨Z3610,(R u127 Z1589 127),Z88,Z402⟩,⟨Z663,Z4069,Z1905,Z3616⟩,⟨Z331,(R (R Z1657 u92 92) u128 128),Z814,(R u60 (R u52 Z3061 52) 60)⟩,⟨Z1196,Z2463,Z1580,Z88⟩⟩,⟨⟨Z613,Z2620,(R Z1577 u63 63),Z3920⟩,⟨Z1712,(R (R u127 Z3259 127) u128 128),(R (R u60 (R Z3075 u44 44) 60) u188 188),(R u85 Z1156 85)⟩,⟨Z4077,Z3906,Z1550,Z1800⟩,⟨Z702,(R u65 Z128 65),Z780,Z88⟩⟩,⟨⟨Z3926,Z2586,(R u57 Z2922 57),(R u60 (R u52 Z2655 52) 60)⟩,⟨Z2409,Z823,(R u85 Z1490 85),Z4060⟩,⟨Z496,Z818,Z1640,(R u121 Z2933 121)⟩,⟨Z1538,(R u60 (R u57 Z3002 57) 60),(R u85 Z1170 85),Z88⟩⟩,⟨⟨Z175,(R u127 (R u120 Z2840 120) 127),Z766,Z88⟩,⟨Z4079,(R Z2456 u44 44),Z1542,Z88⟩,⟨Z190,(R u57 Z2954 57),(R Z1870 u116 116),Z88⟩,⟨(R u85 Z1171 85),Z645,Z1788,Z88⟩⟩⟩,⟨⟨⟨(R u121 Z2942 121),(R u127 Z1595 127),(R Z666 u69 69),Z3742⟩,⟨Z1222,Z793,(R u101 Z2000 101),(R Z2457 u44 44)⟩,⟨Z816,(R u57 Z2921 57),(R u65 Z68 65),(R Z4149 u115 115)⟩,⟨(R u101 Z2310 101),(R u120 Z2889 120),Z521,Z88⟩⟩,⟨⟨(R u65 Z129 65),Z4070,(R u127 Z2420 127),(R Z4148 u115 115)⟩,⟨(R Z4118 u106 106),(R u37 (R u1 Z1672 1) 37),(R Z4058 u115 115),Z722⟩,⟨Z3718,Z785,(R u85 Z1478 85),(R u21 Z1143 21)⟩,⟨Z788,(R Z1338 u92 92),(R Z1036 u92 92),Z88⟩⟩,⟨⟨Z3975,Z2391,(R u101 Z1985 101),Z3663⟩,⟨Z1193,(R u21 Z1131 21),Z3966,Z3901⟩,⟨Z3758,Z3943,Z4094,(R u120 Z2054 120)⟩,⟨(R (R u1 Z18 1) u5 5),(R Z1817 u115 115),Z3564,Z88⟩⟩,⟨⟨Z557,(R u121 Z2930 121),Z815,Z88⟩,⟨Z184,(R Z4107 u115 115),Z4091,Z88⟩,⟨(R u101 Z1895 101),Z3707,Z936,Z88⟩,⟨(R u121 Z1265 121),Z1504,(R Z4114 u106 106),Z88⟩⟩⟩,⟨⟨⟨Z721,Z558,Z782,Z2413⟩,⟨Z1532,Z1313,Z956,Z2382⟩,⟨Z2462,(R Z3970 u106 106),Z2389,(R Z616 u92 92)⟩,⟨Z1548,Z805,Z522,Z88⟩⟩,⟨⟨Z542,(R u127 Z2411 127),Z3694,Z550⟩,⟨Z1288,(R u21 (R Z1059 u5 5) 21),Z3993,(R u101 (R u85 Z2736 85) 101)⟩,⟨Z463,(R u60 (R u57 Z2947 57) 60),(R u37 Z1969 37),Z3618⟩,⟨Z2415,Z2472,(R u101 Z1894 101),Z88⟩⟩,⟨⟨(R Z1389 u92 92),(R Z2140 u44 44),Z1751,Z3746⟩,⟨(R u1 Z408 1),Z555,(R u121 Z1268 121),Z3613⟩,⟨Z187,(R u127 Z2418 127),(R u127 Z2414 127),Z618⟩,⟨Z790,Z700,Z1541,Z88⟩⟩,⟨⟨Z3759,Z724,(R u121 Z3138 121),Z88⟩,⟨Z2371,Z353,Z2476,Z88⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4109,Z4108,Z88⟩,⟨(R u52 Z1828 52),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u65 Z437 65),Z88⟩⟩⟩,⟨⟨⟨Z922,Z2541,Z789,Z2470⟩,⟨Z3173,(R u52 Z2554 52),(R u121 Z1277 121),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u85 Z1108 85),Z4028,Z3981,(R u121 Z2941 121)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z934 u81 81),Z88,Z88⟩⟩,⟨⟨Z3878,Z3716,(R u85 Z1482 85),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z343,(R u52 Z2604 52),(R Z4023 u106 106),Z2218⟩,⟨Z4083,Z1310,(R u65 Z126 65),Z2804⟩,⟨(R u57 Z2951 57),(R u57 Z1251 57),Z88,Z88⟩⟩,⟨⟨(R u121 Z2936 121),(R u127 (R u121 Z3038 121) 127),Z1635,(R u57 Z1239 57)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z1182,Z1076,Z2400⟩,⟨(R Z1865 u116 116),Z2359,(R u52 Z1824 52),Z3162⟩,⟨Z698,(R u85 Z1169 85),Z88,Z88⟩⟩,⟨⟨Z4024,Z2332,Z1859,(R u21 Z1081 21)⟩,⟨Z178,Z2222,(R Z1391 u92 92),(R u101 Z2311 101)⟩,⟨(R Z1815 u115 115),Z2170,Z598,(R Z4043 u115 115)⟩,⟨Z4055,Z4020,Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨Z1591,(R u65 Z434 65),(R Z3911 u115 115),Z4052⟩,⟨Z2383,(R u121 Z2109 121),(R (R u127 Z3261 127) u128 128),Z2465⟩,⟨Z784,Z2050,Z2946,(R u101 Z2320 101)⟩,⟨Z177,(R u121 Z2934 121),Z1539,Z88⟩⟩,⟨⟨Z4048,(R Z296 u69 69),(R u121 Z2981 121),Z4032⟩,⟨(R u101 Z2313 101),Z4040,Z4087,(R Z2193 u44 44)⟩,⟨(R u1 Z44 1),Z2435,(R u52 Z1007 52),(R u52 Z1830 52)⟩,⟨Z3789,(R u101 Z1995 101),(R Z1867 u116 116),Z88⟩⟩,⟨⟨Z3637,(R u21 Z1052 21),Z1632,Z4143⟩,⟨Z2254,(R u85 Z1484 85),Z786,Z3517⟩,⟨Z1331,(R u52 Z999 52),Z4065,(R Z4116 u106 106)⟩,⟨Z2267,(R Z4141 u115 115),Z4034,Z88⟩⟩,⟨⟨Z3876,(R Z2487 u128 128),(R u120 Z1218 120),Z88⟩,⟨(R Z4068 u106 106),Z825,Z3900,Z88⟩,⟨Z752,(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u85 Z1159 85),Z88⟩,⟨(R u37 Z1882 37),(R u60 (R u57 Z2949 57) 60),Z696,Z88⟩⟩⟩,⟨⟨⟨(R Z1653 u92 92),(R Z2591 u116 116),Z2573,(R Z2034 u56 56)⟩,⟨Z720,Z697,(R u1 Z45 1),Z1585⟩,⟨(R u57 Z2928 57),(R Z3950 u106 106),Z4026,Z777⟩,⟨Z3536,Z3983,Z309,Z88⟩⟩,⟨⟨(R u85 Z1481 85),Z261,Z3903,Z792⟩,⟨(R Z349 u69 69),Z2386,Z3752,Z3653⟩,⟨Z941,Z1773,Z4112,Z592⟩,⟨Z1754,(R u120 Z1217 120),Z486,Z88⟩⟩,⟨⟨Z164,Z519,Z4001,(R Z1814 u115 115)⟩,⟨Z2011,Z2042,(R u52 Z2597 52),Z4131⟩,⟨Z1500,Z1397,Z604,Z3563⟩,⟨Z262,Z820,Z1553,Z88⟩⟩,⟨⟨(R Z617 u92 92),(R Z670 u69 69),(R u37 Z1910 37),Z88⟩,⟨Z883,Z622,(R u1 Z37 1),Z88⟩,⟨Z1512,(R u21 Z1449 21),(R (R Z1040 u92 92) u116 116),Z88⟩,⟨Z1229,(R Z2486 u128 128),Z3946,Z88⟩⟩⟩,⟨⟨⟨(R Z2380 u106 106),Z2358,Z472,Z4106⟩,⟨Z781,Z2219,Z4051,(R (R Z1658 u92 92) u128 128)⟩,⟨(R u120 Z2795 120),(R u127 Z1599 127),Z4029,Z158⟩,⟨Z3179,Z1782,Z707,Z88⟩⟩,⟨⟨(R u121 Z3137 121),(R Z4003 u115 115),Z3955,Z334⟩,⟨Z809,Z2370,(R Z347 u69 69),Z3959⟩,⟨(R u37 (R Z1888 u5 5) 37),Z779,(R u57 Z2074 57),(R u101 Z1997 101)⟩,⟨(R u120 Z1215 120),(R Z3929 u106 106),(R (R u127 Z3258 127) u128 128),Z88⟩⟩,⟨⟨(R (R Z1655 u92 92) u128 128),Z1513,(R u21 (R u1 Z842 1) 21),Z185⟩,⟨Z1540,Z1364,Z757,Z3721⟩,⟨Z405,(R Z295 u69 69),(R u37 (R u21 Z2710 21) 37),(R Z3206 u128 128)⟩,⟨Z3938,Z609,Z1216,Z88⟩⟩,⟨⟨(R u60 Z3277 60),(R u120 Z2793 120),Z1533,Z88⟩,⟨Z3945,Z471,Z4053,Z88⟩,⟨(R u127 Z3255 127),Z2330,(R u85 Z1488 85),Z88⟩,⟨Z1366,(R (R Z1041 u92 92) u116 116),Z1519,Z88⟩⟩⟩,⟨⟨⟨(R u127 (R u120 Z2841 120) 127),Z783,(R u120 Z2043 120),Z539⟩,⟨Z3582,Z3692,Z518,(R Z4039 u106 106)⟩,⟨(R u1 Z36 1),(R (R Z985 u81 81) u115 115),(R u60 (R u52 Z2667 52) 60),Z694⟩,⟨Z1496,Z35,Z88,Z88⟩⟩,⟨⟨(R u120 Z2888 120),(R u101 Z1932 101),Z2474,(R u101 Z2307 101)⟩,⟨Z2806,Z819,(R u127 Z1598 127),(R u121 Z1274 121)⟩,⟨(R u121 Z2939 121),(R Z2406 u63 63),Z1530,(R u21 Z1141 21)⟩,⟨(R u65 Z440 65),Z737,Z88,Z88⟩⟩,⟨⟨(R Z644 u5 5),Z3724,Z4142,Z807⟩,⟨Z3940,Z1214,Z4124,(R u85 Z1111 85)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1931,(R u120 Z1228 120),Z1154⟩,⟨Z2438,(R u65 Z19 65),Z88,Z88⟩⟩,⟨⟨(R u65 Z127 65),(R u101 Z2317 101),Z2365,Z4099⟩,⟨(R Z4081 u106 106),(R Z4134 u115 115),Z1314,(R u101 Z1937 101)⟩,⟨(R u65 Z65 65),Z2059,(R Z3974 u115 115),Z1561⟩,⟨(R u65 Z118 65),Z2258,Z88,Z88⟩⟩⟩⟩⟩,Z88⟩
    exact refute (finish_target 6 217 (init4 good) pNeg okNeg)
