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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2080701 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 14966972615) (lf 2023607)) (node (node (lf 96217938927759) (lf 138552827412566) (lf 96217938927759) (lf 96217938927759)) (lf 11363716799950764785684) (lf 14832853147) (lf 3424537)) (node (lf 1253401) (lf 139100905971885) (lf 123710025212065) (lf 3211615)) (node (lf 53330676293649) (lf 118211393167559) (lf 16040911023) (lf 10469269532))) (node (node (node (lf 13221568645) (lf 12885450816) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 14027432081) (lf 16846119099)) (node (lf 14161207443) (lf 105015642742935) (lf 105181121531399715726917660) (lf 3391797)) (node (lf 102815008776339) (lf 12953575583) (lf 7315693637) (lf 3359091)) (node (lf 123708011454621) (lf 5436416069) (lf 1007733) (lf 100066161770526))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 12544308438262509879316) (lf 1139544861982818492)) (node (lf 810731505810817156) (lf 8254890043) (lf 53332689936415) (lf 3522881)) (node (lf 8117288054694580748428) (lf 11806492703664571285536) (lf 1108016365720846534) (lf 86871082516496)) (node (lf 125905424130181) (lf 745539) (lf 2023651) (lf 1597475))) (node (node (node (lf 110511187370117) (lf 126457259802696) (lf 110511187370117) (lf 110511187370117)) (lf 11879686289) (lf 9076770979996205891734) (lf 3162371)) (node (lf 87421443301511) (lf 33538661785629) (lf 14967070879) (lf 3178833)) (node (lf 1318945) (lf 1859779) (lf 1925347) (lf 10200834072)) (node (lf 819750800968704134) (lf 100344827939109294114897932) (lf 8389566549) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 16040714383) (lf 1056887)) (node (node (lf 783713206245908614) (lf 15772418144) (lf 783713206245908614) (lf 783713206245908614)) (lf 9002857884217955877012) (lf 16846119067) (lf 3195163)) (node (lf 1261025489527668744) (lf 9298023808194401697964) (lf 123709890961569) (lf 3375457)) (node (lf 123705863954589) (lf 118210990497927) (lf 16040911055) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 5839167571) (lf 70926889492541)) (node (lf 1220629) (lf 12282405017) (lf 139103322218701) (lf 3359031)) (node (lf 981871590655615122) (lf 105015642808479) (lf 134706081079493) (lf 3162491)) (node (lf 7084274890716363292816) (lf 119310502125765) (lf 974931) (lf 109961766567966))) (node (node (node (lf 22541666164743) (lf 15302418532) (lf 22541666164743) (lf 22541666164743)) (lf 35737416622121) (lf 1761367) (lf 16040845503)) (node (lf 17044108140563) (lf 12685107355) (lf 12913148743045081579550) (lf 3260741)) (node (lf 8117414157133615890572) (lf 12953559217) (lf 843877) (lf 105562780467216)) (node (lf 810742502202318980) (lf 1794253) (lf 2056403) (lf 15033172003))) (node (node (node (lf 110512261177481) (lf 14362001492) (lf 110512261177481) (lf 110512261177481)) (lf 7084346957107568115856) (lf 123709622509721) (lf 3252619)) (node (lf 118209782161559) (lf 106115557187741) (lf 14966972575) (lf 3391829)) (node (lf 18144022437905) (lf 97926681079912863791333380) (lf 16980484325) (lf 105563317338136)) (node (lf 2751782921) (lf 14832738501) (lf 16980549861) (lf 11275165736)))) (node (node (node (node (lf 872488965) (lf 12214501430) (lf 872488965) (lf 872488965)) (lf 4094042157) (lf 12396576851988690042896) (lf 8389615707)) (node (node (lf 7674638256168252850312) (lf 15772450916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11437512784544503578646) (lf 68725718605909) (lf 3309863)) (node (lf 1269787) (lf 35738356146207) (lf 1013431976714764448) (lf 3539297)) (node (lf 106113677910161) (lf 127008023044231) (lf 16040730801) (lf 117658213859356))) (node (node (node (lf 4764803079) (lf 12885778496) (lf 4764803079) (lf 4764803079)) (lf 4228243471) (lf 5839151123) (lf 114852675792889672658288700)) (node (lf 46730922074117) (lf 12953493673) (lf 1135030266232520908) (lf 3178813)) (node (lf 1286173) (lf 7084410014100092207262) (lf 1062975421309026468) (lf 3391869)) (node (lf 811043) (lf 972891882211819716) (lf 679987) (lf 125354929586206))) (node (node (node (lf 40134926082057) (lf 1925187) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 12618104419007622332438) (lf 137454927200446)) (node (lf 30238650343447) (lf 16845856923) (lf 123710025162959) (lf 3375433)) (node (lf 86441664234464075638292494) (lf 1597507) (lf 827433) (lf 9664364560)) (node (lf 56628540137479) (lf 1925327) (lf 1728691) (lf 16912449571))) (node (node (node (lf 112710479126669) (lf 876628) (lf 112710479126669) (lf 112710479126669)) (lf 12282405043) (lf 119311374549144) (lf 3449251)) (node (lf 100615985488007) (lf 139100906021021) (lf 70925010329633) (lf 3539285)) (node (lf 53330676293663) (lf 125907840311429) (lf 16980484269) (lf 10201235480)) (node (lf 11342766245) (lf 14832738445) (lf 2023543) (lf 105565196386356)))) (node (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 15101206735) (lf 16980599003)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 12819292311) (lf 68725987057693) (lf 3309867)) (node (lf 102815008792731) (lf 106115691405495) (lf 1859683) (lf 3178861)) (node (lf 106113677893785) (lf 8486466157489704943750) (lf 130857723101360) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 13423370312) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 981902380672499858) (lf 1139548161054703836)) (node (lf 99516071190675) (lf 100067639099544) (lf 1135030266232406172) (lf 3350935)) (node (lf 103914654638235) (lf 11806208975238779502624) (lf 6913024071) (lf 3539325)) (node (lf 99517413531813) (lf 972891882211819656) (lf 2007267) (lf 12080021539))) (node (node (node (lf 110511187370119) (lf 13422461000) (lf 110511187370119) (lf 110511187370119)) (lf 11879702673) (lf 122609976533143) (lf 8658067521)) (node (lf 47832446984211) (lf 35738221977629) (lf 123710025097375) (lf 3244363)) (node (lf 8191075032088930599054) (lf 811075) (lf 876643) (lf 126453501706256)) (node (lf 127005875314855) (lf 5436448837) (lf 958565) (lf 11274838056))) (node (node (node (lf 918828891648401540) (lf 125358687682646) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550824083) (lf 6376087635) (lf 3326217)) (node (lf 6715326495144419672198) (lf 106115557073053) (lf 12987084341976450596896) (lf 3490135)) (node (lf 53330676293661) (lf 47834058006599) (lf 9298226494919463764140) (lf 126454038577176)) (node (lf 97318121808009) (lf 6375989319) (lf 7986798679) (lf 12080283700))))) (node (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 16040714439) (lf 16577781975)) (node (node (lf 113810124972175) (lf 125359358771296) (lf 113810124972175) (lf 113810124972175)) (lf 11363716796102272647188) (lf 14967070931) (lf 3473689)) (node (lf 1261025489527685140) (lf 139100905971869) (lf 123710025179297) (lf 3277151)) (node (lf 88521357631641) (lf 127007486189767) (lf 1958095) (lf 92369446043676))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 11074117765) (lf 11074117765)) (lf 12684992653) (lf 15101206729) (lf 2072701)) (node (lf 12013756563) (lf 9076653868811560468630) (lf 139103322218715) (lf 3424565)) (node (lf 120409073901723) (lf 105015911309471) (lf 6778560549) (lf 3391859)) (node (lf 123705863905425) (lf 4899512329) (lf 958547) (lf 105563719991326))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 12544308434414017740820) (lf 16846282975)) (node (lf 810733704834072708) (lf 4228341787) (lf 52232909938719) (lf 3547567)) (node (lf 8117414157133615939732) (lf 12953575613) (lf 1108016365720846502) (lf 9663963152)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 2023635) (lf 13422362659))) (node (node (node (lf 110512261111941) (lf 13422649416) (lf 110512261111941) (lf 110512261111941)) (lf 12953460905) (lf 9076798002144061472918) (lf 3187075)) (node (lf 100615985504407) (lf 68723570810909) (lf 14967038159) (lf 3260753)) (node (lf 18144022470681) (lf 1613893) (lf 2056427) (lf 92369177608216)) (node (lf 1035923583082487942) (lf 14027432133) (lf 8389566517) (lf 123156577386536)))) (node (node (node (node (lf 1597575) (lf 12214362166) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 8781650092566125265038) (lf 1056885)) (node (node (lf 927837190414786694) (lf 138553498501216) (lf 927837190414786694) (lf 927837190414786694)) (lf 1499191) (lf 9224371956933029675162) (lf 3326235)) (node (lf 10805780631) (lf 1564735) (lf 123709890896033) (lf 3408225)) (node (lf 88521357598865) (lf 127007083520135) (lf 16040911023) (lf 10469531676))) (node (node (node (lf 7231862348606289805445) (lf 123158187999296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 6107603027) (lf 70926889361469)) (node (lf 46730922074131) (lf 12953510057) (lf 123709890863261) (lf 3408183)) (node (lf 981886983952629915) (lf 12819292335) (lf 130307497435301) (lf 3187075)) (node (lf 303139) (lf 119311039013063) (lf 974899) (lf 10603888670))) (node (node (node (lf 22541666164741) (lf 15435874371) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622097) (lf 12618104422856248672326) (lf 137455464202462)) (node (lf 30238247673875) (lf 16845873339) (lf 123710025195735) (lf 3293509)) (node (lf 1302559) (lf 12953559201) (lf 843849) (lf 9664225296)) (node (lf 1026919682362613892) (lf 1925325) (lf 2056371) (lf 15301640227))) (node (node (node (lf 110512261243017) (lf 15033172052) (lf 110512261243017) (lf 110512261243017)) (lf 3691421747) (lf 119311441666201) (lf 3326211)) (node (lf 100615985488019) (lf 139101174472891) (lf 8265145767599913156766) (lf 3424597)) (node (lf 35736342749209) (lf 125907840344261) (lf 15906676941) (lf 10201096216)) (node (lf 3288670245) (lf 15906480325) (lf 16980549813) (lf 15771959336)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 12396644407632502259728) (lf 8389615675)) (node (node (lf 7674638256168252833928) (lf 138553766936676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11437512780695877238806) (lf 51133398294557) (lf 3162411)) (node (lf 10404369013426501156891) (lf 34638307647519) (lf 1013431976714698912) (lf 3391845)) (node (lf 123705863954577) (lf 7896134315035445444742) (lf 15906513073) (lf 123155772080156))) (node (node (node (lf 4765048839) (lf 15772155968) (lf 4765048839) (lf 4765048839)) (lf 91277957943850287122137102) (lf 14698602707) (lf 114852565098911132447113276)) (node (lf 46732801155093) (lf 12953493657) (lf 1008927827197264028) (lf 3326269)) (node (lf 85837127663781805736280084) (lf 1581121) (lf 1099004218327990436) (lf 3416479)) (node (lf 1351717) (lf 7969930299079227113608) (lf 111830139851395718072385586) (lf 126454441230366))) (node (node (node (lf 79791760605864921497911300) (lf 1597547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751783081) (lf 12618104422856248573974) (lf 135255903944894)) (node (lf 47830836387863) (lf 9224227824150620029082) (lf 15101321431) (lf 3457353)) (node (lf 88521357615255) (lf 565315) (lf 6778593321) (lf 117657408552976)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 9224480056518695862450) (lf 98967321215016))) (node (node (node (lf 95118293049477) (lf 1925204) (lf 95118293049477) (lf 95118293049477)) (lf 12550840499) (lf 123159866572952) (lf 3514795)) (node (lf 118208171532423) (lf 106115557138605) (lf 12987084341976450695248) (lf 3359063)) (node (lf 18143888220177) (lf 918844288368394372) (lf 15906480301) (lf 117657945423896)) (node (lf 11879653543) (lf 15906480269) (lf 974951) (lf 12080144436)))) (node (node (node (node (lf 9463472261) (lf 12214689846) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 123709085556937) (lf 16980598971)) (node (node (lf 14161191059) (lf 16912449643) (lf 14161191059) (lf 14161191059)) (lf 12282290327) (lf 68725718556749) (lf 3326251)) (node (lf 120407194837147) (lf 12953575611) (lf 15504023779) (lf 3309933)) (node (lf 123705863938201) (lf 1646665) (lf 130857723101360) (lf 10603487262))) (node (node (node (lf 11208351879) (lf 688195) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 51132995510293) (lf 1139548161054703804)) (node (lf 99516339626131) (lf 105565331456152) (lf 1826911) (lf 3408193)) (node (lf 121506572230805) (lf 11806492703664705601584) (lf 6912794663) (lf 3383707)) (node (lf 95119098552453) (lf 972891882211803272) (lf 2007251) (lf 12214255651))) (node (node (node (lf 110512261111943) (lf 117661166649416) (lf 110512261111943) (lf 110512261111943)) (lf 106114751766697) (lf 9076798002144061571270) (lf 70926889394241)) (node (lf 47832447049751) (lf 68723839311925) (lf 15101321375) (lf 3293515)) (node (lf 8191210140627843104918) (lf 1614019) (lf 1007723) (lf 138548129792016)) (node (lf 127004935774343) (lf 7315529805) (lf 958549) (lf 13087604776))) (node (node (node (lf 918828892453707908) (lf 126458199326806) (lf 918828892453707908) (lf 918828892453707908)) (lf 1482805) (lf 14967087323) (lf 3490067)) (node (lf 7895918115861830975622) (lf 139101174472877) (lf 12987084341976316379168) (lf 3539287)) (node (lf 35736342700049) (lf 56630687948871) (lf 1957999) (lf 15771828248)) (node (lf 11342749833) (lf 14027448519) (lf 7986667575) (lf 117659824472116))))) (node (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 13893165199) (lf 16577781943)) (node (node (lf 96217938911367) (lf 126458870415456) (lf 96217938911367) (lf 96217938911367)) (lf 11363716799950764670996) (lf 14967070875) (lf 3490073)) (node (lf 1261021641035644936) (lf 139100905906333) (lf 123710025113761) (lf 3318163)) (node (lf 88521357631633) (lf 113812943986823) (lf 1958063) (lf 98966515908636))) (node (node (node (lf 13221601413) (lf 109964048269376) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 14027399313) (lf 70926889607261)) (node (lf 14161240211) (lf 12953510069) (lf 123709890977949) (lf 3506485)) (node (lf 120409073868947) (lf 12819325111) (lf 107598678076771388835266596) (lf 3252619)) (node (lf 123708011454617) (lf 12101424440460528091144) (lf 958515) (lf 10603749406))) (node (node (node (lf 7305658333200028598407) (lf 15033983072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715618958) (lf 102762974726246480931749908) (lf 16846282943)) (node (lf 810733705035423876) (lf 12819341499) (lf 52232641437727) (lf 3178821)) (node (lf 8117414157133615939724) (lf 12953575601) (lf 1108012517094375590) (lf 92368640737296)) (node (lf 125905692565637) (lf 1695949) (lf 2023603) (lf 688163))) (node (node (node (lf 92919001391241) (lf 15772221512) (lf 92919001391241) (lf 92919001391241)) (lf 11879653521) (lf 9076798001593970114710) (lf 3195139)) (node (lf 118208171548823) (lf 95509714830349899919622172) (lf 122609976598687) (lf 3293521)) (node (lf 35736342749213) (lf 55531042054213) (lf 1941613) (lf 98966247473176)) (node (lf 1035927981531652230) (lf 14832771277) (lf 7852564565) (lf 125355600674856)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 1925307) (lf 1712209) (lf 8590901364)) (node (node (lf 7674566190327676371080) (lf 126459138850916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11437260579116744491030) (lf 1810525) (lf 3522845)) (node (lf 14563877013) (lf 35738356244511) (lf 1013431976714764496) (lf 3490145)) (node (lf 106113677910169) (lf 127008023109831) (lf 16040960209) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 125357211287616) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 5704933395) (lf 114852675792889672658419804)) (node (lf 29139004497941) (lf 12953510041) (lf 139103322218653) (lf 3506487)) (node (lf 981886983818403986) (lf 12819292319) (lf 1099008066820260036) (lf 3219847)) (node (lf 319523) (lf 119311039013061) (lf 1007699) (lf 117658348077086))) (node (node (node (lf 22541666230281) (lf 15436636262) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 12617996332616565440534) (lf 137455464202430)) (node (lf 47830433718291) (lf 12819325107) (lf 15101321435) (lf 3342661)) (node (lf 52231030448159) (lf 12953460897) (lf 843817) (lf 13087408144)) (node (lf 1368103) (lf 1695939) (lf 1859795) (lf 15435874339))) (node (node (node (lf 86321394720901) (lf 15301640276) (lf 86321394720901) (lf 86321394720901)) (lf 3959873587) (lf 123709622395033) (lf 3350935)) (node (lf 118208171532435) (lf 103916399665309) (lf 1843297) (lf 3473749)) (node (lf 53328528793625) (lf 112713432342661) (lf 15906676909) (lf 13087473688)) (node (lf 3288670217) (lf 13758931085) (lf 16443547829) (lf 138549740404776)))) (node (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 123709085573321) (lf 13946297033705294348346)) (node (node (lf 82814444134824463330082835) (lf 15435915366) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437512784544503480342) (lf 68725987057749) (lf 3244331)) (node (lf 10404369013426501148690) (lf 11732417495893935505438) (lf 1013431976446263456) (lf 3359079)) (node (lf 123708011454623) (lf 8486430125394151096454) (lf 15973843152) (lf 125354795368476))) (node (node (node (lf 10134560903) (lf 138551351017536) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 14430134419) (lf 114852675792886373586534460)) (node (lf 46732801187861) (lf 12148088985) (lf 1135030266232520860) (lf 3277119)) (node (lf 85837127663780156267462668) (lf 70922862583869) (lf 1099008066820014244) (lf 3441021)) (node (lf 55528894308389) (lf 936859236700815496) (lf 2023669) (lf 138549069316126))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 11879702697) (lf 103367511432038389123694614) (lf 1126035162746568894)) (node (lf 47830433718279) (lf 1548349) (lf 123710025162911) (lf 3162443)) (node (lf 88521357615247) (lf 581699) (lf 598057) (lf 123154966773776)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 2007157) (lf 100066832859176))) (node (node (node (lf 112710479093893) (lf 16912449620) (lf 112710479093893) (lf 112710479093893)) (lf 12148170899) (lf 1794139) (lf 3547567)) (node (lf 118209782210711) (lf 106115557138589) (lf 12986944728738600452128) (lf 3408215)) (node (lf 35736342732825) (lf 1026932878448541828) (lf 139104127590605) (lf 123155503644696)) (node (lf 11342766217) (lf 8707854109071898083468) (lf 974935) (lf 13087703092)))) (node (node (node (node (lf 10000343173) (lf 15772074038) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 14027432137) (lf 2056411)) (node (lf 10403111059) (lf 16577388711) (lf 51132995575837) (lf 3359023)) (node (lf 120407060603027) (lf 12953575607) (lf 1053968771944571074) (lf 3285391)) (node (lf 106113677893777) (lf 40136939708425) (lf 15973613744) (lf 92369580261406))) (node (node (node (lf 13355835527) (lf 1597524) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 12544308438262509879364) (lf 1139548161054572732)) (node (lf 86321931657349) (lf 1531963) (lf 53332690034719) (lf 3440961)) (node (lf 121508719730843) (lf 11806492703664705601568) (lf 108203214782563297027211302) (lf 3211649)) (node (lf 125905692598437) (lf 745549) (lf 2007219) (lf 12885426211))) (node (node (node (lf 84122371432581) (lf 123158724870216) (lf 84122371432581) (lf 84122371432581)) (lf 11879686313) (lf 8191327264458147414166) (lf 8657838145)) (node (lf 87421443301523) (lf 68723839311917) (lf 14967070935) (lf 3342667)) (node (lf 8191210140627843072142) (lf 1630403) (lf 1941739) (lf 85772107743256)) (node (lf 127005875364007) (lf 6241755205) (lf 958517) (lf 109962437656616))) (node (node (node (lf 43432789811215) (lf 14362173526) (lf 43432789811215) (lf 43432789811215)) (lf 11363464594523139899412) (lf 14832853203) (lf 3375385)) (node (lf 7896026205551489900690) (lf 139101174472861) (lf 123710025212121) (lf 3178845)) (node (lf 53328528744465) (lf 56630687883271) (lf 1958119) (lf 138548666662936)) (node (lf 792726454291169416) (lf 14966989007) (lf 2023655) (lf 123157382692916))))) (node (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 16040845519) (lf 16577650871)) (node (node (lf 113810124955783) (lf 15033262176) (lf 113810124955783) (lf 113810124955783)) (lf 12685058213) (lf 14698569883) (lf 3522841)) (node (lf 1261025489527685128) (lf 7084401006900703232156) (lf 123709890961617) (lf 3342687)) (node (lf 106113677910173) (lf 127008023060679) (lf 16040714415) (lf 100066027552796))) (node (node (node (lf 13221666949) (lf 12885590080) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 15101206673) (lf 70926889607229)) (node (lf 7748434236364146507923) (lf 12282405033) (lf 139103053766813) (lf 3522869)) (node (lf 837756402579759250) (lf 12819325087) (lf 130307497681093) (lf 3449251)) (node (lf 123708011454609) (lf 114912455614661) (lf 1007735) (lf 13087522846))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 12544308438262509764628) (lf 16577847519)) (node (lf 1237015) (lf 12685107379) (lf 12913153249393756454942) (lf 3227973)) (node (lf 8117414155484147122316) (lf 12953575585) (lf 1108016365720617126) (lf 100065222246416)) (node (lf 125906229436549) (lf 1679555) (lf 2056419) (lf 14362001443))) (node (node (node (lf 110511187435657) (lf 138551887888456) (lf 110511187435657) (lf 110511187435657)) (lf 12953460881) (lf 123709622509769) (lf 3227907)) (node (lf 118207768879239) (lf 106115557187765) (lf 14967038111) (lf 3375445)) (node (lf 53328528793629) (lf 55531042021381) (lf 13429720636300764741676) (lf 100065759117336)) (node (lf 1384489) (lf 15906513101) (lf 7852433461) (lf 126455112319016)))) (node (node (node (node (lf 106662426886276) (lf 109963377180726) (lf 106662426886276) (lf 106662426886276)) (lf 128655344124076) (lf 53331750363153) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 15301697636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11437512784544503578662) (lf 68725987057755) (lf 3522847)) (node (lf 7969714099905612644488) (lf 35738356211743) (lf 8302034753247350751392) (lf 3514795)) (node (lf 123705863954585) (lf 118211393151111) (lf 16040960177) (lf 10469670940))) (node (node (node (lf 2617319431) (lf 126456722931776) (lf 2617319431) (lf 2617319431)) (lf 3154436111) (lf 6107619411) (lf 114852675792889672658419772)) (node (lf 46731190542357) (lf 12282306713) (lf 139103053652125) (lf 3522871)) (node (lf 981886983952621714) (lf 12819226783) (lf 1099008066820260004) (lf 3342715)) (node (lf 417827) (lf 114912455598217) (lf 1007667) (lf 123155906297886))) (node (node (node (lf 40133852274697) (lf 876611) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 12618104422856248672278) (lf 137455464071358)) (node (lf 17044108140551) (lf 12819325083) (lf 123710025195679) (lf 3293511)) (node (lf 52231030431767) (lf 869299194305052832) (lf 827465) (lf 109960827043856)) (node (lf 30239724216359) (lf 1794255) (lf 1859763) (lf 1925155))) (node (node (node (lf 95118293082253) (lf 15435874388) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 123159866687640) (lf 3416479)) (node (lf 118209782145171) (lf 139100906021045) (lf 70925010329693) (lf 3490133)) (node (lf 35736342749201) (lf 125907571875973) (lf 16980484301) (lf 109961363914776)) (node (lf 97318121824421) (lf 15906611405) (lf 138554908639412) (lf 100067638165556)))) (node (node (node (node (lf 4630683653) (lf 125356540198966) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 14027448521) (lf 2072827)) (node (node (lf 10134659219) (lf 15772467302) (lf 10134659219) (lf 10134659219)) (lf 12819292327) (lf 53332555767837) (lf 3260715)) (node (lf 87421711769747) (lf 11732412989545260630046) (lf 1013430876934635680) (lf 3457383)) (node (lf 88521223381137) (lf 8486466154191170060422) (lf 15973843120) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 13422362691) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 14698569875) (lf 139104127525053)) (node (lf 86321931657363) (lf 12953395353) (lf 1135028616763637916) (lf 3326271)) (node (lf 88521223397525) (lf 70922862583841) (lf 1892455) (lf 3506557)) (node (lf 55528894341157) (lf 972888033719779464) (lf 2056437) (lf 11274616867))) (node (node (node (lf 110510650499207) (lf 16913031292) (lf 110510650499207) (lf 110510650499207)) (lf 12953460911) (lf 122610110881991) (lf 8658067553)) (node (lf 47832447000599) (lf 68723839311931) (lf 15101321423) (lf 3195211)) (node (lf 105014166282395) (lf 680003) (lf 893035) (lf 125353990062096)) (node (lf 100616656707719) (lf 1679437) (lf 1024117) (lf 105564391079976))) (node (node (node (lf 918820095555379332) (lf 123159664394326) (lf 918820095555379332) (lf 918820095555379332)) (lf 12550856883) (lf 6376104027) (lf 3383707)) (node (lf 118209782145159) (lf 139101174472885) (lf 12987084341976450695200) (lf 3473751)) (node (lf 53328528777241) (lf 1630279) (lf 139104127590573) (lf 125354526933016)) (node (lf 11879653541) (lf 6376005711) (lf 974903) (lf 109963242962996)))) (node (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 15101206733) (lf 2056379)) (node (lf 12013723795) (lf 100617327796375) (lf 68725718556701) (lf 3375413)) (node (lf 120409073885339) (lf 12953575599) (lf 1876069) (lf 3482023)) (node (lf 123705863938193) (lf 4899528713) (lf 15839396016) (lf 98966650126366))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 12544200348022960848916) (lf 1139548160517701820)) (node (lf 99516339626117) (lf 4228358203) (lf 53332690001951) (lf 3506497)) (node (lf 6936696433977169445004) (lf 11806492703664705503264) (lf 131407143297191) (lf 85771570872336)) (node (lf 125906229469349) (lf 745551) (lf 2056439) (lf 548899))) (node (node (node (lf 110510650499205) (lf 125357748158536) (lf 110510650499205) (lf 110510650499205)) (lf 12953460909) (lf 9076798002144061571222) (lf 1729453183732547648)) (node (lf 118207768879251) (lf 68723839311901) (lf 122610245099679) (lf 3457357)) (node (lf 8191210140077751713934) (lf 1728707) (lf 1958123) (lf 86871619387416)) (node (lf 127005875298439) (lf 7315497029) (lf 8389566565) (lf 11274977320))) (node (node (node (lf 87420906365063) (lf 15772336214) (lf 87420906365063) (lf 87420906365063)) (lf 11363716799950764785700) (lf 16846135515) (lf 3408153)) (node (lf 7896026205551489900678) (lf 103915996946589) (lf 123710025212113) (lf 3277149)) (node (lf 53330676293657) (lf 98531217785703672605851654) (lf 16040911055) (lf 86871887822876)) (node (lf 876591) (lf 16040730831) (lf 2023639) (lf 125356405981236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf230ac55b0c29 0x113a0b2c165061e 0x16b421e489d8852 0xc7c107489f8c5a) (w 0x1ccc38948a18636 0x114c2d4844c8e27 0x19f433b86f3089b 0xfb403c4453820e)) (q (w 0x19042db863e9147 0x179c05982808c7f 0x138c22d464184d6 0x1cec37948a58bfe) (w 0x1aa639d86a8914f 0x9ac08182910cfa 0x1ccc39848a98166 0x14d2456c70b1157))) (q (q (w 0x150a298c5310b72 0x40a29ac5c50b9e 0x172432548af81ae 0xb2409748b18b86) (w 0x19f2459c1410292 0x16c422748b5914e 0x9ac14848b78b56 0x18e245dc0db1173)) (q (w 0x17fc22f48bd8c2e 0x230606d8450917f 0x118a461c4290bf6 0xe0422ec45d0b86) (w 0x2b4140446389a2 0x8ec14b81e4918b 0x201c2b487fe918f 0x21d42b4886c9193)))) (q (q (q (w 0xad415987d69197 0x233e30b863c919b 0x2346379873b0dcd 0x1b5a469c7330d75) (w 0x108c28648d58e5a 0x23662f588ce91af 0x1cec38448db85ee 0x237e468844291bb)) (q (w 0x10a42ed88e18896 0x19dc39085b291c7 0x1c86197820e8cef 0x112472c7270d45) (w 0xc8432740458712 0x23a6354869e91cf 0x15f432648eb851e 0x23b63028617063a))) (q (q (w 0x1c2c477c7330dd1 0x23ce2b4852c91e3 0x23d63eb82af1011 0x23d415682b70fa9) (w 0x1d8c155876891eb 0x1bca47ac8f50ece 0x7642a246f391ba 0x20bc40483870c06)) (q (w 0x237641487d7104a 0x1afc386c70f0e19 0x23e646986a091ef 0x118247dc27d0672) (w 0x1c9c37548fd870e 0x240626a845e91ff 0x23343b182b10ed1 0x241630b863a9207))))) (q (q (q (q (w 0x6e40df8891041d 0x241e1c4845c8373 0x241a471c5f511c5 0x1524441490989a6) (w 0x243621183b89217 0x1112344c72d0d11 0x239414244458bb6 0x23ec19c85a50d7a)) (q (w 0x96e12d820e8673 0x23ee3c482b70f05 0x8be118822f051d 0x145a0acc18302b1) (w 0x11b43c942318846 0x9ac141490f8f1a 0xa142d2827c9223 0xa162b4863e84fb))) (q (q (w 0x16962de85cb0c75 0x23343f882b70fa5 0x1a6438286da919b 0x83a34cc2010786) (w 0xbec2af86db8b0a 0x244e31d859705d6 0x165a48ac389001d 0x24662b489178b0a)) (q (w 0x18f248dc5d90c19 0x247e2f5891d85ee 0x10fe21f85a3088d 0x111e100866d0d35) (w 0x9ac2fb88eb1221 0x1a6e2fb860c8b47 0x18f2475c32102b9 0xcfa490c3030bd6)))) (q (q (q (w 0x177434d49238616 0xedc1f183b8924b 0x24a639986a0924f 0x24ae257856f0c7d) (w 0x24b6377870f0d49 0x151a497c4430506 0x1832498c1d90c0a 0xc9410749338bba)) (q (w 0x24de38786ee926b 0x2452497c5e7125d 0x694414491586ba 0x664415493990ee) (w 0x176c306493b8336 0x24fe2658906927b 0x122a38ac73b0e29 0x17d449e49418c32))) (q (q (w 0x2516254850c9287 0x14524a3c5b10885 0x14424a4c18f09b6 0x12b4490494b8902) (w 0x253e1f58594929b 0x100423d83e907a9 0x122a4a8c5150a2e 0x167a4a9c437023a)) (q (w 0x23aa4aac57104ba 0x1aaa475c19509b6 0x9ac35082910cde 0x255e2fb85dd1222) (w 0x1cd23d3c7a7001d 0x18c414088e591ca 0x178c056849905c6 0x256e472863092b3)))))) (q (q (q (q (q (w 0x1cc24aec067021d 0x239413f48d391a6 0x115433a86fa92bf 0x18842e949618d5e) (w 0x256e4ad827e8c43 0x12662f182e30932 0x1d7a4b1c5b10501 0x185c325496582e2)) (q (w 0x25a6392866692cf 0x83a4b5c0010d2a 0x1b624b6c2ef0602 0x25a61e1800112d2) (w 0x25be33787310c61 0x22b627d88ad0c61 0x122a392c7250db1 0x14b24b8c11b094e))) (q (q (w 0x9ac14749738aea 0xbc4182820e92eb 0x19ae336866a92ef 0x1be2336c2770ba5) (w 0x25e635686f98e1e 0x11024bdc6190ba5 0x25f62f38497016a 0x112a4bfc8f109ed)) (q (w 0xb541a749818bf6 0x260621489809307 0x23e614088f90679 0x165c1fd857307a9) (w 0x16524c2c35d0b3a 0x22ea10dc59d0436 0x86c2bc48bb8bf6 0x7cc0f049878b2a)))) (q (q (q (w 0x187c1074989846a 0x18be469862e9317 0x9ac22689790525 0x2a40a348d381ae) (w 0x1a1e33a8686931b 0x1cd24c7c0af0f09 0x16b4220499191fe 0x19cc39a86ef0c62)) (q (w 0x19ce35186a50ce2 0x199e33486670001 0x1102334c5e10ce5 0x1cd42d886710dd6) (w 0x178433486310502 0x16741f385788ce3 0x4640ad46738b2e 0x1bae02681068d47))) (q (q (w 0x19c2377c4330c41 0xf7c316499385b6 0x264e0598992932b 0x83a357c6750d5d) (w 0x2cc488499783aa 0x19d633a86a69333 0xa02353c96b0401 0x25ae2d786698cd2)) (q (w 0x1f4c4c982db0166 0x25aa4cdc5e10fae 0x2cc2f0899305b6 0x264e2f0866892d7) (w 0x110234ac6950401 0x169c2d4862d1322 0x1b641e1499d8bc2 0xb9e173820e8db3))))) (q (q (q (q (w 0xbb617f82ed041d 0x18c24cfc8330f12 0x1ba4398843d0b5a 0x1ccc33f47318cde) (w 0x2cc14146a18d42 0x1c7c36949a18bce 0x263e059898e8da7 0x19fa4d1c5770a5d)) (q (w 0x269e22189a591de 0x198400049a98212 0x1ba422046618cc6 0x22d422846638cde) (w 0x10a42fd80d7115e 0x1ba624b84f68cdf 0x40a4c5c5631315 0x26824d5c441134a))) (q (q (w 0x19524d0c1ab035e 0x10f24d6c61d09c2 0x1c9c34049af86c6 0x1c9e13b82d28d03) (w 0x26c62fd830f0529 0xa324d9c6170c99 0x1e1a146c2950b56 0x34c3d04295892e)) (q (w 0x234e2fd88d2936b 0x26de14085af0c61 0x19524dcc261011d 0x7643eb49bb864e) (w 0x1a944db49bd9012 0x19a239bc5e30e6e 0x19a62f182e3016a 0x13241e188d50e01)))) (q (q (q (w 0x235616483088993 0x187c0f083250ca9 0x187c4dd49b78412 0x22e11e808a9377) (w 0x11424dfc2e30f11 0xbcc173497992f2 0xbce474828085cf 0x19a24e0c3fb0a1d)) (q (w 0xf9c2cb4669893e 0x127c22049c38b3a 0x271e28d8544938b 0x272621984cb08b5) (w 0x181c077843508c1 0xc74269864e9397 0x234422049cd8c0e 0xbe410749cf913a))) (q (q (w 0x136c32749d185d2 0x275628d854293a7 0x145a4ebc8d108a1 0x18ca4ecc4a90836) (w 0x1c7c38b49db9322 0x106426885148e2f 0x132c252851093bb 0x278608c82d293bf)) (q (w 0x116a4f1c2d3041d 0x15443bb49e589a6 0x15542a6886093cf 0x175c2ed887493d3) (w 0xa8401f81e093d7 0x15a431d42a18476 0x27be01c854493db 0x18b24f8c08502b9))))))) (q (q (q (q (q (q (w 0x145a4f9c43d1322 0x108c2ce49f587ce 0x19ae335800093ef 0x11724fcc5fd0a85) (w 0x180c2a249fb89a6 0x2040ae49fd8a36 0x280603f809093ff 0x20b249ac32b1269)) (q (w 0xe2c1dc4a038aa2 0x22fa503c423140b 0xb2c2e948bf89a6 0x1b0636186c08597) (w 0x3f2504c98b0c99 0x271207ec0ff0012 0x26ca07fc5d70852 0xdac2964a0b8c02))) (q (q (w 0xbac1074a0d8ad6 0x2d44e24a0f85f6 0x146c2a04a118bce 0x273e21489ce9427) (w 0x262a347c6c30d1d 0x2856329864f0b0a 0x285e44c82df0f2d 0x183c148830b0c9d)) (q (w 0x1c943634a198b5e 0x2852363c3690786 0x36c40f47218e42 0xc9c32747258f6a) (w 0x194a50dc98b041e 0x228a328c6510b7e 0xec0454653804a 0xe661ae83988117)))) (q (q (q (w 0x14721cac35d0729 0xd741c9451d86c2 0x10e61af84388727 0xdca1bac35b06e9) (w 0x119c231437386b6 0xe5e1ae839688c7 0x159a2bcc55d0af1 0x6b40e945678aae)) (q (w 0xda61a9836883a7 0x24421bfc35506fd 0x119c48448a38bba 0x24462f389989213) (w 0x168a4ccc5e91345 0x36c4d845a38bba 0x26c62f089c49347 0x26124a8c35b12a1))) (q (q (w 0x169c50c4985840e 0x63328000938b 0x80204ac67b0129 0x1a5c10046658d26) (w 0x8ce34e82328403 0xf0a33dc6d50785 0x1b741e146938dae 0xf8636f83e08787)) (q (w 0x18522d9c7230b65 0x1ca430a46978e5e 0x8ce39d82328c2b 0xf822d9c7330b65) (w 0x1c3c34243e18e3e 0x25638780948d0b 0x1992346c6c30d19 0x1cac33d46658e56))))) (q (q (q (q (w 0x185639586148cf7 0x1a4a000c72d0001 0x1c7436446938e5a 0x1b0e38e86e28d3b) (w 0x1b2a100c71d0401 0x1c1436746c98e0a 0x1b3e38286e48d97 0x1a2a35bc6b90d6d)) (q (w 0x1ae433c468b8d72 0x1ace35c86b28cf3 0x3a1e6c3cd001d 0xd6c007435f86be) (w 0x1ae63e0800e86b7 0x3a36ac853001d 0xd74007435186a2 0xd861b0800e86bb))) (q (q (w 0x3a1e3c3c7001d 0x1f6c00743d387a6 0x1b76424800e8daf 0x3a36fc839001d) (w 0x208c00746e3907a 0x1c1642b800e8dcb 0x3a387c841001d 0x2134007471d901a)) (q (w 0x1c8e3b6800e8e3f 0x3a394c845001d 0x1d34007472b8fea 0x3600683d4801f) (w 0xf52003c00707a9 0x164503400b8016 0x284449b873687ab 0x1cb605a849f0cb2)))) (q (q (q (w 0x1cbe16c82db0f31 0x1cce2aa855110bd 0x1cde211836f0775 0x1cee18780db0521) (w 0xa423a6c6050a89 0x974183476d8d5e 0x18fc31c859f0c36 0x16523e0c5e90ad2)) (q (w 0x2a3edc56b083e 0x21b23fac4cd09ae 0x165a406c5db0bb2 0x90c19848238afa) (w 0x20e630b89670c9e 0x20f640b854f101d 0x2106436854f10b1 0x224a422c5f51139))) (q (q (w 0x1432424c5d70bb2 0x1ffa426c4d70832 0x1ffa429c5d90bba 0x219a42bc7f70a9e) (w 0x22ea503c8930a9e 0xbce187826b05e6 0x262a50cc6590c19 0x19342a1856d03aa)) (q (w 0x146c2fe857d1046 0x287e0ec8542943b 0x180428d8a218afa 0x10b421589689447) (w 0x25a64d2843e885b 0x24a447789470501 0x19c42d78992928f 0x264e30b864e8ce3)))))) (q (q (q (q (q (w 0x278225ec4bd09ed 0xfbc25949e184e6 0x137c2198970944b 0x3b405344df8c32) (w 0x2ec08b8275086a 0x32c137829092e3 0x17fc27389928197 0x28a62ff8992944f)) (q (w 0x32605580c90205 0x11042d885a90521 0x19fc33e88ef0d52 0x28a2515c0d10206) (w 0x1ea516c4e70642 0x3440834a2f87da 0x2c00686e49463 0x17c04946e5800e))) (q (q (w 0x15c5004a3380da 0x2806190834e80af 0x41a51ac48d119d 0x241a024c049019e) (w 0x80435a40cf81e6 0xd3a15fc2bf062a 0x184c31849078616 0xd5c1a9843c946f)) (q (w 0x28ee2b889049473 0x19ec3704a3d9142 0xcb44c946e18822 0x157c11f896c947f) (w 0x84610886349483 0x280251bc2d7146d 0x2c40844a43830e 0xbd43cc404b8096)))) (q (q (q (w 0x139c3274a4585ee 0x291e30b832d0bfe 0x21d2524c4e70f69 0x15f42ce4a4b8cae) (w 0x17ac17b8904949b 0xa242e5863c949f 0x15f43284a518bd6 0x29561c3854094a7)) (q (w 0x139c3d04a578afa 0x296e014835a94b3 0x297616b830d0679 0x1c006800b0db9) (w 0x846109821094bf 0x84e2ff857d0a8d 0x20d2372c8330dc9 0x239a530c65d0cae))) (q (q (w 0x84a473c7b51492 0x3441494a63870e 0x299e32e882694cb 0x12ca534c58312cd) (w 0xc0451d4a6b88f6 0x341ae43018bd6 0xf641ed889e94db 0x285412f834e87b3)) (q (w 0x1b720c3c321030e 0x15e2128a3300ae 0x227e32a82a108c9 0x1d5c21282471499) (w 0x22344168a6f84a2 0x29c62a887330a9a 0x32418882dd0d4d 0xd0452e804b0092))))) (q (q (q (q (w 0x1c443608687067e 0x25b2353c49509ee 0x224c46c89b30476 0x12ec27387b10d4e) (w 0x15042e385cd113e 0x22440f382130afa 0x180c42387cb111e 0x22341c3886d14e2)) (q (w 0x20b432e87330a9a 0x29bc44646a78aa2 0x29be39985510a9a 0x1b0419f830b0c99) (w 0x227c25d84f70e22 0x15f42a085c70b9a 0x29bc30181e70426 0x20b432e86a7091a))) (q (q (w 0x15442a6888d070e 0x2c0f046a78e66 0x80c44f82a509ba 0x19cc2e385cd082e) (w 0x236c2a0859d1386 0xe1c30182130afa 0x171c450864c94df 0x15f4537854104be)) (q (w 0x22440f383870c06 0xc044e184b094df 0x192c450847b04be 0x15f42a085c70c9a) (w 0x224427686a714de 0x153444683870c06 0x15a353c7330aa2 0x1ec43ab897104ce)))) (q (q (q (w 0x5b40be8795105a 0x1a9c0b0817702fe 0x150a02bc7330aa2 0x7742a146a78afa) (w 0x154443c4a6f8b02 0x1c3a02bc05714e3 0x21fc00680070016 0xc5e35a831694e7)) (q (w 0x15f423285cd0a81 0x171c32a46b5870e 0x1ad42a082a114eb 0xe1c301857d0426) (w 0xc0449a864e94ef 0x10ac21e4a798c2e 0x29ee4508a148857 0x97c12b88a11411))) (q (q (w 0x99c0c8834e94fb 0x29fe2be89c28323 0xee2540c57d14fa 0x186c31d4a83870e) (w 0x10f4290862c950b 0x286a290c8ef1156 0xc0451489670486 0x25b42b8863a950f)) (q (w 0x12c3334a89841e 0x296a024c0490192 0xcbc50a40c98016 0x18be317833c8ccf) (w 0x1e9247bc8f709ed 0x2bc5154a5b89ce 0x2a3624a84f69517 0x2a3e12f8257041d)))))))) (q (q (q (q (q (q (q (w 0x2a462af85630c95 0x207a549c3011141 0xe245364a95892a 0xe1c22e4a6d8702) (w 0x150411f81e0952f 0x158428e423f8a8a 0xee401083b08a3b 0x2a6e1ba83b09533)) (q (w 0x23c627b88f10881 0x2a761c480f708b9 0x193254fc583130d 0xcbc3264aa18b0a) (w 0x3443d64aa38b0a 0x2a9e51c883a954b 0x26ec12e8255041d 0x6cc0fe4aa98b32))) (q (q (w 0x2aa62be8aa89557 0x159c1b486c90e35 0x2ab60f281fc8d93 0x84e1c381d90425) (w 0x1502557c4dd08b5 0x17fc52b4ab18afa 0x169c2d4852094af 0x2ace35d85218c1a)) (q (w 0x1832290c5210e15 0x176c4e74ab58be6 0x100422c8392956f 0x27409744598082) (w 0x12e41e484b49573 0x24400d807a896b 0x5e4374408f811e 0x136420a85148973)))) (q (q (q (w 0x2af620083989577 0x1f9255fc5690c71 0x29f2560c7dd0a9e 0x2402561c5fd0afa) (w 0x27ba480c46901ca 0x15ac2cf4037806e 0x13dc379844e93df 0x2b16074845e8de7)) (q (w 0x241202ec05d0dad 0x15243f34ac78ad2 0x2b2e06d88449593 0x2b363ee854b0fcd) (w 0x198633086c506d1 0x1b162b681c30a5d 0x167a567c51b0a5d 0x8441a04ad18846))) (q (q (w 0x108c28a421185ba 0x110256ac46715a7 0xa3a23bc47708f2 0x1142147c1ad035e) (w 0x13c3a5447981ae 0xd542068427074a 0x17d430643a586a6 0x1340b48a3095af)) (q (w 0x99c08c874b0f4a 0x40a518c851151e 0x2bc0bb849712d2 0x12542f08a3892d3) (w 0x2b6e056810295b3 0x2b760578497087d 0x17ec1ab835508f1 0x2b86496828095bf))))) (q (q (q (q (w 0x2b8e2ee80b512fa 0xc7c572c5850ca1 0x1e2c571883a95cf 0x9ac1ab82d505fa) (w 0x2ba642a8481119e 0x1224574891d0fe5 0x29ea48ec8550902 0xb5431f8ae98ae2)) (q (w 0x110c37886750502 0x2bae1a9835710a2 0x2144576cae7041d 0xbf40a4835100e6) (w 0x1e2c0cc811d023e 0x9ac57580a9016a 0x17542f5883b0fe6 0x121442a891d0b6a))) (q (q (w 0x175c306491d8902 0x17dc578c65715df 0x2bd615b87d895e7 0x1fca48ecaf31239) (w 0x155457a4af78566 0x2bee236883715f3 0x247442181a50a22 0x247640584850902)) (q (w 0xd440a4807315d9 0x47408f82f50342 0x110c05480af0f16 0xd4c1ab88510dce) (w 0x2bb62ed8481090a 0x52403985ff14f5 0xbd40d08351017e 0x12042428851023a)))) (q (q (q (w 0x1e940b18a2a80e7 0x17fc327830b0642 0x2bf605785db093e 0x1e2c57e891f10a9) (w 0x1204242848900e6 0x2bb44538adf107e 0x189c32040739076 0x1bc437386750cee)) (q (w 0xd5c41d80b30886 0x9ac2fb835906a6 0x1dac03987f30bba 0x143248fc80b123a) (w 0x20dc576c42308ce 0x18f42f488470a9e 0x190456f82d5107e 0x1bc43738675114e))) (q (q (w 0xd4c1ab80b30886 0x215441d8aff8bba 0x12042428489123e 0x24743b580730fe6) (w 0x24f441d40739016 0x202c2fb8073123b 0xa04056878a80e7 0x2c062fb891c923f)) (q (w 0x236c42a4b039016 0x18fc2da8ae8960b 0x2b9c42a8a0f0c7a 0x1cc4218b030cae) (w 0x1204242848910a2 0x2ba632e8b0080e7 0x2c062b4854f108d 0x212a583c65d1239)))))) (q (q (q (q (q (w 0x192c2fe8b098a92 0x83c585c8470b0a 0x18e416482250ad2 0x121424488510c7a) (w 0x6fc1444b0d8902 0x2c462ed883a961f 0x144a589cb0d10a9 0x11a422f4b15884e)) (q (w 0x1cec148883f018e 0x47c41c473b861e 0x23bc22180b50f16 0xd5c3d2873b0d56) (w 0x20842fb848706a6 0x120457f876b04d6 0x1cee4058489090a 0x11b458bc54f106d))) (q (q (w 0x1dac39d818f0a22 0x1224242848115fe 0x108c41b473b9016 0x211c39d87f29633) (w 0x17542f485eb1076 0x2ba44218b130b6a 0x1cc410880b10aa 0x2c6e34d880a9627)) (q (w 0x208458986590bae 0x230c41f407380e6 0x2bba461c35508d2 0x175c34d4aef8cb2) (w 0x230258ec6591627 0x2a22460c35706aa 0x2c7e30b885115ca 0x2c862c483830a81)))) (q (q (q (w 0x15444234b238bfa 0x17f42be864a964b 0x185c2a6884b164f 0x208457488429653) (w 0x18e2595c80b15d3 0x13444e04b2d9602 0x1c03a88b29383 0x1d642883510252)) (q (w 0x22fc22d809d1382 0x17fc480846909a6 0x4a404e88be9167 0x11a448088b30336) (w 0x63c09448b38bfe 0x106428749018336 0x14424e0c07509a2 0x24044e08b2f89aa))) (q (q (w 0x22ce23488b3086a 0x240405e8b2f0251 0x11a4459809906a2 0x1fcc46c88549167) (w 0x59445d82df1383 0x59618786c10d5e 0x59445d86591381 0x11420b2c30f0d5e)) (q (w 0xb2406d81650df6 0x63c3c5812b0f4a 0x17dc1ab83550336 0x1d20b2c8b3107e) (w 0x15543ec4075801a 0x107c20c80069383 0x112c25d88510a26 0x20fc0b2835706aa))))) (q (q (q (q (w 0x17dc59588211166 0x32597c0731016 0x12ec289841f0832 0xd5c42883550896) (w 0x20fc59783510bee 0x208459581651166 0x1d2459c80b00e6 0x145c42684db083e)) (q (w 0x18e203ac8510a22 0x153c58088470bd2 0x1d4597c46d106e 0x2a432c88550c2e) (w 0x20ec2ed84430c1a 0x59445986f511de 0x17dc039835306ae 0x1d6595880b1042))) (q (q (w 0x212c58085fd1551 0x15542a588550fb2 0x230c30687a50cb2 0x176c51c86e7114e) (w 0x13f4283883b106e 0x12342fb885108da 0x14bc0f7854282cb 0x146c2fe857d1046)) (q (w 0x1f6442585078bd2 0x153c2aa854b108e 0x135c32848b39602 0xb3c598c5831553) (w 0x2cce094812b001a 0x22cc41b84231292 0x196442a84ad0952 0x12a45994b3590a2)))) (q (q (q (w 0x234451c4b33895a 0x23462ed85f71182 0x2404052809d08bd 0x20fc26985ff0a2a) (w 0x2cde4a487a511a2 0x2ce6006800706a1 0x24b42224b3b8832 0x2cd43064b3d8502)) (q (w 0x2cac03a8b3582ca 0x1cc40585f71042 0x17a44f640759622 0x6d4595c84713db) (w 0xb8c42a82b70fb2 0x1bc433a88a30502 0xd5c13580b5088a 0x2bdc2ed848d06a6))) (q (q (w 0x1e2c09682c905a2 0x2bec20c8b36836b 0xd440da84ab000e 0x1e920dac48d10a2) (w 0x2aec222c83f11a2 0x2bd42aa883708c6 0x22cc25b4b3f834a 0x230c41b87a5022e)) (q (w 0x21440068b3f08da 0x230e04e883b091a 0xb8c59fc0b50501 0x12a425588550f16) (w 0x1b9c33a88a71186 0x9ac41d85db0de2 0x12341a98357087a 0x6d457b883b0bb6))))))) (q (q (q (q (q (q (w 0x73c11941b59076 0x111c3ec822f0626 0x1a5c12382630af6 0xaf4170859f0b2a) (w 0x4ac57183ef07ca 0x6343c584b30f4a 0xf0442787bf0332 0x9ac33b86f10d5e)) (q (w 0x2bc4373835906ae 0x20ec2ed848d1472 0x212a0e7c8430bee 0xe1c3ec822f8a9a) (w 0x17fc087846100d6 0x283c500423388d6 0x12ec0908ae7151e 0x20fc468844b0f4a))) (q (q (w 0x22cc41b81cf0466 0xacc3f98af110aa 0xd5404c80a5013a 0x229c2fb835710a2) (w 0x6d44218a390dce 0x8ce41d85db091a 0x112c25d8b2915e9 0x1a15ec35706aa)) (q (w 0x271409484e3095e 0x17fc08780c701ca 0x214415e883f08d6 0xeea15ec0610bee) (w 0x9c25983e5021a 0x20dc03082bd0276 0x19dc57888551166 0xd641ab826b039e)))) (q (q (q (w 0x229c37886af0bee 0x12344218a390dce 0x4b2086c83b0bb6 0x2bda09dc2c905ea) (w 0x6d41198351021a 0x6640c68128821b 0xe1c28d823e831b 0x20dc42588470c06)) (q (w 0x1f642aa854d0aa2 0x202c039810c836b 0x180c47e410d80ea 0x17a430b8b2c839f) (w 0x2bc42a78855108e 0x11a42358843106e 0x1d415b81b48467 0x1f642aa8b18857b))) (q (q (w 0xb860d28517056e 0xb82189c41f1675 0x16d446742e195f6 0x2b9c5758a0f088f) (w 0x21441aa88e30976 0x215446d87f306a6 0x2b0c1a747bf8cae 0x15c42a488a11096)) (q (w 0xbf4142863f108e 0x1efc05a878b0332 0x215446d87f304d6 0x183417088430cae) (w 0x214415e883f1076 0x43403a880b0bee 0x43632b8b0480eb 0x2c9203acb1100e9))))) (q (q (q (q (w 0x17ac15887d9158e 0x15443ec419985ee 0x211c170c2b1057b 0x108c5618a4c8f7f) (w 0x153441b884b109f 0x1f6457988430aaa 0x21544058851037e 0xac43ec48c38332)) (q (w 0x230e46187be91fb 0x19420dac2b10369 0xb9c095858509b6 0xa24164834305ea) (w 0x4ec521434390a2 0x9d4096812f151e 0x195c421834304e6 0x17b40da883f15ae))) (q (q (w 0x66442a88c30f7e 0x4ee0398b1110a2 0x229c23c81b5107d 0x2a441d84430dce) (w 0xd5c1aa8b110276 0x1d43b585f706a6 0x98c15c413b9016 0x195c42181951402)) (q (w 0x160c27486508333 0x15bc54c8a9a836b 0xd0e568842308ce 0x31c0688a5b0d69) (w 0x25a417247bf8c06 0x210c30a86b10f7e 0x212c13183870686 0x153c2a48855106e)))) (q (q (q (w 0xb04313883f0fb2 0x190456f8551036e 0x19d445386771222 0x2cc22186f10dce) (w 0xd5c4238b031076 0x17dc1e0835906a6 0x9ac19980750ed6 0x4ec3f985dd1016)) (q (w 0x283c551812a836f 0x17fc56382c905fa 0x195c42a85e90c2e 0xbec31d434390a2) (w 0xe5230ac5e90c2e 0x684052846515aa 0x15f4095812f1572 0x193c32583210b06))) (q (q (w 0xa42358c4d30bfe 0x1e941a780d10616 0x4aa461ca430342 0x1dac2fb88c30332) (w 0x66640587f304d6 0x66416a82f9123d 0x16cc33b86ab0d3e 0x185442a86b10c1e)) (q (w 0x29ec102825f0ada 0xd5c42885ff09a6 0x1d43b585f706b2 0x1fcc2ee880b04d6) (w 0x6dc1a188430276 0x15dc30a419980e6 0x17743128aa68c2b 0x230e320883a8d63)))))) (q (q (q (q (q (w 0x17a446182d5158d 0x23bc2d986b110aa 0x11e437d86f50cea 0xd5c1aa8199107e) (w 0x1d43b585f706b2 0x1fcc2ee880b04d6 0x17dc48e81b70276 0x196434d413b9016)) (q (w 0x6de1d28b188333 0x17dc09d8aef1041 0x1a6a1d2c8551016 0x185c4a646b18bb2) (w 0x1ac432e88431187 0xa2415d81bf108e 0x264410880b0606 0x233a04cc5eb0146))) (q (q (w 0x28e0958b330592 0x136c544832f163d 0x210c30b80a30242 0x28e2f588510cba) (w 0x2c0a090c76d0df5 0xe9403a80990146 0x266039813b1042 0x5ac06888a91075)) (q (w 0x28e08b87a5061e 0x1a9449b84431075 0x1e2c16c80ad0502 0x9ac1a983570146) (w 0x17dc04c87f30bba 0x208440580750ed6 0x22cc41b40998276 0x25343c540a388ce)))) (q (q (q (w 0x110c05980af0fe6 0x20fc23c86f511de 0xd5c1aa86170146 0x28e2ed85f706a6) (w 0x20fa095c5db0d35 0xb3c26d866f1452 0x4b40948175015e 0x145a15dc3550f16)) (q (w 0x1c20f892b0272 0x28c15d84ad109a 0x1dac03988511076 0x4ec410880b00ea) (w 0x1ce04c8351074a 0x2ba203ac65d1279 0x1ce405813b00e6 0x2f40a4801b021d))) (q (q (w 0x2660c5895c8037 0xa42051c0af0cdd 0x57209dc26b01a2 0x2d459e42bb865e) (w 0x125c1a983570bce 0x1ac64288720874b 0x1c8632d817109ed 0x193a189c8510625)) (q (w 0x2582168c2d1059e 0xc3c06d88bb0bf6 0x136c26987a5107e 0x1db625d835706aa) (w 0x4ba48fc1a10a25 0x1724219864f0642 0x10422f496185a2 0xe3c22e404188b6))))) (q (q (q (q (w 0x12a4094800b01e6 0x14ba1c7c009095a 0xdcc29949c58ad2 0x2b9e01f84609537) (w 0xd5c2f380b30885 0x107c0054ae986a6 0x144428b848507fa 0x2404070815c95d7)) (q (w 0x12345534b058012 0x2c7e132859c9633 0x1832592c2d90501 0x4b22d0c5f70b42) (w 0x211a596c61b0912 0x154417e8b33850a 0xadc24b87d90f16 0x176c4778a39091a))) (q (q (w 0x20da59dc65710aa 0x16ec58084610712 0x39c119863d0c7e 0xdd420b83ba8467) (w 0x249a580c0030016 0x11ac02c8b010712 0x12044598343106e 0xd0e32b885510a2)) (q (w 0x2c061358ae30f15 0x8cc3f982d505fa 0x215430b8343021a 0x17dc1ab812b0cae) (w 0x2082086c83b0bfe 0x17dc039810d160e 0x2c043f9410d9016 0x197441082f705fa)))) (q (q (q (w 0x8ce1ab82d50256 0x16d422584bb14f5 0x2cec2b888cf0dea 0x21441aa865d1042) (w 0x8cc49e863f06ae 0x98c50042338bee 0x2ca441087d9031a 0x6362fb860d0cba)) (q (w 0x634164813d0259 0x1b9c453844b0976 0x12044688aa70f4a 0xd5c1aa8233091a) (w 0x6362ed85f70012 0x17dc0c68af110a9 0x1cc086883b107e 0x160c328410d9016))) (q (q (w 0xbf451a8a38831b 0x25a437a878b11de 0x176c1a980d715be 0x8ce2fb8af110aa) (w 0x15c400584e314f5 0x233c2ff89050902 0x215417e88511256 0x8cc41f85f715e2)) (q (w 0x18ec2408a248687 0x1a3409982d50c7a 0x5dc24b80af0de2 0xd0c3c58b2d15ba) (w 0x13b4004811106a6 0x17dc41d8af110aa 0x20dc52b884a8267 0x2b7c41f854f0a92))))))))) (q (q (q (q (q (q (q (q (w 0x211c57486e7114e 0x16e42f585e90fe6 0x20ec57888550266 0x2c2a099c76b0bee) (w 0x197458143438ad2 0x202c08681331042 0x237c56f410d80e6 0x4ce1a98357015e)) (q (w 0x1442225c5e9157d 0x2c1246fc1a5165e 0x4b400582cf010e 0x1e9446f84810952) (w 0x1b9c25d88a71182 0x21441aa844311c6 0x2cb42fb835306ae 0x176c099876b0012))) (q (q (w 0x2d457b48df8f16 0x176c099876b11be 0x120459a48df8f16 0xaea512c5db0bee) (w 0x214242818f01c2 0xb244b6812d024e 0x2d43f9800910a2 0x17ac467878b1076)) (q (w 0x208451280b50fe6 0x176c099876b11be 0x216421883b0f16 0x153c58685e9108d) (w 0x108c20f88370016 0x1e940c785130832 0x1b9c25d88a71182 0x2894042844311c6)))) (q (q (q (w 0x4cc3b588df1042 0xd543c5883b0bb6 0x1cc1a9835710a2 0x434421880b0bee) (w 0x1634182863e810b 0x192c289812f0d62 0x1cec256876d05a2 0x17ac2f487f3108e)) (q (w 0x1cc00485b50b6e 0x43442180850336 0xaee40583330bb6 0x25dc3f9876d0685) (w 0x185c467894d0c72 0x21425688510576 0xaee405810d1086 0xadc3ec85511665))) (q (q (w 0x12b415d882105fa 0x20ec0868843010a 0x1fcc574883a8577 0x1bd44778617129a) (w 0x17dc1aa835708f2 0x21415d876b0687 0x21608688431016 0xaee24284d50251)) (q (w 0x572358caff0fe5 0x2c07982cf010e 0x14242548129025a 0x2415d8481071e) (w 0xaec1678a28810f 0x121c45f45098012 0x237e2ff8a868e77 0x49c41d8aff0fe6))))) (q (q (q (q (w 0x2cb415d80870a12 0x21e3b5800910a2 0x12b430b894d0d61 0x20fc043876b1076) (w 0x210c4058073010a 0x43442184d3021a 0x18fa043c085107e 0xe3c288450993ea)) (q (w 0x11a400488511202 0x11a407384d30e76 0x1cc042883f010e 0x2152042c10d1086) (w 0x21e4058085163a 0x252a1c7c26b0501 0x106c3fa46b1890a 0x2a39dc5170a22))) (q (q (w 0x12342558b37082a 0x69442886b10e76 0x20ec57c883708da 0x43c15980c28e77) (w 0x39c07084448187 0x1cec3c5849f0186 0x20dc02c846d1076 0xc00481a515f2)) (q (w 0x121424088d68187 0x1116099883a81c3 0xaec067473b8bae 0x384094873b107e) (w 0x30c3b580090f16 0x21442a80871042 0x202c039810d1086 0x2c2558aea819f)))) (q (q (q (w 0x1f6215dc8511576 0x1bec13186871462 0xd5c1aa8479069e 0x1cee16782c90bee) (w 0x4bc39d8909107d 0x1dac00480e10576 0xeca070c1a10186 0x2b521d9c41b06d6)) (q (w 0x3f40d0841b89a6 0x208406780e10186 0x210c0428855010e 0x386039880b021a) (w 0x684070811b0575 0x210c0438821019e 0x290a067c073021a 0x21445758a8f027a))) (q (q (w 0xd3a070c119032a 0x194416485150b22 0x1ac409684db0642 0x386004819501c2) (w 0x1a0c36981b70a19 0x69c3a5804f020e 0x58c24284810d62 0x1e9441b878b0252)) (q (w 0x134c2ff82d081fb 0x4bc39d883f0233 0x34407e81a10d62 0x2406780e10f4a) (w 0x21c41080c30ed6 0x434421808510aa 0x20fa067c80b00e6 0x4a4097873b09a6)))))) (q (q (q (q (q (w 0x212a070c4850a06 0x1224325857d0a96 0x20dc08c85ff025e 0x3f63b580e108e2) (w 0x234424684230a25 0x3f4233883f1076 0x1dac07087a50342 0x119c222883e81fb)) (q (w 0x20ec57e84708233 0x12242eb876b0232 0x38407e878b0252 0x1192070c76b10aa) (w 0x17fc4758961007a 0x52c2388a5b01e6 0x2442a80c301c2 0x136c58c851281e7))) (q (q (w 0x11e437a88ef0846 0x6540798467107e 0x30c3b580cf01c2 0x21542eb80871042) (w 0x17dc0868843010a 0xd5c1aa80730012 0xbd40a140739016 0xd0c42a40858342)) (q (w 0x1fcc04288210cb2 0x2c642218ae90152 0x1bd456b878b11de 0x20ec23c85db0266) (w 0xd5c1aa8467107e 0x202c2fb807306a6 0x30e26d8512810f 0x247432c88b310a9)))) (q (q (q (w 0x21c41b880b0bee 0x1fcc042878a819f 0x2ba424680a9015e 0xd4c1ab8aa70886) (w 0x98c52640e19076 0x152c3ec884b01e7 0x1bb436981b70aaa 0x21c41b807301c2)) (q (w 0x21e58880cf1042 0x2bec41085db0331 0x202c043876b1076 0x3862b488bc819f) (w 0x33c42a40fd8bd2 0x153c423816501fa 0x11b441b8afb1042 0x21e40580870ed6))) (q (q (w 0x202c0d281991041 0x8e42ca40cf8bb6 0xa142b4896d15a2 0x214421180cf10aa) (w 0x33c2aa8836819f 0xad441d80cf8fb2 0xd5c4d38102821b 0x1344d4411986a6)) (q (w 0x64c3c5874b015e 0x5841a983570312 0x19640708854825b 0x1e2c0d088210c1a) (w 0x1e940688119015e 0x17dc41d85db025a 0xb5431740e182c2 0xc3c32c81470b42))))) (q (q (q (q (w 0x6840cf88210ca6 0x46405480af0f16 0x202c0b0807301a2 0x2864410412d8bae) (w 0x17dc09687a5032a 0x14cc41d85d71016 0x15a442a856d0aca 0x3843ec81bf0a5e)) (q (w 0x17b4405810d0ed6 0x436269851081c3 0x20fa096c00b0625 0x1b444538479021a) (w 0xd5c1aa8517036e 0x1334096410d8bee 0x145c288841f0832 0x38604380e110a2))) (q (q (w 0x173c06f80b9014d 0xe241dc40b98b9a 0x2e605c835100b2 0x1ac486800b0731) (w 0x165406784cd080e 0x146c42885170a1a 0xdbc05c836b1076 0x149c03980870846)) (q (w 0x1004287413381c2 0x1ac05c80cf0732 0xec41dd803900c2 0x146c03984230266) (w 0x2e607080871076 0x212c05c854b106d 0x215205cc0e10a36 0xac418188210cb2)))) (q (q (q (w 0x2a405782890f16 0x34426a87a4819f 0x33c3378119107e 0x153428687d9037e) (w 0x152c41b84230c1a 0x173c2fb83550bb6 0x584070851b1096 0x17b405c876b021a)) (q (w 0x2e641d880b010e 0x33e231893f0015 0x1e92070c4d30a19 0x11e4460876b031e) (w 0x2362086c35706aa 0x208432c885512da 0x4ce428826304aa 0x159429f8aab0a49))) (q (q (w 0xd641a98ad10b3a 0x4cc306413d8846 0x4f458441338bee 0x1bd4389890d0266) (w 0x17dc2118517021a 0x2c2209ec2bd0bb2 0x108c09e883f1506 0xfac099859e827b)) (q (w 0x8421185d906ea 0x21c05c8847027a 0x2e442382bd1016 0x20fc06b84528267) (w 0x152425d884b070e 0x11c035876b0a1a 0x4cc15e83bb0762 0xd54211851702c2))))))) (q (q (q (q (q (q (w 0x2e442380871016 0x2e605c8847162e 0x20fa099c50b01e5 0x2bc05181190f7e) (w 0xd54256878b1076 0x28e40581611622 0x28c08cca1910a9 0x28e4058b110bee)) (q (w 0x2a0c41f88d11075 0x1dac0c7806b0f4a 0x1f6409988210146 0x15242a888371096) (w 0x142c24680870a9e 0x2412051c80b0172 0x167c2ca823912da 0x211c2f688510ad2))) (q (q (w 0x46405c850b0146 0x4ce4058b110bee 0x16fc2e282e713c5 0x15b44508a7b0b0a) (w 0xd34428859f0b3a 0x28c42381331042 0x2e4039850b0a02 0x262c45082d28147)) (q (w 0x97c54782e704e6 0x4ce039885104ae 0x101c09ec00b1671 0x21442cf859d07de) (w 0x13fc099814b88f6 0x155447e41338172 0x4cc28a8423106e 0x462099c0a3010e)))) (q (q (q (w 0x2a120b2c85112da 0x196442a81938ad2 0x95410781650c1a 0x17b42fb885104ba) (w 0x52c28a41659016 0x1064428812c8297 0x2c442518118825b 0x6661f2812c8233)) (q (w 0x28c04381650295 0x208408c81991622 0x2e440585f70266 0x5962be85948297) (w 0x212c42a81a78ad2 0x1f64306854d0cb2 0x208408c81990296 0x2c4440585f70266))) (q (q (w 0x1fd459c41338172 0x20dc42a89d909ae 0x1454306854f0cb2 0x17dc42881190332) (w 0xb8441041199622 0x28c09988470232 0x28e05c80871016 0x20fc3d280db08a9)) (q (w 0xd5c1aa89dd09b2 0x214409e40b98976 0x46405c85148233 0x8dc2cd40b98332) (w 0x4f603087368267 0x39c1c483b3019d 0x132c4a040cf80b2 0x6662a78b2a8297))))) (q (q (q (q (w 0xeec41f810d12a1 0x212c035890d1506 0x211c2a885490fb2 0x17dc42889ed0846) (w 0xdd2086c199106e 0x741d880c51256 0x212c41f8a83070e 0x211c3b5854908f2)) (q (w 0x20dc4f68423021a 0xb5431388550332 0x19dc140860f0c1a 0x1bc43738675114e) (w 0xd5c1aa80a90886 0x9ac2fb835906a6 0x7641d87f30bba 0x4241ba816113b1))) (q (q (w 0xe1c02380630762 0x1dac23c883f1506 0x110c3788687021a 0x17dc1a9835706aa) (w 0x1524425883b0bba 0x27b442385510fb2 0x3160cc88370846 0x4360cd84ad0285)) (q (w 0x2cc05a876b0f16 0x229c30b80c4836f 0xd5c0db84430dce 0x1fcc2ee807306a6) (w 0x21c051801d1076 0x2b84221401d9016 0x2082039c35306ae 0x12b417e85110eda)))) (q (q (q (w 0x2d43b5878b0336 0x7416a80730166 0x1774405826b010e 0x7641d80a30fe6) (w 0x31620f84ab0a2d 0x145c28884cd0259 0x1b9c45380b8825b 0x3140968b19094a)) (q (w 0x2d43b5878b034a 0x2e62ee85f70166 0x1cc37386270ced 0x196441080b90886) (w 0xd4c1ab801d10aa 0x9ac04385f706b2 0x28c3f985dd1016 0x17742fb860d1076))) (q (q (w 0x7640580a30fe6 0x21e266861d0915 0x28e1fe83ff0ca1 0x151a05cc5b30d55) (w 0x102062c603070e 0x10d40e7412d8866 0x10840388092836f 0x185c18189ec8577)) (q (w 0x212c3df896885a3 0x211c359854905ca 0x85441f8697106e 0x2b7c160819913da) (w 0x229c33b82d51222 0x1b9c039865d0cea 0x2cc49e86170de2 0xd4c1ab826b15d2)))))) (q (q (q (q (q (w 0x21542ed83c106b2 0x210c40585f715e2 0x15c47e4073803a 0x17ac11982f7158e) (w 0x2bc442a80730fe6 0x74421880b0bee 0x66632e860c80e7 0x210c40585f700e9)) (q (w 0x1cc4104075803a 0x105c2ce407380ea 0x1ce039883a80eb 0x165a119c1b30a61) (w 0x160c2ca42c18b0e 0xb960bc833c85c3 0x1672189c0590799 0xe5422d43438b06))) (q (q (w 0x211c2a88af4869b 0x2084039876b13da 0x195c42a86170cba 0xe92039c01d1086) (w 0xbdc3c587f304d6 0x215403982d505fa 0x202c32e86571042 0x2c6c41d801d1086)) (q (w 0xc4c1db401d9622 0x214453681191396 0x137422f4073803a 0x181c03983138866) (w 0xeea039c01d01d2 0x1ce0398353883a 0xd4421a81cf045d 0x1cc03580590fb2)))) (q (q (q (w 0x117a02cc01d01d2 0x15343ec40738866 0xe1c425822f855e 0x16400e8061076e) (w 0x155415787d880b3 0x20821d2c01d06b3 0x27321d9c65d055a 0xecc00e43c18c2e)) (q (w 0x1641ac88368767 0x108c0d34059803a 0x197432c884310aa 0x20dc2a6884b0c1a) (w 0x1f6415688210aaa 0xaa43f985dd055e 0x16441f801d0bea 0x69e21183ba80b3))) (q (q (w 0x20fc1acc5f51265 0x11ac1d288368843 0xe9602c85f5107e 0x20dc4e08a230039) (w 0x16602c884308da 0x2152222c5e911e5 0x17542eb852d0ad2 0xecc1d2851b0c1a)) (q (w 0x181c151405980b2 0x212c117801c874b 0x19741ac405980b2 0x7415782bc845f) (w 0x22fa02cc059108e 0x97456842bd886a 0x135c53444538ada 0x12a4251811908ab))))) (q (q (q (q (w 0x17a430086170c72 0x208432c88550ad2 0x72208cc01d055a 0x77c1a8421f843e) (w 0x212c1c389fd1396 0x155441b836f0a9a 0xabc3ec8551108e 0x210a1a8c059003a)) (q (w 0x108208cc3b30232 0x46415487f306a2 0xabc3ec8551108e 0xea45584119803a) (w 0x212c302851b0232 0x15442a68837108e 0x16415787d90aaa 0xcb41514059803a))) (q (q (w 0x2cc45741198c02 0xf1420c8a9e86a3 0x165c12b8a0e8753 0xa4a1d9c56913da) (w 0x343714421916e 0x1226439800b000e 0x282226ac32713c1 0x1366300825d126a)) (q (w 0x165a129c25304b5 0x18fc4bb858104aa 0x100c01c839884b7 0x25fa27fc3b10776) (w 0x140e24b897d02ce 0x19b2285c5fd0a81 0x17f42a3450f8c0a 0x72229fc57d0a4b)))) (q (q (q (w 0xc0c3c441c98052 0x6040b887408a8f 0x16860bf89648b23 0x1cc22ecc1951401) (w 0x34391462f892a 0x194e3bd80070016 0x52e25184330295 0x19b62e485c313a5)) (q (w 0xa42341c9351415 0x1aa406b85fb116e 0xb141074697914e 0x18f431c82250d63) (w 0x1b460b18ada8d67 0x1b4e2ff8433155d 0x14c2389c387138d 0x2acc19e472386c6))) (q (q (w 0x176c0ba82df0cb2 0x153c3e142df893e 0x1cc60ee89d4867b 0x1f3239dc5db0f89) (w 0x1604398474b8a9a 0x1eda3b6c5510f96 0x1e2e153877b8a9a 0x1e2c3e686050ed9)) (q (w 0x1f1a3b6c2a70f6e 0x295a3c5c5f514ae 0x1cec30647a58a36 0x1f2c28d878b0e77) (w 0x1f0c2a687cd0aa2 0x1e2e15387b70aaa 0x64c29781c3041d 0x1db43e7896d0ad2)))))))) (q (q (q (q (q (q (q (w 0x15443e5851b0bda 0xa9c3db854d0f9a 0x1efe42787c88edb 0x1f4432c86570f7a) (w 0x15543e187cf0eda 0xa9c3db854d0f9a 0x262c2e9476d8f16 0x1f6602681088f17)) (q (w 0x1f340df8569159d 0x17ac2a7854b0f96 0x17fc26989929017 0x17dc147830b1043) (w 0x2c00686b8906f 0x83a41fc0071077 0xa1c0e185810326 0x146c2b4852f0b2a))) (q (q (w 0x1f0c3e687cb0846 0x1edc2aa854d0aa2 0x213e2f587cf056a 0x202e2aa880b0f6d) (w 0x20dc14980d70f8d 0x20de2fb81af035a 0x1e6c2ff84d3150d 0x40c45780d10f8e)) (q (w 0x25343c08175015e 0x1ab434287cf0c2e 0x1eec4278761106e 0x1eda41bc7c50eda) (w 0x21462a8884f8562 0x70c107825715a1 0x18ec2e3861b0a5e 0xbdc2f587cf0ad2)))) (q (q (q (w 0x202c3e188370f7a 0x202c42887ca9017 0xa4a405c8370f7a 0x70c4cc483781ae) (w 0x1e6c1858a2690a3 0x1cea147ca65051e 0x1db43dd88b38bee 0x6bc0d6828e916f)) (q (w 0x1edc2a887ca851f 0x1ef417b82b113da 0x1f2430b88b70cba 0x17f44d9480b9016) (w 0x146c52a48b78afa 0x23061f58372917b 0x234632a85c908c9 0x6bc2f084290b65))) (q (q (w 0x14f43e645b38362 0x1f42475c57b0afa 0x1db43dd880b163a 0x23f62fe864e91e7) (w 0x213a480c4070015 0x213e47987bd0aaa 0x1efa48ec40f09f5 0x17dc3e7860d0cae)) (q (w 0x1f442eb876d0f76 0x1f0c47987bd1016 0xac43de476d909e 0x1db43a547bf91e6) (w 0x1f2a3a5c7bf0f6e 0x195c3e4476d8a92 0x1d62c180748f7f 0x1832405c4231291))))) (q (q (q (q (w 0x76c1c9484f8cae 0x167428585430832 0x1ef42fe857d1586 0x1f2c306851b0cb2) (w 0x15542a787cd0f6e 0x11243e787c30a96 0x1ee42f1884f0f92 0x6b441b484f8e96)) (q (w 0x178c3064837835e 0x202a479c74b0f72 0x23cc32b87c908da 0x6b414980db0f36) (w 0x9fa405c84f035e 0x24a42d9860d0c4e 0x6ac0d7880b0d56 0x1f143a587b90bc6))) (q (q (w 0x189e15687bc8b67 0x1ee42f1860d0cb2 0x16ce2d987bb0e96 0x24dc22086250c19) (w 0x268434f86a50cee 0x10a42d987610166 0x6c40d785e30f8a 0x1ef22d9c74b0f72)) (q (w 0x1672312c65d11da 0x22dc2be832b09b2 0x18943e484230f9e 0x153c2a487c30f9a) (w 0x20dc3dd85b30fa2 0x1ee42f3860d0d52 0x112c3e544d98e96 0x1eda405c60f0fa2)))) (q (q (q (w 0x123440584d90aa2 0x19dc2d980b30882 0x1ee42f381b1035e 0x26ba26cc4290e96) (w 0x146c31c852d091a 0x1f2c3e685e90ad2 0x1ee42f385510a9a 0x16cc3e888378e96)) (q (w 0x6c40d786770c1e 0x10a43a587b90bce 0x1eec19a8974909f 0x6b415b82af0f7a) (w 0x8c2476c74b0f72 0x11b40d3423188da 0x153c3e188f380d6 0x110c24683631016))) (q (q (w 0x1d2c3dc85e70882 0x1f2c2b4825a9017 0x1f0c2a5854f0f9a 0x1e040cd84ad0462) (w 0x19743e4880b016a 0x213c3db82b70f7a 0x19dc2d987d10f9e 0x1ee42f381b1035e)) (q (w 0x13643b084290e96 0x8c419e87ca89b3 0x110405a8780867b 0x1ee42f3848d095a) (w 0x136439d480b8e96 0x1ee42f3860c89b3 0x185c41b484f8e96 0x1eda49fc2b70f6e)))))) (q (q (q (q (q (w 0x66c19e4941856e 0x1f2430b89ed1016 0x24fc3de433d8cba 0x2d416a8781067a) (w 0x2684141827f0ec2 0x6bc26c869f109e 0x10a42d987d10356 0xcf63a587b90bce)) (q (w 0x13662a889ed0f95 0xb5426c88ed0f6d 0x6bc4d0827f0ec2 0x1d2c3dc85e70356) (w 0x19d433b860f0c1a 0xcf437886e70d5e 0x16cc3e881b1035e 0x1d2c3dc85e70852))) (q (q (w 0x1e04256863c867b 0xa0c13f80b505aa 0x1ee42f381ab035e 0x161450744d98e96) (w 0x185c1d989ed0b67 0x197431343b38f9e 0x1cc630287308c4f 0x110219ec33d0f89)) (q (w 0x17d419e480b925a 0x213e24a8670867b 0x66c265801b1075 0xcf43e387cf095a) (w 0x20ee3e7883e8037 0x1f1c2a48a570f99 0x16e42a787c3067a 0xeda41fc5e90f96)))) (q (q (q (w 0x6da030c36f00c2 0x10cc48041b781be 0xdc0e7845d124e 0x1840db86b901ce) (w 0x180c28d83870a82 0x18619e87c70f9e 0x3a43dd85f70525 0x1f1c0d781ad018e)) (q (w 0x142400d46b9867a 0x117c256819b09a2 0x2d42df85c90f02 0xcf43e387c509b2) (w 0x6ac13f82d50506 0x6bc3a587b90bba 0x1f2c03087c28037 0x1864a085510aaa))) (q (q (w 0x20ec284c56f1209 0x16142c184dd141e 0x1f1c3e789b31452 0xadc3bd48ed867a) (w 0x1f22030c0610f9a 0x1aac494801b0332 0x17740d685f712ea 0x20ea3bdc74b0f72)) (q (w 0xcac27186b307ca 0x1a0c32584dd0436 0x1f3430b857d116e 0x1f1c30387cf0be6) (w 0x1c544754901867a 0x134c34f83770c96 0x1f2430b801b13f6 0x181c480873b0c4e))))) (q (q (q (q (w 0x6c40d6877b0f76 0x1ef441f833d0f8e 0x20843e4401b80c2 0x189e19e87c70cba) (w 0x1f14352870d0dd1 0xb544bb827f0f02 0x20ec0b8856f120a 0x13743cd85850f92)) (q (w 0x289c4d984d309c6 0x6ac3e781af0bfe 0x1ee42ee833d0f8e 0x20fc25d86270e96) (w 0x1843de801b0616 0x1f1c00d830b1452 0x28f4476401b867a 0x1f3c32e87bd0bfe))) (q (q (w 0x432030c33d0f8e 0x186c30c87811572 0x1f243e284d9016a 0x2a416a860d00c2) (w 0x17dc494828304fe 0x39435c87bb0d56 0x6bc41f801b01d2 0x177419e87c70356)) (q (w 0x1f2a00dc74b0f72 0x19743de83b30a9e 0x11ac3e184690f92 0x18619e87c70036) (w 0x16e432584570a15 0xcf43e389010afa 0x1f342fb87bb0be2 0x6e00d86170be6)))) (q (q (q (w 0x1832086c02906e5 0x1ee42ee80610036 0x26843e2401b8e96 0x1a0a030c74b0f72) (w 0x18e43e785710afa 0x110424685f30f9a 0x1d2c3dc85dd0166 0x1a9449b85a90f8a)) (q (w 0x17dc3dd861700c2 0x288226cc01b0ec2 0x20dc3db84d90b72 0x18435289370f8a) (w 0x17cc3dd87cd0c2e 0x1cec2f885a90bee 0x1eda26cc01b0ec2 0x153c2a887c30426))) (q (q (w 0x18fa313c33d0f8e 0x24d44bb86b98ae2 0x12b42698a290656 0x1ba619e87c70f9e) (w 0x1ef43e683b30ed9 0x1ba43e4865d0c4a 0x23a403044d989b2 0x13643dd85f7051e)) (q (w 0x6c3b0833d0f8e 0x14f41cf87c280c3 0x15c43e68ad10be6 0x42419c82470afa) (w 0x24d43de82d902ea 0x15ec2d187bb139a 0x134c4c9864b0616 0x1c540d887cf035a))))))) (q (q (q (q (w 0xa0c35286850d3e 0x1d840308781015a 0x1ee40d785dd0036 0x1f1c2ff81ab0e96) (w 0x208a0d8c617067a 0x153c3e687cb0ad2 0x1d0c3db82650a96 0x5dc084804f00a2)) (q (w 0x177414186a50d0a 0x1e0405681ab035e 0x1f243a587b900c2 0x13e00d87610362) (w 0x1f2c2d186270f75 0x6b445b87a50616 0x13c3e1833d0f8e 0x1ee40308781015a))) (q (q (w 0x6c3b081ab0e96 0x19741d987bc8037 0x17cc2a4860d0f96 0x1ee42ee801b0f9a) (w 0x6e0d887c90e96 0x1452027c46b039d 0x24aa028c1a3084e 0x6c3e8406185fa)) (q (w 0x1edc2aa87c28037 0x1f2c51187a50347 0x17cc3dd87cd0c4e 0xcf43e389330bee) (w 0x6c32c874b0f72 0x22cc15687ba8363 0xe520e7c1b10f7a 0x1b4c096864b0afa)))) (q (q (q (w 0x277420f883b0c3a 0x6942348ad50a2a 0x73c32b87c909a6 0x17fc0d887bd0036) (w 0x168a0e7c33d0f8e 0x273432787bb0616 0x1d2c3dc81ab035a 0xcf43e384d30bfe)) (q (w 0xd3c10e852e851f 0x1f3c53d856d04be 0x1ef419e87c70bfe 0x168c3dd43398362) (w 0x171c19c830b063a 0x153c3e5828f0b6e 0x2b543e187c50166 0x1f1c0d581ad09a6))) (q (q (w 0x1d840d887bd067a 0xa3e3a587b9039e 0xd3c24c89d10f01 0x193c101825f0c1e) (w 0x6ac3e781af14f6 0x1ee419e87c70bfe 0x22cc3dd831d0e96 0x6c14787c90cae)) (w 0xd7c1b10f7a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,657604719426961424),(13,1015843),(14,1491011),(27,1108012517093875847),(32,9076798002144061571207),(34,64987179143083960426365063),(36,8052809884763821792955880461033497),(37,10330559509787811454981),(39,8523364151435908554902),(40,1013431976445812881),(43,8412530502476195242009),(44,1253443),(46,50780529785106249844572200),(48,139101979811997),(57,9076798003793396162710),(58,13893181616),(66,68010194790009567702106260),(67,1013430877135978650),(69,113260906021007),(71,515044718053547161499015979150),(74,129660319644891343849947155),(76,65289410566464070132859025),(81,14027448510),(92,93998484012079937745469490),(97,1013430876397371551),(98,1071983719337238694),(100,70730204155725630730969234),(101,11437512784544503373843),(103,579425157690738635072842440839),(112,1013430876934693072),(121,127007553233065),(126,16980418780),(127,12544348967910376710164),(134,112163609419941),(140,824256599485046934),(144,12654997893409333985302),(149,8590630967),(150,9076798003793396162695),(153,1071986467646464175),(157,93696104730988573517668377),(158,8449622214435878936709),(165,1139534415481462938),(172,67101249760377172994998414),(178,15839584464),(195,9076797989497865494685),(198,14899863742),(200,869299194304913553),(201,1139544861512794299),(204,64878971461697),(209,13423149091),(211,1013428676904648840),(215,14899478563),(216,532515),(218,13893091487),(219,8523368657784314994835),(220,6863004042621361627236),(228,887308094182588581),(231,1253411),(233,10847144907794660253702),(256,14794766160564486242338),(264,7708107969703015840630590578991136),(265,1040449724912951465),(269,15973613741),(271,810740302977540228),(279,53332152950837),(280,1013430875927609497),(281,129757741613093),(287,74357461319984127709347974),(297,1053948428160475305),(301,76473266007797407371567261),(318,1387141674136010772),(322,139103590645948),(326,1396149973036613654),(327,15100805155),(330,6715317457704702353462),(336,105014636109975),(349,7563957791726800871560),(350,1013428677843796115),(351,262462633466178950501803245598),(352,129756265054383),(357,74357940935336641697374386),(360,139103590326429),(367,37782658488101757654376473),(368,15839396047),(370,96718788372538105765789725),(371,1053948428361834670),(374,1053946228801650845),(377,287228385649131817761157406740),(384,16980025517),(393,1108005919353659542),(395,14757679017633627095070),(414,712739),(417,13960339632),(422,4990042282019735149658621567631494),(424,84628017489329076144701465),(425,972890232944361608),(428,8590647349),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(436,11953940561512800755716),(441,112163609419908),(442,125358017388676),(447,12027736546106405347334),(455,11363716799950899027988),(457,963883583378350214),(458,1035941177416278150),(459,1035945575462789254),(460,1035945575865442438),(466,7932955736241568268438),(468,1135035764260479183),(480,1139534415212847287),(481,15053020595190753755202),(483,112709740839044),(486,113809252466820),(489,120406322233476),(490,8523409190730717143175),(492,7708157487304587255841587886432333),(496,128452353245149422426816524),(525,123709488177312),(528,846844682976075229384914812950),(533,12544308438262912557124),(534,2150145892881844370974053398265860),(540,119861130453138),(543,1531274456545656852),(546,139103590695108),(547,139104798605500),(549,139105000005852),(550,1540282755446259734),(553,1031448023216267433),(554,139104731537615),(556,122608969900183),(558,999917878962077846),(561,1013428127551529110),(571,12544308439912179998740),(572,103367511400510442147602457),(580,119860593524820),(602,138553499295900),(604,106390194929471083625586717),(606,106390194929469984516341791),(612,262472003637517751443241058334),(618,9224218816401206665373),(623,1139531116677685405),(639,72241804197143180798927044),(641,316941969976553742040918384669),(643,1139540463600836777),(644,139104597156028),(645,130857387704518),(647,75566866777478066511241399),(654,15436906723),(656,106692426510487626187505749),(658,130857387475110),(664,129757741613220),(666,130857387319462),(671,15503769766),(675,9334917296341484306460),(691,1639370194458083372),(700,1135037413527748780),(712,711647912471830561),(720,711652310518341665),(721,2287643992259098345492),(722,139104060145843),(729,1139542113069310141),(748,1013416031648350367),(778,139103590424749),(784,74357940935341590908985522),(791,1032480683002443306715641839676),(799,139104060407996),(800,11363577188362450542617),(808,15973728446),(809,981897982155882520),(816,2028429149014349121198275170451460),(817,15385107025613780828180),(818,14352044302795457003554),(819,1108007565869285535),(820,4722929479555867885597),(821,15089733908562725355524),(822,123709219651743),(823,26297272838392927807021076),(824,38690238328064459967733780),(825,9298230998519090905260),(826,3547445),(827,124826092412252981700476978),(828,3350793),(829,14352044320389790793794),(832,3449113),(833,1139541563313414316),(834,3514649),(835,3547417),(836,3219739),(837,3350811),(838,3547421),(839,3547423),(841,14499618272979467206722),(842,14610298719827390726178),(843,15237433991081979469849),(844,2150158270771006118241827568320546),(845,8590884919),(846,3285317),(848,2531609),(849,67102393593621030745907350),(851,135255434215590),(852,3383607),(855,3547447),(856,1053947328850149548),(857,76473782561669116780339374),(858,9076838537839242715286),(859,3350847),(860,139102986404013),(864,3547457),(865,3285329),(866,1099004218327867565),(867,2150183033198643116711202311913476),(868,32946918275626545650696196),(869,3318087),(871,3318097),(872,10330415389101976133654),(873,120411020517574),(874,80273342496875),(875,756685010740740136),(876,14610298737421724516418),(877,131407344517292),(878,1026900988382969956),(879,900800198816596040),(880,262470492148165809933201719312),(881,80273342496852),(882,981897982156210240),(885,10330361346455935041553),(887,74357940935341591244529842),(889,2596440612436604691929739217338390),(892,3514711),(898,1134987379439861884),(902,3514721),(903,963850593599782998),(905,9076838541687533412518),(907,3481959),(910,819735405523927094),(911,1035908187637710950),(912,106390084249006641838039071),(913,129757741350981),(914,9297978755151536250903),(915,9224227824150620070042),(916,1008886589873487968),(917,810728206269186100),(918,37782068178780599932592157),(919,1134992872366907445),(920,1071983720276615343),(921,15302459433),(923,8449622214435878797445),(925,8590901283),(933,1482787),(934,1040455772025577638),(965,74357940935336640959070380),(978,127008962699465),(979,711649014467035166),(991,123153960378403),(992,626466878999079603339101806748),(1004,10330361346455935025169),(1005,130857253478605),(1018,1053966022829768839),(1029,11400610305692517679124),(1030,1867893),(1041,15839584432),(1052,76473634888614243275817118),(1053,119860593524771),(1054,125357748830262),(1056,15302459476),(1058,1540282755446382614),(1060,16913301621),(1062,123709823844559),(1063,38690238350582458104586260),(1064,1139536614974202029),(1065,15302295669),(1067,125357748813876),(1102,12618104422856248696854),(1103,5071211539351523602910608021061799),(1104,128655814025388),(1105,1387138925356941332),(1106,972895731106570438),(1107,3383639),(1108,292179541232660548004851425302),(1109,3416445),(1110,2596457951153752739105010149195808),(1111,10330568524683647590420),(1112,15973728467),(1113,8590385187),(1114,2810137),(1115,16980435134),(1116,11437512784544503603222),(1117,11437373172956055117855),(1118,9076870067985376272585),(1119,1013428677844287638),(1120,130305551278212),(1121,139103321890973),(1122,93091568025196665124397081),(1123,126456656355462),(1124,1067452076055625780),(1125,130300450209876),(1126,84116934918184),(1127,139104597278908),(1128,74357719556396108056346774),(1129,28412966809694825110355993),(1130,9298023808193998979227),(1131,1013431976714764489),(1132,139102986404021),(1133,139102986444981),(1134,559606929959856526646206447656),(1135,9335106465670058385567),(1136,2393611563732978195513216317554708),(1137,3468379745758919294996),(1138,3121461),(1139,76171551115762211568451614),(1140,2548021),(1143,3416405),(1144,2596435660676447550407540109213716),(1145,1013420430231675033),(1146,35187996295192),(1147,11843386209406458495008),(1148,2596435651003860257737006890876948),(1149,702645658804617244),(1150,137454457438398),(1151,3449173),(1153,99510097608728),(1154,139104597409980),(1155,869298093987987519),(1156,1013428127148458119),(1157,125359358795872),(1158,1013428676904665224),(1159,8006589573650897764380),(1160,11363577185613537116185),(1161,9335178535360133603504),(1162,968384434159108228),(1163,15839133871),(1164,139103590285487),(1165,8590901349),(1166,106390194929469983308382225),(1167,8302034753246813757597),(1168,1139548159443640477),(1169,11806776465076047446048),(1170,8590385205),(1172,3416373),(1173,139101979771037),(1174,2793781),(1175,25692699239112873404039188),(1176,1071983718196240553),(1177,8590901301),(1178,128655679742124),(1179,3514709),(1180,7895931627206777421888),(1181,725165861937872960),(1182,8590901333),(1185,8590647381),(1186,9335065933273479381197),(1187,126034796722293547827896340),(1190,1139548159779184797),(1191,130855844028613),(1192,70730462455180858096132256),(1193,9224371956933029240979),(1194,139102180974761),(1195,2287643992258964013076),(1196,316950433490362739825284718617),(1197,2596457951153752716569418014277668),(1198,65289410570967669760229521),(1199,14056941434712359321636),(1201,11363716812595618291732),(1203,139104731644126),(1205,38690238328064460303278105),(1206,1139539361270243502),(1207,126035239624324992524320828),(1208,968373436358566035),(1209,9335151505515361181892),(1211,1139539361270186141),(1212,11474406286437630132246),(1213,76473634987712128990462130),(1214,12544222866021097578525),(1216,12617996332616766767159),(1217,869299193499615293),(1218,1071976571437711533),(1219,9298230998519091167436),(1220,100067437764742),(1221,16845750444),(1222,8117414155484147056661),(1223,810733700538114069),(1224,3121493),(1225,139104731513022),(1226,940873120095352198416701169733),(1227,8634116660276118233255),(1229,3894668353094870811594667575279641),(1230,38690238449674296438202388),(1231,7084401004151520624668),(1233,11437373174605322436639),(1234,2793753),(1237,287229897544375165541547163668),(1238,1108016364915245215),(1240,12544348966810663755796),(1241,139104731644094),(1242,6715326459403781218327),(1243,74357719556380712880103558),(1244,7674624745369370738828),(1245,1108016365116547231),(1246,8523260544995784310824),(1247,7084252354570109820981),(1249,15973589168),(1250,1139544861513105572),(1252,9076811514592278274246),(1253,972895730301067411),(1255,292188911588520833979833827348),(1256,1053948428361777309),(1259,12581210930860203229206),(1261,103065538357668497993728060),(1262,1013428677844263072),(1263,8302021240249377882269),(1266,9076811512942943682758),(1267,125354526449688),(1268,15436677161),(1269,2064501),(1270,139105000005820),(1271,125908041703600),(1272,67102393539577835217404039),(1273,2596457951153752788644606385995844),(1275,130856984846512),(1276,130857387704486),(1277,1013428677844189334),(1279,67102393539577835217404049),(1281,125357210992681),(1282,8523368653936024158343),(1283,138553767559292),(1286,1099004218328064201),(1287,1139539361538744494),(1288,12544348966810663952413),(1289,1108016365720871110),(1290,135254829940908),(1291,9298194926832661831741),(1292,68727396532289),(1293,9076852048635373125791),(1294,1040457420756091049),(1295,9076870067985174683817),(1296,1108012517094252713),(1297,127008962437289),(1299,139102650876063),(1300,139103120842942),(1301,2352987320682783589940046306942996),(1302,139102650900639),(1303,887303695062114436),(1305,62871559003799854209179781),(1307,114852675792886372512571451),(1309,139104597016749),(1311,1139545960554619039),(1312,1139542110049312935),(1313,869298093987979421),(1314,869298644079050780),(1315,139102650818719),(1316,1135029716073283614),(1317,138547122937940),(1318,15503851696),(1319,139104060186805),(1320,9335043396581295685780),(1321,15503966398),(1323,127008761372873),(1324,1004420926617862174),(1326,96718788498638895130607647),(1327,8634103167071704154212),(1328,138551351058529),(1329,127008023060646),(1331,105561774104660),(1333,1008928926910218396),(1334,70730204196258027646017668),(1335,1108012517094252719),(1336,125358687567913),(1337,981902380337037398),(1338,1108016365452378302),(1339,1040453574143320232),(1340,9335160515463126376629),(1341,1108014166093340844),(1342,1108016365921902769),(1343,15503827120),(1344,1108014166697418945),(1348,76473782561669114498556078),(1349,2352987320682783589940046306975769),(1350,106390195055573523063545888),(1351,128655813984433),(1352,16510705886),(1353,1139539361538760885),(1354,9297978721614351212598),(1355,8523395679932774949014),(1356,972891882211819653),(1357,73752924623203818026598532),(1358,8191327264457543311495),(1360,137455463809199),(1361,137455463686303),(1362,7895918079571503816727),(1364,130856984895678),(1366,569507430690105025281710424198),(1368,135255434215622),(1370,8590884967),(1371,35666780080896418227863572),(1374,1035950524204638342),(1376,125357748715560),(1377,128658364178609),(1378,74357129233564152391721113),(1380,126455112310824),(1381,12617996332616766644255),(1382,126457260343336),(1383,1099008066954502308),(1384,129757473218736),(1385,1013431976446206112),(1387,8590884951),(1388,1531292599292960835),(1392,12581201908815595192340),(1393,29319587441475446460792861),(1394,14899724463),(1395,74356907868128918665224327),(1398,1013431976714756297),(1399,8389574721),(1400,8389574753),(1401,8389402679),(1415,73752924452054386326446228),(1417,8590958647),(1418,1013431976714305681),(1422,8389140535),(1423,130855843733649),(1424,1108012517094449353),(1425,127008761307337),(1426,93091568047714663261249556),(1427,16779108574),(1432,15101190334),(1439,93091568137790504300855325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080701,get4 s2080701 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080701 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187c3218a8f1385 0x20ec0d887bd0f9e 0x1f1c0d784dd09c6 0x2ad43e641af867a) (w 0xc740d7864d0afa 0x1f2432b88b30f76 0x1ef400d85dd051e 0xcf43e385ff0362)) (q (w 0x2ad20d7c74b0f72 0x15f43e487cd0cae 0x1774327864d09a6 0xcf43e385ff0036) (w 0x1efa147c74b0f72 0x2b43c0860d0342 0xc743dd85f70b46 0x17740d581ad0616))) (q (q (w 0x167a0d5c74b0f72 0x160c41d841f0ae6 0x17fc2698a7b0ca2 0x2a3c30e833d0f8e) (w 0x6bc0d5828f0c3e 0x1f3c00d81cf0ec2 0x68a0d6c1b10f7a 0x1eec3e68a571442)) (q (w 0x1f1c2ff85f70be6 0x1f2432b873b067a 0x6ac14785c7035a 0x6c0e78761035e) (w 0x1daa00dc1b10f7a 0x11ac0db405980b2 0x6ae23683d48347 0x4f20c9c5e90325)))) (q (q (q (w 0x17fc35a413d88da 0x6be2fd8478835b 0xea2067c46b019d 0x17d40cc41b187a2) (w 0x73e2f38946836f 0x2a02147c60114f1 0x17d455b43398bfa 0xea6171872c867b)) (q (w 0xf621d9c5eb1511 0x17fc44f43d58bc2 0x11e62ef852087b3 0xce2210c5fb0841) (w 0x126c1ea43398796 0x15342a8888c8797 0x1266406860c87ab 0x2b32064c00d0191))) (q (q (w 0x6c33044d993d2 0x1104496827c8a43 0x18e431d848d05aa 0x186425389208b47) (w 0x1896367871a8c1f 0x1082313c3eb0c7d 0x432210c6a9114e 0x108c238410d87d2)) (q (w 0x28fa321c5110a26 0x22d444e46618c02 0x26444d846b58206 0x17842d785b10c62) (w 0x1ba606b81048d9f 0x297a38ac61711f9 0x18042e9471b9122 0x12a438d472d8c2e))))) (q (q (q (q (w 0x1acc50a473b8946 0x13344b38585044a 0x233c31c856f0e36 0x185c44884550e76) (w 0x134c23480508e77 0x1d0e38084c680a3 0x10cc232474b8d26 0x124421e47618bfe)) (q (w 0x6c33585210786 0x36413782928a43 0x126c4ca843c81b3 0x204a3b5c8ab11de) (w 0x144a3b6c5f50bee 0x18c23bdc41f0956 0x88c358478185ba 0x5640a081430482))) (q (q (w 0xe422e414382b6 0xe1c4e44159806a 0x130c22742238c06 0x6c00046b181a6) (w 0x10b600d842c8003 0x1a52335c01b0cd5 0x6c33246958036 0x80600d82008ccb)) (q (w 0x12234cc01b0d31 0x6c15f40498036 0xafe23d84ea8037 0x1e6e40b85491031) (w 0x93e370824f0d31 0x1ede2fd80d70d69 0x34003800b0e51 0x10742ca47b99112)))) (q (q (q (w 0x19ac1e147bb8ade 0x1efe2a487788f7b 0x117a3e1c19d069d 0x1f1621a860701de) (w 0x108c3e3c5690b3d 0x189e1f486268f93 0x18ec31f86190965 0x16ce2d989b28f97)) (q (w 0x2cc3e6c0ad0f1d 0x7160e285308f9f 0x5ac3e8c0d30d69 0x2086235895c901b) (w 0x20de2f382d9167d 0xa42390c4950e41 0x20ee13585fb01ae 0x165241fc2630fd5))) (q (q (w 0x227e2ae855f0846 0x287a459c5fd1521 0x10c2a048b58c0a 0x153441f48eb8a86) (w 0x23b60b48106907f 0x412480c0b30209 0x1a1436849278d0e 0x9c1b9493f8d4a)) (q (w 0x251e2fe864c9283 0x225c1a2855f0ac6 0x16c40d7483f907e 0x176c43949498526) (w 0x72429648738c1a 0x1554432494b8a5e 0x2574212859492bb 0x9a43f5855d0abe)))))) (q (q (q (q (q (w 0x81e41f820b040e 0x43c05e80b706b9 0x136c44440bd832e 0x6e4297410f8662) (w 0x1574106820b1122 0x157c45a41b98ac2 0x17540dc42698ac2 0x24cc306891b100a)) (q (w 0x1fae134881c8bab 0x15842af804313f1 0x222432e85d4916b 0x20cc459820709a6) (w 0xe4c3f585f7107e 0xf4610383d1116a 0x15862b0855f0a15 0xe1c43f85fb10e5))) (q (q (w 0x15841e88269103a 0x43c4a343d1840e 0x157c2b183d10cba 0x20fc419820d0416) (w 0x43e10382691166 0x225c105c5f31265 0x17b40dc420d821e 0x83440285491122)) (q (w 0x21920dcc10f112e 0x1974444889f0a96 0x225c41f88330372 0x19c1dc410f821e) (w 0x836020834c8373 0x6e2134c2dd0d31 0x43c10341b988d6 0x81e0bf833e821f)))) (q (q (q (w 0xd3630884910c59 0xe521e8c04315cd 0x12544b545618086 0x175647b83408ac7) (w 0x165a01ec03d0729 0x43e087855d0abe 0x19aa2aec6650e31 0x2522066c0cd01aa)) (q (w 0xbe06b8031005e 0x572018c2c30225 0x16c44be408b8116 0x35633a88ef106e) (w 0x1142089c4db0cc1 0x336066866b06fa 0x57401d823d03c5 0xb0e0c48119065a))) (q (q (w 0x22143cb88c31131 0x1e1c08c877e8abf 0x17ac300873a8ccb 0x1a6640b88831126) (w 0xe62161c4db0585 0xed4048840500fe 0xed4211846e8e33 0xcb4328473b876e)) (q (w 0x151e17b85468fd7 0x5cc0b480310129 0x19ac02980cb04de 0xbc1e1868b0cf2) (w 0x11dc1ee836506ce 0x110422188af0dd2 0x10a40d783f90bb6 0xbe2fa80d7113a))))) (q (q (q (q (w 0xc60d084ad0c85 0x1e8a04ac3210e29 0x1b1a065c8090cc2 0x4141fc8015073a) (w 0xf7444e847708a2 0xd9621484410886 0x61fc80010e85 0xa8a1b3c00d0e55)) (q (w 0xbe450a439d8c02 0x2c1b34187830e 0xaa440a4367800e 0x11de21183b08787) (w 0x1ffa335c4cd0ca5 0x207a345c80701fa 0x77c2a246c7854a 0x156c2ac86768e2b))) (q (q (w 0x15f428d850a8ab3 0x220c08987b08ab7 0xde41b44743902e 0x1bf437f867b0d3a) (w 0x8c21bcc3dd0942 0x43c34142318336 0x19ee08789348943 0x1a52341c5690a61)) (q (w 0x20b234ec30d0622 0x6da37ec83501fa 0xec0f146ff8bb6 0x259c16286da900b) (w 0x14b410e85c1142a 0x27b42b485e90d06 0x195236dc10f0c2e 0x2b4a40ec15d0812)))) (q (q (q (w 0x12b4118483388da 0x8e011821e8463 0x87e300831d1325 0x251a41fc817105a) (w 0x24ec41948658afa 0x1da43c4882b104a 0x17f428d86a690e7 0x180418e864e90ff)) (q (w 0x224632187749113 0x128c254845506cd 0xd9e08787fd0d16 0x1dd2345c4030b29) (w 0x87c3f843c38786 0x171c29648978fde 0x1ffc43f8800913f 0x17f42be89669167))) (q (q (w 0x23de28d852c916b 0x1ffc40088c90bd2 0x228608788a0926b 0x2542107c10f041d) (w 0x43c339493b821e 0x252608789768ce7 0xb9a176c10f05d9 0x43c4e842e7821e)) (q (w 0x2576087898692a3 0x25b24b0c10f141d 0x43c50d4965821e 0x1e087800692d3) (w 0x32005c10f0015 0x43c3fa400d821e 0xa3e087828e8feb 0x29f246fc10f11bd))))))) (q (q (q (q (q (q (w 0x43c1d9496d821e 0x25d60878a7a8767 0x2a4a4bbc10f151d 0x43c561497f821e) (w 0x26460878a6c930f 0x1aca067c10f019d 0x43c12946b3821e 0x96e087825a84a7)) (q (w 0x3220a1c10f0285 0x43c4cb40c9821e 0x43e08785b2932b 0x2002136c26d0ced) (w 0x2563cf87f1012a 0x1ff2136c61304d9 0x1c39543c38786 0x25604a88068b67))) (q (q (w 0x184e003800d0e39 0x1c7a33bc00d0e09 0x265e003800d0016 0x22d625184a9116a) (w 0x1944521858512a1 0x16ca4ccc32104c6 0x14c22d9c00d0016 0x269e0de89a18ada)) (q (w 0x18044d4c67b1429 0x1ff4018898e935f 0x1c00686d68063 0x270655189689363) (w 0x25944e3c32f15c9 0x2736197820e9393 0x27462e282731071 0x18d2015c06d0055)))) (q (q (q (w 0x16bc13f463585b6 0x1c005867693a7 0x1dd405987fc8cef 0x274e4e9863093ab) (w 0x2766236806b1219 0x1d9239fc17b0e7d 0x27864c7875d016a 0x1ffc4f1c0b30eed)) (q (w 0x27264e488d893eb 0x27c6107832f13e1 0x83a4fcc6591285 0x7f44fec25504ba) (w 0xbc06b83649403 0x1b42017c5f50bb6 0xc8c10746d181a6 0x1b1c40343238652))) (q (q (w 0x1b1e25386e48653 0x18ec2cf823912c9 0x17ac2b7841d0f76 0x138427486e48473) (w 0x27f42c2859a9413 0x18ec1f282ef12ca 0x17ac30b856f0c72 0x282e10d867a8c77)) (q (w 0x248a08bc1170285 0x13a43dc4143848e 0x9742cb492389c2 0x2c4d84a0f8afa) (w 0x184e00586129363 0x74a07fc0af01fd 0xc43b241d3845a 0x37606e81168063))))) (q (q (q (q (w 0x45e19186a3041d 0x112c2b485e9113d 0x127c17189da9437 0x2bc3ba49db9422) (w 0x16042a14a1f8f26 0x83c4c584d49443 0x110c4d288ae89ab 0x60448e4a258852)) (q (w 0x12fc0b886f2923b 0x161c2cd46f381b6 0x18de4b2863704aa 0x23bc34286f906c9) (w 0x83a518c6ab0d5a 0x249c37d45778aee 0x2bc0ba8a24924f 0x14bc01388c0946b))) (q (q (w 0x12544d548c18a66 0x2ec3c34a398bc2 0x7041b940bb8e3a 0x199e3338968947b) (w 0x10f231bc4190c6d 0x17f44b3496993ae 0x9544fb49d78b12 0xdac2984a3f8b0a)) (q (w 0xc9c4fe4a558ad6 0x297e1f78a6a94b7 0x254417c85850ce5 0xe161c2800a85f3) (w 0x299625184a90b65 0x29a60e0836f0a61 0xd92536c36b0769 0x1a944538685126e)))) (q (q (q (w 0x35c32083658d3e 0x16d42e0853294f3 0x15762ae856694f7 0x108c4ec893b11e5) (w 0x1a8e19386a294fb 0x145a2b1c65b0ac5 0x58c4d54a81883e 0x10742cf4a83893e)) (q (w 0x53435788ba950b 0x11044e789ab0de2 0x34c05985e70852 0x11c1bb83b4939f) (w 0x2cc2f38a78950f 0x5ac18788a894f3 0x2a3e2b6859e9513 0xa4c11682150035))) (q (q (w 0xdf41bd87bc8037 0xddc1b188e0842b 0x114400c8378845b 0x20dc14184430882) (w 0x1ab449488ef0df2 0x179c21482910d56 0x48444e401984d6 0x162c19789b28243)) (q (w 0xc3c00c42838bfa 0x271200cc5fb0986 0xde62f4844b0b8e 0x1ef605a880b106d) (w 0xbc44a489fd0581 0x106420f80c88583 0xde43e08a1b0c32 0x227c31c42f18896)))))) (q (q (q (q (q (w 0x227e2f4857506d6 0x5d441b86a106a1 0xc2c4c1435184d6 0x125c0bb89aa91c3) (w 0x286e33e81029307 0x2a4625184a90c25 0x2282363c4af0d8d 0x101c4c946158c2a)) (q (w 0x1baa549c6170c9a 0x5f43ec46eb82fa 0x249e493889c8fb3 0xed254fc57f0a49) (w 0x15c44504aa786ea 0x244429184429557 0x1bec37a867511de 0x179c21480d7113a))) (q (q (w 0x15c433d489d8166 0x1a840824aaf916e 0x2ace2bf859c820b 0x7241b982fb0c4d) (w 0x15a4296852f0052 0x14920e4c51b0bd2 0x2aac2cb4ab7846a 0x2aae4c3857d116e)) (q (w 0x2ae61b781c70a65 0xdca55dc03f0a89 0x2b0e0e38abf8c4e 0x167a563caab0ef1) (w 0x25dc1b580c9082e 0x2b36297852d0c32 0x2b4e3f185511105 0x2b3256ac5e91389)))) (q (q (q (w 0x17a44f681930b8e 0x36c0904acd8ad2 0x25dc48b4adb84d6 0x15a44f682eb12c2) (w 0x2b7630b83d5122f 0x2aac56e82b70fcd 0x15443e94ac7958e 0x1f9a572c7ff15bf)) (q (w 0x2b9e5558add95ba 0x2b0a52fca5f1209 0x724297852d05ee 0x1f942f4851b0ad2) (w 0x2afc29641c989b2 0x146c4e285690382 0x2b343bb4abf8bd2 0x2b343f24ac38ede))) (q (q (w 0x2b343d84ae98fba 0xf942cf4aeb8f52 0x17a42b482850f96 0x2b0c15b8ae8850b) (w 0x1f2e563854d0a92 0x1f8a47dc8fb0eb9 0xadc3ee87e50f92 0xdec4c084bb1122)) (q (w 0x124c32f873d0d26 0x1104306848d093a 0x1a944538559126e 0x2d457182810d3e) (w 0xd2447a88fb04d6 0x188c21484490696 0xbf416a85f900b2 0x15242a685db0f96))))) (q (q (q (q (w 0x23343b24059958e 0x15343e582f700b2 0x166563854b158e 0xd264078acd102d) (w 0xd2e42e8acd1105 0xdee2a681e715cd 0x124e2fe86151325 0x1b7a24ec56f1361)) (q (w 0x1f2e00680070016 0x2ba4555854915b9 0x23ee55588009123 0xaac4c0caab1031) (w 0x152447d889d1587 0x5844834ac78bea 0x35c13587b70242 0x27b41a487ff13ea))) (q (q (w 0x40456386170556 0x224415882630bea 0x2cc018490786f6 0x87c15c40318202) (w 0x16448384bb0202 0x13bc27889aa8573 0x12fc04a80b31286 0x35c25d85db0852)) (q (w 0x22142ec87b289e3 0x25d2563c2631556 0x18fc2b888cf0b6a 0x23ec56389cf091a) (w 0x17d431184f10976 0x152415c8059120e 0x13c615c85491586 0xa144c789830f29)))) (q (q (q (w 0x13b41318aeb1332 0x12ec2ed8429097e 0x35c27882b9120e 0x534512428580b2) (w 0x28c4349883b07ba 0x1ffc26284c3139e 0x1cf44f68aeb111e 0xd2c32f86170bb2)) (q (w 0x176c2fa862304c6 0x7406b84f10572 0xa1401889430516 0x16422489070976) (w 0x244400d883a8063 0x17d41b28a3114f2 0xa2c00e80d70bb6 0x124c447401b84d6))) (q (q (w 0x6c04a414d912a 0x1234223864e8037 0x185c41d89cf0616 0xc41558348812b) (w 0x2242018c2b909e2 0xc61bd80310562 0x1ffa142c2ab102d 0xa2c00e888f14f2)) (q (w 0xd262a488fa8573 0x15643428937005d 0x1a7c35286a9114e 0x17d4214826b0c82) (w 0xd244c0802f8bb6 0x152457382ab003a 0x260c51f87fc8693 0xbc3e987f70f0a)))))))) (q (q (q (q (q (q (q (w 0x10a414580d7003a 0xbf44c789610bb6 0x12821a5c2d505ee 0xf763ea83658b0a) (w 0xf7412989190509 0xdec4b083490696 0x263c17582fb05aa 0x16401882f705fa)) (q (w 0xe8c1cf88e28063 0x2582129c0d7124e 0xa1655f85970b02 0x215c40088c904c6) (w 0x15a414242eb8c46 0xa1613188171032 0x2521a4c19312ed 0x12ec0a6801b1462))) (q (q (w 0xa2c06b8253003a 0xbac05985db0bea 0x153c2aa81c90a96 0x164018839b0c46) (w 0x25615582848037 0x153c0e4854b0036 0x6e018839b0aaa 0x2cc145801d005d)) (q (w 0x6c16a8095005f 0x7242a5805905d6 0xc41cd85550a9e 0x15542a781c90562) (w 0x1b9200dc0310736 0x27b42cb86190afe 0x14b410e82170c4e 0x15a428d852f1296)))) (q (q (q (w 0x1534416882f0bd2 0x2a7a018c1e70aa2 0x148c13e40598706 0x1bec37a8675039e) (w 0xfa412d87c0812b 0x14b40e0837307c6 0x15a42f4851b138a 0x153c2a5882d105e)) (q (w 0x53601887d70736 0x23d40e4c5f515b5 0x1eec1858a090f46 0x2c9c2be88b70976) (w 0x209401886170fe2 0x1b1a0e7c01b029a 0xe3c47a42538582 0x2d422086f10cea))) (q (q (w 0x123416a82530f12 0x20b437e856913da 0x10a40e7882f0a92 0x1f5c3f885db0c46) (w 0x73e00d86170062 0x128412dc571141d 0x15f425d889d1012 0x17d42a4882f164e)) (q (w 0x185c01887d70fe2 0x32a13ec1cf0036 0x1a1c36887a31412 0xbc3c486f114aa) (w 0xb5412984410366 0x15a44f6848d0b46 0x9f441686fd0bd2 0x188c21481cf0166))))) (q (q (q (q (w 0xc43eb87f10bb6 0x6c0a68617104a 0x83c4ca8a208063 0xdac4b940cb8bfa) (w 0x1640f9859c829b 0x24ac37284170afe 0x16605787890c1e 0x167a0e7c4171565)) (q (w 0x73c372841d0ade 0x94e30c861b13fa 0x18f402c848d0679 0x1f5c12985eb1206) (w 0x125c0b384f480b3 0x27dc2ce882b081a 0x1644b2854704aa 0x36c56588a70e12))) (q (q (w 0x282425087a31012 0xc04593857d0976 0x209441782530472 0x15442a785490fae) (w 0x165202cc0310036 0x83c3728581082e 0x15a44f681930c32 0x165c1d38ab68327)) (q (w 0x64c4b285810b2a 0x146c428852d06d6 0x15542a68825105e 0x28020c9c5690bd6) (w 0x165c2cf8a41075e 0xbbc2a58255104a 0x146c4f6882f12ca 0x6fc341852f0b8e)))) (q (q (q (w 0x20b42b481930fae 0xc42f5801b00b2 0x16dc08f848a8037 0xc141b240318b76) (w 0x2a8c4a440599292 0x15a42f48617120a 0x252c10b852e8327 0x9f619389cc84a7)) (q (w 0xcea142c05913c1 0x8cc2d142c18d76 0x179c44f857507d2 0xc1630d857685d7) (w 0x18e21a5c9230cc1 0x26c21b2c575095e 0x5fc3db437b89c2 0x18f4182863e873f))) (q (q (w 0xb1418343059292 0xc162568304860f 0x10e21d1c58b0e61 0x143c16980a5090e) (w 0x9451740a584ee 0x88e233822287bb 0x22f2223c4dd0ec1 0x17ec06c44878c06)) (q (w 0x124e2f68ab881b3 0x29ba1c7c5dd071d 0x17a41b244c58c0a 0xd5e1ab842c86cb) (w 0x1ac2216c4e711bd 0x188c49a442f885e 0x135617684d489e3 0x29f227ac5e30c69)))))) (q (q (q (q (q (w 0x44c1a5450f88da 0xc162f483048697 0x1b3a291c5e10c5d 0x17843b54547893e) (w 0xd9e1b388068ab3 0x276a2bbc27113a1 0xd5410a458b8bc6 0x18be0688a88842b)) (q (w 0x4820c3c321030d 0x17ec37941218bf6 0x3362fc80cc8c6b 0x14822d1c5e70b45) (w 0xd54000435786ae 0xd562fa8af08003 0xbe205bc0b701b9 0x17841ab40dd85fa))) (q (q (w 0x125c490875c85f3 0xc9c1d94357891a 0x105c2c3859c864f 0x115454880fc8767) (w 0x161e27f85948a43 0x16fe2df85cb0545 0x160c03a8a5b0ca1 0x276411688f28b97)) (q (w 0x36c090422d8852 0x45a090c26b061e 0x259208bc32313fe 0x107c31385950b02) (w 0x2b3c29681c706e6 0xc8e2b485eb0a36 0x185c1418327116d 0x46e08d815a8507)))) (q (q (q (w 0x108c2b4868b0731 0x1234528415b921a 0xd8c1ba843d0052 0xc9e11d887e8053) (w 0x12cc11b847b0ca1 0x112c2b482390b2e 0x27b44b2858505a2 0x2bc3c142398c2e)) (q (w 0x62428942d18ec6 0x12ce05a878686eb 0x16063c680b50fed 0x20042fcc0b50f2d) (w 0x197e05a87948c4f 0x2bc3cb46618ffe 0x1ccc3ee46838ef2 0x1e742a887b08d17))) (q (q (w 0xf5456487e48d27 0x1b3e2a688848d63 0x15343bc46f38fc6 0x279c3b146fd8ec6) (w 0x1cf63998ac08e13 0x1d862a785550fc9 0x108c4b285850b29 0x15a430b823913da)) (q (w 0x1f0637f801a8ed7 0x133438d85511361 0x1eec3e08ad308aa 0x185c2be8b270bfa) (w 0x1a2e3b0868b0d62 0x15a42f482531045 0x21723b0c68b0a36 0x6dc3f182390aaa))))) (q (q (q (q (w 0x1a2c00d85db0ec2 0x8e40db86f28473 0x26c211cc01b0bb6 0x12a42c189970a9a) (w 0x108c07e85950946 0xc8a3e0c56909b2 0x1a2c3e087610ed6 0x8744a542398472)) (q (w 0x19ea191c51b159e 0x32a12dc8b704b6 0x1eba345c9fd130a 0x20543dd81211246) (w 0x2c9c12d885d0976 0x220c2a786170afa 0x8e44a1865d0ffa 0x72439547618036))) (q (q (w 0x1fd4003800d0f4e 0x133426d84bb0c26 0x107c2b785948393 0x1154185825b0392) (w 0x22dc2be8b270bfa 0x72611c87610c2e 0x1d863ff85491001 0x22123e0c1c906b2)) (q (w 0x1f0432e88519216 0x1de2448c1c90036 0x12ec22780d3055e 0x108c4aa867b142a) (w 0x153c2a488610f66 0x180411c85f50852 0x34c1578776913b 0x19ec50a84bb089e)))) (q (q (q (w 0x152c42f842312aa 0x180444e888d0e86 0x8e42fa84290516 0xd443cb444f89da) (w 0x144c0c781890ef2 0x218421185cb116a 0x6c2a785491032 0xd4626d81130472)) (q (w 0xae451883350521 0x9ac44780b301ae 0x1d0e0c7850e8573 0x152c42f82b90eee) (w 0x741a8888d102e 0x8e42ed85f50226 0x224400d81c90ec2 0x189c04a41138f82))) (q (q (w 0x15bc31f82d51292 0x161426689970952 0x255433d84a1142a 0x153c2a488610846) (w 0x1dda04ac60108aa 0x2524330822d101a 0x1c6c254856f0c7e 0x28542c284bb099a)) (q (w 0x108c4aa867b0942 0x22343d8854b10be 0x18042278455012a 0x1d8411c85db0bea) (w 0x44c448801b0392 0x24a441b8796812b 0x22ec3bc86ab0462 0x1ecc187826b0c5e))))))) (q (q (q (q (q (q (w 0x153c2a4881910c2 0x1982116c01b0bea 0x217c3bb80190462 0x152c06d862f0242) (w 0x223444787b1102e 0x44c04a801d045a 0x7243b0889109da 0x6600d85f50c46)) (q (w 0x6404ac5690a0d 0x8bc00d41138472 0xabc50f82ea8393 0x24141a5805910ba) (w 0x724442854b0c2e 0x642b485e90852 0x10f2116c1130472 0x6cc1b1827f125a))) (q (q (w 0x15a42f48ad50a5a 0x64c3de8792845f 0x123416a822f0b82 0x205407e890504d6) (w 0x176c214822d0392 0x6c00c85690bd2 0x1b4415787748327 0x2d422086f10d0e)) (q (w 0x241402c848d0f26 0x10a40e487af01fa 0x642b485e90bb6 0x264a116c1930472) (w 0x12ec2e08839058a 0x48424682d5045e 0x1ebc07e890504d6 0x64c11681c9102a)))) (q (q (q (w 0x6c19985db0852 0x48600c85690bd2 0x6c09086ff0ff9 0x341b08ad48243) (w 0x11540d980070016 0x18042d184a30952 0x17a4214861701fa 0x64e09080190ad2)) (q (w 0x64c48282af0509 0x8e400c85690bd2 0x265c2e084548327 0x128c25482d5045e) (w 0x3f4482826b091a 0x7262b485e91032 0x19d42e0838f0a41 0x11040d986f115aa))) (q (q (w 0x123430b85db0b46 0x17a448282d501fa 0xe140ad422d8ad2 0x160448789d900d6) (w 0x12b411680b513c2 0x152c07e84a30952 0x10a422481930392 0x44c00c82390bb6)) (q (w 0x29920adc12109da 0x95418282f10b06 0x1fdc21187c90b2a 0x4840ad88010a96) (w 0xccc00c85690226 0x265a00cc2390036 0x18ec25084070906 0x1c6a089c301051e))))) (q (q (q (q (w 0x18ec25084070906 0xc040898549051e 0x9c412d851d0e5a 0xa0c3d041218bd6) (w 0xe7c14187ae82b7 0x6c2fa880d02b6 0x185c59384bb0032 0x18d4141875e82b7)) (q (w 0x1dd41ab87670cba 0x6400d842902b6 0x6411c82b50c2e 0x56e11c80190242) (w 0x13ac02383830e75 0x19f437381070052 0x5ac181860f10ba 0x1e4c2a7869701ae))) (q (q (w 0x197444188150f5e 0x10a422480af1286 0x12ec05480190bb6 0x197431a40298036) (w 0x1dd41ab87670ebe 0x6400d84290052 0x8e431d8283056a 0xc2c30b8b270032)) (q (w 0x64090815b116e 0x1efc3bb40298472 0xa40db88508243 0x1e52014c01b0bb6) (w 0x24644b2415b8a92 0x171c4f682ef13fa 0xa400c81bf15aa 0x44c39640298472)))) (q (q (q (w 0x96c13885eb0a3a 0x8e431186990a92 0xa2c01484ed0032 0x153c2a488608227) (w 0x217c2a5888c8327 0xd7428541938326 0x1fd4006800706c2 0x2c9c31d84cd09ae)) (q (w 0x6411c86170afa 0x56c2af41c98052 0x272403481a882b7 0xddc24686430e76) (w 0x19bc4d583630976 0x56c0ba8a350f6e 0x188c2248617129a 0x8e419985db0852))) (q (q (w 0x6c01484ed0032 0x44c3cd80d70326 0x56a00dc1c90242 0x2bc27686231186) (w 0x640e481210036 0x6411c82b50052 0x3400383608037 0x27b431b81138016)) (q (w 0x2b5425184a90b8e 0xa400d81bf06f2 0x18f200cc2390032 0x2a4a00dc5c70b72) (w 0x17743fc4029863a 0x20e041815c82b7 0x72625184a90911 0x83a100c201062d)))))) (q (q (q (q (q (w 0x254c006422d846e 0x8c602c892a845f 0x23211bc0d71369 0xffc005408d80fe) (w 0x17a4567423987c6 0xa630080288507 0xc8a142c4010725 0x228408742b98ad2)) (q (w 0xb643c3410f85f6 0x81419842eb9012 0xcbc35942ef8406 0x108450d42f18c2e) (w 0xc0e30c844a8603 0x6d2187c4cd164d 0x2b41c741b58642 0xc8e20a850c862f))) (q (q (w 0x275a197c0191081 0x155442c433189ae 0xd2e00c87df0032 0x232c13186171225) (w 0x147c311865d104e 0x21ac1a583518bd2 0x12221a5c32f0032 0x72426686390aea)) (q (w 0xb821abc029043e 0x232c07e81c90832 0xcbc28f80190c46 0x154443642e18696) (w 0x21ba1a5c7df065f 0x1f7c55583798a9a 0x644358a670032 0xe3e2a4886e870b)))) (q (q (q (w 0xd4400c886d1556 0x299c1c2801910d6 0x21b21a8c01910d6 0x160c0e443858a92) (w 0x232c07e84230b2a 0x12221cfc51f0c46 0x2c9c2be84cd0f76 0xb841c786170662)) (q (w 0xe3e00c886d06a2 0xe3a20ac1a50a1d 0x641a882e1073e 0x80c12c808e85c3) (w 0x1e5c0bb8778811f 0x96612c820e86a3 0x1a42047c081011d 0x153c416438f8d96))) (q (q (w 0xf9c1f1852c873f 0x108429d844c889f 0x15244164421914e 0x2092256c82f0943) (w 0x1fda275c82d0a9e 0x19b2283c8010a96 0x107400342f185e2 0xc64393450f882e)) (q (w 0x218c109887c8633 0x14863f4881b112a 0x116a027c0e9009d 0x83a2afc4d308ce) (w 0x187c2628541130a 0x261c4a385c70c3a 0x218a2bac31d0afa 0x288c24387e90aaa))))) (q (q (q (q (w 0x176c43845818afa 0x22542c0888e8b47 0x14822c0c81b10fa 0x14862c085510a9e) (w 0x1606233854b10c5 0x226a307c549111d 0x189e29085f315e2 0x168e2d18ab50a41)) (q (w 0x20c408789ed0c1d 0x189c30b85a30cba 0x148440d887d0c0e 0xaac2a687e88b47) (w 0x2c00386d48c1f 0x1cc2dd86b30952 0x185c30387c5117e 0x1604313c4d31452))) (q (q (w 0x28a422a85850532 0x181c32c889b12ce 0x206c307883109a6 0x16062c0888688ab) (w 0x28a4201832b0c4d 0x27ec269860712ce 0x100e2f08ab48657 0x21c42c0832b1136)) (q (w 0x21c2195c81b110e 0x28a444d44038806 0x115419582990806 0x206c2d1888709a6) (w 0x284a14cc52110fa 0x2a641ad432b8afe 0x11564b184408807 0x782290c18109f1)))) (q (q (q (w 0x16062a185410086 0x127c14088e50c65 0x168e17185e3016a 0x178405a8ae11421) (w 0xb2409c81268c1f 0x1262313c153013a 0x18642fa82e10896 0x112c420462f8946)) (q (w 0x235a319c4a30c32 0x153c43c46358946 0x914107463790b6 0x1cc22e86030ac2) (w 0x164c2c68637079e 0x55c0aa86350896 0x1444317812302a6 0x18e431e82250a1a))) (q (q (w 0x122a0aac6190946 0x128c30c815505e2 0x117c211863682ab 0x16ec2f4848b02a6) (w 0x186431781550b6a 0x54e25185110a1a 0x49c22e80090729 0x8320aac2c90c4e)) (q (w 0x5560aa863d0b6a 0x54c219814b164e 0x18641e785110336 0x112c31b86350946) (w 0x18d400c84a30c32 0xe54262820e82af 0x1cc22d804101f2 0x18f431f85b50ae2))))))))) (q (q (q (q (q (q (q (q (w 0x52c08f81390036 0x54c28883cf0866 0x4e6251861912a6 0x6a409c80190c6d) (w 0x55c31a81530a22 0x143421386190896 0x153c3bb41398946 0xa6c2a1420d8ede)) (q (w 0x3e400d863f0b1a 0x1cc020809d0c4e 0x10cc0a581550c06 0x54c2868619079e) (w 0x6e25185110342 0x18da0a5c54f10b5 0x186422581390036 0x18d40ab80190946))) (q (q (w 0x128c28684230c66 0x1524225886c8037 0x5ec0b587408273 0x1e8c0b4874882a7) (w 0xbec31f415582a6 0x643fd41578ae2 0x15343ef42458ff2 0x1334444429b90de)) (q (w 0x17d4170891a8593 0x17a41ab42f190da 0x21a2178c61705e2 0xc8a178c2f10782) (w 0xae456642fb89a2 0x216c43d88790bd2 0x1f842aa854d0aa2 0xbc415282ab0032)))) (q (q (q (w 0xbc62b488788573 0x11da026c04d11d9 0x34003835b1322 0xae2191c4670016) (w 0x29c43f042b98782 0x29cc00c848886af 0x11762e6845a8783 0x2792262c5ff12cd)) (q (w 0x6a1afc35d06be 0x17fc2af401b8996 0x56e2ed815a8a23 0x157e2c4838d0a15) (w 0x194218bc2e3062d 0x40a2b0c55b050a 0x7f2009c1070026 0x164e0e085330042))) (q (q (w 0x16ee2ad804310fd 0x1832125c24b0dc1 0x23bc21e86198b52 0x6440846278e16) (w 0x64435462f9026 0x138c26e85b28c67 0xec41e884028c6b 0xe1c30181a308d6)) (q (w 0x134c45885108763 0xa0e2b4828287a3 0x27b2201c4d30989 0x102446845118c2e) (w 0x13940ae85ff080a 0x175c4ce860c89cb 0x18ee07a81188c6f 0x119208bc0f5022d))))) (q (q (q (q (w 0x1344020464389ce 0x106265804089a3 0x187430f868b0a15 0x142e593857d0b8e) (w 0x274a330c0d10dd5 0x183a336c9291156 0xe34195460f85c6 0x228c068893e8657)) (q (w 0x2aec11f467d815a 0x1a4628d874c8d17 0x27604b809d027d 0x2da097c481025d) (w 0x23540a440b78306 0x28f447b41418282 0x1ca34bc5e90506 0xe1c23b44cb8996))) (q (q (w 0x16bc2d8858a8d33 0x183c2d685a28b17 0x35438545a38b16 0xfcc29840d58e22) (w 0x81a03dc07b07ba 0x12434a869d0492 0x1a1c4558a5d0422 0x1e7c388870b0d82)) (q (w 0x1fcc25d84e7151a 0x125432d817f1006 0x18342d3862c8423 0xf2c27d862707be) (w 0x2a121e5c4950bc2 0xe0400343dd8ae6 0xf942d943819322 0x1caa1efc47b07fa)))) (q (q (q (w 0x2e2073c0e701be 0x2e613780d90862 0x16ca137c243041d 0x6c4ee8a651502) (w 0x1674112826e87fb 0xd3a137c2c50b3e 0x139c0c3443192a2 0x150c021898888f7)) (q (w 0x18142ba40438a82 0x16b62a688010aeb 0x16be18f861d0c99 0x29fc2be81e10b66) (w 0x17f44c385bb1646 0x200428d85ad1166 0x2b942aa854d0fee 0x20022d6c1e70aa2))) (q (q (w 0x15543fb45b18a9a 0x1b0620e89ee8d57 0xd2612b89610691 0x1b2e35d85a712dd) (w 0x23da195c6030655 0x4b41ca46d18ad6 0x181c23246d58da6 0x108c28346e181ea)) (q (w 0x215c3018a128dff 0xffc1fd84170a0e 0x16b44664727848a 0x1ff432e872d8fe2) (w 0x1fba39dc72714ca 0x181c56247418d36 0xf7c23587410e9b 0x16cc0ad847d048a)))))) (q (q (q (q (q (w 0x1cee39d872707ca 0x15542b486970fa5 0x1cec3fb850710ae 0x28ac3cf469787ca) (w 0x17fc4c98a2d0616 0x91432e88970fe2 0x23bc30c84408e77 0x5dc39d84fb0e16)) (q (w 0x1e1434b876513c2 0x129c3fc815b0ffa 0x103439385b314ca 0x18661f283df091a) (w 0x1cc23283ab08e5 0x1ff457888068d2f 0x19ec16947278c32 0x14b40e285bd041e))) (q (q (w 0xe8c28d82d50aca 0x1ffc1b186310c5a 0x1c2c23c86271156 0x1e7c1e9816d09f6) (w 0x1a5c07b80f501de 0x17dc40087fb0fde 0x17c42d385f30bea 0x123420687650e4e)) (q (w 0x201c32b85d707be 0x120423f87f90ffa 0x18641f284b108fa 0x189e235874c838b) (w 0x1f4c534858d0c95 0xe1c40087610a9a 0x11ac22f86d301ce 0x2c9c28340e78bfe)))) (q (q (q (w 0x11f40e283df01ce 0x18641f284b108fe 0x156c2dd839281cf 0x1fec0db872c88bf) (w 0x175c3fe81c501ce 0x108c073c619100e 0x155428587d2838b 0x1bfc1ef81c50fee)) (q (w 0x2c743f740e781ce 0xf7e45888a4838b 0x2c9a1fdc3ff07f6 0x258456643ff8c6a) (w 0x11fe3d2824488fb 0x185c2be87bb07fd 0x16ca1ffc761048a 0xecc07383038606))) (q (q (w 0xd2423e86c10b3e 0xc0a1a4c3ff0ad2 0x1b042cf80e7082e 0x13c2073c3ff0ad2) (w 0x29a41b787d30a9a 0xc0e1ff85690a3e 0x94c2a6851b1001 0x11fc40042538fa6)) (q (w 0x119c00d43b387fe 0x1caa20bc2450ffa 0x118c0d4815901da 0x16cc1dc89d9080e) (w 0x12a423384230702 0xc14225859507fa 0x1ff420b842308ce 0x95413283030692))))) (q (q (q (q (w 0x15a412989fd0c36 0x39c12283ff0bd2 0x39c2f9819881cf 0x56c1a487f10766) (w 0x266072809881cf 0x1f0a076c425163d 0x138c262415984ce 0x15404642538b06)) (q (w 0x39c2a787f680ab 0x61408b408d8ffe 0xc0e0738506822f 0x28ea182c5ff12e9) (w 0xd262ff8305021e 0x81c1a0831104d1 0x9a632d817f14ba 0x193c359824312cd))) (q (q (w 0xb3c11642438c2e 0x94c0e481388623 0x21ac170861710d2 0x4e632c865d10ea) (w 0x9601283ed06e5 0x1674325861f13f9 0xb1410c822c8393 0x16e42da86a68433)) (q (w 0x149422c82a2845b 0xece30281d90a6a 0xfb6302838b0e29 0x2921fec4370c41) (w 0x181415182c50cf6 0x8142f682710a36 0x28605084350b92 0xfac1b98b210019)))) (q (q (q (w 0x29414385330a5e 0x142f6851b0c0a 0x29621b84350b92 0x1e2c05282970141) (w 0x17b4302851b04e2 0x32050c2050412 0x23042e98b230c3a 0xfac11282890136)) (q (w 0x83c0e185330a5e 0x9c428d860503ba 0x174a052c0a10bda 0x25c04d82a30c8a) (w 0x2942a185ed04e2 0xa2204bc6050a36 0x17b40e1852f044a 0x26c1d1820e8137))) (q (q (w 0x9c428d80a1012e 0x83c21c82ca812f 0x23042b683cf0512 0x71c249852f0726) (w 0x77c1ae85ed0006 0x18142a185410e62 0x15f404b82710a36 0x23041f6835a8143)) (q (w 0x70c04d8533004e 0x25c2f682710a36 0x26e2f686c4804f 0x29630283910e29) (w 0x77628d86051561 0x1c3778a6f041d 0xd740e3853306e2 0x17b41388605004e))))))) (q (q (q (q (q (q (w 0xe3428d80a5012e 0x25ea013c0a103ba 0x643f040978866 0x26fc41a40a18fbe) (w 0x2962ee827f0e5e 0x5be3aa816f0f5d 0x71e33480b50a8d 0xeda0eec02307e9)) (q (w 0x74a104c35d06b6 0xa0a0e9c37f071e 0x4362b488f7021a 0x32e2e3861f0195) (w 0x2c52143c50b0fad 0x14ec146419f833e 0x35c4bc828c852f 0x136c49142a38852))) (q (q (w 0x5362f4814c8597 0xbea164c61d0591 0x10cc02042fb88ce 0xdc623386988083) (w 0xd321bfc4e307f5 0x864137434d8bc2 0xe3e27183de84df 0x74a0e3c2e3038d)) (q (w 0x196449940338066 0xe462f1866c83a7 0xc0205cc5fb0171 0x16ec2b0430181ae) (w 0x92e0ff824a8727 0x93a1d1c6570795 0x152c44c424b8496 0x15243d8424f90ce)))) (q (q (q (w 0x152444943cb8f66 0x108c52643df9132 0x20621fdc26307db 0xca1ffc80f0a96) (w 0x2cc403403387f2 0x7a401944078efa 0x1bd437481af108a 0xce06b84290cfe)) (q (w 0x1904220862b1249 0xa44019892911de 0x2cc1358a310526 0x35c21485db0bea) (w 0x240454384508067 0x1bd433f84290bea 0xe442b2823283d3 0x22ac1b1843b09ea))) (q (q (w 0x8740a4423385b6 0xbb2011c0230282 0x10a10ec799147e 0x9c2be8a4d0bfa) (w 0x19aa021c51b0846 0x142a1c8c50b1646 0xe0c0068417899a 0x276409e81ab0412)) (q (w 0x29541c8846d00d6 0x7bc43f41ab8a36 0x108c0d58391949a 0xe4621183908357) (w 0x12ec30988d30b65 0x2c8c20b8377039a 0x288c2ad887f0a16 0x29540d580430a36))))) (q (q (q (q (w 0x77452a40438722 0x97c54741ab8ad6 0xe460d2883283bb 0x1b0417382f5011d) (w 0x1b42047c2670322 0xd742ad42e786d6 0x105e006800b000e 0x160221ac51b1646)) (q (w 0x10de2cc8543046a 0x10da21cc26b0c1d 0x15ac17385b50afa 0x10c28d8423086a) (w 0x105c2b581648087 0x108c02186051642 0x187418740438a36 0xc3e2c5860e82cb))) (q (q (w 0xdd625284cf06e9 0x2262021c1650085 0x10de3f684358a9a 0x26aa21dc4a5123d) (w 0xb54315834f02c2 0xac44f08785005e 0x98c2cf856d1142 0x108c21485db0f06)) (q (w 0x1d2a22cc0d70202 0x4d40ff862907c2 0x4408a8413062a 0x33434486c30d6e) (w 0xd8c38087030e0e 0x131c14680d904da 0xfe429d8539076a 0x1ba40d7804706ee)))) (q (q (q (w 0x1abc343868d114e 0x1b9c376817302c6 0x2bc19e89ab0de2 0x153422c849f01fe) (w 0x10a42ed85f509da 0x196406b84230736 0x1ecc190808e8023 0x5840b981630eb2)) (q (w 0x127c400808f9356 0x22543cb86830066 0x10a42ed843b0022 0x10c28f84230736) (w 0x404266801d08ea 0x1ea066c94301ae 0x24c0df856d06de 0x1fc41bb859f076a))) (q (q (w 0xc5c0d7826500d2 0x5cc33a88a70e92 0x26ac37886e702c2 0x1e2424f80ff015e) (w 0x1a606b84290bb6 0x6fc1b18a7b0c9d 0xa343f884430616 0x19fc29d802f11de)) (q (w 0x26ac457866f0c56 0x10a42ed85f51462 0x1f5c41880d70a3e 0x83a03dc6590a9a) (w 0xa242e782730136 0x17b40df899f022b 0x1ec05480b30fe2 0x4c4252851302c2)))))) (q (q (q (q (q (w 0x15343eb8a3f00d2 0x250c32c80cd105e 0x187400e80430846 0x10e43f84069899a) (w 0x21cc2a687d7056a 0x1d92066c769105e 0x167c2b2830f0562 0x1d742a6876304c6)) (q (w 0x108c1c8843b0ef2 0x28640664135899a 0x17d42768069026a 0x10c1cd84290bb6) (w 0x12344b44069899a 0x14341bb83630e4a 0x11b44ec88f30e86 0x4d621184290032))) (q (q (w 0x268c19b80130001 0x9ac40382b1106a 0xdf4146829301b2 0x10840d7860d0a76) (w 0x1b9c3578687114e 0x15343f685f50de2 0x6fc08a400181ae 0x2bc203821d0bda)) (q (w 0x29ea009c77d0152 0x9ac3278807037e 0x36614682930616 0x58406c853b0cdd) (w 0x110c24683630a26 0x40098a310882 0x28fc09a877d01ae 0x226c44c854d0fda)))) (q (q (q (w 0x642fa84ed00d2 0x147c21184290bb6 0x187400e84750086 0xc3c3f74001899a) (w 0x1e1c2cf82b10aca 0x1964404843b04c6 0x133421184291286 0x15343ea8019103e)) (q (w 0x600080431032 0x1a6417854d0fad 0x9740348a19086d 0x193c33d856d15a2) (w 0x1804164861d099a 0x176c00c85f50002 0x269c4d440018086 0x7242c1867706d6))) (q (q (w 0x7dc36040d98c02 0x135c33b811594aa 0x1fb4000842301b2 0x6402188990a9a) (w 0x2af41b587f481b3 0x11244ec88f3026a 0xc2c14b866e826b 0x99432885cb02aa)) (q (w 0x1d42c184d704c6 0xcd441d41f781ae 0x98c4038835005e 0x19dc52a86c1037e) (w 0x35c518860d03ee 0x28fc09a877d0026 0x15343f680d9103e 0x17d444d88551132))))) (q (q (q (q (w 0x10c28f85db0032 0x24443f840138002 0x250c37d86590cea 0x1da206cc429035e) (w 0x3643b2813583a6 0x27e440440d98bea 0x7e41da837701b2 0x6fc0d9836b04c6)) (q (w 0x1d432940d994aa 0x7a43158662835f 0xac42d9802f0166 0x2c37280d706b6) (w 0x1d4309800d000e 0x1b0400084290bb6 0x250c00986590846 0x6be00086c1035e))) (q (q (w 0x22a40548b0f0fe1 0xb342da815500f6 0x7242e5830b04de 0x35c4c589fd0ca2) (w 0x2024417858309ae 0x17d432c87690dca 0x98c00e80010086 0x364132825d04aa)) (q (w 0x6bc30684230026 0x194203dc5db0bea 0x160c26b80d9868a 0x8541eb89b100ea) (w 0x6be3f480b10156 0xc0424684bb123d 0x1d143ce81691356 0x95c12f826709aa)))) (q (q (q (w 0x9ac3e982f5069e 0x28c414682930616 0x108c214853b035e 0x6be0d080d70fd2) (w 0xb433c816900a5 0x136c55e86cd0f3a 0x5448f83b506d2 0x11c246849b06c6)) (q (w 0x19bc37484410886 0x108c1cd85db0892 0x1a1c00980430a3e 0x114437a88ef0df6) (w 0x5606b85f50852 0x5440e8807d05f1 0x1d14088853d02d2 0x99c04285190af6))) (q (q (w 0x1b04255852d0b2a 0x26c41eb836b0ad6 0x12ec26d84d70f3a 0x1fa428f84230736) (w 0x160c06c402d8bda 0x1dec4d8805380ea 0x2cc05587d3005a 0x1c5c00a80a90162)) (q (w 0x1bd437b868f11de 0x6840d784510df6 0x10a42ed85f50022 0x19643eb80d70002) (w 0x147c02187e71286 0xc2c0c640118026 0x7443bd82a31362 0x6843e982f9005a)))))))) (q (q (q (q (q (q (q (w 0x5c05480b30156 0x3fc21584410f06 0x1bdc34788ef0e2e 0x17d422886fb0dea) (w 0x35c00084290bb6 0x1fa44a186590fae 0xe6c28f80430fce 0x4424883bd077e)) (q (w 0x6d44d840158026 0x10bc25d879d0ef6 0xbe437388a70842 0x1fa416880b10342) (w 0xef41df876301ae 0x11c53689b0802f 0x1a1c3ce86e9036a 0x110419e86f10986))) (q (q (w 0x14e41be80b9002e 0x184400a83770a76 0x19643eb80110922 0x1d8c3f380d71286) (w 0x176c2fa807b0faa 0x147c211839b0852 0x7400980010086 0x1dec02989968023)) (q (w 0x127c04740158342 0x5e3bc87970d06 0x1a1c133804d0eb1 0x1ecc4cb86fb0d82) (w 0x12ec26d84d7108a 0x19640348017002a 0xcc40080d71286 0x153444a87791032)))) (q (q (q (w 0x176c00e801103ce 0x147c211839b0852 0x4600980010086 0x1d64155804d0fcd) (w 0x1e5c32c8071105e 0x13f407f860d07ea 0x1bd427f868711de 0x15ac42285950df6)) (q (w 0x1ecc4cb80d306d6 0x112425d84db09ae 0x421185db0bea 0x20ba00ac0430026) (w 0x544fc89af03ba 0x4c02184230ef2 0x29544d840158022 0x2b442c1825d042e))) (q (q (w 0x5e211856d0436 0xe7200ec54d135e 0x3ec1da827703ea 0x1c55e835b041e) (w 0x135c26d87f5001a 0x153400b8423022a 0x1f5a016ca3f003a 0x18340d582a50cb2)) (q (w 0x15ac2ca84ff09fa 0x19ec01689b106d6 0x112400b801d09ae 0x10c21185db0bea) (w 0x153400880130002 0x744044011802a 0xe6c2768391019a 0x15ac2c340158202))))) (q (q (q (q (w 0x135c4d8401786d6 0x276420086e4803b 0x5400b801d082a 0x11242a689430cb2) (w 0x402184230852 0x56008846d0026 0x265a009c9f90025 0x20bc1c8801709ae)) (q (w 0x4423680150026 0x108c22480430002 0x400c81b08003 0x68406e834e8023) (w 0x168c15888008027 0x15cc45080130f2e 0x167c2b2801907be 0x108c00086b104c6))) (q (q (w 0x1e5c3418a828027 0x133411b87b30876 0x15e411282ab0bb2 0x176c0088013132e) (w 0x48400c83df0852 0x98c211859f082a 0x1d82008c0010d62 0x641ef85a30562)) (q (w 0x1ac4131859f0aca 0xa42009c4230002 0x9ac0178a3111c2 0x1e6c4fa87ff01ae) (w 0x1e540d082ab0562 0x152444788470026 0x105413181210022 0x1ac41ea85db0bea)))) (q (q (q (w 0x286425640118002 0x642fa83df0022 0x1fb2008c0010bb6 0x1f5a009c8930aa2) (w 0x196452689871406 0x253c4ae40158026 0x108c00a88f30afa 0x764c38a4c802f)) (q (w 0x5c3be86590ed2 0x421180191286 0xfec00840178022 0x1e6432c8788805b) (w 0x1ad405480af028e 0x19ec13782cf046e 0xfbc0aa80cb128e 0x27f425d84db07e6))) (q (q (w 0x257407685950436 0xb42be8a4d0a16 0x108c00c85f5002a 0x600b80110002) (w 0x171c4c582350a85 0x430640118bfa 0x1c6a00ac5f50bb6 0x107c3e584170a9e)) (q (w 0x15f40b2821b0832 0x231c14e864e805b 0x187426681fd03ca 0xdcc00180070042) (w 0x6f42cf8419083e 0x64c12e856d134e 0xb6101802d09b2 0x27bc1318a19105d)))))) (q (q (q (q (q (w 0xbe44c8997083e 0x1cf2019c4d90326 0x10e2be83b30726 0x27bc1318a191049) (w 0x152c43387cb083e 0x13640c98033009b 0x19ec26b84cd0086 0x642fa8449135e)) (q (w 0xce00a802d0bb6 0x176c00c85f50099 0x13640c9802f002a 0x542ed80190bea) (w 0x183432c84ea805f 0x117c5038673130e 0x135c266802f0afa 0x176c00c85f50892))) (q (q (w 0x262a017c015005a 0x2c9c328873d064e 0x2a6a021c57d0a16 0x16542ce856b03de) (w 0xdcc0f88532809b 0x16d42e0804d083e 0x7944c580030c96 0x1dfa026c6510476)) (q (w 0x24dc45d8441016a 0x29434f86a50d52 0x176c00c848d094a 0x1df2029c26b0852) (w 0x524034c19b026a 0x1e8a03dc0a90166 0x255c39280db13f2 0xb3c184812700f6)))) (q (q (q (w 0x6fc2838053010e 0x18743258a7b0366 0x109c005837300f2 0x642fa8419083e) (w 0x10c1ff819309b2 0x228418588b10066 0xb4017865104fa 0x1ee0018009002a)) (q (w 0x228a03ec053010d 0x1a409f40859016 0x12dc04280a90166 0xea43bf4069891a) (w 0xa4445d87250f46 0x29434f86a9011f 0x144c238819b014b 0x1f40058069109a))) (q (q (w 0x6cc0df850704d6 0x17041b980790a66 0x15ac13283110b6a 0x16542ce81c904de) (w 0x17d4224800300f6 0x136421485db0032 0xcc02183ff0326 0x9f4450830b1162)) (q (w 0x54016802f0ca2 0x265c2a587ca80d3 0x904132808880f7 0x1f620c840b0b3a) (w 0x10a400c85f50149 0x14c117408984d6 0x70428383d30112 0x64c26c81b3037e))))) (q (q (q (q (w 0x22600a807b07fe 0x10f437886af011d 0x141c24684a504d6 0x8641888289010e) (w 0x23041b183730b26 0x170404485c50a66 0x1ec30e864b0b6a 0x1a41cb87db00fa)) (q (w 0xc2c450827d009a 0x17d422486511162 0x136421485db0032 0xbc02183ff0326) (w 0x13600a8033005a 0x1a63c6854b0f2d 0x1cbc1d482f30f69 0x2d421485db0032))) (q (q (w 0x1f4307883480fb 0x9ac214801900d2 0x14cc012814680fb 0xc404385cd1182) (w 0x9616282cf094a 0x22bc4818b1d0ef9 0x14c42c6851502c2 0x110437886871282)) (q (w 0x11c42e68087091a 0xa2415a80a91182 0x9403e85070bda 0x10a42ed80190892) (w 0xffc0c989e909b2 0x10c2c1807b0066 0xb3c13e88a1005e 0x161410782cd058a)))) (q (q (q (w 0x9600a802d009a 0x5140a3819b0181 0x1f4029819f00f2 0x70404485070012) (w 0xb1401281b3037e 0xc2c450827d059e 0xcc1ff819309b2 0x1ec2c2898b041e)) (q (w 0xbc021804d0b06 0x11c2012c015005a 0x144c286807d034a 0x11242408123023e) (w 0x2d40344053802a 0x21c24684a5010a 0xdcc296858d00a6 0x6cc0df81c10a0e))) (q (q (w 0x64c26c84290bb6 0x1614107803307fe 0x10c026858300f6 0x28542e185c10b6a) (w 0x54017802d004a 0x163c0018aac80a7 0x29ec29783730042 0x28542da85c100a6)) (q (w 0x64c26c8033004a 0x54016802f0086 0x141a010c04d0b0a 0xad40cd818f00fa) (w 0x1124289850d08e2 0x27bc131803307fe 0x13640108193083e 0x54016802f0086))))))) (q (w 0x141c05a8084804b 0x1a429881b3037e 0x9424684ab07d2 0x64c1ff80210ad6) (w 0xcc017804309b2 0x5421485db005a 0x2b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1013420425734709333),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,657604719426961424),(8,1130534363857297580),(9,138553767297148),(10,15100207189),(11,1013420422916120600),(12,16979255381),(13,1139534415481471191),(14,15503851713),(17,5111711971772587440219856609452180),(19,127008962437301),(20,139102114029751),(21,59243416400319521383055493),(22,15101132973),(24,9039904516195933970589),(27,1108012517093875847),(30,1035941177416278159),(32,9076811514592278274183),(34,64987179143083960426365063),(36,983009019136208714960300400665),(37,10330559509787811454981),(39,8523364151435908800665),(40,123709487784081),(42,62870046294220767264604295),(43,8412530502476195242009),(44,139100905988253),(46,50780529785106249844572200),(48,139101979811997),(52,126457260245020),(57,9076798003793396162710),(58,13893181616),(65,67103020796430335752716433),(69,549707644132933932576710770832),(70,139103523209268),(74,139103724937385),(75,76473634987712128990503090),(76,65289927264452617086075025),(77,125909249466541),(78,6936696433976968110220),(80,139102583586856),(81,14027448510),(91,8191345248066774179987),(93,55012803184930330922893340),(94,534850246823776878918754173062),(97,1013430876397371551),(98,1071983719337238694),(100,981897982156251301),(103,8449622213886123122823),(106,13023838211936405069853),(112,1013430876934693072),(115,139101711269940),(121,127007553233065),(126,16980418780),(130,1391626030229389320),(134,9335151506615074267336),(135,139104731275453),(137,124809201172684),(139,67103315912816914783772817),(140,824256599485046934),(141,67103463518288104782012566),(144,126459139260440),(149,8590630967),(150,9076798003793396162695),(151,995397782834733202),(153,1071986467646464175),(156,70925412892737),(157,93696104730988573517668377),(158,1031448023216103557),(160,5111711971772587458231506138464396),(161,11806776492018310324256),(165,117661166772310),(166,1139536614974398665),(169,711647910324084761),(171,139102986444973),(172,869299194304897169),(173,1474677),(178,15503991003),(183,8264852992934283845665),(195,1108007567077138589),(200,869299194304913553),(201,15436906696),(204,64878971461697),(207,1013431976714281105),(209,1040449724912705683),(211,1013428676904648840),(214,1040453574143320214),(218,13893116063),(219,63778184683585),(220,7933036810931807658129),(226,819754096617070644),(227,576529477484847133),(231,127007486189744),(233,68727396114485),(238,125908041605293),(256,32038858770779428822024222),(259,96718788372538105765691417),(260,7969898743641104498820),(261,8590778421),(262,125357748584472),(263,12483674284),(264,303567597947007077752964281039363955302425),(265,1040449724912951465),(268,12819341489),(269,15973613741),(271,139103120662711),(273,1040455223679312073),(278,16443564198),(280,139101979730077),(281,8458331819950977567482374403825685),(283,819741999438700567),(284,1076480171736342663),(287,74357461319984127709347974),(289,1139545962031333596),(290,139102583685172),(293,17614096561584327188257083269163991089),(295,138553901777020),(297,16980304079),(300,102266461061265),(301,139103724560553),(308,3568289390562598732611920067987327424508715033),(311,13960208573),(321,139103724937380),(322,1004420378071195782),(323,1040453572598693928),(327,139103120580789),(330,6715317457704702353462),(332,7181353014),(333,15436415060),(336,105014636109975),(348,139103321989303),(349,7563957791726800871560),(350,1013428677843796115),(351,8265145769249180598430),(352,15348267565816939511856),(353,569520426900938313425690534038),(356,123709756547255),(357,122609238007904),(360,6198808653876867432469),(367,37782658488101757654376473),(368,16979599447),(370,96718788372538105765789725),(371,1099005318041018569),(373,7084369465202650300469),(374,103915996954781),(375,864796144030818462),(376,1139541012214743126),(381,1013430876867518665),(384,28412966742131483441569812),(385,139103657426996),(386,122060220670124),(387,7084410015749225414812),(393,1108005919353659542),(395,11363757329598631878681),(396,9224241334949502181530),(401,8302016736099391078601),(404,1135013217291386932),(405,127008962699471),(407,15301509161),(408,139103724904655),(412,15503827137),(417,13960339632),(420,1139544861043253441),(421,15302197332),(422,14020102025498287890517),(424,8486204919017993150497),(425,972890232944361608),(426,8389402711),(427,125358688239702),(428,8590647349),(429,108311694327940),(430,109411205955716),(431,74357239914028590353662084),(432,124804368744580),(434,1139548160047816861),(435,9076608800374458679348),(440,1040455223410761924),(442,1013430326641549469),(444,15435726889),(445,8228175710559159967784),(447,118761685917903),(448,981902929958609095),(450,15301664852),(455,1071975473000079558),(458,1035941177416278150),(460,1035945575865442438),(463,125357211066432),(465,114860497212363179532328992),(466,7932955736241568268438),(472,69823399128566814393819289),(480,1139530566855147724),(481,1008859096713429016),(483,112709740839044),(485,126459139309598),(486,113809252466820),(488,1071980420802355398),(489,120406322233476),(490,15436906537),(492,619041958920279965994392551591),(494,112713432170669),(495,138553902006396),(502,127008694149296),(510,74357940935341589365407891),(511,126457260458038),(513,139104194666711),(515,9297969744653746610197),(525,123709488177312),(534,139102650802335),(536,7121298993149788815517),(538,138553901154345),(541,8302034752697057943709),(543,1531274456545656852),(546,139103590695108),(547,120410953269398),(549,139105000005852),(550,1540282755446259734),(551,1099004218328096973),(553,1031448023216267433),(554,841892318282227916377462054932),(558,9076820523440800456902),(559,1040457422366949576),(561,1013428127551529110),(571,1013428676904665284),(572,13023977845517502349397),(573,1108003718786441373),(579,1071983720276877513),(580,119860593524820),(588,15301869686),(590,9335119974269313155112),(592,125357211312192),(598,126459139588160),(601,6715317451105015078933),(602,138553499295900),(604,106390194929471083625586717),(606,106390194929469984516341791),(610,139104194642135),(612,262472003637517751443241058334),(613,9076811514592278274198),(616,74357239914028594649227399),(618,815247201609703581),(620,15436677288),(623,1139531116677685405),(626,7933032301282316247190),(639,72241804197143180798927044),(641,316941969976553742040918384669),(643,126457260441652),(644,139104597156028),(645,15503966377),(647,119860794826885),(648,16980418748),(654,15436906723),(656,106390194929471083290042385),(657,126035239624311246548402236),(658,130857387475110),(664,129757741613220),(671,15503769766),(684,126035239624324990443864141),(685,15504023750),(686,32947139744644019507281964),(687,127008761372879),(689,4612122914324849532953),(691,1639370194458083372),(698,15503728823),(699,9335052405979573805214),(700,1135037413527748780),(704,74357719596934550942761128),(712,711647912471830561),(720,711652310518341665),(721,563009332753899549),(722,139104060145843),(726,106114952101929),(727,1108016364915269807),(728,126455917215785),(729,981897982156111924),(733,15504023687),(735,1130507972356915350),(746,316941969976585257892931043360),(764,8486204891529061244949),(778,139103590424767),(786,2990417),(787,8191322758109136871577),(791,139102583701558),(793,139103254085719),(794,1004420928095289396),(795,4722929492202869137428),(797,968374537145335967),(799,139104060407996),(801,9076766473646993825942),(808,15973728446),(815,8412417914134711410709),(816,84628386289094863456772113),(818,53803323994527478711566364),(819,135254829793439),(824,38690238328064459967733780),(826,3547445),(827,1135026966690889852),(829,12819292332),(830,2029380558681591226393),(832,3449113),(833,8486204919017993052181),(834,3514649),(835,3547417),(837,74357461319984127709347991),(840,1040457421293019302),(841,125355601149982),(842,1783483730447679532),(845,8590884919),(846,14610298723676822274079),(848,2531609),(849,8191196629828961018006),(852,3383607),(853,109963242799145),(856,15436906664),(858,292182262238226981049451331604),(860,139102986404013),(864,125907840344240),(867,9335047910077265846336),(868,32946918275626545650696196),(869,97021019953572243063930940),(871,126458870366249),(873,120411020517574),(874,609136020754375712235035672776),(875,756685010740740136),(876,14610298737421724516418),(877,139103590662340),(878,1026900988382969956),(879,900800198816596040),(880,8191322758108935544991),(881,80273342496852),(882,981897982156210240),(885,10330613552982870114321),(889,126458870956128),(892,3514711),(894,126455112728600),(898,1134987379439861884),(900,125355601100824),(902,3514721),(903,963850593599782998),(905,9076838541687533412518),(908,38219645829515324900525405569062936712),(910,819735405523927094),(911,1035908187637710950),(912,106390084249006641368277023),(913,129757741350981),(916,1008886589873487968),(920,1071983720276615343),(921,15302459433),(923,8449622214435878797445),(926,15302459560),(927,5756032705080064180249),(944,126459139489844),(949,139103590490293),(950,14362787959),(957,1013431975707672733),(960,940873120095352198416701071405),(973,126459139506230),(978,127008962699465),(979,711649014467035166),(988,1008926177124515936),(994,999917878961954963),(995,139103590547632),(997,981897982156275784),(998,702607724915138581),(999,85765463941141),(1000,292182262238226981049854009364),(1004,10330613552982870097937),(1005,130857253478605),(1013,130856783372447),(1026,1035923583082487951),(1038,619044376771883155458056511638),(1040,64987179116064012466552977),(1041,15839584432),(1049,1013431975439237273),(1051,11363577191111095369757),(1052,76473634888614243275817118),(1054,125357748830262),(1055,9335079444064575684662),(1056,15302459476),(1058,1540282755446382614),(1060,16913301621),(1063,38690238350582458104586260),(1064,126459139850336),(1065,15302295669),(1067,125357748813876),(1074,16779108542),(1087,15504023718),(1092,137453853221047),(1104,12953575596),(1108,292179541232660548004851425302),(1109,3416445),(1110,2596457951153752739105010149195808),(1115,16980435134),(1116,11437512784544503603222),(1122,93091568025196665124397081),(1132,139102986404021),(1133,139102986444981),(1134,559606929959856526646206447656),(1139,76171551115762211568451614),(1140,2548021),(1141,1108016365720846471),(1143,3416405),(1144,2596435660676447550407540109213716),(1146,35187996295192),(1148,2596435651003860257737006890876948),(1150,137454457438398),(1151,3449173),(1154,139104597409980),(1156,1013428127148458119),(1162,968384434159108228),(1163,139105000005825),(1166,106390194929469983308652561),(1170,8590385205),(1172,3416373),(1173,139101979771037),(1175,25692699239112873404039188),(1176,1071983718196240553),(1177,8590901301),(1179,3514709),(1180,7895931627206777421888),(1181,8302007725051375820960),(1182,8590901333),(1185,8590647381),(1186,9335065933273479381197),(1187,137454927274174),(1188,139100905914525),(1192,106115557081245),(1195,2287643992258964013076),(1196,316950433490362739825284718617),(1197,2596457951153752716569418014277668),(1199,14056941434712359321636),(1200,139101174472878),(1202,139100905971886),(1203,139104731644126),(1205,38690238328064460303278105),(1206,135255903707313),(1208,968373436358566035),(1210,135254829965484),(1211,12953534641),(1214,12544222866021097578525),(1215,139101174489269),(1219,15503728817),(1221,16845750444),(1222,8117414155484147056661),(1223,810733700538114069),(1229,3894668353094870811594667575279641),(1232,125907236135076),(1234,2793753),(1237,287229897544375165541547163668),(1238,1108016364915245215),(1239,14899667116),(1240,981897982156013608),(1241,139104731644094),(1243,74357719556380712880103558),(1244,7674624745369370738828),(1245,1108016365116547231),(1246,8523260544995784310824),(1248,1126035161672417439),(1249,15973589168),(1251,14899601567),(1253,972895730301067411),(1258,8264952076524132671509),(1262,1013428677844263072),(1263,8302021240249377882269),(1264,810733705034899477),(1265,8412399899736201928725),(1268,15436677161),(1269,2064501),(1270,139105000005820),(1272,67102245952114446658879623),(1273,2596457951153752788644606385995844),(1275,130856984846512),(1282,8523368653936024158343),(1283,138553767559292),(1285,130855843913911),(1286,1099004218328064201),(1290,135254829940908),(1291,9298194926832661831741),(1292,68727396532289),(1294,1040457420756091049),(1296,1108012517094187174),(1297,127008962437289),(1299,139102650876063),(1300,139103120842942),(1301,2352987320682783589940046306942996),(1302,139102650900639),(1304,423330872915607263595841219272227271393300),(1305,62871559003799854209179781),(1307,114852675792886372512571451),(1308,309514329408786528776199782420),(1311,123708548440233),(1313,869298093987979421),(1314,869298644079050780),(1315,139102650818719),(1316,1135029716073283614),(1317,138547122937940),(1318,15503851696),(1319,139104060186805),(1321,15503966398),(1322,125907840344228),(1323,127008761372873),(1324,1004420926617862174),(1326,96718788498638895130607647),(1327,76473561110662192471441564),(1328,138551351058529),(1329,127008023060646),(1333,1008928926910218396),(1337,981902380337037398),(1338,1108016365452378302),(1339,1040453574143320232),(1349,2352987320682783589940046306975769),(1350,106390195055573523063545888),(1354,9297978721614351212598),(1355,8523395679932774949014),(1356,972891882211819653),(1358,8191327264457543311495),(1360,137455463809199),(1362,7895918079571503816727),(1363,68916446482413364322566276),(1364,130856984895678),(1365,16980435137),(1367,139104127606967),(1370,8590884967),(1374,1035950524204638342),(1384,129757473218736),(1385,125359359328352),(1387,8590884951),(1388,1531292599292960835),(1391,98967321616436),(1398,1013431976714756297),(1399,8389574721),(1401,8389402679),(1417,8590958647),(1422,8389140535),(1425,127008761307337),(1426,93091568047714663261249556),(1427,16779108574),(1432,15101190334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080701 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8643385550fd9 0x9640780270fed 0x15543ea80270fa5 0xdac1914025804a) (w 0xbe1b8832b0446 0xce13585e30501 0x10e41380151051 0x1362f182e31189)) (q (w 0x1c4a029c36f0a65 0x37c05340798c06 0x3dc1d2407b823a 0x21632c81c680fb) (w 0x21e27081830235 0x146c43f823d0b01 0x4c44c85fd0afa 0x28aa044c1e70a9a))) (q (q (w 0x11ac54b408f8616 0x262052c4e701ca 0x97c26a409988d6 0x12fc3da89c71486) (w 0x35c19440a78976 0x24421280208157 0xa940ce82670112 0xac43f686eb0eb6)) (q (w 0x1bec3438107008e 0x291405380ab108a 0x2cc05784070f32 0x22608080151116) (w 0x10a435a84ef1355 0x153415587ec8123 0x35c40f85751132 0x250c53080890122)))) (q (q (q (w 0x17d42ed80151116 0x270c27086768113 0x6d44a88585138e 0x1d6c190819104ce) (w 0x1e640bf883502fa 0x2240b687b502ee 0x20d2044c0151116 0x5444582b7036e)) (q (w 0x226044877d0bb6 0x208c50e856d1141 0x16bc33b409184c6 0x17f42ba833903c2) (w 0x298430640a78afa 0x16ec43f8b23014e 0x842a688990a36 0x17d404487ed0026))) (q (q (w 0x22600a888b0bb6 0x29e30e84e10c9d 0x2202055c0b30fa1 0x8443a808914ae) (w 0x1fb42a688990a36 0xe1c0dc40138026 0x220404488748043 0x2e626086d88163)) (q (w 0x30623480df0579 0x15e2065c2b50025 0x18f2066c22707e6 0x18d2069c617021e) (w 0x43c1a4890507de 0x34e2ff80d30bfe 0x3663fd80150ff1 0xeea06ec26104b1))))) (q (q (q (q (w 0x2f2076c36f00c6 0x26e205ec38900ce 0x2b5c3fd40fb80de 0x201c32c85d70426) (w 0x3fe15587f101ce 0x3fc0ec887f10ad 0x16ca083cadf01ff 0x4462be81650fb6)) (q (w 0x4443f881b70ff9 0x175c3fd8b230aea 0x1ffc28d8245100e 0x41c3ff8025020e) (w 0x1d92083c0ff0516 0x1ff43f8804f0422 0x295c26985750b9a 0x1fe407f87d314ee))) (q (q (w 0x1aac073880702b6 0x3fe08380ff0fa6 0x3fc32c8303100d 0x3fc55a8800820f) (w 0x41e3fc85db020e 0x20042a682ab0fa5 0x3fe08387f101fe 0x1fc2083c5ad0fa5)) (q (w 0x1fbc2fb81070332 0x41e0ad80ff0ffa 0x1662069c5e901a5 0x2bcc3fe41158ad6) (w 0x91440380ff0fde 0x2bcc403411b8892 0x1ff407f87ef01ce 0x254589880681cf)))) (q (q (q (w 0x3fc3f788570a0e 0x23204ac0e7020e 0x195c3f8880701a6 0x1fec3fe80950cba) (w 0x7143f8408d8236 0x100c122409581fe 0x25440340d3811a 0x1f4c2d8857d01a6)) (q (w 0x152432c8366812b 0x1fbc2fb815b0c1a 0x17fc07f808d09da 0x23406c88010fe2) (w 0x201c4298a1881b3 0x15f426b80d30222 0x1fc404a80d90a16 0x23407f87ef0bee))) (q (q (w 0xb42298760812b 0x134c2858095060a 0x2343fc80150ff6 0x23604a85ad0fa6) (w 0x21ea01ec4050079 0x15343f040959556 0x16542c18a7281a7 0x15a421184a30952)) (q (w 0x152c43c885b0896 0x166a06cc6170a92 0x39e2b7863f0432 0xcc4539841f0952) (w 0x21ec45b81650afa 0xacc04640ff81b2 0x4462a4887a820f 0x44208dc4230295)))))) (q (q (q (q (q (w 0x21e41ab811b01e6 0x3fc44086591052 0x4762a6887a8237 0x1e4208fc423003a) (w 0x15941a785a312a2 0x114c0468ad11142 0x1f841588263147e 0x152c43d411f823e)) (q (w 0x15543f041238122 0x47e08f885b0246 0x16ec52989f70509 0x48e2be89870ab6) (w 0x17f42be851b0b01 0x47608e87e0824f 0x47c43441358aea 0x220432c88290236))) (q (q (w 0x208c08840ff81fe 0x185443c831b12ee 0x472088c8a10ae2 0x165a08dc111116e) (w 0x25842c2854905e2 0x21ec08d8263069e 0x20a44408111116e 0x3fc43b865d0cae)) (q (w 0x44645b887a81ff 0x21e204ac5490129 0x25630b8095122e 0x46e2eb849f1515) (w 0x21a200ec4230039 0xc2c18e88130236 0xccc49c877302c2 0x6543d681a10f22)))) (q (q (q (w 0x254440865710ee 0x2bc434411b81fe 0x1dcc43b81a10f22 0x25444086571272) (w 0x216a08ec0ff0666 0xac4046411f8a96 0x1f844948317028b 0x584081854d0cfe)) (q (w 0x47406881a10f22 0x1dcc43b81950f5a 0x3fc19986571272 0x34a08ec0951102) (w 0x34e08e88130556 0x216c07985530fc1 0x294c00e88790a0a 0x46c069887b0246))) (q (q (w 0x254440865710ee 0x140407340d381fe 0xcc45938a730a0a 0x185c45b81650afa) (w 0x39c06c887a81cf 0x197443b86591102 0x36607f80d31052 0x29ca073c2f70119)) (q (w 0x2a07fc4cd09ae 0x26a08dc04109a2 0x15f43f5409b8a36 0x48e2fa8878823b) (w 0x51e04680271059 0x213a0a5c4950881 0xe40d341518166 0xe6211893b157a))))) (q (q (q (q (w 0xc4a0aac23b03c9 0x262c169415b8bfe 0x24ca0bbc20f1142 0x63e281818d8b52) (w 0x26ba0c8c2a50119 0xfbc2bc419989a6 0x6ae25b82fa833b 0x277428b84ab000d)) (q (w 0x18da0d7c1a113be 0xf3c0d541b18aca 0x263c3e641ab878a 0x97c1ee41b5811a) (w 0xb240cc80070383 0xae423381af0356 0x17cc43d41af8846 0x741cc41c58bea))) (q (q (w 0x7c1e28423076a 0xd2a00fc36d0006 0x7c52a8357002a 0x1dca00fc1af0556) (w 0x1a00bc771002e 0x7c18e82c91662 0x1e4400a878e803f 0x29cc00a8488835f)) (q (w 0xc741648b310393 0x272c265838083a3 0x796303846701de 0x3dc02084630015) (w 0xd7a020c60708ce 0x104303846703ca 0x2422020c01f03a2 0x3bc15e41d181ee)))) (q (q (q (w 0x74623381d1078e 0x7a643d801510dd 0x183414d800101a5 0x175c0f485f30a6e) (w 0xce415582b90162 0x600f804103a2 0x216c00fc02d0331 0x60008859002a)) (q (w 0x24cc2d585a712b1 0x18942b340418cae 0x1df2069c3db0822 0xb8404a40cb8196) (w 0x7463198876812b 0x320f7c5630ecd 0x15c04641f587fa 0x4be097813e80af))) (q (q (w 0x4fe25584a5000d 0x7de2bf838d0a49 0x15e20ffc56300ad 0x16245544203844a) (w 0x1560c580548423 0x2a92109c0371409 0xdc1db421581ae 0x138c4b340378716)) (q (w 0x9e40fa42178b12 0x40c350803283eb 0x2b4082804c8067 0xb8c0b18032809b) (w 0x9ec0da878f0f56 0x4160ba873e8207 0x640b1c3550111 0x27b455586b0836b))))))) (q (q (q (q (q (q (w 0x2bcc3f68617021e 0x1f7c0da87e10bfe 0x1f840508162836b 0x28651680a082c7) (w 0x25431f84dd0939 0x1fb40878029043e 0x1f9a10ec6010cae 0x175c30685f30aea)) (q (w 0x24ac4d842238faa 0xa410f82fd09ba 0x88e3ea82230fda 0x12bc25380291361) (w 0x88c32b821d0fda 0x27b4358421d8faa 0x1fb445b810f0c2e 0x1f5418e86010cae))) (q (q (w 0x293c0c7808c8447 0x2843ce83ef0fbe 0x2340c787de844b 0x1e744d8822511b6) (w 0x87c05084bb09ba 0x1040c840298052 0xa43f682ad0ec6 0x1f5410e82230f06)) (q (w 0x18342ed87de8053 0x13a41bd40418bea 0x10602087e08143 0x10432b80950fd9) (w 0x13a440e40298052 0x20e27480828083 0x1f7a014c1b50051 0xb41824095802a)))) (q (q (q (w 0x543f081b589a6 0x87601487e30fbe 0x134c18281dd0d61 0x108c00e80150fc2) (w 0x1f7c01487e3043a 0x4ec47483168053 0x87600a87e08277 0x94c4d8841f1289)) (q (w 0x19643f6801b09a6 0x87e01487d68037 0x15f426c401b8036 0x6e00d84670806) (w 0x1f82111c659043d 0x88c3f682e10036 0x1f8c32e821e8037 0x4cc326401b8036))) (q (q (w 0x139c33341338b0a 0x89616d86708447 0x4de0af813702b9 0x57e1e784dd0da9) (w 0x29a113c2750119 0x1dec244422f865a 0x8f617f808c846b 0x232120c2890119)) (q (w 0x17ac04640bf817e 0x96613d85ee848b 0x232133c5ed0119 0xa9c046426d856a) (w 0x9e6154808c84eb 0x232138c2710119 0x6fc046427384e6 0x70e0e1808c837f))))) (q (q (q (q (w 0x266a0e5c27b0395 0xbb4046427d84f6 0xa164b2808c8503 0x232144c9710119) (w 0x10b4046428d851e 0xa4646c808c851f 0x23214bc8db0119 0x9ec4ea429b92fe)) (q (w 0xa8e2bb808c853b 0x232152c27b13c1 0x2ec04642a789aa 0xaa63b5808c8177) (w 0x502158c27b060d 0x9c046414184f6 0x8e13d8022804f 0x232065c0cb0119))) (q (q (w 0x1db4306408d8136 0x9ee093887a8137 0x14c2029c51b00a5 0xace2b5859f07c6) (w 0x171c2e683d90a49 0x138c2af85891262 0x270c08942b5871a 0x9cc2e942b98a86)) (q (w 0x86441142738c3e 0x118215ec8b70c7e 0x46c07c84cb0702 0x3b4009411b88ce) (w 0x12a41c0401387be 0x6243bd40ed8946 0xdd426d82348313 0x187426e864a846b)))) (q (q (q (w 0x9ac14942c58bfe 0x1744113811a8527 0x64044411b8b8a 0x22601380568033) (w 0x522113c3871261 0x23bc22a412f825e 0xd320a4c5e71252 0x165a164c3bd0d92)) (q (w 0x50210cc9b30432 0x1c4130853107d2 0x148a038c2bb0ad6 0x125411282db0466) (w 0x9ec1ab41418cb6 0x95c119c7e10a9a 0x986156882884af 0x41c3b680d91265))) (q (q (w 0x512130c82904c2 0x1db406c88291266 0x1c44343866084f7 0x5f427084f90f5a) (w 0x109420e875314e6 0x216a0bec4bb081a 0x28c06c817d0aaa 0x21dc20f80fe82fb)) (q (w 0x8ca0bec65102fa 0x1dcc409817d063e 0x5f612b859d0fc2 0x9ec0be85850465) (w 0x20a20bec2611052 0x5f4155817d026a 0x249440f41359052 0x8dc10a881282fb)))))) (q (q (q (q (q (w 0xce06b8032842b 0x196403a896d1055 0x70c29842338b06 0x2844e042378ada) (w 0x170453a40a18f3a 0x98633d864c84af 0x90213dc0270fcd 0x103c29042cd8386)) (q (w 0xb4e2ee8b24859f 0x15602a805d0125 0x1b403789f10dad 0x2dc35180dd00aa) (w 0x2ad202ac4e701ca 0x1763ef801b0bb6 0x25ac0138af30fa9 0x1b63ef84950036))) (q (q (w 0x1f6c4d84093843e 0x1f84195857d02ca 0x1f8c05bc7df002a 0x3f43f6809305db) (w 0x24e02e87e70ec6 0x2bcc38581410049 0x1f7c3ee801b059e 0x1f842068054804b)) (q (w 0x13cc0db81970f3a 0x71c38587830e42 0x2bcc3ea80270282 0x1f8c24a80250e8a) (w 0x3f405b87d70fda 0x1f9c2ed801b0052 0x9604987df00ba 0x176c00d8ad70fc1)))) (q (q (q (w 0x8fa049c7df00ab 0x8fe30180091396 0x84a167c50f1531 0xb3c36b80370472) (w 0x121c301851b047e 0x157c4d84037870e 0x1b43f6814d829a 0x146c01b846b0ec6)) (q (w 0x24c01787e30fae 0x1743f380250052 0x111c15088fc80db 0xe1c03684dd0c3a) (w 0x1f9c012809300f2 0x17a42e9402580ba 0x23742b1861d0fda 0x1d8c14580270052))) (q (q (w 0x1194235868b053e 0x12ec3ef843308b6 0x180c28d85370892 0x1f8c1c380790736) (w 0x146c0a6406d805e 0x1f52049c02500da 0x9f4013814d9626 0x24c3f684950052)) (q (w 0x1b401b846b0ec6 0x9400d802f0fc6 0x1c8c21e40378fbe 0x1cd410788ff0ada) (w 0x65c31889b70046 0x18343a285a70b52 0x1c2c3c180a9123a 0x71c16d82250ec6))))) (q (q (q (q (w 0x9c39885630282 0x176c01284bb0036 0x1f7c3f684950fba 0x1f5c2be854311d6) (w 0x180c00d814d0a36 0x3f401487ed006e 0x1743f3402385da 0x9a2011c023004b)) (q (w 0x6c56b40378496 0x15202ec0190bc2 0x1362011c7df0046 0x15b40504055816e) (w 0x14c42db817107de 0xe841b18533115a 0x23fc13f843d0366 0x1ce439a851b0cea))) (q (q (w 0x16a42f986310fce 0xb6c2f085ab0b4e 0x1543f187df0fba 0x1b600d8023091a) (w 0x1b2049c5e10c19 0xa43eb80930be2 0x1f52036c7df0036 0x18342fb85f304f6)) (q (w 0x1f7c2f0806d0127 0x176c049406d8036 0x28a2049c7df0036 0x1aec25d82e50616) (w 0xb6406a814909ee 0x1f7c00d8179016a 0x26c2050c0290fae 0x1e0c25384af04a6)))) (q (q (q (w 0x8c24680930142 0x1f843f680550fc6 0x8e3ef806d0032 0x18342f987a50fcd) (w 0x1f7c2ed80230036 0x1f8a02ac7df02c6 0x92036c055012a 0x1f8c03687e1005e)) (q (w 0xec2011c02300aa 0x138c2e68113083a 0x29dc369853f14ae 0x2522017c38708d6) (w 0x10742b7892b0266 0x1ac2036c9b100ab 0x1ac2049c023005e 0x185c036409594ee))) (q (q (w 0x92036c5ff04a6 0x11e454684bb14ee 0x5fc01187e5092a 0x6c3ef80290fae) (w 0x1b426e8094804b 0x1d8c01180250fda 0x160c1c740258126 0x12944d880298702)) (q (w 0x108c269850d0956 0x9601287e308ce 0x1cf2036c0a90481 0x9601280938046) (w 0x1f8a050c7df043a 0x1f8400c80a106aa 0x1f7a012c7df004a 0x134c04a405d80ba)))))))) (q (q (q (q (q (q (q (w 0x24c02e87e10046 0x110401782d08143 0x6c30685a90d62 0x1f8401187e50bca) (w 0x943c1849700ba 0x2843f180930fbe 0x12e425d8094805f 0x1e0c011801b0e16)) (q (w 0x1f7c02e87e1004a 0x23bc017401b8126 0x87c05087e30036 0x85a011c2b70037) (w 0x15543b740258c06 0x17624a8636805f 0x2042049ca951021 0x16a44f94095852a))) (q (q (w 0x204a050c5db0b4e 0x2d640a8811002a 0xa1a05bc4d30085 0x1aea089c82b09a6) (w 0x51400d41498292 0x58e2a7885c829b 0x39c14b83ef1209 0x152c44240e7848a)) (q (w 0x6fc00d421390ba 0x85e13a86f2837f 0x82210ec54d0035 0x1ee20d1c46b0346) (w 0x166a104c32b1386 0x171c593421f87ca 0x1ee411cc4e30abe 0x261c41180f307ce)))) (q (q (q (w 0x2b4a079c57d058a 0x15f407982c50412 0x26343c940f3930e 0x17d409d81690602) (w 0x4ee0e8888b10ee 0x73409d82b70ee9 0x1be422683770a7e 0x6c0a288b90d5a)) (q (w 0x36c18585f50aa2 0xc7440a88770f5e 0x147c0e88203019a 0x10943aa857d0b2e) (w 0xc8415f84bb149a 0x1874593848501e6 0xce44c381cf0f72 0x49a066c54f10ba))) (q (q (w 0xc7406688830122 0x28c3dc4091863e 0x18744c389c3149a 0x15f42fe80910c9a) (w 0x744577888a8123 0x20aa066c5f70147 0x165206dc091163a 0x15bc15e812787ca)) (q (w 0x138c3dc80db1116 0x20ac2be80cd09ba 0x2c7444540cd8122 0x20ac066857d098a) (w 0x17dc05188150122 0x28e048882b102a 0x17f452b838708b9 0x15f41138162819b))))) (q (q (q (q (w 0x36e0518a231106 0x196406d8ad710ed 0x96c511888b1092 0x28e048882b0146) (w 0x36e32681431385 0x28e051851b15a5 0x185c2ff84e70c95 0x50e12f82288277)) (q (w 0x1bf20a2c8a1069d 0x4ba0b1c27904ea 0x81411e806f013a 0x1eb400a87aa80df) (w 0x4be2a681e8813b 0x57413a80811009 0x1dfc33284db065a 0x584138828b020a))) (q (q (w 0x2060b1817502d6 0x9c4161821d0f65 0x9d40b1816b0102 0x2060b1817f042e) (w 0x2cc421380150469 0x3e196800f0e1e 0x2cc40c480a7000d 0x3c4075800f09b6)) (q (w 0x20410b860101ea 0x5840b1817b02fe 0x134c0cf400f865a 0x29c598813e814f) (w 0x1e9c05f806f0cf6 0x54c04e80ef01ee 0x5ac0408217001e 0x3e0b0816302fe)))) (q (q (q (w 0x3c3bf80f5035d 0x5ac0ba8081042e 0x472007c16302fe 0x5ac3ba406f89b6) (w 0x3a407a85a10f5e 0x2760bf8ad28103 0x1bc13a80270d25 0x29da037c00f02d6)) (q (w 0x543b9802f09a6 0x1bc13a801b0ee2 0x274384402f801e 0x3c13a8027005e) (w 0x543a8402f84f2 0x16440b7406f8ea6 0x29e0ca80c2813b 0x148c21f82d500d9))) (q (q (w 0x1c7a061c49511de 0x111436e8a570a92 0xf041ad83610f96 0xf341e3870507a6) (w 0x153c22286dc81d7 0x1c14075835b06c2 0x17fc072864281d7 0x3be26980fe81cb)) (q (w 0x57a078c601045d 0x17dc14940ff8bfe 0x47618f8aa0820b 0x12e2086c5e90219) (w 0x17840a5413f8cba 0x54e2ff82228297 0x15720afc60104c1 0x11ac05e41638aae)))))) (q (q (q (q (q (w 0x5ae12e801a817b 0x6a0b7c1bb0035 0xaac00d417b84c6 0x67e132801a8313) (w 0x6a0ddc2550035 0x7e400d41cf83e6 0x196032801a83e7 0x6a035c06b0035)) (q (w 0xabc00d405b80b6 0x80e13a801a83f3 0x6a0eac1d50035 0x76400d41db83b6) (w 0x6f60de801a83b3 0x6a031c0630035 0x7ec00d41f183e2 0x75e0eb801a83f7))) (q (q (w 0x6a102c26d0035 0x79c0f0401b83fa 0x78e0f381e283c3 0x12f20e5c1e70395) (w 0x119c23b41e7891e 0x156c2a5871e83fb 0x6f44d0420986ba 0x156c55a871e842f)) (q (w 0x1b7c0fe87b90cae 0x3ac1ad85d70412 0xf341e983c706ba 0x1c740ec85448413) (w 0x18342f985f70e3e 0x82436e85df06c2 0x7f43dc80eb0cae 0x1b7c1e383cd07a6)))) (q (q (q (w 0x7f62ff835b06ba 0x1b7210ec23b03c1 0x7f4111c2090a9e 0x154c52b86de83fb) (w 0x89e2a6871f06c2 0x7f411382090db9 0x15f41ae854083fb 0x195c02e420986c2)) (q (w 0x8262fe820880bb 0x3ac00a83550e51 0x3ae37181fd0e1e 0x108c445865d1265) (w 0x111c0644227906a 0xdac29585990812 0x6fc0c48227076a 0x1a4444c85f30036))) (q (q (w 0x19ec03e40c98162 0x6ec0b5820f04ee 0x3dc02d80450192 0x1a4444c80b10a9a) (w 0x7641c5853e808b 0x1f644983df0aa2 0x3260eb81df0869 0x1f402283890161)) (q (w 0x6f400d40458192 0x21fc127407d82d6 0x32402280f7940e 0x222c5308932808b) (w 0x29540f281890406 0x17cc03181fb03fa 0x32605880791132 0x24f453081991115))))) (q (q (q (q (w 0x1534064807d0312 0x2c403c88990be6 0x2c203cc0f710ea 0x3dc03c83df14c6) (w 0xcb4272808a80f3 0x1e2045c0f50232 0x7b4022c1d9008a 0x1a1435d81090682)) (q (w 0xb4c44c86a51252 0x5d449985ab0be6 0x23f203cc0ad05b2 0x219a056c32d0b7e) (w 0x1b841c380c98aaa 0x23f2056c0ad03b2 0x2b619680ad0b92 0x2c9c2be85c70a81))) (q (q (w 0x5ac0dd820e81ef 0x46603583b88213 0x15ac0bac17b0b3d 0x24441541bb883e) (w 0x139c04541d78cb2 0x77e1f2863e8117 0x7961c581db0a49 0xd4a0f6c19f0139)) (q (w 0x24436741fd86d6 0x150a114c023044f 0x196456b422f83b2 0x222c2eb82291056) (w 0xd62114c44903a2 0x3cc44242358cb2 0x8640ef40f39056 0x13743dc856f0b2a)))) (q (q (q (w 0x185c2fe8b270afa 0x75c44581d1004a 0xe9c1d6845a804b 0x28a436d826f03bf) (w 0x94c3dc8a6b0866 0x15a410c85851292 0xed211dc5110bfe 0x92e1dd823f88ae)) (q (w 0x1b0452a86db03e6 0x3f411d841d06d6 0x14c40ef859e8477 0x137418281bd0ada) (w 0x5ec36087b90866 0x222c32c82331056 0x153442885ff0476 0x94442854b10ba))) (q (q (w 0xa745188104837b 0x210c00d814d039a 0x8a43ba80d7110e 0x9ac14e892e83bf) (w 0xebc0ef81b3037e 0x8ce114842906c6 0x1704328858d0a59 0x85c4ba88a10b6a)) (q (w 0x187444488150466 0x5ec03a86c10f72 0x122c17484b4842f 0x16c075812502ee) (w 0x25d40ef85c30b8a 0x15b4295820f06de 0x16742cf858509fe 0x21ac4448815042e))))))) (q (q (q (q (q (q (w 0x21dc114846f03a2 0x1d436087b90c3a 0x5840a2412582f6 0x1ebc2e980ab058e) (w 0xb2c241864704e6 0x49430e820f0976 0x14a42b6852710d6 0x221442887b90a92)) (q (w 0x1dd40eb80750b0a 0x112431982291116 0x75e1f586090c16 0x20ac0eb81bd01b1) (w 0x7420ebc59f0b3a 0x74632c888b037a 0x744415817b03ae 0x77e012888483af))) (q (q (w 0x8a423742178a9a 0x940de887709fe 0x85c0bd81d70b3a 0x5320ebc1d11056) (w 0x1dd43d781690156 0x49411484bb0596 0x214443b854910d6 0x182c01281bd110a)) (q (w 0x10740e8882b0c12 0x85c0eb84250eaa 0x21742a581de804b 0x17fc0874025804a) (w 0x43e2ff847a8157 0x18e414283e50265 0x91430b856f0a12 0x20e40188242824b)))) (q (q (q (w 0x17fc26e84a709be 0x7cc11f81fc8063 0xfa41f286c114aa 0x1b4c372413394d6) (w 0x9bc1b583a7075a 0x20940998a290db6 0x15f4417854d0a96 0x17fc05586c70432)) (q (w 0x14442b480fd04a6 0x11cc06f84468267 0x12820b4c0ff072a 0x15bc09341bd8266) (w 0x20bc2be82c50dca 0x18fa0dec253037a 0xb14372856f0432 0x74612985ff0afa))) (q (q (w 0x6f40e88549105d 0xf520dec133105a 0x72c0a188a1116e 0x15bc31f83f101ce) (w 0x15bc31f83e502ea 0x39e0de80ab0266 0x56e0ad83ab088d 0x5d615289570f35)) (q (w 0x1eac408867d0ee1 0x31c06f81750f1e 0x1dc0a181b302b6 0x129c0b4859f084a) (w 0xa6c0ab825f0ae2 0x2c9c18288890616 0x39c00684dd1452 0x3ac0de8a2d0156))))) (q (q (q (q (w 0x1de09982530c2e 0x143c1b680630495 0x137400383d50326 0x6a063c13304a6) (w 0x5ec031830502de 0x5541ea8193095a 0x1dc09980c71452 0x9432e82e101b2)) (q (w 0x137444484ac80c7 0x25dc2cf40c78c2e 0x4a431f831907ca 0x8c42568a2d0156) (w 0x18c06380070ade 0x1409982530c2e 0x197417080d900ee 0x42415c4005804a))) (q (q (w 0xa2c1928551137a 0x18fa031c8b70afa 0x31e2b782b1024e 0xbbc06384af03a1) (w 0x22dc129882d00c6 0x4942be82c50276 0x87c31f40638bfe 0x15bc03180ab130e)) (q (w 0x15f4162800700c7 0x4cc1298077000a 0x9432e82e101b2 0xb14031800a800b) (w 0x167a031c2530afa 0x4a41f2817704be 0x15bc030863f0b4a 0x185c08e8a2d0792)))) (q (q (q (w 0x21ba030c0ab0bfe 0xd445154077870a 0x152423585f90ef2 0x1e6c2ee81930796) (w 0x185c4448a2d00c6 0x4b4514829b0616 0x55c253848d0bfe 0x64a055c4dd060a)) (q (w 0x59c515877708d6 0x1ec441f865f0f2a 0x28b403180770156 0x17742ff812d0616) (w 0x129c2468a290536 0x2c26e830502ae 0x14004825300c2 0x197417080d90266))) (q (q (w 0x18c2564061804a 0x36400280610266 0x16012865d05c2 0x2a9a030c5bb0869) (w 0x111c18280350ada 0xc48a800b09ba 0x2a01ac58d0012 0x18e2be8339058a)) (q (w 0x76c16281f70571 0x17fc0bd824f0afa 0x154444940778162 0x219c2aa80768157) (w 0x18603080aa80ef 0x111c182803f00f9 0xf7c360800b09ba 0x5ec02d807500c6)))))) (q (q (q (q (q (w 0x2c403b891500c2 0x940028a610cae 0x792001c0030012 0x1452540098afa) (w 0x295c064403f804a 0x2c42be89470b8e 0x78443f80aa80b7 0x1df4156805b063e)) (q (w 0x15f421a405b886a 0x138c4e1867680c3 0x1844b682c50ca2 0x10d2030c0b10bfe) (w 0x219c45480570f4a 0x1ed42aa816d01a2 0x17dc030830b0642 0x2262030c0b10032))) (q (q (w 0x18440f854d0aea 0x298432b803f00b6 0xe0018025000a 0x19dc03a847306fd) (w 0x15f452682c51386 0x93c01fc0b102f6 0x1b041ef405b8202 0x344454406182f6)) (q (w 0x239c40f830b02da 0x137430e88890c9e 0x19da031c0b10bfe 0x22642f9806300c2) (w 0x16c0a6817b00ea 0x195c43a8101007e 0x940028a610006 0xfc011877c807f)))) (q (q (q (w 0x195c0028a610006 0x7545104003804a 0x2c00680ea800b 0x12a42518007800e) (w 0x3609c886e8017 0x2c57680fd0325 0x8e30b8253164e 0x8a012c6b9135d)) (q (w 0xc17080d909a6 0x15b40b5859e8047 0x8c32c824e807f 0x20942a5882e80b7) (w 0x245202dc05b00c3 0x22642a681190026 0x4f406780ea8027 0x12dc085807280c7))) (q (q (w 0x1ac48a81a706da 0x119c2ff84d30232 0x1ce0cd80c10846 0x30421186590025) (w 0xc011805b08ce 0x16c0608063095a 0x160c1e840138006 0x12ac25286770702)) (q (w 0x1ed203bc4d315da 0x54c50a881f011e 0x15341ef803f0332 0x176c03b8799015e) (w 0x196400688990efa 0x106c0b084230bfe 0x134c02d8aed091a 0x3600980030046))))) (q (q (q (q (w 0x2854404808f0f45 0x12b401f819902a6 0x108c2ff80b30a9a 0x2bb4246841b02c2) (w 0x20d42f0800309a6 0x28aa03ec82f0046 0x1e8c185826f00da 0x54c50a88090236)) (q (w 0xfc1338a550332 0x1f42a684ad037e 0x20d441787690bc2 0x1234009800d104e) (w 0x108c20d8aed02c2 0xc26985ff00b6 0x1964021400d8046 0x8c001800d0162))) (q (q (w 0xcac3ed8676801b 0x1964058857d140e 0x8c006800302ca 0x192c26980b08027) (w 0x108c1f6821b0022 0x15f400186590026 0x4e011800d0bfa 0x209427685550225)) (q (w 0x3400180130086 0x4610d80108087 0x192a02dc57d149a 0x10c211805b016e) (w 0x342be85fd0026 0x54077400d8006 0x6ec43781e9060a 0xc0c9854b005a)))) (q (q (q (w 0x6d406c4013801a 0xc0098859002a 0xb44504013801a 0x1b630e80068087) (w 0x17fc2698b310c9e 0x4e4f4801280fb 0x1a047c1a10861 0x5ec52689c30832)) (q (w 0x2102055c57d02ca 0x134c06c845f002a 0xc0098a530422 0x134c2fe80f68027) (w 0x107c2b9859a815f 0x2bc1c68007016f 0x340218012815f 0x73408240138006))) (q (q (w 0x1a7c02386a90036 0x6e1358317009a 0x7423680390231 0x343b884231066) (w 0x4c20d80d9002a 0x7409740398006 0x4c20d800d0087 0x72201cc0030072)) (q (w 0x51432481c10876 0x1d40068951011e 0x106c211859d0b0a 0x1c62023c0130006) (w 0x5cc0ce806f0a56 0xcc05381fb0442 0x1f3c08182e30036 0x2d406b8047035e))))))))) (q (q (q (q (q (q (q (q (w 0x740bd800115a2 0x8c27688750846 0xe400a839b001a 0x4c001841b01b2) (w 0x34001841b0086 0x168c3c3401b8026 0x1f2019c81f1022 0x134c18281c1068e)) (q (w 0x85400a81028073 0xe406c80b1002e 0x456885650066 0x4c1cd802302f6) (w 0x6c0d281950342 0x3e200bc003001a 0x96428e85d3013e 0x15b430e84330996))) (q (q (w 0x86c5688035096e 0x6ac070825f0382 0x134c2ff8467060a 0x400e8423032a) (w 0x6840d280130736 0x8c00680030036 0x34009801d025e 0x340a680170006)) (q (w 0xf540ee8304802f 0x119c26980cd0846 0x3400b80030026 0x5400e83788037) (w 0xc00b801b01b2 0xffa001c00d0026 0xc34d800d83f2 0x49400340138bb6)))) (q (q (q (w 0x5e2ff825301fe 0x35409f84bb1429 0xf94034803f04de 0x1444129800706ca) (w 0x17fc0c9861701fa 0x74c2f987788037 0x3fc00d401d8ac6 0x6c08f887a8037)) (q (w 0x6e00e824f0032 0x93c1018b1307fd 0x11cc00d8003002e 0x8e001860c8037) (w 0x6c019c1c50bb6 0x152c43740138026 0x184009801b90b2 0x1e43cc40138426))) (q (q (w 0x183201ac0030efa 0x4ac40c4039838a 0xc016854b0332 0xc095402d8026) (w 0x10c00f880e8087 0xc01c8013005a 0x10641a140138bb6 0x7e0df82b3000e)) (q (w 0x32009c0130035 0x4c0838003124a 0x152c0c48818801b 0x226449980168037) (w 0xc00d85f70a96 0x219c0998192802f 0x249200bc333002e 0x4c00d802d8006))))) (q (q (q (q (w 0x64200dc013029a 0x2bcc40780399266 0x5c00d88610be6 0x4c00684730006) (w 0x3600981b50426 0x71400bc0031265 0x4c0a6800d0037 0xc402a8006801b)) (q (w 0x2062009c61704a6 0x1774018c003156a 0x4a026c1f9008f 0x249402640138bfe) (w 0x82c3bc404d8006 0x129c01240558006 0x8c402c800709ba 0x22643cb802584a6))) (q (q (w 0x17cc034c83700c3 0x18203ac0170b56 0x24cc2d485f312fa 0x1d400186a5126e) (w 0x15602380550ac6 0x154030cab5105d 0x221202ac5dd0006 0x13400180550416)) (q (w 0x1ca026c003124a 0x2bb428a811901da 0x13423384d30846 0x94c0054055801a) (w 0x207c03b80348017 0xd62698aed0016 0x1d9c090803f0331 0x108c001803512d6)))) (q (q (q (w 0x24942698aed091a 0x34026800300aa 0xd62ee800300c2 0xd443785f3002d) (w 0x2c402c8510806b 0x21e43c8881303a6 0x2c42888878807f 0x13616a82db0032)) (q (w 0x1a00dc0350035 0xd60c580870106 0x1c26e82a3012d 0x94c15481250a3a) (w 0x1562ff828f048a 0x30a01bc3f7006d 0xa4003405986c6 0x2bb423384ab094a))) (q (q (w 0x2ad444c402989a6 0xc2030c5db0006 0xc0308b130bb6 0x3400d80550406) (w 0x27ac30640318066 0xe1400182a900c3 0x6c018886f0be6 0x1374003400d801a)) (q (w 0x17cc2fb88188037 0x1ce19988f48063 0x62400180311265 0x36006814d001a) (w 0x24ca03ac00302f9 0x1e600180778eda 0x1ea03ec10d01f9 0x14cc21982230b7a)))))) (q (q (q (q (q (w 0x6cc1b180070056 0x65c13f843d0576 0x19d447f8065033e 0x247439c87350e8e) (w 0x89438586310152 0x5042d585a70b52 0x20543c381d30126 0x2142ed8003101e)) (q (w 0xc03a892505b6 0x76428d832b0b76 0xae006807d10fe 0xac3be8b130ecd) (w 0xc43f81d900fa 0x7b406d402b801a 0xb1409d80071386 0x20f2032c61704a6))) (q (q (w 0x83400181f9124a 0x4ac40a402b8056 0x1f40ec80750ac6 0x1d6006800310fe) (w 0x17f455782191209 0x16e4503807b8afa 0x17f441e81d90a86 0x20e001812b0afa)) (q (w 0x4ac41e80a3045d 0xac03a80830ac6 0x342be85fd0006 0x21fc49289bc8057) (w 0x20941cf800d0006 0x2540a4402b8056 0x4c03282eb0966 0xc492881f102a)))) (q (q (q (w 0xac06281d90bfa 0x143a009c00d0afa 0x11ac1d881a30da6 0x15f4062800900d6) (w 0x19652b85cd070e 0x4c09581ef1029 0x15f406281d90006 0x4e006802b00ca)) (q (w 0x314009802d1379 0x4e006857d0056 0x1dc0ec822d00f5 0xae00680030162) (w 0x1e40fc83550ee5 0xd6443b402d8ac6 0x4c015802d0006 0x26f443f84988057))) (q (q (w 0xac41485f50006 0xc492800d0026 0x157c20f80068027 0x134c59385c700b6) (w 0x5ac05b402b82ca 0x171c325815f01de 0x15f42fe81d90a86 0xac00a8079005b)) (q (w 0x1a009c00d0026 0x16e2be82c50472 0x2c403980b300b9 0x159455589c300b6) (w 0x2440bd857d0b2e 0xc4928013001a 0x4e00680130156 0x15941b180a10c19))))) (q (q (q (q (w 0x6fc133852f0a66 0x16e2ed80030a36 0x94c09282c5000d 0x116022881e80cb) (w 0x20f2035c0130409 0x16e40a809300b6 0x7c412080bf0175 0xc2c16f87870502)) (q (w 0x11e454684bb11fa 0x171c2dc85cf102e 0x31452b87a503aa 0x16c0bf80930012) (w 0x80c40488150ece 0x15f4032804500d6 0x4c00685fd0006 0x1162ed80030d36))) (q (q (w 0x176c00182030135 0x822022c0450026 0x14591820f03ea 0x6fc13382e700a6) (w 0x242fe851b011a 0x4c0a68044800b 0x21fc0e7801e8013 0x1db400fc49902ca)) (q (w 0x34001802d0056 0x2600480150026 0x2102009c9251021 0x15f40ec887f018a) (w 0xc0098009001a 0x6dc413402d8012 0x3443585dd0aea 0x4c004802d10d2)))) (q (q (q (w 0x21a2009c0090006 0xc009802b06b2 0x8a009c009001a 0x20442fb806513d6) (w 0x17f4009857d0406 0x2102011c009001a 0xb6004800d00fa 0xb4022c9eb036d)) (q (w 0x24435802310d2 0xb40028498805b 0x8c43485f50006 0x7c004800d0026) (w 0x8c43485f50006 0x16004800d0026 0x144138aab00c1 0x8c43485f50006))) (q (q (w 0x63a002c009001a 0x8f416640098976 0x17d400b400d84ce 0x222c45b88848027) (w 0x7e08880b0802f 0x15544f488b710cd 0x9444c4023800a 0xb62f980310bf2)) (q (w 0x15441ea88b71125 0x28a43174031800a 0x243cb4053851a 0x11c44c80251452) (w 0xc400b801f0f4a 0x64001854d0046 0x1e9444c4009800a 0xc400bc01f0552))))))) (q (q (q (q (q (q (w 0x14004854d0046 0x1dfa004c0190616 0x28a45138a59004a 0x161401d81e2804b) (w 0x17242e886550c76 0x189c01e405b8bfe 0x574056805b01ca 0x1e643be80e90306)) (q (w 0x94524881f0f6a 0x1040788006804b 0x185c11880e30306 0x1dcc3c887ad0c02) (w 0x9601288130162 0x22640238a470f65 0x8c018801f0f4a 0x7e00c80050a9a))) (q (q (w 0xa4201ec0090616 0x12ec2ea82d514be 0x5e4098824500a6 0xf0c01280cb092e) (w 0x9600280190006 0x21dc445828f0f5d 0x153400b80228083 0xf4012804100ae)) (q (w 0x6418580050012 0x1e9409988988013 0x142a680230062 0x640048135002f) (w 0x1b2c1a040098616 0x5c424a802583a6 0xf616d85db0006 0x10642e87a51105)))) (q (q (q (w 0x15342aa8551110a 0x14e0048005007a 0xf4029823510ed 0x1e9440b40538012) (w 0x11e023880f00af 0x26431385d10115 0x27a43cb84e70306 0x16e2a687790f66)) (q (w 0x9616d80030049 0x58404e88210f51 0x374227811480cb 0x1c399874f0b6e) (w 0x6b447e89bb04ae 0x15542ff84e7135a 0x1d7a035c57d000a 0xad4040806b00ca))) (q (q (w 0x15542a8804700b6 0x158c02981c70616 0xc16d86710152 0x1424a80250302) (w 0x257a023c5db0012 0xd403886310366 0x38c03385ab0b4e 0x1eb442d8879007e)) (q (w 0xc3a987730f22 0xb6c19986230bb6 0x1e40db8563092a 0x60402385550aa2) (w 0x19c4054802502c2 0x71c18585db092a 0x2416d8003000a 0x6b442e402580a6))))) (q (q (q (q (w 0x3d42a68555110a 0x1ebc40a800509ce 0x21da01ac053004a 0x9401a803f9286) (w 0x15c40c40258006 0x9e43bc4035901e 0x173402740478a9a 0x13e399877714ae)) (q (w 0x142a88047004e 0xd04365860c808f 0xdc27d40538006 0x1c441d1872103ce) (w 0x1a1c47788ab0d7e 0x1a74024867f0d0a 0x224425805305ba 0x15542a88035008e))) (q (q (w 0xc18681710a9a 0xa6424a80050bb6 0x4dc00640378892 0x8ac0f182a70076) (w 0x80427380f50c76 0xb7416b87b3142e 0x11c029808903fe 0x154401a8271005e)) (q (w 0xa6401b854d0aaa 0x188c18585db0892 0x2424a8025000a 0x21ec0138878801b) (w 0x6dc409854d0aa2 0x2834003402f8bb6 0x14006802e806f 0x9c441400d804a)))) (q (q (q (w 0x20542a68551110a 0x360028025001a 0x15342aa85510069 0xab43bc4025800a) (w 0x1e94412402f905e 0x23c201dc575105a 0x5b424a8a39029e 0xec01780b3031a)) (q (w 0x942a685550aa2 0x962ed80050006 0x2a341d181e70171 0x2b64001816d0092) (w 0x64401d882e80a7 0x15342aa8551006a 0x96002802500af 0x1e8452c81870f0d))) (q (q (w 0x1e5a02dc5ff1012 0xec3d9882f021e 0x16c2a685550aa2 0x940028003038e) (w 0x1402b8009001a 0xd5409a4025801a 0x260068009004a 0x3400482271055)) (q (w 0x49400d4009800a 0x362ff8a2904a6 0xfa004c0430011 0x221442e88830f4a) (w 0xc2a685550aa2 0x441f6401b800a 0x46211857d10ca 0x16dc2e3861d006d)))))) (q (q (q (q (q (w 0xac32783d513d2 0x2cc400285ff09a6 0x7a4008885a804b 0x142a68555004a) (w 0xc2c00480150023 0x21fc2dd821c8013 0x50416d82c0804b 0x144416a88f8806f)) (q (w 0x7c44c802d02e2 0x242ed8003006e 0x142a6888507aa 0xb24264401f8b56) (w 0x14c02584fb07ee 0x1c343c084f7087a 0x23bc45585590d02 0x1aec35e86bf092a))) (q (q (w 0x3400782071132 0x169c2d4801f008e 0xd400485db0006 0x112414c85550aa2) (w 0x142a6884b110a 0x362ed80030c1a 0x7e01187a50061 0x1ccc4f180a50f61)) (q (w 0xc01b803d044a 0x11a011c4950aa2 0x7c02080230112 0xd42248009001a) (w 0x142aa854d0aa2 0x7e01b8068801b 0x70c11b80591131 0x7c02a827104ce)))) (q (q (q (w 0x183435d85ab1252 0x22143d98171067e 0x176c00183d513d2 0x14199854d0012) (w 0x1e9403e8866803f 0x295c2dc807a805b 0x155401687331126 0x13a016c0050aa2)) (q (w 0xb401180270112 0xcb433d801f0082 0x242248035001a 0x142a885550a9a) (w 0x50414180b0801b 0x9fc43b88790366 0x24a430685ab0bea 0xc026833b0d76))) (q (q (w 0x142a880090bb6 0x20540db88128013 0x9c091860c803f 0xcc004801f0006) (w 0x142a885db001a 0x1f644d2814a8013 0x56430687590b52 0xbc059815105aa)) (q (w 0x64400b81c70f2e 0xd401d882f063a 0x15342ed800301e6 0x3600285510aaa) (w 0xc40c8039105d 0x4d42fa80050a9a 0x10040364017801a 0x294c19c855b10ca))))) (q (q (q (q (w 0x205a011c809102e 0x4c09a402f804a 0x15d40a34013801a 0x205c01280228063) (w 0x5c009c0130062 0x1a6c00285510012 0x1cda004c5db0006 0x18c07581a900be)) (q (w 0x41968a9d0f8a 0x134c01484670836 0x7a41ea89e91032 0x4400285550a9a) (w 0x282a000c009002a 0xac017885b0846 0x15442aa80010afa 0x2400a8011000a))) (q (q (w 0x2f40dc40018086 0x1fc075400981d2 0x61408b80fb1466 0x1a52008c4250512) (w 0x1e5a011ca5d0092 0xc0e3801d0012 0x28dc0b1862c8013 0x16a42d388ab0ab2)) (q (w 0x8c00887b2803b 0x9e402e87790d06 0x13dc1fb84bb01a6 0x1aec33f870b09f6) (w 0x212c44a82470006 0x9443ac824d0492 0x3c24a8001000a 0xc00e860c801f)))) (q (q (q (w 0x3a008c4950bb6 0x4430681c50012 0x1d6421287c71132 0x20641288249049a) (w 0xf544f48017110a 0xc2a685550aa2 0x412385db000a 0x262ed80030d36)) (q (w 0xd2007c5e900f5 0x15442aa8537005a 0x3c43c4011800a 0x154400888130162) (w 0x6434d800f800a 0x4600485db0006 0x8200bc2db12b5 0x1ccc3ab8777084a))) (q (q (w 0x169c00b80270112 0xd4128860d0b56 0x176c0018449001a 0x15442aa80090a6e) (w 0x1254002800103d6 0x169c00b400d8022 0x176c00181d30b56 0x9c00f4017892a)) (q (w 0x7ac00485db002e 0x3400880050002 0x5c0db8878802f 0x3400285510bb6) (w 0x142a880090026 0x6c00180111626 0x223400580fc8013 0x1544007889903d2)))))))) (q (q (q (q (w 0x2400a80050a9a 0x594057400b8086 0x15b4568400d8afa 0x1a0c24681b0801f) (w 0x1440148aed15a2 0x1554015875910c2 0x91c00184d30a9a 0x14128800b0012)) (q (w 0x29340f4400b8002 0x2c03784270a9a 0x4123800504a2 0x34182400b8012) (w 0x1554412400d89a6 0x412383ed001a 0x540058135000a 0x3c182400d8012))) (q (q (w 0x15341ea89e9105e 0x2c09a84d3001a 0x41238009002a 0x24cc0134001800a) (w 0x1e9443485f50006 0x155442c855110da 0x4002854d10de 0x9445b80448013)) (q (w 0x21b43d288690012 0x21bc2aa88590aa2 0x2600080050a9a 0x15f40b287db000d) (w 0x2c004886a8017 0x2164436855b0706 0x15342aa855110de 0x12004c001000a)))) (q (q (w 0x1a005c00106f2 0x15f416284e30672 0x21b42a98858800f 0x19442e3802514ae) (w 0x14003857d164e 0x400488270016 0x400488270aea 0x9419740078016)) (q (w 0x16000800b000a 0xc00288b700c1 0x1c43485f50016 0x209c00585750002) (w 0x10012 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  intro h44 h52 h60 h81 h92 h106 h120 h127 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2080701 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z334,Z4131,Z334,Z334⟩,(R Z1311 u28 28),(R u101 Z2311 101),Z3434⟩,⟨Z565,Z1544,Z2465,Z3752⟩,⟨Z797,Z1796,(R u120 Z2839 120),Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4065,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R u120 Z2053 120),(R u121 Z3150 121)⟩,⟨(R u65 Z447 65),Z1384,Z2353,Z3564⟩,⟨Z656,(R u127 Z1589 127),(R u52 Z2553 52),Z3833⟩,⟨Z819,(R u52 Z1830 52),(R u57 Z2915 57),Z3965⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R Z2140 u44 44),(R Z3210 u128 128)⟩,⟨(R Z509 u106 106),(R u21 Z1456 21),Z2391,Z3619⟩,⟨Z719,(R Z1632 u28 28),(R Z2641 u116 116),Z3897⟩,⟨Z925,(R u37 Z1882 37),(R u121 Z2936 121),Z3990⟩⟩,⟨⟨⟨Z182,Z4107,Z182,Z182⟩,(R u120 Z1224 120),Z2220,Z3317⟩,⟨Z543,Z1517,(R u127 Z2424 127),Z3689⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z3920⟩,⟨(R Z983 u81 81),Z1931,(R u57 Z2952 57),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u101 Z2000 101),(R u60 (R u52 Z3057 52) 60)⟩,⟨⟨(R Z347 u69 69),Z4136,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1339,(R u101 Z2322 101),Z3443⟩,⟨(R (R Z591 u28 28) u44 44),Z1548,Z2474,Z3758⟩,⟨Z807,Z1800,(R u127 Z2849 127),Z3946⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u57 Z2067 57),Z3173⟩,⟨Z459,(R u92 Z1423 92),Z2369,Z3572⟩,⟨(R Z666 u69 69),Z1596,Z2584,Z3865⟩,⟨Z824,Z1846,(R u57 Z2921 57),Z3969⟩⟩,⟨⟨⟨Z149,Z4088,Z149,Z149⟩,Z1187,Z2170,(R u127 Z3257 127)⟩,⟨Z513,(R u85 Z1481 85),(R Z2408 u63 63),Z3637⟩,⟨Z723,(R u92 Z1643 92),(R u60 (R u52 Z2649 52) 60),Z3903⟩,⟨(R Z930 u81 81),(R u101 Z1891 101),(R u121 Z2940 121),Z3999⟩⟩,⟨⟨⟨Z186,(R Z4114 u106 106),Z186,Z186⟩,Z1229,Z2256,Z3322⟩,⟨Z548,Z1529,(R u127 Z2428 127),Z3708⟩,⟨Z782,Z1735,(R u120 Z2790 120),Z3925⟩,⟨(R u52 Z999 52),(R u101 Z1936 101),(R u121 Z2977 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4054 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1078 21),(R Z2034 u56 56),(R u57 Z3111 57)⟩,⟨⟨Z404,Z4143,Z404,Z404⟩,(R Z1364 u28 28),Z2335,Z3505⟩,⟨Z618,Z1561,(R Z2484 u128 128),Z3764⟩,⟨Z811,Z1811,(R u120 Z2895 120),Z3951⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4073,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1143 21),(R u57 Z2080 57),Z3181⟩,⟨Z474,(R u92 Z1431 92),(R Z2376 u106 106),Z3598⟩,⟨Z671,Z1600,(R Z2590 u116 116),Z3874⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1865 u116 116),(R u57 Z2928 57),Z3973⟩⟩,⟨⟨⟨Z161,Z4092,Z161,Z161⟩,Z1199,(R Z2194 u44 44),(R (R u127 Z3261 127) u128 128)⟩,⟨Z518,(R u85 Z1493 85),Z2413,Z3652⟩,⟨Z746,Z1659,(R u60 (R u52 Z2662 52) 60),(R Z3907 u106 106)⟩,⟨Z956,(R u101 Z1896 101),(R u121 Z2944 121),Z4013⟩⟩,⟨⟨⟨Z288,(R Z4118 u106 106),Z288,Z288⟩,(R u121 Z1265 121),(R (R Z2273 u106 106) u124 124),Z3333⟩,⟨Z555,Z1536,Z2445,Z3715⟩,⟨Z787,Z1757,(R u120 Z2794 120),(R Z3929 u106 106)⟩,⟨(R u92 Z1017 92),(R u101 Z1940 101),Z2999,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u120 Z2045 120),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1373 92),Z2345,Z3524⟩,⟨Z647,Z1580,Z2488,Z3810⟩,⟨Z815,Z1817,(R u120 (R Z2908 u116 116) 120),Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R Z2112 u106 106),(R Z3205 u128 128)⟩,⟨Z488,(R (R u92 Z1444 92) u124 124),(R Z2381 u106 106),Z3613⟩,⟨Z700,(R Z1627 u28 28),(R u52 Z2597 52),Z3879⟩,⟨Z920,(R Z1869 u116 116),(R u121 Z2932 121),Z3983⟩⟩,⟨⟨⟨Z176,(R Z4103 u106 106),Z176,Z176⟩,(R u120 Z1218 120),Z2214,(R u60 Z3277 60)⟩,⟨Z528,Z1512,Z2417,Z3665⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z3911⟩,⟨Z971,(R u37 Z1906 37),(R u60 (R u57 Z2948 57) 60),Z4020⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4125,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1280 121),(R u37 Z2287 37),Z3359⟩,⟨Z559,Z1540,(R Z2460 u44 44),Z3722⟩,⟨Z793,Z1770,Z2804,Z3933⟩,⟨Z1027,(R u37 Z1969 37),(R u57 Z3013 57),(R Z4039 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R u121 Z3039 121)⟩,⟨⟨Z335,Z4133,Z335,Z335⟩,(R Z1312 u28 28),(R u101 Z2313 101),Z3436⟩,⟨(R (R Z588 u28 28) u44 44),Z1545,Z2468,Z3754⟩,⟨Z804,Z1797,(R u127 (R u120 Z2840 120) 127),Z3943⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4066,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1110 85),(R u120 Z2054 120),Z3158⟩,⟨(R u65 Z449 65),Z1393,Z2358,Z3566⟩,⟨Z660,Z1591,(R u52 Z2557 52),Z3835⟩,⟨Z821,(R u52 Z1834 52),(R u57 Z2917 57),Z3966⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4085,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R Z2141 u44 44),(R u127 Z3251 127)⟩,⟨(R Z510 u106 106),(R u21 Z1461 21),Z2395,Z3620⟩,⟨Z720,(R u92 Z1633 92),(R Z2642 u116 116),Z3898⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),(R u121 Z2937 121),Z3993⟩⟩,⟨⟨⟨Z183,Z4108,Z183,Z183⟩,(R u120 Z1226 120),Z2221,Z3318⟩,⟨Z544,Z1519,(R u127 Z2425 127),Z3692⟩,⟨Z778,Z1712,(R u101 (R u85 Z2746 85) 101),Z3922⟩,⟨(R Z985 u81 81),(R u101 Z1932 101),(R u57 Z2953 57),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4051,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),Z2009,(R u60 (R u52 Z3063 52) 60)⟩,⟨⟨(R Z349 u69 69),Z4139,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1341,Z2325,Z3449⟩,⟨(R u92 Z597 92),Z1553,Z2476,Z3759⟩,⟨Z808,Z1801,(R u127 Z2850 127),Z3947⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,Z1129,(R u57 Z2070 57),Z3174⟩,⟨Z463,(R u92 Z1425 92),Z2370,Z3574⟩,⟨(R Z668 u69 69),(R u127 Z1597 127),Z2586,Z3866⟩,⟨(R u21 (R u1 Z836 1) 21),Z1849,(R u57 Z2922 57),(R Z3970 u106 106)⟩⟩,⟨⟨⟨Z155,Z4089,Z155,Z155⟩,Z1190,(R Z2191 u44 44),(R (R u127 Z3258 127) u128 128)⟩,⟨Z515,(R u85 Z1482 85),Z2409,Z3639⟩,⟨Z724,(R u92 Z1644 92),(R u60 (R u52 Z2655 52) 60),Z3904⟩,⟨(R Z933 u81 81),(R u101 Z1892 101),(R u121 Z2941 121),Z4001⟩⟩,⟨⟨⟨Z187,(R Z4115 u106 106),Z187,Z187⟩,(R u57 Z1239 57),Z2258,Z3327⟩,⟨Z550,Z1530,Z2430,Z3710⟩,⟨Z783,Z1750,(R u120 Z2791 120),Z3926⟩,⟨(R u52 Z1002 52),(R u101 Z1937 101),(R u121 Z2979 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4055,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R Z2036 u56 56),(R u57 Z3112 57)⟩,⟨⟨Z405,Z4146,Z405,Z405⟩,(R Z1365 u28 28),Z2336,Z3517⟩,⟨(R Z642 u5 5),Z1570,(R Z2485 u128 128),Z3776⟩,⟨Z812,Z1813,(R u120 Z2901 120),Z3952⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4074,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1154,(R u121 Z2102 121),Z3183⟩,⟨Z475,(R u92 Z1432 92),(R Z2377 u106 106),Z3604⟩,⟨Z694,Z1606,(R Z2591 u116 116),Z3875⟩,⟨Z883,Z1866,(R u57 Z2929 57),Z3974⟩⟩,⟨⟨⟨Z164,Z4093,Z164,Z164⟩,Z1213,(R Z2195 u44 44),(R (R u127 Z3262 127) u128 128)⟩,⟨Z519,Z1496,(R u127 Z2414 127),Z3656⟩,⟨Z751,(R u37 (R u1 Z1666 1) 37),(R u52 Z2663 52),Z3908⟩,⟨Z959,(R u101 Z1898 101),(R u121 Z2945 121),Z4017⟩⟩,⟨⟨⟨Z290,(R Z4119 u106 106),Z290,Z290⟩,(R u121 Z1268 121),(R (R Z2275 u106 106) u124 124),Z3337⟩,⟨Z556,Z1537,(R Z2456 u44 44),Z3716⟩,⟨Z788,(R Z1760 u106 106),(R u120 Z2795 120),Z3930⟩,⟨(R u92 Z1020 92),(R u101 Z1941 101),(R u60 (R u57 Z3001 57) 60),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),Z2048,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z441 65),Z4158,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1375 92),Z2346,Z3525⟩,⟨Z648,(R u127 Z1583 127),(R u121 Z2516 121),Z3816⟩,⟨Z816,Z1818,(R (R u120 Z2909 120) u128 128),Z3961⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4081 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),Z2135,(R Z3206 u128 128)⟩,⟨Z491,(R (R u92 Z1445 92) u124 124),Z2382,Z3615⟩,⟨Z704,(R Z1628 u28 28),(R u52 Z2604 52),Z3881⟩,⟨Z921,(R Z1870 u116 116),(R u121 Z2933 121),Z3985⟩⟩,⟨⟨⟨Z177,Z4104,Z177,Z177⟩,Z1219,Z2217,Z3280⟩,⟨Z531,Z1513,(R u127 Z2418 127),Z3668⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z3916⟩,⟨Z972,(R u37 Z1908 37),(R u60 (R u57 Z2949 57) 60),Z4021⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4126,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1288,(R u101 Z2304 101),Z3408⟩,⟨Z560,Z1541,(R Z2461 u44 44),Z3724⟩,⟨Z794,Z1782,Z2806,Z3935⟩,⟨(R u92 Z1029 92),(R u101 Z1985 101),(R u57 Z3015 57),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u101 Z1997 101),(R u121 Z3040 121)⟩,⟨⟨Z343,Z4134,Z343,Z343⟩,(R Z1314 u28 28),(R u101 Z2317 101),Z3437⟩,⟨(R (R Z589 u28 28) u44 44),Z1546,Z2470,Z3756⟩,⟨Z805,Z1798,(R u127 (R u120 Z2841 120) 127),Z3944⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4067,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),(R u120 Z2056 120),Z3161⟩,⟨(R u65 Z450 65),(R u92 Z1421 92),Z2359,Z3569⟩,⟨Z663,(R u127 Z1592 127),Z2566,Z3854⟩,⟨Z822,(R Z1840 u44 44),(R u57 Z2918 57),Z3967⟩⟩,⟨⟨⟨Z139,Z4086,Z139,Z139⟩,Z1180,Z2142,(R u127 Z3252 127)⟩,⟨(R Z511 u106 106),(R u85 Z1475 85),Z2400,Z3632⟩,⟨Z721,(R u92 Z1637 92),(R Z2644 u116 116),Z3900⟩,⟨Z928,(R u101 Z1889 101),(R u121 Z2938 121),(R Z3995 u106 106)⟩⟩,⟨⟨⟨Z184,Z4109,Z184,Z184⟩,(R u120 Z1227 120),Z2222,Z3319⟩,⟨Z545,Z1524,Z2426,Z3694⟩,⟨Z780,Z1726,Z2753,Z3923⟩,⟨(R Z988 u81 81),(R u101 Z1933 101),(R u57 Z2954 57),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1073 85),Z2011,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u188 188)⟩,⟨⟨Z401,Z4141,Z401,Z401⟩,(R Z1362 u28 28),Z2329,Z3458⟩,⟨(R u92 Z607 92),Z1556,(R Z2482 u128 128),Z3762⟩,⟨Z809,Z1808,(R u120 Z2888 120),Z3949⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,(R u21 Z1140 21),(R u57 Z2074 57),Z3179⟩,⟨Z471,(R u92 Z1426 92),Z2371,Z3578⟩,⟨(R Z669 u69 69),(R u127 Z1598 127),(R Z2588 u116 116),Z3868⟩,⟨(R u21 (R u1 Z842 1) 21),Z1855,(R u57 Z2924 57),Z3971⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,Z1193,(R Z2192 u44 44),(R (R u127 Z3259 127) u128 128)⟩,⟨Z516,(R u85 Z1484 85),(R u127 Z2411 127),Z3641⟩,⟨Z734,(R u92 Z1649 92),(R u60 (R u52 Z2656 52) 60),Z3905⟩,⟨Z936,(R u101 Z1894 101),(R u121 Z2942 121),Z4003⟩⟩,⟨⟨⟨Z284,(R Z4116 u106 106),Z284,Z284⟩,(R u57 Z1248 57),Z2267,Z3328⟩,⟨Z551,Z1532,Z2435,Z3712⟩,⟨Z784,Z1751,(R u120 Z2792 120),Z3927⟩,⟨(R u52 Z1008 52),(R u101 Z1938 101),(R u121 Z2981 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),Z2042,(R Z3129 u63 63)⟩,⟨⟨Z429,Z4148,Z429,Z429⟩,(R Z1366 u28 28),Z2341,Z3521⟩,⟨(R Z644 u5 5),(R Z1577 u63 63),(R Z2486 u128 128),Z3784⟩,⟨Z813,Z1814,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3953⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4077,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u121 Z2106 121),Z3184⟩,⟨Z478,(R u92 Z1434 92),(R Z2378 u106 106),Z3610⟩,⟨Z696,Z1610,(R Z2593 u116 116),Z3876⟩,⟨Z898,(R Z1867 u116 116),(R u121 Z2930 121),Z3979⟩⟩,⟨⟨⟨Z172,Z4099,Z172,Z172⟩,(R u120 Z1215 120),Z2196,(R u127 Z3263 127)⟩,⟨Z521,Z1500,Z2415,Z3661⟩,⟨Z752,(R u37 (R u1 Z1672 1) 37),(R u60 (R u52 Z2667 52) 60),Z3909⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),Z2946,Z4018⟩⟩,⟨⟨⟨Z291,(R Z4122 u106 106),Z291,Z291⟩,(R u121 Z1271 121),Z2276,Z3339⟩,⟨Z557,Z1538,(R Z2457 u44 44),Z3718⟩,⟨Z789,(R Z1763 u106 106),Z2796,Z3931⟩,⟨(R u92 Z1023 92),Z1957,(R u60 (R u57 Z3002 57) 60),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R u120 Z2049 120),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u65 Z443 65),(R u92 Z1376 92),Z2347,Z3536⟩,⟨Z651,(R u127 Z1586 127),(R Z2537 u81 81),Z3823⟩,⟨Z817,Z1822,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3963⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4082 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),(R Z2138 u44 44),(R Z3207 u128 128)⟩,⟨Z496,Z1447,Z2386,Z3616⟩,⟨Z707,(R Z1629 u28 28),Z2620,Z3888⟩,⟨Z922,(R u37 Z1875 37),(R u121 Z2934 121),Z3987⟩⟩,⟨⟨⟨Z178,Z4105,Z178,Z178⟩,(R u120 Z1221 120),Z2218,(R u60 Z3283 60)⟩,⟨Z539,Z1515,(R u127 Z2420 127),Z3670⟩,⟨Z775,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3918⟩,⟨Z980,(R u37 Z1910 37),(R u60 (R u57 Z2950 57) 60),Z4022⟩⟩,⟨⟨⟨Z309,Z4127,Z309,Z309⟩,(R Z1309 u28 28),(R u101 Z2307 101),Z3432⟩,⟨Z561,Z1542,Z2462,Z3742⟩,⟨Z795,Z1785,(R u127 (R u120 Z2837 120) 127),Z3938⟩,⟨(R Z1038 u116 116),(R u101 Z1986 101),(R u127 (R u121 Z3036 121) 127),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R u101 Z1998 101),(R u121 Z3041 121)⟩,⟨⟨Z344,Z4135,Z344,Z344⟩,(R u92 Z1325 92),(R u101 Z2320 101),Z3439⟩,⟨(R (R Z590 u28 28) u44 44),Z1547,Z2472,Z3757⟩,⟨Z806,Z1799,(R u120 Z2842 120),Z3945⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4068 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R u120 Z2057 120),Z3162⟩,⟨Z455,(R u92 Z1422 92),Z2365,Z3570⟩,⟨(R Z665 u69 69),(R u127 Z1595 127),Z2573,Z3861⟩,⟨Z823,Z1845,(R u57 Z2919 57),Z3968⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,Z1182,(R Z2143 u44 44),(R u127 Z3254 127)⟩,⟨Z512,(R u85 Z1478 85),(R Z2406 u63 63),Z3635⟩,⟨Z722,(R u92 Z1638 92),(R Z2645 u116 116),Z3902⟩,⟨Z929,(R u101 Z1890 101),(R u121 Z2939 121),Z3997⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,(R u120 Z1228 120),Z2254,Z3321⟩,⟨Z547,Z1527,(R u127 Z2427 127),Z3707⟩,⟨Z781,Z1732,(R Z2776 u56 56),Z3924⟩,⟨Z989,(R u101 Z1934 101),(R u57 Z2956 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4053,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2029,Z3105⟩,⟨⟨Z403,Z4142,Z403,Z403⟩,(R Z1363 u28 28),Z2332,Z3467⟩,⟨Z613,Z1559,Z2483,Z3763⟩,⟨Z810,Z1809,(R u120 Z2889 120),(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4072,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1141 21),(R u57 Z2076 57),Z3180⟩,⟨Z472,(R u92 Z1428 92),Z2375,Z3579⟩,⟨(R Z670 u69 69),(R u127 Z1599 127),(R Z2589 u116 116),Z3872⟩,⟨(R u21 (R u1 Z847 1) 21),Z1857,(R u57 Z2925 57),Z3972⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,Z1196,(R Z2193 u44 44),(R (R u127 Z3260 127) u128 128)⟩,⟨Z517,(R u85 Z1487 85),Z2412,Z3649⟩,⟨Z743,(R Z1656 u128 128),(R u60 (R u52 Z2661 52) 60),Z3906⟩,⟨Z941,(R u101 Z1895 101),(R u121 Z2943 121),Z4006⟩⟩,⟨⟨⟨Z287,(R Z4117 u106 106),Z287,Z287⟩,(R u57 Z1251 57),(R (R Z2272 u106 106) u124 124),Z3331⟩,⟨Z554,Z1533,Z2438,Z3713⟩,⟨Z785,Z1754,(R u120 Z2793 120),Z3928⟩,⟨Z1016,(R u101 Z1939 101),(R (R Z2998 u106 106) u124 124),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4057,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),(R u120 Z2043 120),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1372 92),Z2342,Z3522⟩,⟨Z645,(R Z1579 u63 63),(R Z2487 u128 128),Z3789⟩,⟨Z814,Z1815,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3954⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R u121 Z2109 121),Z3204⟩,⟨Z486,(R u92 Z1437 92),(R Z2380 u106 106),Z3612⟩,⟨Z698,Z1616,Z2594,Z3878⟩,⟨Z901,(R Z1868 u116 116),(R u121 Z2931 121),Z3981⟩⟩,⟨⟨⟨Z174,Z4100,Z174,Z174⟩,(R u120 Z1217 120),Z2201,(R u60 Z3276 60)⟩,⟨Z522,Z1504,(R u127 Z2416 127),Z3663⟩,⟨Z753,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3910⟩,⟨Z970,Z1905,(R u60 (R u57 Z2947 57) 60),Z4019⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4124,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z3341⟩,⟨Z558,Z1539,(R Z2458 u44 44),Z3721⟩,⟨Z790,Z1765,Z2797,Z3932⟩,⟨(R u92 Z1026 92),(R u37 Z1960 37),(R u60 (R u57 Z3003 57) 60),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R u120 Z2051 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u65 Z446 65),Z1381,Z2348,Z3563⟩,⟨Z654,(R u127 Z1588 127),Z2541,Z3830⟩,⟨Z818,(R u52 Z1828 52),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3964⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R Z2139 u44 44),(R Z3208 u128 128)⟩,⟨Z502,(R u21 Z1449 21),Z2389,Z3618⟩,⟨Z718,(R Z1631 u28 28),Z2639,Z3896⟩,⟨Z924,(R u37 Z1879 37),(R u121 Z2935 121),Z3989⟩⟩,⟨⟨⟨Z180,Z4106,Z180,Z180⟩,(R u120 Z1223 120),Z2219,(R (R Z3288 u56 56) u63 63)⟩,⟨Z542,Z1516,Z2421,Z3675⟩,⟨Z776,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z3919⟩,⟨Z982,(R u37 Z1911 37),(R u57 Z2951 57),(R Z4023 u106 106)⟩⟩,⟨⟨⟨Z331,Z4128,Z331,Z331⟩,(R Z1310 u28 28),(R u101 Z2310 101),Z3433⟩,⟨Z563,Z1543,Z2463,Z3746⟩,⟨Z796,Z1788,(R u120 Z2838 120),Z3940⟩,⟨(R u21 Z1052 21),(R u101 Z1987 101),(R u127 (R u121 Z3037 121) 127),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
