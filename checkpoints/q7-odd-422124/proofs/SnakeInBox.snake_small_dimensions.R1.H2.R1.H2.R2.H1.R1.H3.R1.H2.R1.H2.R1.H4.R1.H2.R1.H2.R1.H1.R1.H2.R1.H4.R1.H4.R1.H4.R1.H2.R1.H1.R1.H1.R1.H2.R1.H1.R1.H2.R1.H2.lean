import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1968465 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (lf 55528088969221) (lf 1581121) (lf 130307497681093)) (node (node (lf 110510650499205) (lf 10469531676) (lf 110510650499205) (lf 110510650499205)) (lf 876603) (lf 1646665) (lf 2056427)) (node (node (lf 99516339658901) (lf 12080472116) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 1712335) (lf 1728691)) (node (node (lf 3394471143134332141580) (lf 131956428636256) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 3959840795) (lf 6241869851) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 1026919682362613892) (lf 869298094524989600) (lf 4058752127208773959718)) (node (node (lf 112711552835717) (lf 10603749406) (lf 112711552835717) (lf 112711552835717)) (lf 7315365933) (lf 8560226109437932765320) (lf 139104127393965)) (node (node (lf 10256777031044682629126) (lf 13422362691) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12148170899) (lf 123709085573321) (lf 974935)) (node (lf 7010483411371519295630) (lf 35738221977645) (lf 68725718556701) (lf 3293463))) (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (lf 1035923583082487942) (lf 55531042086981) (lf 7047274569)) (node (node (lf 7674638256168252850312) (lf 13422362659) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243495) (lf 1925325) (lf 131407143362735)) (node (node (lf 18143619768341) (lf 16107044931) (lf 18143619768341) (lf 18143619768341)) (lf 134702591025317) (lf 5704933395) (lf 68727731888189)) (node (lf 35736342700049) (lf 106115557138605) (lf 15101255887) (lf 3244337))) (node (node (node (lf 40133852209159) (lf 13087473688) (lf 40133852209159) (lf 40133852209159)) (lf 101716705222821) (lf 47833655336967) (lf 132506789388489)) (node (node (lf 46730922074131) (lf 123156577386536) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688745) (lf 14832771277) (lf 974931)) (node (node (lf 32437673631771) (lf 15435874388) (lf 32437673631771) (lf 32437673631771)) (lf 12953526453) (lf 64877025181718) (lf 1958079)) (node (lf 123708011454621) (lf 1432179870104240174) (lf 15101272273) (lf 3211591)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (lf 99517413531813) (lf 4362477601) (lf 9003074085041039229124)) (node (node (lf 110511187435657) (lf 117658213859356) (lf 110511187435657) (lf 110511187435657)) (lf 1925293) (lf 468418346611163204) (lf 68726792429613)) (node (node (lf 810733705035423890) (lf 12885450816) (lf 810733705035423890) (lf 810733705035423890)) (lf 132503030800529) (lf 1958095) (lf 958549)) (node (node (lf 8117414155484147122316) (lf 15772450916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685107379) (lf 1794203) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 56627600613383) (lf 680003) (lf 131407143297191)) (node (node (lf 9961593105864873598982) (lf 117658348077086) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906250925) (lf 647245) (lf 1957999)) (node (node (lf 10268893319) (lf 14362001475) (lf 10268893319) (lf 10268893319)) (lf 1482805) (lf 132505178579145) (lf 8389615675)) (node (lf 35736342749213) (lf 33538661785629) (lf 123709890977949) (lf 3178789))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (lf 26940786663433) (lf 97926681115943859833552900) (lf 7047258185)) (node (node (lf 5570207763) (lf 15301640227) (lf 5570207763) (lf 5570207763)) (lf 7449468943) (lf 1794243) (lf 7584194609)) (node (node (lf 17593863946248) (lf 13422461000) (lf 17593863946248) (lf 17593863946248)) (lf 9002857885867424759956) (lf 14430134419) (lf 68726792364093)) (node (lf 87046201075363972919820304) (lf 139101174472877) (lf 1794263) (lf 3244349))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 6789194545579406164104) (lf 98531217785703672605851654) (lf 1080992019110461640)) (node (node (lf 46731190542357) (lf 15771959336) (lf 46731190542357) (lf 46731190542357)) (lf 62125695672361) (lf 15906480325) (lf 811091)) (node (node (lf 102815008792731) (lf 16912449620) (lf 102815008792731) (lf 102815008792731)) (lf 12953526425) (lf 14564384919) (lf 1024065)) (node (lf 123708011454609) (lf 12953575611) (lf 1859683) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 106115557171377) (lf 9003074083391570215076)) (node (node (lf 7379454313395251101828) (lf 10469859356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128655344124076) (lf 468418346611146760) (lf 132507057823949)) (node (node (lf 17044108140563) (lf 117660629778496) (lf 17044108140563) (lf 17044108140563)) (lf 8855234388183685070992) (lf 62127843434569) (lf 8389566517)) (node (node (lf 17044242358287) (lf 15772467302) (lf 17044242358287) (lf 17044242358287)) (lf 16845889723) (lf 68725718605909) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3309953) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 1728707) (lf 1071984270166769830)) (node (node (lf 44531361898505) (lf 10604077086) (lf 44531361898505) (lf 44531361898505)) (lf 15906349229) (lf 647235) (lf 16175194343)) (node (node (lf 118208171532435) (lf 15301640259) (lf 118208171532435) (lf 118208171532435)) (lf 270245118056103956) (lf 132506252353737) (lf 16980599003)) (node (lf 53328528793625) (lf 95509714830349899919622172) (lf 139103322218653) (lf 3227943))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (lf 468396903785332744) (lf 125907840311429) (lf 7584161833)) (node (node (lf 10403111059) (lf 16912449571) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 5436448837) (lf 1085498367919587536)) (node (node (lf 101715631349911) (lf 126457259802696) (lf 101715631349911) (lf 101715631349911)) (lf 12819308711) (lf 51132995510293) (lf 139104127525053)) (node (lf 106113677910169) (lf 139100905971869) (lf 1695903) (lf 3244351))) (node (node (node (lf 79791760533807327459983364) (lf 15771828248) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123400) (lf 127008023060679) (lf 1080992018976014504)) (node (node (lf 46731190509573) (lf 12080144436) (lf 46731190509573) (lf 46731190509573)) (lf 91882494649641645491191824) (lf 8707854109071898083468) (lf 2056437)) (node (node (lf 1286173) (lf 14362173526) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 123709622509721) (lf 794689)) (node (lf 319523) (lf 106115691307167) (lf 1053968771944571074) (lf 3260747)))) (node (node (node (node (lf 106662426886276) (lf 3342701) (lf 106662426886276) (lf 106662426886276)) (lf 125905692565637) (lf 869299194305118384) (lf 56631493189671)) (node (node (lf 86321394720901) (lf 10603487262) (lf 86321394720901) (lf 86321394720901)) (lf 7315267629) (lf 128106595147913) (lf 132507057627309)) (node (node (lf 47830433718279) (lf 12885778496) (lf 47830433718279) (lf 47830433718279)) (lf 3557187603) (lf 53331750363153) (lf 16980549861)) (node (node (lf 279240771163602958) (lf 16108052592) (lf 279240771163602958) (lf 279240771163602958)) (lf 35738222026781) (lf 53332555767837) (lf 3178773))) (node (node (node (lf 7231862348606289805445) (lf 86871082516496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419399) (lf 55530505183301) (lf 7047274597)) (node (node (lf 2951695242168969052172) (lf 11274616867) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3288719399) (lf 12175328519692063703106) (lf 16175194287)) (node (node (lf 14429708439) (lf 876611) (lf 14429708439) (lf 14429708439)) (lf 522450545680875540) (lf 8265082710607389065360) (lf 16846119099)) (node (lf 18143888220177) (lf 139101174472891) (lf 1135030266232520860) (lf 3195179))) (node (node (node (lf 13356032135) (lf 92369177608216) (lf 13356032135) (lf 13356032135)) (lf 128104447402149) (lf 1630279) (lf 128108608659625)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 7315497029) (lf 1085498367650955440)) (node (node (lf 7969822190145161576596) (lf 138551887888456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954128022) (lf 522468140014665748) (lf 1139548160517701820)) (node (lf 106113677893785) (lf 9298010295745849426076) (lf 6510321697) (lf 3227973))) (node (node (node (lf 92919001325703) (lf 10469269532) (lf 92919001325703) (lf 92919001325703)) (lf 385059) (lf 127008023044231) (lf 1007723)) (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 5436465167) (lf 2056419)) (node (node (lf 51129505521685) (lf 125359358771296) (lf 51129505521685) (lf 51129505521685)) (lf 4094124083) (lf 123159866687640) (lf 3195139)) (node (lf 29140078370853) (lf 1564859) (lf 4280131071041755430980) (lf 3211601))))) (node (node (node (node (node (lf 286725) (lf 3244381) (lf 286725) (lf 286725)) (lf 55528894341157) (lf 35738221944865) (lf 134706081079493)) (node (node (lf 92919001325701) (lf 13087506460) (lf 92919001325701) (lf 92919001325701)) (lf 10994736881380318609442) (lf 44535120453701) (lf 1941613)) (node (node (lf 99516071190661) (lf 15772057652) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607917) (lf 16040730831) (lf 1126034062429536434)) (node (node (lf 8117288054694580748428) (lf 138553498501216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8254873627) (lf 549489738181656602) (lf 3318163))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 1026919682631049348) (lf 1597507) (lf 4353900032388126785574)) (node (node (lf 918828892453732493) (lf 13087522846) (lf 918828892453732493) (lf 918828892453732493)) (lf 3984766962290204639244) (lf 8560262138234951729288) (lf 8855504637150434525356)) (node (node (lf 10268893331) (lf 13423370312) (lf 10268893331) (lf 10268893331)) (lf 1532083) (lf 132505178595529) (lf 7986798679)) (node (lf 1318945) (lf 35738221977629) (lf 105181121531399715726917660) (lf 3244315))) (node (node (node (lf 2617434119) (lf 9664225296) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 55531042021381) (lf 7047274537)) (node (node (lf 7674638256168252833928) (lf 688163) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3154436111) (lf 1695939) (lf 16040714415)) (node (node (lf 13745439023113) (lf 16107724912) (lf 13745439023113) (lf 13745439023113)) (lf 134702322458773) (lf 6107619411) (lf 8389501021)) (node (lf 53328528744465) (lf 106115557138589) (lf 1843415) (lf 3277107))) (node (node (node (lf 22541666164741) (lf 109961363914776) (lf 22541666164741) (lf 22541666164741)) (lf 97318121808009) (lf 56630687948871) (lf 132506789388457)) (node (node (lf 46731190509587) (lf 125355600674856) (lf 46731190509587) (lf 46731190509587)) (lf 35737416622097) (lf 15906513101) (lf 974899)) (node (node (lf 50029859676187) (lf 876628) (lf 50029859676187) (lf 50029859676187)) (lf 12416622761) (lf 531472590289027094) (lf 16779165886)) (node (lf 106113677861009) (lf 1432179320012783646) (lf 15101272225) (lf 3227975)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162467) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 292768064666468384) (lf 9003074085041039229092)) (node (node (lf 110512261177481) (lf 123155772080156) (lf 110512261177481) (lf 110512261177481)) (lf 1532079) (lf 360328107062231048) (lf 110016824881924623630434348)) (node (node (lf 810733704834072708) (lf 13087801408) (lf 810733704834072708) (lf 810733704834072708)) (lf 132504104607889) (lf 1695887) (lf 958517)) (node (node (lf 8117414157133615890572) (lf 131956697071716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107355) (lf 14698569883) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3277179) (lf 11074084997) (lf 11074084997)) (lf 10846892702916925472774) (lf 811075) (lf 1071984270166999238)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 12684992677) (lf 630851) (lf 62129856897071)) (node (node (lf 118207768879239) (lf 14362894422) (lf 118207768879239) (lf 118207768879239)) (lf 33538661834773) (lf 114912724066449) (lf 8255135803)) (node (lf 53328528793629) (lf 68723570810925) (lf 139103053766813) (lf 3309861))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 26940786647049) (lf 125907840344261) (lf 7047258153)) (node (node (lf 3422740499) (lf 15435874339) (lf 3422740499) (lf 3422740499)) (lf 4058562945784431820814) (lf 1925339) (lf 4169459615997977296944)) (node (node (lf 17593863929864) (lf 117661166649416) (lf 17593863929864) (lf 17593863929864)) (lf 9002839869819446395028) (lf 14698569875) (lf 4612235521360850026556)) (node (lf 87046201075363972785569808) (lf 139101174472861) (lf 1794207) (lf 3309885))) (node (node (node (lf 40134926016521) (lf 125354526933016) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123428) (lf 118211393167559) (lf 1080992019110461608)) (node (node (lf 29138736029701) (lf 131952670539816) (lf 29138736029701) (lf 29138736029701)) (lf 35737416572945) (lf 15906611405) (lf 811059)) (node (node (lf 981871590655615122) (lf 123159664394326) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416524441) (lf 14430036119) (lf 8389402689)) (node (lf 7084274890716363292816) (lf 12953575599) (lf 6913040483) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 106115557171361) (lf 9003074085041038983332)) (node (node (lf 24740957921293) (lf 15771861020) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 114912455614661) (lf 132507057823917)) (node (node (lf 47830433718291) (lf 123158187999296) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827497320592) (lf 53331750412305) (lf 7852564565)) (node (node (lf 34636696870935) (lf 131956831289446) (lf 34636696870935) (lf 34636696870935)) (lf 9224227824150620029082) (lf 51133398294557) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3342721) (lf 11074183301) (lf 11074183301)) (lf 11342766215) (lf 1859779) (lf 1071983720075411622)) (node (node (lf 44533509398537) (lf 15771877406) (lf 44533509398537) (lf 44533509398537)) (lf 15906218125) (lf 745551) (lf 132507192058063)) (node (node (lf 14429642899) (lf 15302418532) (lf 14429642899) (lf 14429642899)) (lf 522450545680990244) (lf 123709085524113) (lf 16980598971)) (node (lf 35736342749201) (lf 95509714816837451367415836) (lf 139103053652125) (lf 3309863))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (lf 468400752277372936) (lf 918844288368394372) (lf 7047028777)) (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 6241787981) (lf 1085498367919587504)) (node (node (lf 119307817394327) (lf 13422649416) (lf 119307817394327) (lf 119307817394327)) (lf 12416508055) (lf 522468140014780484) (lf 1139548161054703836)) (node (lf 106113677910161) (lf 139100905906333) (lf 1008926177661403294) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 131951596797976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034107016) (lf 118210990497927) (lf 893035)) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 1695823) (lf 2007267)) (node (node (lf 33537051025429) (lf 15772336214) (lf 33537051025429) (lf 33537051025429)) (lf 106115288604825) (lf 119311441666201) (lf 1729450434148171840)) (node (lf 417827) (lf 12953575599) (lf 1876069) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 869299194305118368) (lf 61029808136231)) (node (node (lf 95118293082253) (lf 92369580261406) (lf 95118293082253) (lf 95118293082253)) (lf 4094009381) (lf 114912455598217) (lf 139104127590605)) (node (node (lf 47830836371475) (lf 15772155968) (lf 47830836371475) (lf 47830836371475)) (lf 11289668610479358230546) (lf 62127843385361) (lf 16980549813)) (node (node (lf 279240771163570190) (lf 16912449643) (lf 279240771163570190) (lf 279240771163570190)) (lf 33539064504349) (lf 68725987057693) (lf 3211543))) (node (node (node (lf 1105927) (lf 9663963152) (lf 1105927) (lf 1105927)) (lf 15503581351) (lf 55531042054213) (lf 57731273498697)) (node (node (lf 2951695242168969052168) (lf 12080021539) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 4228259887) (lf 1695949) (lf 132507191861423)) (node (node (lf 14429642887) (lf 1925187) (lf 14429642887) (lf 14429642887)) (lf 103916265447589) (lf 1728595) (lf 2072701)) (node (lf 35736342732825) (lf 103916399665309) (lf 15101288663) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 98966247473176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104984289447) (lf 47834058006599) (lf 132506789404873)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 5167947789) (lf 1085497268139327664)) (node (node (lf 7969822186296669536392) (lf 14362001492) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167016493206) (lf 1761367) (lf 9335178535360133824700)) (node (lf 123705863938201) (lf 1564735) (lf 53332488618016) (lf 3260741))) (node (node (node (lf 110511187370119) (lf 92369446043676) (lf 110511187370119) (lf 110511187370119)) (lf 483375) (lf 7896134315035445444742) (lf 1941739)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 7449731143) (lf 2056403)) (node (node (lf 51131384602653) (lf 126458870415456) (lf 51131384602653) (lf 51131384602653)) (lf 8254890043) (lf 119311374549144) (lf 3227907)) (node (lf 55528357437477) (lf 12819226783) (lf 4280131071041755430948) (lf 3244369))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (lf 55528894275589) (lf 4362575921) (lf 130307497435301)) (node (node (lf 110511187370117) (lf 109961632350236) (lf 110511187370117) (lf 110511187370117)) (lf 1433773) (lf 40136939708425) (lf 68727060930661)) (node (node (lf 99516339626117) (lf 131953475846196) (lf 99516339626117) (lf 99516339626117)) (lf 106114751733905) (lf 1695943) (lf 1024117)) (node (node (lf 8117414157133615939732) (lf 126459138850916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4501284810151336230938) (lf 1810651) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 565315) (lf 131407277777063)) (node (node (lf 25840603766799) (lf 109961766567966) (lf 25840603766799) (lf 25840603766799)) (lf 11879686309) (lf 8560262142083443769480) (lf 9298240007368015970476)) (node (node (lf 118207768879251) (lf 688195) (lf 118207768879251) (lf 118207768879251)) (lf 1466515) (lf 132506252353743) (lf 2056315)) (node (lf 18144022470681) (lf 68723839311925) (lf 105181121517887267174711324) (lf 3211553))) (node (node (node (lf 4764917767) (lf 109960827043856) (lf 4764917767) (lf 4764917767)) (lf 26940786663461) (lf 97926090784102505085681668) (lf 7584161893)) (node (node (lf 1543675923) (lf 14362001443) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 1794255) (lf 8855513644349823500462)) (node (node (lf 17593863946260) (lf 16912449603) (lf 17593863946260) (lf 17593863946260)) (lf 6936804533563976614036) (lf 5839151123) (lf 8389500989)) (node (lf 53330676293657) (lf 139101174472885) (lf 1843407) (lf 3309875))) (node (node (node (lf 40133852209157) (lf 10201235480) (lf 40133852209157) (lf 40133852209157)) (lf 128105521160357) (lf 56630687883271) (lf 128108474212521)) (node (node (lf 46732801122323) (lf 126455112319016) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605737) (lf 14027432077) (lf 1007715)) (node (node (lf 10404369013426366930962) (lf 1925204) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12416622745) (lf 64877025083414) (lf 1024113)) (node (lf 123705863905425) (lf 12953575611) (lf 15101206689) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 106115691421873) (lf 8707908163813707907236)) (node (node (lf 110512261243017) (lf 125354795368476) (lf 110512261243017) (lf 110512261243017)) (lf 1925295) (lf 468414498119122952) (lf 110016824868412175078228012)) (node (node (lf 810733705035423876) (lf 109964048269376) (lf 810733705035423876) (lf 810733705035423876)) (lf 7084346957107568115856) (lf 1712209) (lf 8389566565)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 16845873339) (lf 1810525) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3309947) (lf 13221568645) (lf 13221568645)) (lf 10847144907794593103878) (lf 1614019) (lf 1071984270166999206)) (node (node (lf 927837190414786694) (lf 125354929586206) (lf 927837190414786694) (lf 927837190414786694)) (lf 11611185293) (lf 745549) (lf 13503521126143666798638)) (node (node (lf 14429659287) (lf 15033172035) (lf 14429659287) (lf 14429659287)) (lf 29140480991253) (lf 132506252353741) (lf 13946297033705294348346)) (node (lf 18144022437905) (lf 68723570810909) (lf 139103322218701) (lf 3162407))) (node (node (node (lf 13355786375) (lf 15771762704) (lf 13355786375) (lf 13355786375)) (lf 216195324652584968) (lf 112713432342661) (lf 57731139051561)) (node (node (lf 10134659219) (lf 1925155) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 1053962173398220994) (lf 132507192107185)) (node (node (lf 88520954929301) (lf 123158724870216) (lf 88520954929301) (lf 88520954929301)) (lf 9002857884217955877012) (lf 981902380672499858) (lf 139105067180221)) (node (lf 88521357631633) (lf 103915996946589) (lf 1761487) (lf 3326269))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 127007486189767) (lf 1049465172316979368)) (node (node (lf 46730922074117) (lf 138549740404776) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446953) (lf 14832738445) (lf 679987)) (node (node (lf 981886983952629915) (lf 125358687682646) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703145) (lf 972895731106496662) (lf 925793)) (node (lf 8264866511433774596240) (lf 12953575583) (lf 106993846205060452603936802) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (lf 99517413499013) (lf 106115557105825) (lf 1892455)) (node (node (lf 9887797121270329483268) (lf 131951865233436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288703013) (lf 119310502125765) (lf 139104396091597)) (node (node (lf 17044108140551) (lf 125357211287616) (lf 17044108140551) (lf 17044108140551)) (lf 1466419) (lf 62127843418185) (lf 7852564533)) (node (node (lf 34636696838159) (lf 138553901154406) (lf 34636696838159) (lf 34636696838159)) (lf 1548349) (lf 53332555767885) (lf 3244303))) (node (node (node (lf 13221666949) (lf 83572547584016) (lf 13221666949) (lf 13221666949)) (lf 15503532199) (lf 1613893) (lf 1908841)) (node (node (lf 2951623176328392572936) (lf 131951999451166) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 8707709976289488437388) (lf 745539) (lf 132507192058031)) (node (node (lf 10671546503) (lf 15435874371) (lf 10671546503) (lf 10671546503)) (lf 522450545680990228) (lf 132505178546321) (lf 2056411)) (node (lf 53328528793617) (lf 106115557187765) (lf 1135030266232520908) (lf 3326247))) (node (node (node (lf 11208417415) (lf 86871619387416) (lf 11208417415) (lf 11208417415)) (lf 468400752277356552) (lf 1026930679425286276) (lf 132506789404901)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (lf 11745419407) (lf 7315529805) (lf 8892402629997261095088)) (node (node (lf 6789122479188201341064) (lf 15772221512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819161239) (lf 522468140014780436) (lf 1139548161054703804)) (node (lf 123705863954577) (lf 7084401006900703232156) (lf 1843297) (lf 3178821))) (node (node (node (lf 79791760605869319544422404) (lf 138548666662936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 385069) (lf 127007083520135) (lf 909419)) (node (node (lf 46732801122309) (lf 109963242962996) (lf 46732801122309) (lf 46732801122309)) (lf 132503030849705) (lf 5436465223) (lf 2007251)) (node (node (lf 51129237069845) (lf 131955757547606) (lf 51129237069845) (lf 51129237069845)) (lf 864792845361676440) (lf 123709622395033) (lf 3162371)) (node (lf 811043) (lf 12953575583) (lf 59930162520133) (lf 3342667)))) (node (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (lf 810742502202318980) (lf 869299194305052832) (lf 4353927054535982596166)) (node (node (lf 112710479126669) (lf 98966650126366) (lf 112710479126669) (lf 112710479126669)) (lf 3020201997) (lf 8560262142083443769540) (lf 139104127590573)) (node (node (lf 47830836371463) (lf 131954281152576) (lf 47830836371463) (lf 47830836371463)) (lf 1482931) (lf 101553901283135817486237712) (lf 16443547829)) (node (node (lf 88521357615255) (lf 16913358972) (lf 88521357615255) (lf 88521357615255)) (lf 68723570860085) (lf 68725718556749) (lf 3227927))) (node (node (node (lf 1543577607) (lf 92368640737296) (lf 1543577607) (lf 1543577607)) (lf 127005338427527) (lf 46734143692805) (lf 57731273498665)) (node (node (lf 6493974569610265067656) (lf 12885426211) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719375) (lf 1679555) (lf 16040911055)) (node (node (lf 7895918115861830975622) (lf 1597547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447573) (lf 5839167571) (lf 8389615709)) (node (lf 53328528777241) (lf 139100906021045) (lf 1843419) (lf 3309867))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (lf 101716168335497) (lf 56630151028807) (lf 132506789404841)) (node (node (lf 15944596496403) (lf 11274977320) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622121) (lf 7315628109) (lf 958563)) (node (node (lf 7969822190145161576584) (lf 15033172052) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954029718) (lf 64877025181766) (lf 1139544861982818492)) (node (lf 106113677893777) (lf 35738356244511) (lf 15101305049) (lf 3293509))) (node (node (node (lf 110512261111943) (lf 98966515908636) (lf 110512261111943) (lf 110512261111943)) (lf 876591) (lf 8486430125394151096454) (lf 1958123)) (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (lf 97318390276241) (lf 5302181903) (lf 2056371)) (node (node (lf 51129237020685) (lf 15033262176) (lf 51129237020685) (lf 51129237020685)) (lf 4228341811) (lf 1794139) (lf 3252619)) (node (lf 29139809902597) (lf 1564847) (lf 4280113054993776934948) (lf 3342673))))) (node (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (lf 88255274414894044026257412) (lf 4362575905) (lf 134705543946405)) (node (node (lf 110512261111941) (lf 10469670940) (lf 110512261111941) (lf 110512261111941)) (lf 1532077) (lf 44535120453641) (lf 68726792429645)) (node (node (lf 702645114753925252) (lf 138550545711156) (lf 702645114753925252) (lf 702645114753925252)) (lf 132504104607913) (lf 16040714439) (lf 958565)) (node (node (lf 8117414157133615939724) (lf 15301697636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819341499) (lf 1794259) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 581699) (lf 128108608413863)) (node (node (lf 9961593105863934074886) (lf 10603888670) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685025453) (lf 8560262142083443753096) (lf 9298226494919463764140)) (node (node (lf 10671562903) (lf 1597524) (lf 10671562903) (lf 10671562903)) (lf 12550824083) (lf 123709085556937) (lf 8389615707)) (node (lf 18144022470673) (lf 35738221912093) (lf 139103322218715) (lf 3244321))) (node (node (node (lf 4765048839) (lf 9664364560) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 97926681079912863791333380) (lf 62129454227497)) (node (node (lf 1812111379) (lf 15033172003) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 1925327) (lf 1974385)) (node (node (lf 13745371906056) (lf 16913031292) (lf 13745371906056) (lf 13745371906056)) (lf 9002857885867424759972) (lf 14698602707) (lf 8389369917)) (node (lf 53330676293649) (lf 106115557073053) (lf 1843359) (lf 3178813))) (node (node (node (lf 22541666230281) (lf 117657945423896) (lf 22541666230281) (lf 22541666230281)) (lf 128105521160329) (lf 98530627489893313900199942) (lf 132506789159081)) (node (node (lf 29139004497941) (lf 11275165736) (lf 29139004497941) (lf 29139004497941)) (lf 26941055115281) (lf 14832738501) (lf 1007667)) (node (node (lf 87421711769747) (lf 16107044948) (lf 87421711769747) (lf 87421711769747)) (lf 12953526441) (lf 14564384967) (lf 1024097)) (node (lf 123708011454617) (lf 106115691405471) (lf 1013430876934635680) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 106115691421857) (lf 9003056068993060733092)) (node (node (lf 7379382255801213173892) (lf 126454307012636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1925307) (lf 468418346611163144) (lf 139104396091621)) (node (node (lf 1237015) (lf 12885590080) (lf 1237015) (lf 1237015)) (lf 8855301943827497320616) (lf 53331750412361) (lf 8389566549)) (node (node (lf 18144022454295) (lf 15435915366) (lf 18144022454295) (lf 18144022454295)) (lf 12819325083) (lf 53332555817045) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3342715) (lf 10000375941) (lf 10000375941)) (lf 11745435815) (lf 1630403) (lf 1044962122311188646)) (node (node (lf 927837191354310790) (lf 126454441230366) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218149) (lf 876621) (lf 13503516619794991923246)) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (lf 33538661720085) (lf 132505178579089) (lf 2072827)) (node (lf 35736342749209) (lf 68723570745373) (lf 123709890863261) (lf 3211559))) (node (node (node (lf 10134610055) (lf 131951059927056) (lf 10134610055) (lf 10134610055)) (lf 468400752277372964) (lf 125907571875973) (lf 7584161865)) (node (node (lf 14161191059) (lf 16107044899) (lf 14161191059) (lf 14161191059)) (lf 12819243183) (lf 1679437) (lf 132507192074417)) (node (node (lf 88520954929289) (lf 125357748158536) (lf 88520954929289) (lf 88520954929289)) (lf 9002857885867424645268) (lf 51132995624981) (lf 139104664527069)) (node (lf 106113677910173) (lf 139100905971885) (lf 1761439) (lf 3211583))) (node (node (node (lf 79790579942186610048679940) (lf 10201423896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118005452542083208) (lf 113812943986823) (lf 1080992019110232232)) (node (node (lf 46732801155093) (lf 105565196386356) (lf 46732801155093) (lf 46732801155093)) (lf 62125695639569) (lf 15906480269) (lf 4501537042519412064306)) (node (node (lf 981886983952621714) (lf 126458199326806) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288703129) (lf 123709622509769) (lf 925761)) (node (lf 303139) (lf 1581247) (lf 15504023779) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 7121298999747529801888) (lf 61029808365639)) (node (node (lf 9887797121271134789636) (lf 138548935098396) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4094042157) (lf 110514274869385) (lf 139104396091565)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 62128917192777) (lf 7852433461)) (node (node (lf 144132232251097102) (lf 16107044971) (lf 144132232251097102) (lf 144132232251097102)) (lf 35738222026805) (lf 68725987057749) (lf 3326223))) (node (node (node (lf 13221798021) (lf 85771570872336) (lf 13221798021) (lf 13221798021)) (lf 127004935774343) (lf 46734412161093) (lf 62129454243941)) (node (node (lf 2951695233922430500872) (lf 138549069316126) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1433647) (lf 876635) (lf 16175194319)) (node (node (lf 118208171532423) (lf 15436636262) (lf 118208171532423) (lf 118208171532423)) (lf 522446697188851732) (lf 132506252353681) (lf 2056379)) (node (lf 53330676293663) (lf 106115557187741) (lf 1008927827197264028) (lf 3162411))) (node (node (node (lf 13355901063) (lf 10200834072) (lf 13355901063) (lf 13355901063)) (lf 97318121824421) (lf 1026932878448541828) (lf 128108608659657)) (node (node (lf 14161240211) (lf 11274838056) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 6241755205) (lf 1085498367919390896)) (node (node (lf 7969714099905612644488) (lf 131954818023496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465954128038) (lf 522464291522641940) (lf 1139548161054572732)) (node (lf 123708011454623) (lf 9298023808194401632412) (lf 53332555735073) (lf 3195205))) (node (node (node (lf 110510650499207) (lf 86871887822876) (lf 110510650499207) (lf 110510650499207)) (lf 483373) (lf 127008023109831) (lf 876643)) (node (node (lf 83417800140907063963435012) (lf 12080283700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783057) (lf 7449747535) (lf 2007219)) (node (node (lf 51131384569883) (lf 138552827412566) (lf 51131384569883) (lf 51131384569883)) (lf 1531963) (lf 123159866687688) (lf 3187075)) (node (lf 1351717) (lf 12819325087) (lf 55531981545509) (lf 3178833)))) (node (node (node (node (lf 4630585349) (lf 3260783) (lf 4630585349) (lf 4630585349)) (lf 1026915284316102788) (lf 869299194036617376) (lf 4353927054535982596134)) (node (node (lf 112710479093893) (lf 105563719991326) (lf 112710479093893) (lf 112710479093893)) (lf 7315234853) (lf 7969930299079227113608) (lf 130307497500845)) (node (node (lf 10256524826167014998022) (lf 138551351017536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550840499) (lf 101553901350691461298487312) (lf 974951)) (node (node (lf 10805829783) (lf 138554572243056) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 51132995575837) (lf 3277079))) (node (node (node (lf 2617319431) (lf 98965710602256) (lf 2617319431) (lf 2617319431)) (lf 15503515783) (lf 55530236715013) (lf 7584161895)) (node (node (lf 7674638247921714299016) (lf 1597475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449485359) (lf 1794253) (lf 16040911023)) (node (node (lf 1253401) (lf 1925315) (lf 1253401) (lf 1253401)) (lf 101716973625493) (lf 6107603027) (lf 8389615677)) (node (lf 53328528777233) (lf 139100906021021) (lf 15101288607) (lf 3211569))) (node (node (node (lf 22541666164743) (lf 10201096216) (lf 22541666164743) (lf 22541666164743)) (lf 128105521160359) (lf 56630687899719) (lf 128108608430249)) (node (node (lf 29138736029715) (lf 117659019165736) (lf 29138736029715) (lf 29138736029715)) (lf 26941189333009) (lf 14027432133) (lf 958515)) (node (node (lf 7969822190145161560200) (lf 15301640276) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465551376534) (lf 47834259308566) (lf 16846282943)) (node (lf 123705863938193) (lf 35738356146207) (lf 15101304993) (lf 3342661))) (node (node (node (lf 92918464454789) (lf 105563585773596) (lf 92918464454789) (lf 92918464454789)) (lf 483363) (lf 8486466157489704943750) (lf 1925347)) (node (node (lf 86321931657349) (lf 126455917625396) (lf 86321931657349) (lf 86321931657349)) (lf 132503030833321) (lf 14027448519) (lf 1859763)) (node (node (lf 51131384569877) (lf 15772418144) (lf 51131384569877) (lf 51131384569877)) (lf 8254906427) (lf 8255152219) (lf 3260675)) (node (lf 55528894308389) (lf 1564831) (lf 4280131071041755185188) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1572396c6790e59 0x118c2ae49a188be 0xd1437b834e9347 0x269618e8358868b) (w 0x269e082820f0689 0xa424d4c53d0ac1 0x157a1f4c3e907e6 0x1d622afc5650dc2)) (q (w 0xcd22b2c75d0de2 0xdbc1a4475981de 0x3bc0a2475d8786 0x1d8c16b835e9357) (w 0xefc1e9829107fa 0x1bcc30949ad8aca 0x1bfc316460d8c1a 0x62c1c5816e8c27))) (q (q (w 0x1bb42b0438b8306 0x1cbc3a946e38dc6 0x26c629e8554935f 0x23f24d9c0e70669) (w 0x26d648289070d1e 0x259c4b4868f12bd 0x247c0eb88b6936f 0xdbc46a49b99306)) (q (w 0xfc414849bb86e2 0x17ac30e43e787ce 0x26f6397875687e3 0x26f24dfc53d0ab9) (w 0x1c6c4de49c1878a 0x1d5a4e2c3c51387 0x25224e3c72f079e 0x25aa4e4c95d0aea)))) (q (q (q (w 0x252a4e5c94d0ae6 0x272e4e585710aea 0x1d8a02dc47300b5 0x1cbc1f789cd8d62) (w 0x273e45788b7116a 0x17f24e8c3ff06b9 0xffc1ac49d38dd2 0x2434332891493ab)) (q (w 0x1a3c30449d791aa 0xda41b588d493b3 0x21641b3885c93b7 0x8d431749dd93b6) (w 0x15b24f0c47113bf 0x1c242ac49e388e2 0x24342ba89128ab3 0x279e397875493cb))) (q (q (w 0x25e24f4c721137d 0x1e6c08f49eb8c72 0x27b617d82908f37 0x10824f7c96507d1) (w 0x14c42f349f1860e 0x22142ba888a93e7 0xce436f833093eb 0xce634785648663)) (q (w 0x1d5236fc7830f41 0x234a3c1c6f70dfa 0x1e864dd88ef06e6 0x1fca4ddc71b11ed) (w 0xa0c25c87bd1012 0x27e6119835a93ef 0xd124fdc3070831 0x1ae436949fd8412))))) (q (q (q (q (w 0x1d5a500c68f13ff 0x107a501c71b078a 0xd72502c1d107ea 0xfa420c4a078466) (w 0x17f2504c3c50412 0x1c6c3ab4a0b8dd6 0x1a5c1484a0d87a2 0xa42507c3f907fa)) (q (w 0x20943ce4a118e66 0xd941b588d28f3b 0x28561b5887a9427 0x285e25184df0949) (w 0x239a50cc2a50521 0x1a542b24a1b86d6 0x14f42ab4a1d8b66 0x21cc322886a943f))) (q (q (w 0x288e3978a0c9443 0xd22512c3250031 0x8bc1ae4a2787a2 0x28ae1fc82909453) (w 0x28b647d81e711dd 0x28be4ae81e7121d 0x28c64b581e71221 0x244a519c30704e5)) (q (w 0x159251ac1db03b2 0x1c2450f4a378d06 0x28e634786d0943f 0x155a51dc70106b5) (w 0x1ef41414a3d8dda 0x197c11b82708f7b 0x28362d88a0c947f 0xc4a520c4e90da1)))) (q (q (q (w 0x28941ad4313854a 0x1332512c23508ea 0x179c282858509ce 0x9bc1fe83129487) (w 0x1d4a189c35d04e2 0x26b64d68a458dee 0x9ca523c76f10e5 0x8241394a4985fe)) (q (w 0xc1c20f4a4b85f6 0x1a5c17f86da949b 0x764080815e949f 0x228e451801894a3) (w 0x289e18e871b144d 0x294e333830704e1 0x29560ec83cb0841 0x1c0a52bc1ff0661))) (q (q (w 0x1bb419a47398e72 0x296e412877a94b3 0x1a9252ec00b0f76 0x297e304860f055e) (w 0x1a9415482af04e5 0xef41e7829094c3 0x2c52d87ee94c7 0x20943f74a5b8972)) (q (w 0x299e03f827294cb 0x182a534c69b0c11 0xf4c1484a6b8d36 0x1e1c3c24a6d877e) (w 0x1e1e39a87028f0b 0x29be2a986e90bf1 0x1822538c3230e05 0x93a539c553086a)))))) (q (q (q (q (q (w 0x29de3238a7583fe 0x1c0a53cc3230521 0x3cc2aa4a7b8e62 0x29fe38b859914fb) (w 0x2a060ff864d0bf9 0x2432541c3e50835 0x1332542c9150876 0x1b6436984ff0d32)) (q (w 0xaa43684a87885e 0x1b443538a898db2 0x2a3639b82909517 0x108420f83c707cd) (w 0x43c0a44a8f839e 0x2a4e21d85529523 0x2a54ac0e910f9 0x10623bdc77d0ef6))) (q (q (w 0x22123bec2d3059a 0x155254bc88d0876 0x107254cc3370dda 0x1a9a54dc2d3059a) (w 0x2a7636986d909c6 0x52254fc64d0919 0x151c39c4aa180ce 0x2a7e0368a9e8e73)) (q (w 0x2a8e47a843b11f9 0x2a9628686830da9 0xd62553c10f0289 0x1152554c23b14f2) (w 0xc741a34aab806e 0xe461c88702955b 0xa0a118c2310521 0x85c5564a5d94ba)))) (q (q (q (w 0x145e28b8488955f 0x12e23ddc7bb0505 0xed414847ef8fde 0xf341dd82909563) (w 0x2ace48d887f0777 0x225255ac2ed14ed 0xaac1a44ab781d2 0x1c5c07783369573)) (q (w 0x2a560778a949577 0x155a55ec69d0c15 0x6f443f4abf886a 0x16542a94ac1838a) (w 0x1ddc3ba800a9587 0x1dde2cc85548eeb 0x157a562c3ef0ec5 0x1a045464ac7821e))) (q (q (w 0x7bc0f98aba951b 0x2b2e21a85529593 0x512566c3230725 0x1cbc3b14acf81b6) (w 0xac41c683d695a3 0x2b4e075814a87af 0x29fa56ac23511a9 0x3cc19a4ad78a7a)) (q (w 0x155256cc711075a 0x2a142a94adb81b6 0x2b616a80ac95bb 0x158a56fc08d02bd) (w 0xf045584ae1821e 0x2b8e06a854c9563 0x2b9619b86eb0bf5 0x2b9e36c84e30da5))))) (q (q (q (q (w 0x94a574c2d5015d 0x2b8c3814aeb80da 0x1a04265867f127e 0x2bb6066810695c7) (w 0x1d5420d869d07d1 0xd1a577c72f078a 0xaa43aa86fd054a 0x2bce2d0855495e3)) (q (w 0x2bd60b0816313ed 0x4f257bc5ef0c5d 0xa4257cc00f001a 0xedc1484afb8d7e) (w 0x2bf620f841b054e 0x2bfe09985490ad9 0x2c0621082a50689 0x2c0e36b86250db5))) (q (q (w 0x2c1603680671089 0x2c1e1e2899d1561 0xa42584c117114d 0x155a585c3b7078e) (w 0x24545428b0d8e26 0x2c464ea889e961f 0x2c423ebc8290fad 0xd1a588c10f022e)) (q (w 0x2c4e143831f043e 0x2c5602b805906b5 0x90258bc5ef0c59 0x89430f4b1985a6) (w 0x2c76025815c9637 0xd6c1ac8b151631 0x2c2a58cc12d0ada 0x2c7e20f842107d6)))) (q (q (q (w 0xbe41488b0b1505 0x179a590cb1f0606 0x902591c5ad0a4e 0xd5c1ac82cd0252) (w 0x1d8c3128356964b 0x43c1ad4b2787de 0xa40ac4b29844a 0xb3420f4b2b82ba)) (q (w 0x108418083e6965b 0x1bf41a44b2f8836 0x155c2c680db0eae 0xc0c1484b318aa6) (w 0x106c21083e507d6 0x2cd611d83569667 0xd5a59bc3e50521 0xac1a24b3987de))) (q (q (w 0x190c4a84b3b8052 0x16844d84b3d8ca6 0x1a3c3aa4b3f8e12 0x2d0e22f85629683) (w 0xc7c50cc2cf1431 0xd3e2108349069e 0xd1a5a2c7211351 0xd2a5a3c6f30dfe)) (q (w 0x1d8a5a4c6f30dfe 0xfa420f8b4b85a2 0x2d3e27185e6969b 0x2d4633085310db1) (w 0x18ba3c2c7850015 0x18425a9c5ef0caa 0x1ac2484b558552 0x2d6617c8ab096af))))))) (q (q (q (q (q (q (w 0x2cb61f58b2d06ad 0x262a562c6f11589 0x2ac25adc6510c96 0x2d76210841f07d6) (w 0x28aa5afc0ab0181 0x86c1a54a2b87fa 0xb5c1ab4b618e3a 0x1cbc1fe876316c7)) (q (w 0x2694169835a96cb 0x2da61488b67863a 0xd2a5b5c5eb0c3d 0xbac4274ab99572) (w 0xe343814b6d85da 0x2dbe166835c871b 0x188a5b8ca2b1349 0x1c8c22f8b738bd6))) (q (q (w 0x2dde1f789a496eb 0x2de618e8b6514c5 0x12925bdca8d0ec5 0xa425bec5310cb6) (w 0x2bca5bfc3c90772 0xf625c0c71701e6 0x2b425c1c2850516 0x1d8a5c2cb7f05a2)) (q (w 0x17bc3154b878dfa 0xfac5b7841e9713 0x2e2e1f6835c96df 0x111c25c8a650fb1) (w 0x1da43b7899e94cb 0x194c3288956971b 0xc7409389d4971f 0x2d745ac8b329723)))) (q (q (q (w 0x1d4c37c861096b3 0x1bf433d875496bb 0xf1420d8349069e 0x2254579899e869f) (w 0x256421d898c9727 0xc4156821e972b 0x2ba60288ae8972f 0x11fa056c0510159)) (q (w 0x19f4362447f885e 0x11f6217847c8d8b 0x11ea2f8c4330be1 0x10c42a6447b885e) (w 0x115e21684568a9b 0x1152229c42d08a5 0x19ec3514455885a 0x1a9633d86a48d47))) (q (q (w 0x2aaa353c67b0d4d 0x1d341eb4aab885a 0x2dde1b08b7687af 0x1d725c8c3651721) (w 0x19cc346475d8202 0x1a2e339868a8d1b 0x8b2115c1f10455 0x7cc18d422d83e2)) (q (w 0x112621284488637 0x119a223c425088d 0x109c2344467884e 0x1ab633a86ac88d3) (w 0x1aba222c4250889 0x19dc2f646af8cea 0x81e0f782068bdb 0x29424e3c71b138d))))) (q (q (q (q (w 0x1f451f4a5186de 0x292e1b68a4a947f 0x2af2535c71914d5 0x18ec5ba4abd8e32) (w 0x268639189a096eb 0x2a024d1c7231345 0x1c645ae4a818e2a 0x2e663878af296bb)) (q (w 0x290a578c3cf15e1 0xa245434a43885a 0x298633d8a60950f 0x2892597c1d3165d) (w 0x1c645774a25885e 0x26b639789ac95df 0x2d0a598c71b1661 0x1e040054b438e46))) (q (q (w 0x1de63bc800a8f03 0xa0a005c77f0015 0x1ee4141477f8f6e 0x1ede3e1831a8507) (w 0x12e218dc7c50635 0x1fb425c47b98fd6 0x1f163f884b88f87 0x12e23f5c7f30971)) (q (w 0x203c2f644b98fea 0x1fc640685ec8fdb 0x1cb22f6c80b0bd9 0x20bc39647f39056) (w 0x1cb6416872c8feb 0x1dfa3d6c8270f59 0x209c3dc477f904e 0x17b641385ec8f73)))) (q (q (q (w 0x204a400c8291001 0x20a43bc480b9052 0xa0e41482828ef3 0x1ec23e1c8290f85) (w 0x20943ec47b1904a 0x1f8e41287e28fb3 0x1f6a406c821103d 0x20843f247db9042)) (q (w 0x2e410800a8fcb 0x1e323e2c8210f89 0x20243ee478d9012 0x1f9e40487e68fbb) (w 0x1faa3c0c8090f01 0x1f4c3cb47eb9012 0x1ed63e987b48f2f 0x623e6c7d30f99))) (q (q (w 0x130c00c47d3927e 0x10c621880188987 0x62216c42d0031 0x24f400c4809917e) (w 0x108e2118018901f 0x62217c42f0031 0x12f400c44338866 0x13262648018897b)) (q (w 0x62409c8d90031 0x248c00c481f9266 0x209649380189043 0x62413c90b0031) (w 0x250c00c4829928e 0x20b649580189057 0x62417c9370031 0x24bc00c486190c2)))))) (q (q (q (q (q (w 0x23664798018917f 0x133200cc8830031 0x442664017802e 0x5600a84cc8023) (w 0x1fc2266c1f50fd9 0x7d42f647ed83ea 0x1fc638d8af08bdb 0x2e12441caa906b9)) (q (w 0xdb450448f3881a 0x248e0ff8ae49217 0x249e0948123104d 0xcca495c1ff0bfd) (w 0x253a497c1ff1416 0x2972499c6530c96 0x7f449bc319062e 0x24ba49ec331066a))) (q (q (w 0x48c216492f8e2a 0xbfc1ea493f8252 0x15943a986db0e66 0x250e33187190d1e) (w 0x251e2de85c50029 0x282635182b10ead 0x28fc13782a50445 0xd2a505c2370cbe)) (q (w 0xd62554c2110642 0x3cc2ab4ae59456 0x14c433384a495e3 0x1c24383895e970b) (w 0x23d422f88fe9737 0x2e7e35886d2973b 0x11843bd4ba18cba 0x157e2b0855f0a8a)))) (q (q (q (w 0x1c6c18e820f0695 0x241432288fc9747 0x1914327894e974b 0x2634322899e974f) (w 0x18e432289929753 0x282650487529757 0x2eb6383870b11f9 0x2ebe47a864911f9)) (q (w 0x2ec64c6864912b1 0x9bc1ab83f91431 0x1ac432e861304e2 0x19743094bb3846a) (w 0x48c46c4bb58d62 0x8d43164bb78252 0x17bc5ddc6b11773 0x19c12a4bbd8cc6))) (q (q (w 0x7fc38a8332977f 0x2f0e1f9841e9783 0x2cda479cb7f11e6 0x108420d82f70602) (w 0x2dfc17b8bc2966f 0x23cc20d4b37966e 0x2f16019834691e7 0x62a589cb13063e)) (q (w 0x2f261a28bc7972e 0x2f2e2a0853f14b5 0x17f25e6c0e90295 0x36c374834503ee) (w 0x2f3e38985590aa6 0x2f4627582af0d45 0x28425e9ca3d0669 0x28462b287570552))))) (q (q (q (q (w 0x2976113822914b9 0xd2401982af043d 0x15943ab86fd068e 0xc7c589834897ab) (w 0xc0417b82909627 0xc06273845685ef 0x2f5e0f881ef049d 0xc842a4813101b1)) (q (w 0x1e7a098c0fd02ce 0xd620b3c1210016 0xc741b0813907da 0x2f6e06d855697b3) (w 0x154a5eec1a3154d 0x2ca40a24bdf8b1e 0x163451b4b29849e 0x2f8e2fb86ee97c3))) (q (q (w 0x1d5a5f2c3611559 0x8042224be78e66 0x2fa638385f90bf6 0xd240fb80db1651) (w 0x2ca618e8361155a 0x73642081cd10fd 0x209a5f5c4eb0ead 0x2fb60088015002e)) (q (w 0x2fbe036843b0921 0x26604c80810185 0x15525afc07716bd 0xfd420e4bf18b1a) (w 0x2fd61b0841697e7 0x2b025fbc36106b1 0xfb45fa4bf997b2 0x17c08a814897f7)))) (q (q (q (w 0x2ffe0878b7697fb 0x7bc0fa85fb1191 0x300e03681489803 0x30160ee81cf1071) (w 0x17e20c3c16f030d 0x2fe443b4c078d0a 0xfc25fcc1bd0362 0x116423889950e3e)) (q (w 0x10a421285529813 0x2645af88289817 0xd3204cc1310a6a 0x2644284b5f863a) (w 0x6c40e18897116e 0x22da04cc1a3037a 0x73c5f94bd997b2 0x1a2c40587be981b))) (q (q (w 0xa6426a880b85e2 0x1ee4408868a981f 0x304e03182509823 0x1072608c6731821) (w 0x243a1f3c69707ce 0x8c2ff4c15838a 0x30663dc87f6982f 0x1f5c3e1842b17d1)) (q (w 0x1a2a3ebc51d0ff2 0x1e143ef47f98532 0x2fa62128023088a 0x306e18e83610691) (w 0x2a7a60ec0230295 0x17ea54fc427084a 0xb5c5314c1f8cee 0x4cc4144c218cfa)))))))) (q (q (q (q (q (q (q (w 0xf0c5fa4c238276 0x17ac3774bf587de 0x14fc549851c984b 0x1a1c2208a6e984f) (w 0x30ae0e98bf29853 0x44408a82010ef5 0x1474036814904a2 0x1fde3dc87ef0fee)) (q (w 0x24d434186b10dad 0x10ac4a086210bf2 0x221a310c427084a 0x227a606c8a7181a) (w 0x2fe45fa8c2d8b9e 0x30be0d881c50346 0x2daa618c0450c45 0x52a619c2bf0572))) (q (q (w 0x17ea61ac06301da 0x30e63838c378bd6 0x15542ac84411795 0x2c1c1a24c3b9816) (w 0x18c60e4c3d86c2 0x5240628784983b 0x30fe12582010296 0x31061e283c3112d)) (q (w 0x310e38d83c51835 0x30c2622c3ef0831 0x2fd45fc4c318086 0x173c4e74bf98346) (w 0x30c40628166988f 0x307412581490296 0x30042fc85fb084a 0x17ac61985db181e)))) (q (q (q (w 0x2fe43838c470e3e 0x18720b3c2db185a 0x20343f286ad08ce 0x146428981210f3e) (w 0x52c2ed8c31018a 0x311c38f85eb0292 0x2fe40b3806705be 0x17ea090c2db185a)) (q (w 0x92c37484d10ff2 0x59e0a585550ab2 0x11123f2c5cf116d 0x13543fc480d89a2) (w 0x1f7c40685ff17f3 0x20363bd8785102a 0x300260ec76712d1 0x1b62623c279181e))) (q (q (w 0x312e32d8c498d62 0x482626c5eb0bf1 0x2052090c7670ee2 0x5140b381110ef6) (w 0x59e6058c3517fa 0xf84627c1650331 0x147413b84b309f2 0x29bc268843b05e2)) (q (w 0x12b46134c51981e 0xaf40cc81650966 0x1fec628827b0576 0x1dec3e887a30f82) (w 0x2ff40b380e101d2 0x17ea0b3cc0b186a 0x18c125880d0856 0x5140a5811100da))))) (q (q (q (q (w 0x1b412847fb97fa 0x30e4406822d184f 0x1f043d782f1052a 0x303c383877b0ef2) (w 0x305e1008c16901b 0x19dc26885830fed 0x13e42fd85ff0dca 0x5240cb824b0492)) (q (w 0x203406480c70222 0x303c3fd8c1717fa 0x2a7c3eb40c78e0e 0x12c449c84ab096a) (w 0x304a063cc0f018e 0x204440c8775187e 0x1c6c531834c8193 0xc7461e891f1236))) (q (q (w 0x50c12881f7032f 0x3245fc87fb01b6 0xaf4310819b0222 0xadc15d82bf0572) (w 0x14346238167018e 0x1c1c16d8bfd0bb6 0xf1455640c78362 0x243a064c3610e36)) (q (w 0xff4568416796ee 0x247c48e82498d72 0x279a0cbc19716ee 0x247c48e891b141e) (w 0xd6c1b0833b0682 0x9421a0c31d06be 0x7dc1a084ab844a 0x52c08780db032e)))) (q (q (q (w 0x31c03381b10292 0x1db43b887670242 0x135c26e85fe818f 0x38406e85a48243) (w 0x1fbc3e2877b100a 0x26e04d82908963 0x159225ac2991015 0x1bf43ab43e787ce)) (q (w 0x271448c44f9869a 0x15445f446219336 0x1fde16d8c2e8faf 0x1fee1b08c410689) (w 0x1cbc3ab833d16f1 0x2ddc48f891b0e36 0xaf40cd4197832e 0x13742fc419b8576))) (q (q (w 0x16345488196867b 0x13e638d84f89017 0x202e0fb824b1015 0x20364878c4312d1) (w 0x16544064a0f8b1e 0x17c06d8a0f0962 0x12c60a4814500c6 0x283e6168c4317b1)) (q (w 0x3743ec88030b49 0x3762a887d7088a 0x3740cd84b50bfd 0x36c25484b3141e) (w 0x1b4031805f00ce 0x1c1c0a481450962 0x2fda06ec58d0c42 0x66e18e8c2d07de)))))) (q (q (q (q (q (w 0x59a222c58f02cd 0x1e1422284b90b2a 0x1634310825100c6 0x43c0cd8bfd0222) (w 0x243429a80be82cf 0x19c5bb891d1082 0x2ba4128805d00da 0x89416d816709e6)) (q (w 0x6342c681970682 0x65c5cb810f0336 0x163412180dd021e 0x1db406387f71016) (w 0x23444e288bc81bb 0x25144e2890882cf 0x31c2c6816701ba 0x376238862a818f))) (q (q (w 0x30c20cbc6b10cb6 0x2dca0cdc71f0bd6 0x1dc406343418e3e 0x1116036848e818f) (w 0x2fda258c673183d 0xdc21644b5863a 0x1f66036814a8b4b 0x12423fbc3c3110d)) (q (w 0x1d9c06348038a32 0x202e1e889bc818f 0x4400b8015103d 0x2b4428485c9141f) (w 0x279c34a869707d2 0x1d9c4c6871b078a 0x1dc448a8a919312 0x31e3b680c71316)))) (q (q (q (w 0x12825b9c71f16d5 0x265460485350cb6 0x2f664cf895910a2 0x36c0fb87f70689) (w 0x43c1128145049e 0xd8418e84b506ae 0x1fde2cd890f07de 0x243a5fbc71b12d1)) (q (w 0x2b3c4064bf9896a 0x2ca2406cbf9021e 0x2fdc40683eb160e 0x1dc406387f7121e) (w 0x203635886308fef 0x247a583c9c112d1 0x16345fcc87f1446 0x26a5fec5990b2e))) (q (q (w 0x30c04dc3eb07ca 0x77429a830b082e 0x267444b895910a2 0x1c6c5944c09933e) (w 0x1b403383611812 0x952594cc4100ba 0x52c06d87fb03ee 0x31c3b68bfd1652)) (q (w 0x1fdc2cc85970ee2 0x211c1858c0c8fef 0x305444383c312ce 0x1db40de81b10386) (w 0x2f1c5af47fb8fee 0x3041668a10978f 0x4dc03b853500b6 0x2f1c08288270156))))) (q (q (q (q (w 0x2434098871b07a2 0x246c44f8841123e 0x7140d18ac1123a 0xf9a02dc1c30362) (w 0x255442288a50616 0x26203bc95912ae 0x70c4cf88510616 0x310403b89bd0133)) (q (w 0x68c0d881c3037a 0x310403b80990e36 0x165c5f7805b00ef 0x6c40e185d70ff6) (w 0x16343fb81a3037a 0x243a04cc76d0486 0x4e41af40ab8ee2 0x25604a81808263))) (q (q (w 0x2fda09bc91b17d9 0x1d9c58343e78ece 0x29ba1f3c3e70156 0x2b4226ac4d109aa) (w 0x298c35c85d79456 0x247c3978757079e 0x1dc43b3891d1236 0x1d9c48f47f78eda)) (q (w 0x1fdc38d87fb8ee2 0x18744e08bd88fef 0x1ba427b84f5086a 0x155461d85590dc2) (w 0x1c1c59485db01d2 0x30d4200862102ce 0x59e033805f00ba 0x36c0748c411835)))) (q (q (q (w 0x10720b3c1670296 0x225c0ee80c30136 0x14d4185899d1882 0x17403380e910a2) (w 0x267c5ff8149028a 0x1d9c0b3871b12b2 0xf9c04c80c70eda 0x10c5e5409b8fee)) (q (w 0x94c60585530ce6 0x13542878a6f0292 0x52c07687070922 0x1b421d825503de) (w 0x26406383e70136 0x31044de89688087 0x6f460a876717ee 0x1d9c02d409b8086))) (q (q (w 0x11c52d405b8486 0x14fc2a084d50a1e 0x94c2a98bef091a 0x8040b3c43b00da) (w 0x246402d806d04aa 0x7143838909117a 0x68c3b3807680b7 0x16c0e181b1037a)) (q (w 0x302c339816680b7 0x7bc100843b14de 0x26c02d806d04aa 0x1c1c063876d0086) (w 0x19dc2fc40438132 0x16142db405b8ce6 0x52204cc4eb00ef 0x1a5c4f3409b97fe))))))) (q (q (q (q (q (q (w 0x279a063c71b079e 0x4dc531816789d6 0x2b442c285cd0d72 0x31c515871b1236) (w 0x1dc43fd891d1236 0x16e21f3c0430eda 0x21445ac81dd0b0a 0x13561b0899f133a)) (q (w 0xcc10f82af13cd 0xf14064850f9886 0x26c03384d50e36 0x5c451409b8486) (w 0x19ec2758011002a 0x279c2c285cd0b9e 0x13563f283c50e36 0x17541f387670135))) (q (q (w 0xa4204dc0430eda 0x1d9c26a45b99626 0xf9c04d81b10086 0x26e112835e8087) (w 0x24521f3c017085d 0x188602184d58ee2 0x10c3108a911315 0x192c26a40438eda)) (q (w 0xabc5f244d58086 0x18ac54e86f30782 0x11c435889c50da6 0x1be41f487628c43) (w 0x1ac4310862b0606 0x16d2310c98908e2 0x161418180c715ce 0x18ac37c876307d2)))) (q (q (q (w 0x175426a86210d62 0x11c44c48b5b0c6a 0x24cc3258643130a 0xb943de40438086) (w 0x8ec31644d585ba 0x1dc448845b58d6a 0x5441646218086 0x1b864b980170022)) (q (w 0x161437086b70ec5 0x31c4f383e909d6 0x1c6c1e289c50e5e 0x25cc4ba876712ee) (w 0x10e021876d0c42 0x16e2310c53f0aa5 0x1b943a545b994c6 0xa6414a82970bf6))) (q (q (w 0xfa45bd42998e1a 0x12323fbc30305f2 0x74c20e443f887e 0x1ac457341d38616) (w 0x1ac43fb88a38cb6 0x2b0627a85da9523 0x1692583c7330ea9 0x14fc5ef4b13802a)) (q (w 0x13e61e884f89653 0x2f1e18182f90521 0xd2a5ecc0c707d1 0x11cc1f34bdf8dfa) (w 0x5441543e788d6 0x128a235c999002e 0x17c250bca1708ae 0xb424e45f18cfe))))) (q (q (q (q (w 0x2f141a444a5894a 0x1134295849e978b 0x1adc545452b8102 0x2fde35c876297db) (w 0xd325fec0e91111 0x1a44014c098642 0x10e434385f89007 0x302c49244398e1a)) (q (w 0x13dc27a861c8d0f 0x303618a86ee89ef 0xd5a607c81b0d59 0x2482609c22f07fa) (w 0x305621384250912 0x221a60fc22f06ad 0x20322cdc5970b36 0x199c2388c2f846a))) (q (q (w 0x2eee32e8bba9863 0x15c282856b08f5 0x30fe06a854c987b 0x1e7e005879f023d) (w 0x142e285804f015d 0x57a623c50508fd 0x2c02628c0850206 0xd3a580c3e90782)) (q (w 0x177c3ab434f8e36 0x3156347875298a7 0x2f0a479c3ef11e5 0x2ccc1dc8b7f178e) (w 0xfbc5b78afc98af 0x316635887f695fb 0x316e22f843b0919 0x15b42e0804d08f9)))) (q (q (q (w 0x317e34886da98bb 0x3186471864511d5 0x2dfc20c86cd13cd 0x902366cad10d72) (w 0x18a602c82d70c52 0x4b4631ca3b0ad9 0xf1c5a68b0a98cb 0xc7455c8b70969b)) (q (w 0x236c32088e498cf 0x31ae5a4860e98d3 0x31b63ba87d5088d 0x26c2637c10f1689) (w 0xd62638c70901b6 0xf1c20b4c7387de 0x10ec2c68bce98eb 0x85c3054bcf9792))) (q (q (w 0x193c4754c778d26 0x2a4e3898a9298f3 0x2d8a63dc5ef0c15 0x3f44094b6385b2) (w 0x31fe39189a898fb 0x1894640c5090d89 0xfbc56886cd16ca 0x12405f46259672)) (q (w 0x15a40f6850b027a 0x2f64366450b833e 0x1afc5c38b389907 0x1541204c858476) (w 0xedc17b8a8e990f 0x33402a8812876f 0x1552547c35906ae 0x4643c24c8981de)))))) (q (q (q (q (q (w 0x1fbc25c855f0226 0x1c363868c068abf 0x2da21dbc3b7165d 0x1d5c2b28733055e) (w 0xf9450c4b2f955a 0x301e166824096d3 0x1b6a5b4cb691559 0x7a459b4c8b8a62)) (q (w 0x2abe1e68aae966f 0x17ea646c43b0ab1 0x31f231bc5eb0c6e 0x1a44214c7d820a) (w 0x109c28685370916 0x3bc2ab448b884a 0x323e21284290e12 0x28624f8c36d13e1))) (q (q (w 0x3246210841b071e 0x302a5e6c1bd1799 0x512649c5970e1e 0x16642ac4c9581ce) (w 0x1c3c2d08c0a992f 0x109c32785169933 0x18e42fc4517884a 0x327657888809937)) (q (w 0x18aa64fc5311241 0x328635e846d88da 0x2422651c64b0bf9 0x27c1c54ca58ee2) (w 0x10a421385628717 0x123432988d6994f 0x1094213805d0106 0x10a4213855c9953)))) (q (q (q (w 0x32b62e189289957 0x32be00b80110845 0x32c607983a30669 0x2482554c71d1551) (w 0x1232654c0851952 0x10942138cb38ca6 0x10940ff8ca2996b 0x1592651c70b0856)) (q (w 0xc1c52a4cb78796 0x22042cc86869973 0x24940f381d9125a 0x324664883449977) (w 0x32f6108836d0689 0x24d265fc0e90289 0x155c4924cc18682 0x278c4904cc381b6))) (q (q (w 0xf243aa4cc5926a 0x331e34e87190e5e 0x2832245c48b193d 0x16c44de4c9f8e5e) (w 0x9c0ab4cc987a2 0x15b2013c0ff0316 0x1a40a44ccb8a0a 0x1e41b98270999b)) (q (w 0x10a45ed8156999f 0x2512668c709084a 0x1c6462a4cd39926 0x17bc11b862e98ab) (w 0x2d3c2b24cd588ea 0x32d665a88d6969f 0x335e293844b093d 0x26ba66cc3070db5))))) (q (q (q (q (w 0x287a4d7c7190d1e 0x19c0a54cdb81b6 0xc842a480d899bb 0x5266fc12501f6) (w 0x32ba670c5c10b76 0x1a3c5834caf802a 0x32be49d8cae960f 0x3382671c2cf0dad)) (q (w 0x335e03d847319ae 0x1a92670c0db02ad 0x17bc3074ce58566 0x33a63b7890899cf) (w 0x33ae21284270919 0x2f6a5a0c7191681 0x32ba676c4250852 0x1a922ddc5bb0b82))) (q (q (w 0xe9419945c18562 0x33be2a489e2874b 0x30a678c10102b1 0x2d02061c52f013a) (w 0x1b62679c72f07a2 0x10a46614cf58a46 0x1aec3694cc3884a 0x33de121866c8d77)) (q (w 0x108a67cc07b0985 0x61267dc0790106 0x326a67ec1d90202 0x128a64dc42b084a) (w 0xf9c6578aff19f2 0x2b921f3c5c91276 0x4b449d8b19041a 0x33e41b48ce899f3)))) (q (q (q (w 0x183421183250a92 0x138c23984711282 0xf9c25384a30a52 0x11ce112825287cf) (w 0x1dc467cc5c31259 0x278c58c83691212 0x1ec21183250a92 0xf9e09683e7011a)) (q (w 0x32922ddc5270b75 0x129c2dd892d06d2 0x325c4924ca5810a 0x56c06d80ff1102) (w 0x129c2dd892d194a 0x4b421283e7010a 0xd741918a1887cf 0xdac137827106b6))) (q (q (w 0x194c49a88d7046a 0x1b322ddc93b0c82 0x25141b483ef0e32 0x1db43b389091282) (w 0x56a652c93b0ee2 0x1ac57880db1426 0x76c42188810aae 0x24b46758cd103ca)) (q (w 0x1c242128429194a 0x248409685bb124a 0x2f6c0ad4cff87ce 0x32d61b58cb497b7) (w 0x8d467d832506b5 0x1904329893511ae 0x4b465a8ceb1a03 0x8d462e4d0380ba))))))))) (q (q (q (q (q (q (q (q (w 0x33ec192854906b6 0x340c67f4c5d825a 0x32aa1f3c3e71242 0x340e4948cff8e42) (w 0x14c425343e787ce 0x10a42138ae09a0b 0x8d41374d078e42 0x25140f388f29a13)) (q (w 0x24ec3b787651212 0xc1c1918b249a17 0xfbc20f8c59178e 0x1ec0ae4d0d9276) (w 0x2f6a688c1291a1f 0x10942148ceb00ba 0xf9c31a89250e12 0x3192689c12d17b7))) (q (q (w 0x36c112815b0932 0x109c38485570c46 0x18d421584250852 0x195c49a871f025a) (w 0xf9c6898921124a 0x1db4685892c9a27 0x56465d8ce89a17 0x155c2b180db021e)) (q (w 0x19844a089250e12 0xf9c2128429084e 0x33a668989290e42 0x2b846748bdb1241) (w 0x109c68989290e42 0x1c842b14bdb8852 0x33a6087812d1252 0x2422689c429084e)))) (q (q (q (w 0x2bfc2114d1587de 0x32d4490849919ae 0x76c668805d1952 0x10a449d8af11102) (w 0xd94478870b084a 0x32d6652892c9953 0x2f6c1f389251952 0x24a4390855c87cf)) (q (w 0xf9e214842707ce 0x24a45edc721194d 0xf9e68983e6994f 0x158a654c5751241) (w 0x109c09689290852 0x28ac4414cd1821e 0x145c4a04cd79276 0x342e68589409a2f))) (q (q (w 0x16ea68cc0db02a9 0x79468c45bb9a02 0x1eca680c8430aae 0x315a037c06f0f1a) (w 0x3434685478d86d2 0x1d4a62bc1e706d2 0x1cbc3478d0b8bba 0x1da44a089450e32)) (q (w 0x24b462b89090ede 0xb143564d0d994a 0xf9e68683e69a33 0x330611282351981) (w 0x23c468dcca311ad 0xd7268ec36506d6 0x18e46624d1f87de 0x23468d4cc58c92))))) (q (q (q (q (w 0x23c467589211a43 0x22040ad8a2700ba 0x324c2cc80db128a 0x10a466286870aae) (w 0x1c1c68e812d084a 0x29b44404cc5924a 0x16644a286830eb6 0x1a1c64985f90b1a)) (q (w 0x249421584251276 0x24d411a88d68d0f 0xb4c34386390c96 0x1bd43808a3b06b2) (w 0x34740968cc50df6 0x1dc468a42d38e0e 0x1c1c11786869477 0x1bf437b88f11a36))) (q (q (w 0x28ec1ae8359134a 0x15cc49086490d0f 0x24a468e812d05a6 0x28ee1f3893119fe) (w 0x235c298808d094d 0x192432589411242 0x24b41f389310c8a 0x34844984cc59476)) (q (w 0xdac68d4cff87ce 0x24b43908cac9a2b 0x18d46624d1b9476 0x348651d8cf8998b) (w 0x17467f848d1241 0x12366628425084e 0xf9c4988d1502b9 0x2bc4492448d891a)))) (q (q (q (w 0x10a424681db1102 0x1c1c51d892d084a 0x24a468383e71262 0x346c655448d9a42) (w 0x24b424685711252 0x8d41ad448d9476 0x19246548cc49957 0x28ec49683e71262)) (q (w 0xeec6898b669477 0x1c6c4a28c991102 0x7dc1a2834b124a 0x109449d8cc30bfa) (w 0xf9c49887070856 0x12344788365063a 0xd40ad43e79476 0x3174048448d805a))) (q (q (w 0x56c0ac849703ca 0x4b4246842315fe 0x134632409187ce 0x109c6604a3b8096) (w 0x16ee31a85ba98bb 0xd7419182d90521 0x24ec11a820d06b6 0x24843588d1698cb)) (q (w 0x25142c6875a9933 0x32bc39a8c930aa6 0x10a466b86bd0556 0x181c4928709084a) (w 0xf9c64c844b0c0a 0x24a466d815a8c0f 0x109424a8471092e 0x250224ac92507ce)))))) (q (q (q (q (q (w 0x114c28b84df0daa 0x335c15284951242 0x24fc2f786070c56 0x3402302c3e70c0a) (w 0x16ec675805d00d6 0x249438484250852 0x210c17589088b77 0x17404481e7049a)) (q (w 0x287c06d815b02b2 0x8fc2118aff1252 0x12542ba862f044a 0x249421285bb1242) (w 0x181449683e7127e 0x335a126c5ef03ee 0x1da44a28495957a 0x24fc2f78c571212))) (q (q (w 0x1252302c24d07ce 0x24fc4928cd30bde 0x1814496824d07ce 0xc9467d826e849b) (w 0x8d4316835b18ca 0xf9c49f824d11ae 0x16ec496424d8bde 0x2482302c517092b)) (q (w 0x342446b844f0b76 0xf9c126802d006e 0x324c55e89448c0f 0x2494303892d19ae) (w 0xf9c12680370bde 0x936214842719d2 0x181e18e871d0695 0x102a35ecd0d02b1)))) (q (q (q (w 0x2204421817f05d6 0x32d40d181db03ca 0xd7465d83db1212 0x188c06d82250d7a) (w 0x190c66885570aa6 0x10ac2128429084e 0x5fe38f89250e12 0x1c7410880fb0695)) (q (w 0x315e046815c95ff 0x1c246764c658aea 0x76c64e4c93924a 0x2bfc4788c930d7a) (w 0x10a449f8423064a 0x249438483e7084a 0x93449a817f11ae 0x188a211cca5125a))) (q (q (w 0x24841378641044a 0x109c016844f006e 0x235c38f83e70856 0x1af6126893502fe) (w 0xd74137820d1455 0x24fc211823300f2 0x24d40bf88d70d7a 0x9361f3893b049a)) (q (w 0x1aac115851b00dd 0x33ac30e8623182a 0x250449089350e3e 0x90c33186650cb2) (w 0x10ac0048005084e 0x161268635027e 0x248428b8cd10929 0x24d432a89410cae))))) (q (q (q (q (w 0x93400288d702fe 0x24a409686048013 0x24844a080090e42 0x5fc49a86570caa) (w 0x16126800511ae 0x12342b886871259 0xf9c240864908aa 0x24a409680051262)) (q (w 0xb4c67c40098e42 0x24a400489210ae6 0x2600289310e42 0x14498857305a5) (w 0x109c4f4406f9a06 0x1bc4968925195a 0x2440878ca680df 0x115401a800d091a))) (q (q (w 0x2461f3800500de 0x19240a98c5d06b5 0xc7404889311242 0x5520bfc00500de) (w 0x24214842715c2 0x1bc22a8035005a 0x235a004c3e7000a 0x240a9817f0b76)) (q (w 0x15c4494806f1242 0x76c0aa40098122 0x2f6c578810f1102 0x15c4494800911e2) (w 0x1c2421284290122 0x115401a802d124a 0x261f3800500de 0x14644a083091085)))) (q (q (q (w 0x317460a851704d2 0x328c46b89210c92 0x115401689311556 0x24b41f3800500de) (w 0x1c6c66940918012 0x244478831d0696 0x2aac01a8009125a 0xf9c002806f08aa)) (q (w 0x2668e8005924a 0x16b42d385c5195d 0x1a3c38c872f0ea6 0x1dbc3b48941128a) (w 0x24b400283691212 0x24c465280091262 0xab410e40058012 0x1be1ff835e8013))) (q (q (w 0x181a048c3630691 0x22020bfc3630422 0x21c137424d8786 0x13a422b42d38cbe) (w 0x2fb21f3c49d094a 0x2dfa211c4bb0a4a 0x1a3c5a086d305f2 0x4400b882488ab)) (q (w 0x60a22bc965002a 0xd1a0c1c5af013a 0x27b2246c211063e 0xbd4369449585e6) (w 0x12962b28a6d0d6a 0x11fa28bc53d0ac5 0x12742538507009a 0x181601b821c8b77))))))) (q (q (q (q (q (q (w 0x8aa303c3d110fd 0x1a1e30e8623058a 0x20e235ec5ef13bd 0x1e120dbc1c7036e) (w 0x21820e3c0e501ea 0x21c40088015002e 0x148429380149087 0x1904327899291e3)) (q (w 0xac41c382909263 0x259a49dc7570ea6 0x44235493f81de 0x69464a446b9332) (w 0x27b64cc85d693d3 0x2ae249bc9370669 0x45c2b04aab8206 0x15da570c53d0e42))) (q (q (w 0x2bc60aa81590112 0xcc418c80250f3d 0x2bda3cfc551066a 0x2d6c321899308e2) (w 0x184257fc635171e 0x11ac10c84510d3e 0x2fb63788735151a 0x2cb235ec6590d79)) (q (w 0x106c5858b4d0dfa 0x11a25a6c36907de 0x7cc1d24c1589ea 0x1fac39643a583de) (w 0xe9638883a498bb 0x18e445c817f1191 0x3344044c938c86 0x40c5b04c998692)))) (q (q (q (w 0xc7409481231012 0x328e1f58c1e993b 0x309a652c12d0ad9 0x27e2613c1ef03e2) (w 0x1aa436b49f98276 0x232c341871f0c3e 0x198432d85351802 0xbb417588cf1076)) (q (w 0x309c4608bd705b6 0xd9445c88bd10ae 0x7d40f8836306c2 0x2f5a653c7050c6a) (w 0x32b64678ca985da 0x17f2657c2331011 0x32d60fa81ef0876 0x8bc12c8ab1068d))) (q (q (w 0x1da445e8b39119a 0x233a65dc31d194e 0x23043308cc18eca 0x215c65d88b9184e) (w 0x329c31a871d193a 0x32763b488bd16ee 0x215a64ccbc51931 0x43c06d814d028a)) (q (w 0x1d9c4634cbb8346 0x32fc42b8cc383ce 0x8ec3358b590346 0x23341e18ab110f2) (w 0xc746538b391186 0x1da445e8b77021e 0x2c9c1204c9d993a 0x32643788b390efa))))) (q (q (q (q (w 0x329c59c8055193a 0x1da445e8b77063a 0x96c5588418964f 0xfbc59c8b27045e) (w 0x23346538769117a 0x2d042dc4b27863a 0x23345bc8b65018e 0x16e6397871b063a)) (q (w 0xc7446683610c49 0x189659388d10e36 0x90c59385b911a1 0x189445e8635195a) (w 0x31c35485d69933 0x196c465871f0c3e 0x309c17688c1119e 0x32641b2885717ae))) (q (q (w 0x18d40fa88cd03e2 0x189445e8b2711a2 0x8445bc83468c4b 0x234438d831d119a) (w 0x279a64cc363164e 0x234438d88cd16f2 0x1c1c2fd8683164e 0x7d40f78c991192)) (q (w 0x189445c83630c6a 0xd8c0818ba28c4b 0x4a40918808964f 0x32763b488bc9933) (w 0x9bc468822f1562 0x83c0418b27068a 0x18944668c990206 0x32744684b2786c6)))) (q (q (q (w 0xd1438d8ab1193b 0x2c9c5b388cd0696 0x2dc2653c363063a 0x2c9c4668ca70412) (w 0x40c4044ca786c6 0x8cc6538cad81f6 0xd8c18e8b2706b6 0xa442f88390964f)) (q (w 0x23341a182090422 0x1da45bb88bc8687 0x52a1c8c71b11a2 0x22f413981bb00ba) (w 0xe441a38ab1054e 0x21e41a183f90522 0x189446680cf01fa 0x2d9c06d8b2710ae))) (q (q (w 0xc741ad8235134a 0xe445e2434386c6 0x9cc1fc8291054e 0xd0c404820f0052) (w 0xd6c5b389a50466 0xd8c312831d119a 0x83c014826e8687 0x9bc1048a2a8723)) (q (w 0xd541c888090092 0x3341b18625119a 0xe463b488d086ab 0x23422f8c1bb0289) (w 0x22f406483071982 0xa443c82730be2 0x154404820f020a 0x43c066835506ae)))))) (q (q (q (q (q (w 0xd8c312831d0686 0xd0e06d8b2710ae 0x2cfa1aac2cf04d5 0xeec43c85f181d2) (w 0x2e8c461834511a2 0x4d41178809041e 0x27541ff8357025e 0x215c1b1831d119a)) (q (w 0x230a653c343164e 0xeec43c814501d2 0x22640d78117119a 0x32fe5938857194e) (w 0x330611980d10279 0x28ac14883570726 0xd14378820916e2 0xc744668cbf0692))) (q (q (w 0x329c2ad834306c6 0xd8c18e8c13164e 0x2024107826a9827 0x2d9c1ab8133059e) (w 0xd8c4fc8625045e 0x3a443c42cf863a 0x230c1a283bb028a 0x226440481af041e)) (q (w 0x233408781390266 0xd8c4fc8b2710ae 0x304c46282cf063a 0x2e8c1c84b278686) (w 0xe42653c3630686 0xe3c1488ab90e36 0x329c404854901b2 0x27e41678b27134a)))) (q (q (q (w 0xc744668c13118a 0x32ba167c34306c6 0xe4c4d2835701a2 0x83c104829107ca) (w 0x2ac41a483450de2 0xd0c1b1831d119a 0x22f465182cf117a 0xb3e18e8363059e)) (q (w 0x23141a1cb451185 0x2d9c1c8c10f025a 0x1c842b049f990ae 0x233c29a84a6964f) (w 0x19c17684351076 0x5245eb85fd00ba 0x1c1c0d781f503de 0x14c436a4c138c96))) (q (q (w 0x1a0c34288cf194f 0x8ec16688cb1872 0x310c1f588d106ae 0x7bc2b78c13117a) (w 0x22640878b630c4a 0x231c464864b0272 0x4cc4048b610086 0xc745b388c50276)) (q (w 0x15be4fc82cf1172 0x15bc342cc271181 0x20245b088c90c96 0xc74462813b0266) (w 0xb3c45c89f916ce 0x226611d8b168adf 0xd0a4fcc7091185 0xd0e2b78b67021e))))) (q (q (q (q (w 0x6e465d80bd1075 0xa442b8879028a 0x2024081802f020a 0xd5c16a82cd0472) (w 0x43c18e80db07fa 0xa61a18b67019a 0x20ec2508535119d 0x174460843508b2)) (q (w 0x155c31182ed05d6 0x14f45eb8251184e 0x7c432188c30e12 0x22e431281f503de) (w 0x36c1b088bd059e 0xa41b288570e42 0x1a0c38385fa805f 0x14d444c86d51192))) (q (q (w 0x2304467883b0d6a 0x309c16d82ed05d6 0x2f60fa81ef17ae 0x233c46486b51131) (w 0x232c05e86510c96 0x22e4312802f017b 0x215c1b088bd059e 0x2d4a017c02906ca)) (q (w 0x2bfc46088c908e2 0x6e632886530c96 0x189431884710d09 0x6e4014836510ae) (w 0xb3c45c88c50476 0x170c46341b98d7e 0xd8465488bc8687 0x15be16788b90c86)))) (q (q (q (w 0x1ab423387e31039 0x309c311861f09f6 0x9e40fa800703e2 0x190c38f836510ae) (w 0x232c2b782cf1172 0xa401780078372 0x1e0038028805f 0x233c41d85350db1)) (q (w 0xb6c17682eb0d52 0x7d40f88bd70c3e 0x324c61388c10e42 0xbc16788b90c4a) (w 0x22f41b28857000e 0x215c05e802906c2 0xa41b08365117a 0x1e16788b90c4a))) (q (q (w 0xa639081971189 0x192c46485ef032d 0x194c46086431196 0x230a017c651119e) (w 0x7cc39286ef0a7a 0x233c01489f903ea 0x192c46485ef0ca2 0x190c46586531182)) (q (w 0x157205ec2cf1172 0x116405e87030a76 0x17bc01486b10c56 0x194c46086431196) (w 0xbc4628651119e 0x22e432588c90e3a 0xa618e8625059e 0x302017c1e71665)))))))) (q (q (q (q (q (q (q (w 0x1c0a05ec53703ca 0xd0446541b9951a 0x9e60f8845908e2 0x327229dc5df02b1) (w 0x1c4668ab114c6 0x231c01788ce800f 0x1da43b38765117a 0x14f45f8402f919a)) (q (w 0x32644618b2f0e12 0x1c6c1a48bc501b6 0x23341b2802f11a2 0x233a017c007063a) (w 0x15be167876d0b72 0xabc5068aed16e1 0xd2446689e70e5e 0x1c38d8bc5068e))) (q (q (w 0xabe2b788c7063a 0x7a441d806704a1 0x22f446388cf1666 0x23443b487670eca) (w 0x7bc46681f1055e 0xbc42b80070052 0x2022014c2cf1172 0x17144a380170022)) (q (w 0x23444e185ad0b4e 0x23343b88769118e 0x1d9c1a14007800e 0x22f41b08029118a) (w 0x28ec0ae402f800e 0x4b40f38cad0ae2 0x15bc1578c43118e 0xa4462802f11a2)))) (q (q (q (w 0x1e00388bd06c2 0xd2a014c6511951 0x1a8c3aa402f8e02 0x5c40442af8b5a) (w 0x2af2167c011002a 0x74420d456f842e 0x18963588ad08b73 0x372342c7091361)) (q (w 0x82413540dd8bde 0x202616886128dab 0x1bba40ec4e908a5 0x7d40f9870f0a7a) (w 0x26c62cb89b09077 0xdb438e83b50919 0x28ee1f78a4c93f3 0x2936094807902a9))) (q (q (w 0xe9600383a51175 0xcca576c6b719e9 0x7bc0f9883b0e7e 0x230c00388bb0e22) (w 0x20ee19183568e7f 0x1fca57fcac910ad 0x233c32784470fb6 0x232438c87530d1e)) (q (w 0x1c94468827f0006 0x1c56488ba8007 0x18242c68aca84ff 0x1c6434785ef0ea6) (w 0x190c46488cf1196 0x1c5c31a864b0ca2 0x2952564c0071176 0x3cc45e887906d2))))) (q (q (q (q (w 0xccc19b82db080a 0x23440f78ac917ae 0x7cc37787250e7e 0x1c45d871703ea) (w 0x2b2613f88570a7a 0x764541ca830929 0x3002565c8cd14aa 0x231c5a085b1146e)) (q (w 0x22f43b78771119e 0x3cc43c836b1596 0x7cc1998337072a 0x1c5c39f88d103de) (w 0x233a58bc0071176 0x29fc3b688791972 0x2cbe1b980071176 0x2b2e1b983cb1595))) (q (q (w 0x233c4f9c57513e5 0xc32486451182 0x155c2c684d70afe 0x2b2c43c80f30aaa) (w 0x1c5c59788c703ce 0x2b2e46880071176 0x230404685751a09 0x15fc21a80030c92)) (q (w 0x15542ab858d09ae 0x18d400388bb0e2e 0x232434784a48007 0x230432086491196) (w 0x21e40ed85b113e6 0x233c463800301e6 0x2b2c45e876f0ee2 0x2b2445c8b170c6a)))) (q (q (q (w 0x1c9439f88d1119a 0x1c5c0fa81f30dde 0x215c29e80071176 0x192465a400384fe) (w 0x7d600388bb0e2e 0xcda13fc395146d 0x1c5c0f981ef01e6 0x1a8a39fc0071176)) (q (w 0x2b7a564c4ef0566 0x2342bb4acb8aea 0xcda56fc15902aa 0x22ec58bc1ef03e6) (w 0x16c43ab4b2f800e 0xccc079839510f2 0x1c5c0f781f3066e 0x16e2599c0071176))) (q (q (w 0x1ae45bf45b986e6 0x1cbc22a8b4117af 0x1156466876d119e 0x179a600c08d02ad) (w 0xfbc5684c138a02 0xe00188c2984f 0xa351c2a90d45 0x116425140038e42)) (q (w 0x23044f188ca9927 0x2302465c6490c72 0xc4628cb504f2 0x232c00388bb0e16) (w 0xc462812d0ada 0x230c38c88c90dea 0x232e1b4815884f3 0x2f82167c8cd059d)))))) (q (q (q (q (q (w 0x17bc4f04be1872a 0x32660928cee93c3 0x231c3978b331185 0x9e4599c8cf0eda) (w 0x279c1ca8332993b 0x17342e482cf0d2a 0xc46281ef03e6 0x32a600388bb0e16)) (q (w 0x32a2656c2a70619 0x232264ecc9d04f2 0x1dc445e845503ea 0x23044618571118e) (w 0xc4628c9d0ae6 0x231e07788c288ab 0x22ec597c70b165e 0x115442b8c9d800e))) (q (q (w 0x1a5c35885d688ab 0x22ec3858b169953 0x7d44614b17800e 0x197c32c88c11192) (w 0xb6c52a41f588aa 0x93c43c88bd1183 0x7c446180f30052 0x18d400388bb03de)) (q (w 0x278a464c455162e 0x232445c49e38ae6 0x22f2464c8cf03ea 0x22e446483690052) (w 0x215a014c8cf03ea 0x22ec58b8029118e 0x15cc13c4029800e 0x231459987190cd2)))) (q (q (q (w 0x215c01484550006 0x16b45a74029993a 0x9e6597885683eb 0x230a22ac3cb1439) (w 0xb3c22a88790e7e 0x1dc445e85c90b9a 0x23440148003118a 0xa600188c50686)) (q (w 0xc8c5e342cf874a 0xfbc096841f06b2 0xb3c45e88cd06d2 0xa46618003118a) (w 0x22ec13c82cf117a 0x2c2c5414003800e 0x9e64668b6f163e 0xccc16d83950841))) (q (q (w 0x7cc0f88651049e 0x1c45d870b03de 0x22e2001c003119e 0xe440ec800304f2) (w 0x22ec56c887906d2 0xb3c45e81f3000e 0x1c45d8aff0052 0x1442f40039186)) (q (w 0x1e21587ec800b 0x17b2014c42b0999 0x13bc67241ef8856 0x7ce647800483e3) (w 0x2e8a13cc5731931 0x18e41a042cf86c6 0xd0e31c8b728683 0x120cdc6390335))))) (q (q (q (q (w 0xc2c6154391953e 0x133638e8aae874b 0x2c1a245c48b0009 0xf0c67e45ed8e32) (w 0x60e0ef81828cd3 0x123239fc7071935 0xdac526448d8e3a 0x215e32c89e08fdb)) (q (w 0x30e242fc7151255 0x131c21148798c72 0x22e61b08b588847 0x2f4a45dc00d1415) (w 0x19345f748bd8e2e 0x23163898a6e9187 0x2f52387c70f1851 0x1be45f648c78e36))) (q (q (w 0x23360ec8b4c9193 0x145a386c6450e19 0x1c5449145178e42 0x23460f08afc919f) (w 0x142a252c65d0949 0x3c086450b8bc6 0x1f445d41098212 0x22ee2608a90821b)) (q (w 0x3212387c59d0e1d 0x1c6c641492387fa 0x54e0a9850a9257 0x142e2518035142d) (w 0x2786321864b1309 0x282e2c785950971 0x17ac0ff87150bf9 0x293600b8b12942f)))) (q (q (q (w 0x285a537cb3d18d1 0x2f8442f4a838c72 0x2a46324892f1526 0x2a7e2b28ac90315) (w 0xcda557c70b0669 0x17c1284ac9840a 0xc6364afd8452 0x2c1e5f8875295ff)) (q (w 0x1592589c5b110fd 0x44c2b14b1789d2 0x1516391845f0a8a 0x1872597c103124d) (w 0x2cce2f5861d88be 0x1c0a507c989141d 0x16c454f4b4d8e5e 0x28d44c689790796))) (q (q (w 0x1dbc3b2876d122a 0x2e4445b4b4f8d8e 0xcda5b9c90710ea 0x9ba36ec6dd0dd6) (w 0x42a5d1c0790466 0x296a5e9c013001a 0x31fc2ae811308c6 0x16442a94a5b8006)) (q (w 0x1e1457f8bd58972 0xb143574be18006 0x1dd43cc80f697db 0xa5410340f78006) (w 0x49407d8158852b 0x262c32489568f33 0x1db44cf4ba7974e 0x6fc43b4bef8ece))))))) (q (q (q (q (q (q (w 0x6d441b48399072 0x2bea41bc8390356 0xd7241cc6330cfa 0x1b825f8c3ed06ce) (w 0x8d459c4c298b7a 0x3bc4674c2b86ce 0x24618e80909873 0x1d62634c7e908d1)) (q (w 0x1a743a94759862e 0x522504ca0918db 0x321608b8c83835e 0x24f257ac00315e9) (w 0xc52e493d8006 0x1dd6001877494bb 0x1de2005c0030015 0xc5e547798006))) (q (q (w 0x1e1600187849797 0x1e023bdc0030ef5 0xc3de47818006 0x1eee00187ba8f7b) (w 0xa0a3bfc0030efd 0xc61d42838006 0x27de00189f69877 0x1f5a26ac00309a9)) (q (w 0xc5f447d78006 0x157e001855e97d3 0x24da3cfc0030f3d 0xc0e349378006) (w 0x71e2c285d28007 0x323e03c823304e1 0x37264cc36b10e9 0x29c0cc40dd8cae)))) (q (q (q (w 0x25b40ff88de9937 0x256428c8850993b 0x17ec26c868a995f 0x7fc38a85eb142e) (w 0xc40b78188942f 0x313a019c00f0066 0x1dec3de87a30592 0x1dd43c4416f8f02)) (q (w 0x8aa3c4c0730313 0x3172627c7bb0f62 0x31763778c3b0afe 0x22fa3f9c7f30ddd) (w 0x25fc00b8011002a 0x1a5429486d0996b 0x32fe3c284b89977 0x2b442c285091085))) (q (q (w 0x1c6c4f389c509d6 0x77420e4cc3878a 0x330e1f78cc2998b 0x21a2668c5c51085) (w 0x16b46684cd38eda 0x1a3c36d4cd199a6 0x2c5e2738b1699a7 0x9aa5ebcbd715a1)) (q (w 0x291266bc2710056 0x39c4434a458dfa 0xacc158818a99b7 0x33a6118863099cb) (w 0x1c04096836906b1 0x86610c860c99d7 0xa2628c36f18a1 0x33b622f84610006))))) (q (q (q (q (w 0x5123cdc7790f35 0x33d60d78cef822e 0xf56142828b07a9 0x2602556c3631559) (w 0x33e63b887570b62 0x29e207bc0c501ed 0x29e61ae8ae5045e 0x33ee081836516c1)) (q (w 0x32c267ec2b30145 0x1d9448f4cb18e2e 0x10dc65f4cff8ede 0x2cfc2a980f101c6) (w 0x118422d853d0e0a 0x340e07985589a03 0x2a62683c2350c65 0x14c43684d0d83fe))) (q (q (w 0x1d52689c67b0cfa 0x345633d86810e32 0x18b268bcc3d0c65 0x7fc12a4d1b8caa) (w 0x224e59f88929a3b 0x1d52690c12d06b5 0x348e33d86810e36 0x36c080889312c9)) (q (w 0x574066815e9127 0x16346868a0e9a4b 0x131c26085651a2a 0x522686c67b0996) (w 0x3bc0a34d15835a 0x19f434087629a4f 0x34ae21a85589a53 0x3432696c3ef1a51)))) (q (q (q (w 0x348c4b2890301de 0xd5c64383589a1b 0x12d464383569a47 0x1e146344c87863a) (w 0xd7c22c8ac698d3 0x1ac68e4d2f8c66 0x196c32a8955141e 0x132c26384c10c6a)) (q (w 0x182c30286088983 0x347629e89648997 0x1f4a698c0ff02a9 0x2c723e9c0fb0206) (w 0x197c1874b1d80aa 0x34b414682890cb6 0x19f429b86d09a67 0xa24186830f0cf6))) (q (q (w 0x157269acd2d051a 0x34e63908d379a3a 0x34d469dc77112fd 0x34ea69acd2d1236) (w 0x34f6696891b0b86 0x34b469fc7711235 0xc7402b806e9a83 0x7fc319890308f6)) (q (w 0x94c12a88b3044a 0x131c33e806d190a 0x255447482db0cfe 0x18d469e89731a66) (w 0x34d448d86551312 0xa346968289061e 0x350e21d8964990b 0x35164b984591a6d)))))) (q (q (q (q (q (w 0x1c6c6a3c7691339 0x10ec2ab80db0696 0xc7468e836512ca 0x93c0fb81ff1206) (w 0x21c46a28633044a 0x34f44b98721190a 0x23a416d867f0cfa 0x246c69989550c6a)) (q (w 0x34d432a89890e0e 0xa346968289061e 0x19fc33e8bb88697 0x32163b789989773) (w 0x11e44b984591a71 0x347469e847a9a3b 0x19f468344c7898e 0xa2441c4d078cfe))) (q (q (w 0x18aa147c67f051e 0x19fc33e828f04b6 0x34cc5dc425b8696 0x96e1a5825b098e) (w 0x1562147c58d0aa5 0xc741ab434b865e 0xa6c15085fa898f 0x25cc22f8d369a3b)) (q (w 0x266468989550b86 0x1c7c3b8876f12fe 0x96c4c88d2d1236 0xc5c18c8a5c9a27) (w 0x34d60fe82549a67 0x32120c4c18900e1 0x344c696891b0cc6 0x1a041ed87629a73)))) (q (q (q (w 0x1c8c69b4d3d8cfa 0x26442e1897308be 0xc3c330895504b6 0x34b414682891a72) (w 0x34de6a0897f1a26 0x34a41ff8ae11165 0x34a62e1897312ca 0x2d142aa810f19c1)) (q (w 0x16344b28ce18a7a 0x7942ba808913e6 0x170c4b98d2910e2 0xc34187866d0e0e) (w 0x34b412d828d0512 0x117c4df42899312 0x1dbc4cc866712aa 0x34b448d828912ca))) (q (q (w 0x170c4b987231a26 0x96c4c88d4112fe 0x4b41ae425b9a6e 0xc3603682548513) (w 0x2552187ca5d049d 0x15c42ba897308be 0x1a1c3c087b29a27 0x34a60fb83308d0f)) (q (w 0xd0a69bc0ef1179 0xd846434d39844a 0x351618b83329a83 0x18826a4cd2d1235) (w 0x9526a5c43b0b22 0x147a6a6c1fb05ca 0x3840a3451f9832 0x110c2fe4c198226))))) (q (q (q (q (w 0x11941a04d4f8402 0x14dc42642298452 0x35460e281c112fe 0x102a6a9c7691a91) (w 0x25943848d0d072a 0x14dc42682eb1a7a 0x35444748d53133a 0x19ec33e86d71a92)) (q (w 0x34ec438899904b6 0x350c2484d0d9a92 0x143429b884d00d2 0x198c4aa89891a76) (w 0x1b4c36b86350cce 0x19f44cc8d491a1a 0x3436438825b0cf6 0x26a408b85c71165))) (q (q (w 0x44c08c87849167 0x21c445989649a77 0x170c4b948718e42 0x21c64bf88711167) (w 0x1c362f5843b0e19 0x21c6686876d10e1 0x26424b9c367083d 0xfb44b94d0d9a0e)) (q (w 0x1f4c0bf898892e7 0x21c411282330682 0x224e44988708fa7 0x1304247845f1321) (w 0x255442682eb00d6 0x1b5c28685310a6e 0x96c33d867d0da6 0x26262d88cb68983)))) (q (q (q (w 0x125e24c84970c19 0x21c422c8d131a19 0x1a0438d8d0a8933 0x14dc5814d0b8cf6) (w 0xbb41758999109a 0x17402582530482 0x89412d867b051a 0x1f4c4c8428d91d2)) (q (w 0x55414684991956 0xc74438836506b6 0xa340878b26851b 0x342c4ce88930bc6) (w 0x26a2146c9650a7a 0xa3448d47d3821e 0xc74571853a851b 0x1c6c3a9887106ca))) (q (w 0x155406d86810cf6 0x16344b287090a7a 0x19ec340871b0ea6 0xa3448d8d470ab6) (w 0x146cd2d12fe 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(3,222108194734179),(4,810740302977540228),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,544758906216522944908151144581),(20,224307217989731),(23,9002961468658854166676),(25,544759510679549850211432243333),(33,8412530502476195242009),(45,522476387627212868),(55,97867676246166),(59,123160135041180),(72,1098981675319500948),(74,44531004028663239178086170507977293828),(76,130307162087580),(77,104465551245351),(85,12885696596),(86,113260906021007),(94,72846082459332233862955144),(97,72845344589573134576918664),(99,139104395632813),(100,139101174407332),(110,1071983720276877513),(123,163423802254450953630540414980),(132,98966516727957),(134,69823878703367138647023751),(144,4280113054993441464356),(152,968378385436033183),(155,981897982156210240),(169,4401797920247911455337558224027788),(179,1139544860976062652),(183,10140349670991280598220647093129396300945748443140),(191,125906229469332),(193,8301958157414907936913),(195,4462669911486872350414054800638092),(196,178283313818643190094904737796),(203,1085494518957662409),(205,56631627014151),(219,711647912471830561),(220,9003029036946714640556),(227,1008927826928844958),(230,7084274891259944075280),(233,8892199942722308792465),(247,213861857525859),(248,138554573168781),(249,5704802357),(250,9335065929974206136480),(259,10773348927599370608644),(268,8707908163811694452869),(276,463926292795170823),(277,1324083581899038726),(278,1324114368627269638),(280,8634116660276118233255),(292,16980517039),(294,869298644078583836),(301,1925297),(316,1040449724912705683),(319,139102985756733),(321,1769972931565568044),(324,968378385838686361),(326,1058445425214488663),(327,995359295028215876),(330,10773348927599706152964),(332,4612154448320146055213),(343,5132068673496845767988289310523564),(359,1139510222869659781),(361,69822882502617717389164677),(379,1053948428160475281),(384,125359158239364),(390,3837251556495415607321),(391,144297005627674727207321776929832091926532),(393,4868352767089857822715825561403528),(397,1819486138784964626),(408,32988905898004),(412,1139543212245614780),(414,35062686146509022329151556),(416,56631627399206),(417,60480052568102),(418,846777897163456660),(421,3394583752918373408805),(423,9334921797192333394068),(426,70124745022643199228035236),(453,4462669916623847844076646281920645),(454,9003029036947452944562),(456,55530236698665),(466,1085473625686139025),(475,8633945522389894013073),(477,1053946228801650845),(490,864795044384989340),(491,1130533811484336284),(499,71637415128356456089854150),(500,128655814025388),(504,4353927054535982620742),(529,9298244508218461790415),(534,108311694327940),(535,109411205955716),(536,116008275722372),(537,124804368744580),(540,4612154448320548937801),(543,3837377671030823256069),(546,3837283095438648746009),(547,11953940561512800755716),(548,11953940565911115702276),(553,112163609419908),(554,1139543210634780829),(555,119860593524820),(563,12027664488512367419398),(564,12027736546106405347334),(565,1080983771162443888),(566,8781695141208057831625),(569,752158315597078536),(573,963883583378350214),(574,1035941177416278150),(575,1035945575865442438),(581,132506252353603),(582,8449455565305607004329),(586,1053948428160475305),(587,8707894637619850805385),(588,1058469622054199367),(594,626470506366951372618804306077),(597,752158315127275528),(600,522476387627212836),(602,106115624247446),(604,15053020595190753755202),(606,112709740839044),(608,596758131628958907329054941225),(609,113809252466820),(611,104465954152614),(612,120406322233476),(613,604186074354943536044875022504),(614,1031425481885720733),(618,14905446628855839596585),(635,4353900032388126875727),(636,9335043392731864080532),(645,70126110225834137407889544),(647,626471412765983507184493068453),(651,47834460635158),(655,2271892347914856037619194541916176),(661,7969916788280344584325),(674,463918595274121235),(678,119861130453138),(684,50583239688212),(687,19608263096101000288375549421137633284),(690,139104060407996),(695,9335097462319832539309),(717,85770296369245),(722,108312969494662),(730,1085495069049110703),(732,7121298999746523029657),(733,591805464962424588981524570308),(736,1135039063399170237),(747,139104194740396),(758,1139543212245352635),(760,562997787881611289),(770,887308094182588581),(771,9334917296341484306460),(774,1062977070777794724),(777,1071984270166614182),(782,35667370430758769427931209),(784,522468140417458244),(786,139104396042430),(788,131404995559591),(795,4280153591239049781284),(820,8117436686676624883865),(834,50583374045204),(835,19608222563471558257265569583452962820),(837,13429788193594314162220),(838,13429788191944442740780),(849,1080994217999302833),(850,1135039063399170220),(851,1135037413527748780),(854,1648379043718479918),(855,1648378493358686254),(861,8892393620597305114799),(862,127008962560169),(866,1080995317645164718),(870,76473561187229431571660984),(874,70124486754715918436475046),(878,54429382639636),(879,3318039),(880,981902380337037398),(881,5838888982),(902,4612194981816908292169),(903,563007134804648013),(918,1819522427433730106),(924,9003029041897000100018),(927,59380540940355),(940,4280027464058251157529),(942,9002880402216092672153),(954,1751936540138848260),(955,4280081520999218257940),(956,1769950938648330244),(957,1787965337157812228),(958,869298094524981415),(959,1751958533056086060),(960,1823994134176776196),(961,139104060145843),(962,1842008532686258180),(963,1099002568590901426),(964,178283314408939000453610389508),(966,9335137997463043178649),(971,3350799),(972,65289927187903518518485139),(973,19948382936384840604368900),(974,3252503),(975,157906472250942118679331564756369712275462),(976,833250047998459944),(982,3186983),(984,3252519),(986,3350823),(987,1801471740275482642),(988,14352044320389790793794),(989,1783483730447679532),(990,1819512527466643500),(993,14499618272979467206722),(994,14794766178158820032578),(998,3350845),(1001,83021047455829),(1003,28110329535436439895031814),(1004,328785314934104084),(1005,3285317),(1006,3318085),(1009,3252551),(1010,138552894521374),(1011,3318087),(1013,14942340130748496445506),(1014,761196308224704647),(1015,14610298737421724516418),(1016,1139511872942645421),(1017,8113270886258002708545983775981618),(1018,1837536825943212090),(1019,1085498367785050289),(1020,13429788193594314162225),(1021,16913006689),(1024,3219805),(1025,3837359656632179695633),(1028,8560329680133324923046),(1029,1139544860908757149),(1030,1085495069048881318),(1031,80273342496875),(1033,756685010740740136),(1038,130305551278212),(1039,1026900988382969956),(1040,900800198816596040),(1042,80273342496852),(1043,864771401797632064),(1044,1134987379439861884),(1045,1080944183911415920),(1046,963850593599782998),(1047,1035908187637710950),(1051,711654512695975969),(1052,8523413684433733386406),(1053,104466155503782),(1057,981897982155882520),(1067,1040457422434017449),(1071,3984965149812410720297),(1072,684627416702812184),(1080,1925272),(1084,59380540940324),(1089,8634116662475946819734),(1100,1071984270167023791),(1105,1085494517548261552),(1113,15772426326),(1116,1085496166010232992),(1117,1085494517548261569),(1118,382843355748802580),(1119,1008886589873487968),(1120,9334921797190722723889),(1121,3726625152843020312601),(1122,3984965149814021595204),(1123,76472970796818191319736488),(1124,75868950649410937341124720),(1125,7969862722541807911060),(1126,128655813746841),(1127,3984965149811403989012),(1128,8634089642527449915542),(1132,810728206269186100),(1144,8634089656273023344775),(1145,1139539361538703520),(1157,76473192036146037067686053),(1169,127006546526383),(1171,864775251229179968),(1173,9335137997463043375285),(1175,3837377668281373466665),(1176,131956831232073),(1177,125357748199465),(1179,19275956037725488262696618093675855876),(1181,76473782561669116780339374),(1182,19275956037725488262696618095085256710),(1183,1080925486777049109),(1185,5132046386041928847735396098187420),(1187,128657961615495),(1209,869291496448458911),(1220,1139540463197888669),(1232,56630687973449),(1233,56630687973455),(1234,104465954152598),(1235,6936804533563372576901),(1236,64877025206294),(1237,382835107532316694),(1238,9335115479466718240918),(1239,139104396026076),(1240,4612208489316315996180),(1241,4279914870218672021529),(1242,8744567407048492089396),(1243,1067421288924741716),(1244,9297884160865784561694),(1245,139104663273524),(1246,139104597278908),(1247,64877025206342),(1248,1139544860908855477),(1249,139102986404021),(1250,139102986444981),(1251,139102986346669),(1252,977365238222061640),(1253,977365238222078024),(1254,137455128600766),(1255,7121154849370249412638),(1256,101166211129494),(1257,4280113054992770301988),(1258,101167016435862),(1259,8597047484457519939624),(1260,76473561187228334476247236),(1261,101715093749800),(1262,101709120864280),(1263,1044962122311188649),(1264,126459138875433),(1265,8523364151435908554902),(1266,8006751703237483102272),(1267,139104597409980),(1268,238707824627228694),(1269,1026943867390058592),(1270,1139542663093387376),(1271,106115691282516),(1272,8892199941622327484576),(1273,8892344074403931488409),(1274,8006589573650897764380),(1275,262470492037476332793191841836),(1276,1031430430090764457),(1277,8892199942722308997289),(1278,6936804533563641110676),(1279,1085497268139065519),(1280,9335137996365947601071),(1281,1139548159443738805),(1282,869295894964723865),(1283,855785095612776583),(1284,76473782561672415315329197),(1285,123314344747336099095494722),(1286,1139548159779184797),(1287,1026940575633997924),(1288,76473561155696537263022254),(1289,101715093651496),(1290,833251703238492188),(1291,7383104138712711144528213442920489),(1292,1053947328648847525),(1293,101715094102056),(1294,1139543210634739869),(1295,47834460618772),(1296,1080989265095893016),(1297,139102986346653),(1298,69822882570179958338142340),(1299,1139511872942481556),(1300,855785096015585430),(1301,15705039020),(1302,6641553030194527731764),(1303,725163659089313856),(1304,7895931627206777421888),(1305,72846340790327503502999688),(1306,725165861937872960),(1307,139102986403949),(1308,9335137999664684245200),(1309,1085473625417785504),(1310,522464290582978580),(1311,8523301086745796616327),(1312,8892402627796627202245),(1313,70730462455180858096132256),(1314,139104060407987),(1315,131951596412952),(1316,72846340749789059542712456),(1317,8560158544446727987336),(1318,8634058124478226407589),(1319,9335137996364538290345),(1320,7969862734086948462728),(1321,72845197092194933510815880),(1322,9334921797191997825177),(1323,454896551270359060),(1324,522463190534496276),(1325,1315888263552517321281495897825792200317911044),(1326,2150190453584585897409895756611588),(1327,5111771407403575510474127448834244),(1328,623994324093810174514053849224),(1329,1139539361270243502),(1330,2150183033198643116711202311913476),(1331,70124486732194071404748933),(1332,76473561146694288360972484),(1333,9335097462319832735908),(1334,1139539361270186141),(1335,126457260343401),(1336,1126034062429536443),(1337,4949492321115697447244426442874962),(1338,3837377660034230853670),(1339,4169419053361002782758),(1340,8633932011591884415126),(1341,9335151503865624019122),(1342,4280059003001081602077),(1343,436895898602479645),(1344,3726683695789549985833),(1345,463926291520200745),(1346,8412616123095850721344),(1347,72846562326915467196104877),(1348,1085498367650955437),(1349,623994626362167588914137268428),(1350,16845750444),(1351,57430765635247113562521640),(1352,626428188391663516322424594473),(1353,454914145604223049),(1354,810733700538114069),(1355,8412616103304641421340),(1356,4280059002999135305748),(1357,869298093920936096),(1358,623994626362167588914137006252),(1359,626470203840285489743847989396),(1360,184665178586136593),(1361,8412616116498780954676),(1362,8892402627794478932049),(1363,83015275585556),(1364,8449437547607555735699),(1365,73751264213560905472090245),(1366,1098981675319500964),(1367,32988906012692),(1368,1053948428361834670),(1369,7084401004151520624668),(1370,4169419059958408093734),(1371,8855139778500810186773),(1372,9002839869819446468756),(1373,382835108740366361),(1374,9335097462319832473764),(1375,887272903971323924),(1376,436899746691997728),(1377,4280081520999218651204),(1378,16443621569),(1379,10134151238),(1380,4280099517803394138117),(1381,68009493773195773224362132),(1382,1126004373065261210),(1383,81915763957782),(1384,16980492478),(1385,238708374114467845),(1386,1040437078246555688),(1387,436896998315434013),(1388,562996686222671901),(1389,671100122327326802),(1390,564561111289186329257218555968),(1391,554661821920362761248994148500),(1392,47834460315673),(1394,1053943479821238422),(1395,1085498367650930864),(1396,113260906135695),(1397,3837251556495415623705),(1398,1085495067438293168),(1399,76473192198282221259759776),(1400,554661821920322225003855773841),(1401,4612208482718910226452),(1402,2150128559605231334346751075393563),(1403,1044962122512515238),(1404,963857191877664901),(1405,1076488969305669804),(1406,3837386660635610390535),(1407,247610980104290664207699984388),(1408,70729281750956954652770452),(1410,900799093062967305),(1411,626473226745202354682075955220),(1412,711616575517696023),(1413,1053948428361777309),(1414,454910297112084500),(1415,68916151280401209981665300),(1416,58035228545009892223819799),(1417,9335065932722111774748),(1418,109413756452999),(1419,139101979844796),(1420,569517707998579925212902785177),(1421,6161744005855139651682),(1422,7969822193993922060423),(1423,8633945522391034888349),(1424,8892384591956029997213),(1425,9335065929974206242976),(1426,69520245219349387025907865),(1428,522470889196527684),(1429,7969822190145161576581),(1430,869295895099072672),(1431,7084364959959796064320),(1432,626454486181141341105216438340),(1433,35667370430758769629257801),(1434,1040435979876712623),(1435,9335106467317849456785),(1436,106115221569702),(1437,846777897163235461),(1438,126457259827241),(1439,562997787881611284),(1440,1139548160853319868),(1441,463918595878494230),(1442,5839167510),(1443,1022420481855627428),(1444,1022418282630906004),(1445,137451705606319),(1446,1139544861311647922),(1447,8412422446875625267300),(1448,8892402626148500578480),(1449,1085494519158849702),(1450,73752924623199418436657316),(1451,3837283095438514528273),(1452,8892384591956030169248),(1453,131956697014313),(1454,9335115476717939490980),(1455,1098981675319459988),(1456,8449437547608159715461),(1457,131403989008559),(1458,139100570402991),(1459,101167217893526),(1460,604185468453016533304650145969),(1461,4353927054535982620710),(1462,1080943079768596521),(1463,869295894897623190),(1464,1053943480022565014),(1465,1134975279308193816),(1466,463926292795432998),(1467,12953493654),(1468,1139539361270268085),(1469,130854635815084),(1470,72846304040972138493558920),(1471,1139539361538744494),(1472,562996688168853533),(1473,1135011022027219100),(1474,72846082639502610793832584),(1475,15973466291),(1476,1071984270167023814),(1477,869295894293635222),(1478,16913399873),(1479,131954817966121),(1480,12148007065),(1481,623994321104915166432152141844),(1482,9298185943824139460677),(1483,125355601207437),(1484,562996688168656916),(1485,1867893),(1486,8486403092793753395252),(1487,1085497268139516080),(1488,1085497268071956649),(1489,8560118005452407775367),(1490,1080989266974941236),(1491,131956697792617),(1492,1135039062794535017),(1493,131956831232101),(1494,15302295669),(1495,1026930678283706420),(1496,1135032463845720169),(1497,8892384612846750998664),(1498,1085494515803168934),(1499,810732055700734004),(1500,129208187412649),(1501,132506655146153),(1502,132506655170729),(1503,3837138962656105013265),(1504,454896551270432809),(1505,869295894964854944),(1506,9002857885867424759941),(1507,1085496166010273969),(1508,4624934140076169162931527503552660),(1509,262468981064678267941168398340),(1510,436895895045480456),(1511,2542540875548331019047138395537585344434839625),(1512,1080994217999442085),(1513,98966516703367),(1514,67793163373465294761640995516557328450),(1515,9335137997463043424445),(1516,9335137997463043432629),(1517,5839020054),(1518,88520819679252),(1519,9261364504478491115668),(1520,11419275129165534473241578837830406115883382521860),(1521,302093037177410952383628197925),(1522,1098984424568430756),(1523,1139544860908814523),(1524,25390246441303524251942918),(1525,9335178535360200810684),(1526,1648378493358686247),(1527,16913399905),(1528,869287647956426902),(1529,869298093987987615),(1530,869294245697290397),(1531,137455128264879),(1532,8117432183074782183452),(1533,7121289988699447361695),(1534,7895909072374262341653),(1535,12953493527),(1536,65289410611503914898604180),(1537,328785314934104086),(1538,869283249304879120),(1539,1035925232349929606),(1540,9002857884217016221843),(1541,63777849122883),(1542,6604483882421530148946),(1543,1765472634030112814),(1544,307042983687519092713074475052),(1545,1013430876934627488),(1546,12027736547755672788998),(1547,35062833733974056664997893),(1548,391859898503290888),(1549,1098984424568430740),(1550,16912228436),(1551,855785096216961193),(1552,1139542110049312935),(1553,1135025313731870844),(1554,36876591452321773685194802),(1555,16980492481),(1556,1013427577728630870),(1557,127006546477225),(1558,118210385412126),(1559,1085495069048881321),(1560,1085494518219350185),(1561,4353900032388327940143),(1562,382828510462550021),(1563,4280131071041889673252),(1564,32644834507272614469509145),(1565,2353021987840693798823959604543492),(1566,13423403159),(1567,119861130453143),(1568,869298644079050780),(1569,139101174407316),(1570,106115490054320),(1571,126458200121478),(1572,1085495069048963248),(1573,1085494517749588144),(1574,4280131071041889673284),(1575,32038674249289998237229062),(1576,65289410719601851297374341),(1577,9335178535359395365025),(1578,1139548160853319900),(1579,65289410679062857581273238),(1580,1085496168560468145),(1581,31435871794170939535073288),(1582,6227608346210064836291588935745451496490587640208394081583108),(1583,8892375604549595537584),(1584,1080989266169634856),(1585,7969961822626411495574),(1586,68009493773195773224362134),(1587,9003065051450283573396),(1588,252563344724350999821138575364),(1589,604184865318294815096062640276),(1590,9335178535359664062637),(1591,10134151253),(1592,81919790997589),(1593,106115221569686),(1594,58337681387912967379746973),(1595,73753367372096930460377261),(1596,1080956276592681000),(1597,9003074085041173471396),(1598,6678478045741919027240),(1599,56630687997974),(1600,131957436235950),(1601,292751019887214600),(1602,16108052545),(1603,69520355926838725850808488),(1604,4280059003001081602073),(1605,8892393620598513279152),(1606,454914145604149268),(1607,8560118009301034016903),(1608,579414275993158908073238290580),(1609,8560262138234817019975),(1610,238708374383042582),(1611,436895897662758932),(1612,1135008822265348120),(1613,5476443730372126982402407848345606),(1614,8412679160296561352741),(1615,139103321890973),(1616,1044962122311262409),(1617,869295895099072681),(1618,972895731106496665),(1619,72846562344937564032016560),(1620,1139543212782600423),(1621,1040432680939102358),(1622,7084401001952498221200),(1623,9298059812248247607377),(1624,382841706011574301),(1625,328801260268757000),(1626,1008926177124515936),(1627,1139540462862344349),(1628,76473450290564717798989977),(1629,9335137999664684048585),(1630,8449478083853298245780),(1631,262470492037476332790507159556),(1632,64683767101067584267813015),(1633,1139516820744765464),(1634,7121298999746992775313),(1635,139103590424749),(1636,1139544861244301469),(1637,972895731106570390),(1638,328780366661992465),(1639,70124818773587398310961287),(1640,9335047916671650897944),(1641,9335137996365947863216),(1642,8560329707622726180999),(1643,8560118009301034123397),(1644,8892393620597372362921),(1645,702607724915138581),(1646,184665178586120209),(1647,968373436022988947),(1648,534838459649385103805704233045),(1649,8892402629995650343087),(1650,8744747577974843482260),(1651,9003056070092773687460),(1652,589330189420618157237992784041),(1653,968389931314954393),(1654,2028486098790218399601680219283477),(1655,391830761847857172),(1656,65288783476248604570755222),(1657,1139543212245295261),(1658,391848903789715476),(1659,1049465172316979241),(1660,626473226745220408667836121153),(1661,1031423832416788613),(1662,1067465272343003277),(1663,16913006705),(1664,20771337597365468860754538394114605085),(1665,414377899526103069),(1666,72846340934460285912645768),(1667,129208120033449),(1668,8560329682881567031432),(1671,65289410679057909309161607),(1672,7969898764533436194951),(1673,8670983143866927734855),(1674,139625333820366856),(1675,8781690634857906225303),(1676,1648379043718479911),(1677,8892402627248280846502),(1678,4280113054993776877613),(1679,106115221471382),(1680,968375086901149849),(1681,8486358059002610696360),(1682,7969822190145161552008),(1683,382835107062530056),(1684,90713736257556),(1685,108308070047764),(1686,1925313),(1687,71939609680750471044972631),(1688,55616491367525793297137797),(1689,2150190453584401461496005454520324),(1690,3837161484502867968005),(1691,382843355748802585),(1692,91816603738213),(1693,15089828501747556081668),(1695,15772156001),(1696,8486371573100229017768),(1698,522450546083668004),(1699,16913358913),(1701,4612208491515607687241),(1702,3837377666631099293704),(1703,35062686146509021791985669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968465,get4 s1968465 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968465 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c644c886710c55 0x1d4c22c8d130932 0x17842ee855d0dae 0x19fc33d867d0d02) (w 0x14f42ba872104b6 0x246c6a3887112ca 0x321224ccd2d12fe 0x2e1464244c18982)) (q (w 0x264422f8955011a 0x116426088e91a0e 0x21c44b2853d0aba 0x1264481891b0e42) (w 0x22cc696897f051a 0x329c4aa428d92fe 0x194432984999332 0x25fc12d867b0cfa))) (q (q (w 0x1262260c28d0c6a 0x19ec33e863f0c82 0xa3431a897f04b6 0x13045dc88e884b7) (w 0xa3431a825b1322 0xb1c30f425b9a7e 0xc5404d428d8582 0x96a24cc333049e)) (q (w 0x15ac319425b9a5a 0x10ec36e8a808983 0x15cc62b453b83fe 0x178621d89d28bbb) (w 0x19c602f8119028d 0x11a4020804704a5 0x157402280f68cf7 0x1429e8721168a)))) (q (q (q (w 0x7410082548cfb 0x19fe1ca89bc8403 0x34ec3c284650ac5 0xe061c0858288cb) (w 0x1cac2fc86ef0fae 0x20642f58a5b0d16 0x14f407080ed08ca 0x110419e85528d03)) (q (w 0x94c3408a5c867b 0x3b463f81431a9a 0x1bc43b468181c2 0xa043db86ee8dbb) (w 0x327c5c642818cf2 0x1ab23dbc981112a 0x9145b5834109f6 0x206441187f910f2))) (q (q (w 0xf442b247d79866 0x22044a2858d0d06 0x1cfe3848c0b0e7e 0x1cfc39084650fad) (w 0xcf407080ed01d2 0x2136384853d0bd6 0x2f5227cc5b109f1 0x22da438c7df088e)) (q (w 0x224e51188818b8e 0x1b74449806f1155 0x9ec3568b6b044a 0x15fc37783150636) (w 0x201c41185a30966 0xca439084650f02 0x26a2449c5eb0b1a 0x33d439088930226))))) (q (q (q (q (w 0x110c2aa84d7084a 0x224e384853d0aae 0x2daa459c57f0ddd 0x91e33a84b1048e) (w 0x296a449c2291125 0x44c474c00b0502 0x224c0dd8593028a 0x1c842f582290ed2)) (q (w 0x155426b84250652 0x1c2429e85570886 0x240e2e388ae9127 0x33d448dc5c71135) (w 0x23a24b2c8e112ab 0x1b1c44948e98a7a 0x213c29984a09127 0x30642b1806708b2))) (q (q (w 0x1eda4bfc53d0226 0x1c8438488e90b26 0x1744bf49918652 0x1c844c089911832) (w 0x1f1440285a292ff 0x19ac3b7897e8f8b 0x17cc2f582291126 0x155426b8425086a)) (q (w 0x1c2429e85570886 0x25fe22c855c9127 0x25ec481ccf51205 0x14c42bc48939126) (w 0x25fc4c8c4a30942 0x4fc390855b1333 0x1c2429e8557086a 0x12cc2d1499d8cb6)))) (q (q (q (w 0x201c4df867b8cf6 0x52c69d81bb0fd2 0x1c844ce805d028e 0x15542ab84d7084a) (w 0x1da430a853d0e12 0x14f42ab84430876 0x1dbc3db499d8e12 0x1fa4403867a937f)) (q (w 0x274e2e388b48cf7 0x2674540c76f1302 0x1744cc499d99ea 0x1c842ad84090296) (w 0x155c21a865b027e 0x267454087090a7a 0x2212449ccf51126 0x16340a581bb1446))) (q (q (w 0x266629e87090aaa 0x2c1429b81d50bcd 0x17cc3b48b951332 0x156c2bd85550b1a) (w 0x253467a88a5027e 0x1c2429e85570876 0x1f4c4498cf51502 0x25540eac7210ee2)) (q (w 0x23b20eac1d511c2 0x1dc40ea47d38ed2 0x12dc363868083ab 0x3a43b4873f11d2) (w 0x754076822901c2 0x1c2419485eb067a 0x316a340c53d0e42 0x1da4426473f80da)))))) (q (q (q (q (q (w 0x1cfc0ea86c70d02 0x1a060ea80e9137e 0x9ec16083b30815 0x50c6a68253045a) (w 0x1f243d789a90282 0x384074877b0ef2 0x26a408c876901da 0x89403743b38e42)) (q (w 0x50c08b82531142 0xecc5ed831d021e 0x13e44ca43b38652 0xffc312473f911e) (w 0x220427c8877109b 0x21344bd473f8e7e 0x7dc39f88ab1306 0x2d140a1811704a2))) (q (q (w 0xa0239fc0e901b6 0x8b439f484d8cee 0x38407687790f5e 0x4644d442dd85ba) (w 0x1da41d9872105ba 0x24842458c4a85bb 0xb741c8892d126a 0x1a044df83b305b6)) (q (w 0xb763b881d501d2 0x1fa425c8d4b08d1 0x327c3e943918f0a 0x754074887b11c2) (w 0x11ca0eac77105ba 0x2fec1f6835d05b6 0x247c45b83611882 0x31041b088c685bb)))) (q (q (q (w 0xece2f98a2310fe 0x11ce0a581a305ba 0x14cc185866b0941 0x22dc5ca8c4117f6) (w 0x260c4dc891f10a2 0x11cc02e80670766 0x163c2c98591086a 0x17cc2aa85570b1a)) (q (w 0x2d1408b810f03aa 0x1c842ae861508b2 0x181a1d9c7090a7a 0xe0418d4473878a) (w 0x2ddc43f43818dce 0x181e255806e8917 0x227c5af831d03ee 0x1c6c2398c430cd7))) (q (q (w 0x1a0606d8b45021e 0x22dc44b81cf05b9 0xe0437742dd923e 0xb742c8873f8e4e) (w 0xecc07481430d02 0x353c19e878111d2 0x14f439087090bd6 0x44c08781d50652)) (q (w 0xcf65a281170232 0x16340878a230915 0x1a062e3889e8767 0x1c6c4e087d39226) (w 0xdf61be831a9127 0x224a450c3ed0969 0x45c0ea83b30b32 0x2d1438485550b1a))))) (q (q (q (q (w 0x171c48943b38a7a 0x227c48f859711d3 0x247c45088b69243 0xecc5bb8920926b) (w 0x14f40ea87090aaa 0xece5a28117021e 0x94412a82b90459 0x1c6c2398b5e9243)) (q (w 0x7dc07480db03aa 0x3b43bc87af1242 0xcf41d981430226 0x4da4aacb450232) (w 0x26660c585cb013a 0x244c2d485af026d 0xeec4cc858d0bb6 0xc740e6806f0476))) (q (q (w 0x122c44f89171082 0x13f405a8b7704b6 0xe4404b84f309ea 0x7ec4aa89350e1e) (w 0x1ebc3c7884d1242 0x50c3bc87750016 0x36c07480ed0282 0x46408b833d0766)) (q (w 0x2d142ae810f0226 0xca429e87210e12 0x15459c41cd83aa 0x11cc60d87d2867b) (w 0xd8459c43918e36 0x1e1402f81468767 0x9341a241479a76 0x17f406d80e903ee)))) (q (q (q (w 0x10ac48483610aae 0x14f438481cd084a 0x228444d41cd83aa 0x2d14126c10f022e) (w 0x7360e681d511aa 0xc6a0eac3c5118d 0x2484377820704ee 0x157c3d787ab0afe)) (q (w 0x1e04014806d08b6 0x44c69d8aff0ef2 0x135c2ae84270232 0x195c112862e8857) (w 0x7c012890d04a2 0x245c2f7842b087a 0x245429e855d08b2 0x9430344f39232))) (q (q (w 0x13cc22f8aff003e 0x43c194889f063a 0x2d1408b81190226 0x135c390855d084e) (w 0x14f438485550aae 0x2c426842a89e7 0x157421381190226 0x22dc18e806e8857)) (q (w 0x30d420482548c0f 0x2bfc204c01f004a 0x228626b842708be 0x13cc45084090855) (w 0xca438485550aae 0x44c29e87210aba 0x19aa204cb450232 0x1c745a2810f08e6))))))) (q (q (q (q (q (q (w 0x176c47444f3922a 0x2f842ce855309a2 0x109c384845f08c6 0x19ae29e87210aba) (w 0x81c12982750459 0x247a450c921052a 0x213444f84f30cd6 0x1eac45087090016)) (q (w 0x109c3bc87af0f02 0xca429e87210aba 0xa6c1f1840a89e7 0xa54103827704ea) (w 0x1bc2d888aa87c7 0xc7436e83d11386 0x19ac3b486068cd7 0x1dc41f18251044a))) (q (q (w 0x1e043e787ab09e6 0x3b40a081430ef2 0xca420480db01d2 0x464089810f039a) (w 0x15742138b45022e 0x27121f1c53d0e42 0x1c242aa84098b1a 0x117c57f44f38a7a)) (q (w 0x109c08c81130856 0x122a215c4d70aba 0x2e2a303c40117ea 0x2482335c8b706c2) (w 0x2cfc30346dd8f6a 0x68c11282db0cd6 0x9461a825104aa 0x155c279842b003e)))) (q (q (q (w 0x43c19487090aaa 0x14f43908b45022e 0x13442ed839089e7 0x1004204855315fe) (w 0x1eac450845f0e12 0x109c3bc87af0f02 0x14f4390855d0652 0x10261b083448723)) (q (w 0x301420e460783ee 0xae416d80a9016a 0xf0c303825104aa 0x134426d848b07de) (w 0xb745f0859d0aa6 0x228422f84630722 0x1e4c3d787ab109a 0x50c3bc87810016))) (q (q (w 0x36c07480ed0282 0x109c1f1840109e6 0x43c0898119022e 0x1c843848b450aba) (w 0x2a60e683290a7a 0x2d60e781e11155 0x228216ec72d0ddd 0x1de43c087af0f56)) (q (w 0xf8e33089908723 0x13ce128829504a5 0x2bfa303c0a912c9 0x181a335c01f090a) (w 0x464335814b038a 0x1c845a2855d0226 0x155c26b88d7039a 0x2a429e87090aaa))))) (q (q (q (q (w 0xa440b481a08c0f 0x133463e82cd00a2 0x306c1f68bfb06ba 0x43c08b889b06c2) (w 0x73c12d83c30e3a 0x26a2028c1171136 0x1c8430388d5049a 0x171c470424d8152)) (q (w 0x14446a87711136 0x21ec0e688e3022e 0x26a4054824d01d2 0x34741d840518e42) (w 0x23bc0ff8331062e 0xcc41d08a168153 0x275444e41cd83fe 0xe8452e8ab4849b))) (q (q (w 0x7fc1988317039a 0x1bbc18a80a9049a 0x12dc2bf8c690bd6 0x1f2c39085a30966) (w 0xcc2054c4270f02 0x73661c81ff0e92 0x734126c76911dd 0x464087843b0152)) (q (w 0x15542ab84d7022e 0x51c40c88070e12 0x14f4390855d084e 0x13360b88b450226) (w 0xd6a303cb111689 0x181c26a8aeb044a 0x15fc3778315062e 0x201c08785a3096e)))) (q (q (q (w 0x1e040038171028e 0x4640898aff08be 0x10ac26b855d084e 0x14f45a285570aaa) (w 0x2462303c7090e42 0x181c2c8855f0ed2 0x44c2668aff08b6 0x15742138b450232)) (q (w 0x15542ab84d70e42 0x12e2266c53d0e12 0x91e2138c69048e 0x181e44e85c711f5) (w 0x7fc396c3a30661 0x43c05487d30c0e 0x4642aa84d7022e 0x109c0a38819100e))) (q (q (w 0x2d1408987210aba 0x1c2429e85570876 0x2cfc0e6887c8153 0x14f438485550152) (w 0x171c44540a9899a 0x24642af414790ee 0x116c21385930376 0x52c0a3853d0aba)) (q (w 0x1334054866b15fe 0x2d1408b81190226 0x135c390855d084e 0x14f438485550aae) (w 0x13364e8889e8153 0x133420183310c0d 0x30d41288255044a 0x155c054801f004a)))))) (q (q (q (q (q (w 0x45c087853d0e12 0x3bc30340a9968a 0x45c1ba80a90807 0x2a609f8051168a) (w 0x181a266c01711b1 0x1f3e5a28793822e 0x8942b2806f116d 0x1a2c3de82e114ea)) (q (w 0xa8418a8317072a 0x2aec19886730d06 0x43c3e78c3903fe 0x1e0469d8819022e) (w 0x1c842ae84270226 0x135c2c68b450232 0x14f438485550aae 0x94c16180b691d3))) (q (q (w 0x1bbc18b87bd05be 0x25c0e484b70afe 0x171c45840b78b46 0x157e2af81c992fa) (w 0x24840fc80b70b26 0x117c241845b000e 0x10ac3358aff0296 0x1e04200811711d2)) (q (w 0x1ebc3d28d3b100e 0x44c3ba878f0ef2 0x464390855d084e 0x15542ab84d7168a) (w 0x181a05bc53d0e12 0x116c2af41cd839a 0x2dc2c881cd15fe 0x1c242aa855709ae)))) (q (q (q (w 0x2d1408b81190226 0x14f4390855d084e 0x7362e3889c816f 0x2d1408b8403016d) (w 0x100e25b85a2816f 0xc542afc3ef06bd 0x94411286071576 0x3b40318557004a)) (q (w 0x43c08b80a9016e 0x14429e8709168a 0x241416d86ca8153 0x32dc312841d0d06) (w 0x23bc0e783ed0796 0x10ec47f8c1509f6 0x296c3f48a0b0ee2 0x109c08c8d3b0856))) (q (q (w 0x227448087210aba 0x16342ab8b45022e 0x165c48385950b1e 0x1c242aa859910fa) (w 0xf2c4de40b78a7a 0x23f4477842b8e32 0x2dc61a8443038a 0x165c2cc890710fa)) (q (w 0x1c242aa85570b1a 0x1b3c5f940b78a7a 0x241c48283cb15a2 0x14343b3876d093a) (w 0x2ca42ed84351546 0xfb40e787090b1e 0x241c31289048f1f 0x13d42ed85970eda))))) (q (q (q (q (w 0x34ec52d84b911fe 0x5043b888ef07da 0x46405b80ed1202 0x14f4390855d084e) (w 0x1e965a28117113a 0x1e3c3d284411585 0x17542bc87090be6 0x227422c813f0ab6)) (q (w 0x1dc44778a95022e 0x15745a280b70282 0x2bfa3c7c53d0e42 0x282c2a985db09a2) (w 0x1e3c450845f08c6 0x1de43c087af0f56 0x3b40a081431a76 0x44c3848901016e))) (q (q (w 0x15742138b450232 0xec205bc53d0e42 0x1f2c18b8d1d0ee2 0x1e042fa8abb0662) (w 0x44c2218c3903fe 0x15742138b450232 0x165c2ab8a7f0e42 0x14f438480ef0aaa)) (q (w 0x2bfc22d84b88283 0x109c08c81131a76 0x19ac2ec814a8287 0x15542ab85950282) (w 0x46421380b701de 0x1c245a2855d0226 0x241a05bc53d0e42 0x2dc05441418ece)))) (q (q (q (w 0x80c19840a980a2 0x45c48d40b78742 0x2a447080a9168a 0x18943b688ea8beb) (w 0x23943b888d507da 0x155c26b844314b6 0x165c47687210b1e 0x46429e87090aaa)) (q (w 0x17d45a281171136 0x235c47388d301de 0xcc23c7c0a900a2 0x50c38c80250cfe) (w 0x1574476878f11c6 0x17d42c78597168a 0x15542ab858d09ae 0x2a446988e701de))) (q (q (w 0x14f4390870900a2 0x2e5c604882680a3 0x9c0ab818b00f6 0x76c080871b08e6) (w 0x243443f891f13ca 0x327c43a40279226 0x2a642d886910a6 0x22144ac810109f1)) (q (w 0x68c43c89f303ee 0x9dc1bc840b0d16 0x205c1be831b0fae 0x1bbc06587810f0a) (w 0x202c0a341438bd6 0x31a408d88810e36 0x143b787b70286 0x157402284d70b1a)))))))) (q (q (q (q (q (q (q (w 0x260a0a1c0a90e42 0x16340a1888b1446 0x17cc2c6810f004e 0x4426640278152) (w 0x179c59188f10287 0x21f42ba81db1826 0x9c47d8aa3120e 0x15fc2c985910152)) (q (w 0x14f438484b30afa 0x17cc2c68b4500a2 0x9e12d843b0886 0x51e08d85c710a9) (w 0x118c43686bf0bad 0x298c0a387850972 0x1438d89c7137a 0x14f4390855d008a))) (q (q (w 0x1da443a415784b6 0x216c42e886902ae 0x135c2c68b4500a2 0x15542ab80270886) (w 0x22921bcc53d0e12 0x914205437d8b8e 0x27cc5b588790346 0x1dbc54086ad0d16)) (q (w 0x2e4445544cd86fa 0x9ec1cc837f099a 0x1f4c3778c5d04ee 0x46c23485a30bd6) (w 0x1ffc408881b0196 0x1ee43e187850fc6 0x1439084b90fde 0x1142aa84d70b1a)))) (q (q (q (w 0x14f42ab843b0886 0x271c5b844cd8e12 0x13e612d891f06ca 0x17d612d836516e1) (w 0x19fe32d85310939 0x271c2fa478f8aea 0x1ede1b28cf08f4b 0x1f2e2c6810f0f49)) (q (w 0x5840bb84d50815 0x1ffc2d181a90332 0x26943c0877507b6 0x1e945b983650236) (w 0x43c028800509f2 0x157402284d70b1a 0x110c5a2853d0e42 0xde426684fd004e))) (q (q (w 0x1c242aa8557004e 0x1c842ae8051168a 0x3ec45f44cd8a7a 0xd6c5558ab9047e) (w 0x25ec1b2831d0bea 0x1e963b789048beb 0x116423188ff0cfe 0x1e1408d86068fa7)) (q (w 0x23bc2ba87d30972 0x1426688fb1546 0x11426b843500a2 0x17cc5a287210aba) (w 0x15542ab80270886 0x13361bc853d0e12 0x1e14065873d0ddd 0x1142f584630972))))) (q (q (q (q (w 0x21fc0ed87b68fc7 0x10ec087876913ca 0x202e39d8cfe8f6f 0x7323dbc7b71689) (w 0x1f4c25c87850236 0x1edc55188ef0aea 0x135c21a8051000a 0x14f4390855d008a)) (q (w 0x9c22185f3168a 0x18ac37985f4839b 0x202c4c0865b0d62 0x23ec4a687e312f6) (w 0xde42668b3f039a 0x43c0288005004e 0x157422c855509ae 0x10ec2218b450e42))) (q (q (w 0x9e384853d0aae 0x73642d8cc310e9 0x57407d807b1051 0x2e542ba8c5102b2) (w 0x7561b781e703aa 0x43c0ea89c51305 0x50a0eac5f3168a 0x2c8c60989470b7a)) (q (w 0x2a8c4838a2d0aea 0x1440e681d511f6 0x50e12d84010be6 0x2f220eacb7710b5) (w 0xdbc1bcc1010786 0x10040f3848b099b 0x222c51a83788beb 0xde6200836f0bea)))) (q (q (q (w 0x7541bc88cd10f9 0x1440138143167e 0x15542c68b45021e 0x1c2429e85570be6) (w 0x2c140402784b6 0x19e433b86ef0196 0x1440028443004e 0x157402287090aae)) (q (w 0x9e5a2853d0e42 0x22820a1c6170ddd 0x1ee43f787a90f62 0x1a3c33086da8503) (w 0x94176825486f3 0x19ac62a815710e6 0x2a40a3872f0b26 0x135c2c6800510ea))) (q (q (w 0x14f4390855d008a 0x21ac434885b168a 0x17d63da88a082af 0x15542ab876902ad) (w 0x21720abc53d0e12 0x43c42d815716ee 0xd945134157968a 0x17d23dbc87f0202)) (q (w 0x17d60f780290f52 0x46c5b987cb0c0d 0x135c002804515fe 0x1bbc2bf82808f97) (w 0x117c1c880cb0bea 0x14f43e5845b090a 0x32e02284d7000a 0xa0608784f911dd)))))) (q (q (q (q (q (w 0x24122fac36506b5 0x1f2e48388fd135e 0x15fc37783150be9 0x2bd41ee81988fa7) (w 0x168c08f80a70352 0x27dc3ff879d0f2e 0x143dc87ef0972 0x186436e8028814f)) (q (w 0x5840cc402984a2 0x168c08f81a907ba 0x1ecc40082830dbe 0x13f423189210f5e) (w 0x14f401487d3014e 0x89415c8045021e 0x95417282eb04a2 0x1bbc3f38006814f))) (q (q (w 0x47e259857f08d2 0x25ec4c086571019 0x1f2a141c979129a 0x95414082ed014e) (w 0x32c000801f004a 0x135c2c68b450e12 0x29e29e87210aba 0x1c74080836518cd)) (q (w 0x96c47789150916 0x32fa065c10f0ed2 0x32a140c43d08b6 0x15542ab80a7167e) (w 0x55c5a2853d0e12 0x347a053c051004e 0x224c30340cb86d2 0x1ea43ba811b16e6)))) (q (q (q (w 0x94c1288025052a 0x181a172c045000a 0x19ac08d8b73138a 0x14065822505ca) (w 0x11426b858d021e 0xf1421042e58802 0x1c84172855c88d3 0x3242172cb450a7a)) (q (w 0x28d408086690786 0x96c200836f0916 0x21f41b488d08cd3 0x19a612d866911f6) (w 0x19a236ec65715ed 0x2cfc5a2858d021e 0x1440ab80a705ca 0x14f438485550aae))) (q (q (w 0x1da44cd40a7804e 0x55e3b78997135e 0x14f438485550b1a 0x106c3998a1885cb) (w 0xf145018469068e 0x1d744488b991336 0xb9448c81e706de 0x261c377871d062a)) (q (w 0x19dc437897d1202 0x14401380a70cf2 0x1c8438485550b1a 0x247a013c25b0a7a) (w 0x89c4fb40a78f6e 0xdec37742e588c6 0x16343b88bf88dbf 0x23ba3bac5990b2e))))) (q (q (q (q (w 0x1dd63ba87978ee2 0x262c4ab86dd1325 0x225c0ec84cc8dbb 0x1336620836f118e) (w 0x1bdc3cec36918e5 0x1cbc1e587570f53 0x734266890710fa 0x163408780510be6)) (q (w 0x1dd42cc8597168a 0x122c18e875c8f67 0x43c266871d0802 0x16642cb8b450b1a) (w 0x23f4215887c899b 0x1ecc0e684cd120e 0x165c2c680510eea 0x1c242aa80270b32))) (q (q (w 0x2ffc5a240278a7a 0x29e053885c899b 0xd623aec23f0c5d 0x32fa3bac25b07d2) (w 0x167e07885930b3e 0x1ece00e802104a9 0x12aa3dbc36510e9 0x19f42fa801d0042)) (q (w 0x163427c85a1063a 0x12ae42e8b45021e 0x1b5a2fac31d0be9 0xd7c3b08a2b19ca) (w 0x21cc18e853703be 0x96c4348853106a 0xbac17682250bea 0x843d9825105b6)))) (q (q (q (w 0x163406d867d003a 0x1c20efcb45021e 0x8b426a82530172 0x118c0cc83df07ba) (w 0x167c27a84fd08b6 0x2c3c587af109a 0x5d43cd87790f02 0x77c078817902fa)) (q (w 0x11406280050e12 0x2d1429e87210aba 0x22dc2e3898280e3 0x19e433b86ee82fb) (w 0x14403884aa83bf 0x27946704071804e 0x1c242a9805d090a 0x1f4e29e87210aba))) (q (q (w 0xcc216fc2df0f75 0xe423f1c1f9052e 0x1eca1c8c0230876 0x167c33e887d1182) (w 0x116c22f83910aa6 0x5542ba805d11ea 0x14384836902b2 0x1c842ae8045021e)) (q (w 0x36c480885b0a7a 0x1ece5168b45018a 0x9c47d840110b6 0x198424e47e780a2) (w 0x1a2a24ec5750a62 0x233c19888018542 0xda40aa480b83fe 0x262a40dc1e7102f))))))) (q (q (q (q (q (q (w 0x24823c6c25b0f1a 0x2156242883588be 0x2562449c5930761 0x5542ba805d106a) (w 0x21d40f3836902b2 0x29c47748359306 0xb943d889209143 0x2992172c2510f76)) (q (w 0x26b2452c9a31342 0x22344c2898b1952 0x29b44de48c184b6 0x2d7434788d1912a) (w 0x96c21a88c10e32 0x94c16286ca91af 0x1ac45c448e985c2 0x26344ca88f18caa))) (q (q (w 0x1dcc46b8935971a 0xc5c3de82b711d2 0x164c2c886ef0d1a 0xa0424180070afe) (w 0x7e43358aff08be 0x1c8438481f703fe 0x116426b858d0a7a 0x1e1441988190f02)) (q (w 0x5ec0bb819892ab 0x1ef41d882c30582 0x34743b786c914ee 0x1d1c57f88cf1016) (w 0xcc442a86eb062e 0x1f243d78955066e 0x1dec3bc87811032 0x43c002879b0f0a)))) (q (q (q (w 0x1c242aa855709ae 0x14f4390855d008a 0x171c4564177968a 0x1c644de417b92f2) (w 0x1d1c0be817b115b 0xcdc19a81ff072a 0x5f62c683190236 0x1dfc17287c71125)) (q (w 0x1d1c3f182b9080a 0xcc41288255062e 0x5dc0fe801f066e 0x5f402284d7000a) (w 0x15542ab87210aba 0x5de3848b450a7a 0x261c3ce81571231 0x21bc0ef88cf062a))) (q (q (w 0x43c39081770ce6 0x1c242aa858d168a 0x116c22341578a7a 0x1ffc40287b90fb6) (w 0x1a0bbc4d70b46 0x5f622d845f0fd6 0x29943ea846303dd 0x1d04377817d088e)) (q (w 0xb720bbc4d702ee 0x7be22d817d0fd6 0x55e0288157004d 0xf7c0c481b30815) (w 0x1dec26a87bb04a6 0xe1216ec0050f02 0x1c30c82dd07ba 0x15fc2c086ef19da))))) (q (q (q (q (w 0x1407287810a7a 0xcb40fc81ff01ea 0x2bec4c9477f865e 0x1c6462a8a0913da) (w 0x24d412d876f1182 0x1bbc39287f506ee 0x1c84384845f19da 0x1da422c80f30a7a)) (q (w 0x1452e82dc8f8f 0x253c4f9898a85bb 0x179a3edc97910d6 0x21cc4c085330aea) (w 0x1f6a3f5c84f12ae 0x27cc4ac47ff98aa 0x1fac3ff898310ea 0x91420581a30366))) (q (q (w 0x1ffe377861f0e4a 0x21ac44681db0fb5 0x7943f547db92f2 0xbac5b688731302) (w 0x1f6e4d787da8fd7 0x2564402c1db13e5 0x1f6c4c18875112e 0xe140c7840b0fd6)) (q (w 0xf7435687ff0dca 0x1f1c63482dd04f6 0x1dfc2d184a9099e 0x7fc0fc832d065e) (w 0x3cc29e87210e12 0x39407a879b021e 0x1140018823100e 0x1dbc3b4858d000a)))) (q (q (q (w 0x1c644d788d08eff 0x1f1e12d876f1182 0x26345c68b531329 0x8b415b87c71127) (w 0xc5c26a824f044a 0x15fc3fa47c78ed2 0x1f1c19986ef072e 0x1c84384845f19da)) (q (w 0xc22c80f30a7a 0x3d43bc87af0f02 0x1f1e3b4858d01ca 0x6cc20583db0931) (w 0xcac26a82550312 0x23060028781062e 0x297463484a90cf5 0x10141d08397049e))) (q (q (w 0x1c243e388c10666 0xc07280f501e6 0x24ba33dc769000a 0x19ec09085ff1002) (w 0x1e6c08787090efe 0xc40c80e501ea 0x1da42a88005008a 0x12bc20141218ede)) (q (w 0x201c07987690242 0x48600280450006 0x1244357824b0d95 0x1fd426e84d304f6) (w 0x1cf42bf87730b46 0x116c22f8ced0dde 0x208c40380f30a7a 0x92e19685511066)))))) (q (q (q (q (q (w 0x21c43778463000d 0x100e29e859d0e7a 0x134e4358b4f1119 0xf6c33dcc8115a1) (w 0x1b2c0c480b10596 0x1415b82e104a6 0xda41ae40b18d8e 0x1b0c16b81371086)) (q (w 0x1d4c142869b0bae 0x96c38c872f0cf6 0xf6c1c287ba8597 0x143bd82cb0162) (w 0x15d40ac40b18d8e 0x33fc4ac81e706d2 0x2c2357c98310ea 0x1bbc30a86170c32))) (q (q (w 0x15f42bf8581023e 0x1c6439787530d06 0x186c36540b18b1a 0x175a122c245023f) (w 0x96c515457d84b6 0x222c1e589128b03 0x18542c082cb0b7a 0x2c42d184a918d2)) (q (w 0x1cbc3ab87530562 0x1b1c26986af0e32 0xcbc12584030ee6 0x1c8438481f9065a) (w 0x1e0407980db0a7a 0x20cc40380f501ca 0x2c62c680050006 0x92e17482e10f75)))) (q (q (q (w 0x9d436584dd0d19 0x92c127822d17da 0x16443f742e18ee6 0x1b7c19942e98b3a) (w 0xba4170831709bb 0x117c6768921090e 0x20643bd853d08b6 0x1ebc00188331046)) (q (w 0xb8607280f50ef2 0xac4243c58106bd 0x93c3ab8753044a 0x1abc12587190e5e) (w 0x2df22d1c77309a6 0x217448b890d13ca 0x8941f782830dba 0xb7a141c24f0932))) (q (q (w 0x62414182df85ce 0x21c4231892100ba 0xcac2d1859d0eca 0x3cc29e8315062e) (w 0xc419877b08b2 0x39407a87790f5e 0x1405882e10b1a 0xa0e06d87090e42)) (q (w 0x1dcc26988ad0d5d 0xa0c1998403072a 0x1c8438480b105c2 0x3943c080f301b6) (w 0x14001883301ea 0x233448c40b18b1a 0xa0e12d886f1122 0x15943b9883519fd))))) (q (q (q (q (w 0x24bc3418749072a 0xa0c05881ff0bfe 0x1c242c685510242 0x20cc08780f301b6) (w 0x1143bc87af0006 0x2c600280e501ea 0x2232090c7691125 0x223a170c9790b62)) (q (w 0x2d0430885ef14da 0x100e12d87190d1e 0x100c44a8a6d19f1 0x10d446b82e10e32) (w 0x894090825b0ede 0x13543dd8253056e 0x1fbc37787250e56 0x117c2428ced086e))) (q (q (w 0x14f4390870908b6 0x7e40fb845901e6 0x63c2054121865a 0x1f6c37287eb070a) (w 0x22120c7c3dd0ffe 0x18321c2c94d0b62 0x22522d1c68f0cc2 0xe142d189810b62)) (q (w 0x63e0fb818f05c2 0x26345c6849d12b1 0x1ab40c7898310ea 0x12a463482dd04f6) (w 0xcb4197812115fe 0x43c079872103f2 0x1e043bd879b08b2 0xc41180f501ca)))) (q (q (q (w 0x154c21a8005008a 0x1da4384853d0162 0xa8c16e41218ede 0x1e0418b832b09aa) (w 0xe5c187418f800a 0x63c19984050742 0x12a426c84db18d2 0x1e6c090885515fe)) (q (w 0x3d402287790f5e 0x2c42a9800501ca 0x26ba090c7090a7a 0x261c4cd89970b62) (w 0x3cc090897d1122 0x160a090c76f0ed2 0x118c20582470326 0x9d40c4822d0366))) (q (q (w 0x13543458255049e 0x1bac18b832b0bf6 0x20643c0879b0dce 0x1402287790f5e) (w 0x2e20c7c1ff0962 0x1eec0c48c150586 0x9541278a17012e 0x101420383a1072e)) (q (w 0x1104258818f0666 0x1dbc09081ff0876 0x20643f480f30ed2 0x1143bd87910006) (w 0x154c00280f501ca 0x2d14390855d0162 0x1eea090c7090a7a 0x1cac3b9868d11d2))))))))) (q (q (q (q (q (q (q (q (w 0x10dc3f786ef0e4e 0x116c242848319da 0x63e19681f90a7a 0x25e4435881b1229) (w 0x218c40b890c848f 0xf8c40b87d285bb 0x1c842ae84590ab6 0x1c2429e8553086a)) (q (w 0x205c48e42e180ba 0x91c16e82e110e6 0x5bc12981a300ba 0x297430f82c7057e) (w 0x1d2c39486e50f76 0x1dec3cd810f0ee6 0x31a426c84ad0506 0x1c242a98aff0952))) (q (q (w 0x15740028b45008a 0x15f20b7c53d0e42 0x244a123c72f1412 0x331c2be42bf9626) (w 0x91e38c8247057e 0xd7443483691225 0x19ec16582d70b7a 0xda466842cb8b02)) (q (w 0x1d442c084190b0a 0x184434e82cb057e 0x1b2c30f82db0bd2 0x91438c82470d52) (w 0x1b1c3b284d30d5e 0x1364634861502de 0x2bfc25484cf09a2 0x7dc0fc832f031e)))) (q (q (q (w 0x3943bd810f01b6 0xc419881901ea 0x154c21a8005008a 0x2d14390855d0162) (w 0x48414187090a7a 0x233448a418f81e6 0x91612d886b111a 0xa0c0b7839d14b9)) (q (w 0x154c57f84a918d2 0x145a280450e12 0x1dcc29e87210aba 0xb2c1d582a28597) (w 0x2bfc26d84d9049e 0x1143bc87af10aa 0x145a287210aba 0x1dcc384853d0aa6))) (q (q (w 0x94416f81888547 0x1dec0b782cb073a 0x1de43d788550506 0x1143848553000a) (w 0x14f4390855d168a 0x326a0b7c2a30ee6 0xb9c0b283e10396 0xa8c0b7827704ea)) (q (w 0x1e8c3ca87d10f36 0x12b4254877b0f4e 0x1de43d7885515fe 0x2d14390855d008a) (w 0x14384853d0aa6 0xc5c01484dc82df 0x1b2c177824b0312 0x1d9435782470d52))))) (q (q (q (q (w 0x1364122816f0d8e 0x215457f84cf09a2 0x1dec08780db031e 0x1de43d780031066) (w 0x1407280f5008a 0x1c842ae80b10aa6 0xa0c384853d168a 0xdd2014c0f30242)) (q (w 0xd7c1ad83ef0fa6 0x217451a887e82df 0x126418a83ef02de 0xca402887090666) (w 0x89412a8b45021e 0x1f4c42e418f849e 0xda418188728397 0x72c1f7841b083a))) (q (q (w 0x68c0b783230522 0x1eec15b82c30172 0x96c1128791012e 0xe7443c8c150756) (w 0x6240c783950e8a 0x1dec1948255049e 0xa0c3f480f501ca 0x10ec22081ff01e6)) (q (w 0x1c2405885530052 0x20cc0908773021e 0x1c842ae80450006 0x1440028b450a7a) (w 0x624128409782ae 0x1dec3dd82df0572 0xe746a2416f800a 0x1dcc04b829902de)))) (q (q (q (w 0xc41980e501ea 0x4841418005008a 0xa421d81ff01e6 0x1c842ae80b10aa6) (w 0x14f40288157168a 0x309411640978e12 0x8b20e5c27b06f6 0xec413a82a10c6e)) (q (w 0x93c0c7832b0396 0x1ebc3bd87c901e6 0x1c842ae80450ef2 0x7fc00280e501ea) (w 0x55c5a287090a7a 0x624490418f80a2 0x1b2417786370397 0x10ec04b8765031e))) (q (q (w 0x154c090802903fe 0x1143bc87af0162 0x3d40728b450aba 0x1429e87210e12) (w 0x1f2a014c15700a2 0x60204bc58d00e2 0xa74058c40b0326 0x6a41038295074e)) (q (w 0xe9c1cc8a5c8243 0x62405c81950816 0x6a40028255049e 0x13540b08180831f) (w 0x136c634818f080a 0x215457f84a909a2 0x1ebc3d5884d0242 0x1de43c0800b0352)))))) (q (q (q (q (q (w 0x154c01180f70f36 0x1440028709012e 0x1dbc3b484010052 0x15740228157018a) (w 0x25e5a2853d0e42 0x66447f83db0c49 0x241c48284fd08c6 0x1403881750b3e)) (q (w 0x157402280c500a2 0x4865a2853d0e42 0x63e1ee83df0f75 0x294161818904a5) (w 0xe640b987bb0332 0x1dec0c781a90816 0x58404a40a5800a 0x29420284d505d6))) (q (q (w 0x4842a98a930882 0x2c0d48791109a 0x3dc3cd877b0f02 0x14384802103f6) (w 0x1da4200802900a2 0x1140ab80c50ede 0x2d1429e87210aba 0x2f441f4095812e)) (q (w 0x93c02e82db05d6 0x18cc1128ae904a2 0x17ac2e288ff0d62 0x24142fe85c70bd2) (w 0x1c42a888fb10b6 0xa40ab80510e12 0x157422c876f0802 0x25404b853d0e42)))) (q (q (q (w 0xe9c04980b080e3 0x1412a80a50312 0x72a052c1a9018a 0x1ebc05282eb0fae) (w 0x3dc3cd87850ef2 0x154c54980230882 0x25c04a84b100e2 0x2d14062855d008a)) (q (w 0x1c8438487690ede 0x55c02880050a7a 0x13f40cc40718052 0x2560bc81750b3e) (w 0x247448a849d1219 0x216a04bc91310ba 0x16045bb835d06d2 0x1ab430f8225012e))) (q (q (w 0x340457f84a918d2 0x1dcc3a586e50e4e 0x20cc41184590e42 0x154c21a80050f0a) (w 0xe4204bc7090a7a 0x1b2a052c45f090a 0x134463487f50286 0x29457f84a9095a)) (q (w 0x2542a980970eca 0xa6c14f831b07c2 0xa54149827704ea 0x1f443d5884d040e) (w 0x1e143bd87810016 0x1c2401080f70f36 0x114062810f000a 0x2d1429e87210aba))))) (q (q (q (q (w 0x228406580a8812b 0x2c625588ee8153 0x2d14087866903a9 0x23ea05ec0b10b1a) (w 0x20d4090cc430f66 0x16843bc81cd0f5e 0x1405880bd01e2 0x114062810f01b6)) (q (w 0x2d1429e87210aba 0x47c12740bd812a 0x23bc2fa885c823f 0x50c09081cc8287) (w 0xbbc0c484f3044a 0x2543b986af023e 0x1e1441980db021e 0x136426887810f56))) (q (q (w 0x8c57f84a918d2 0x1c2405e8553014a 0x1c842ae8005008a 0x47e5a280c50a7a) (w 0x6041d7839f0f75 0x89c0d380b90322 0x1dec12a824f0312 0xe7c3a540b9800a)) (q (w 0xebc04b41438e52 0x143bd87bb0526 0x25e38481430eca 0x50c04b827502dd) (w 0x136c634811f0172 0x213425484d109b2 0x3dc3cd800b15fe 0x2f42a98023014a)))) (q (q (q (w 0x43c0028709012a 0x1c842ae8045018a 0x1aba04acb450a7a 0x1dcc0e6845b0242) (w 0x1e142d0859f1066 0x43c06d800501ee 0x1c842ae8045018a 0x16c0588b450a7a)) (q (w 0x25e04a87090aa2 0x9443a182250151 0x3c400e8021182e 0x2d140878709012e) (w 0x310c3f34097812a 0xd22054c15701b6 0x1c6c1b2831d16f2 0xa405488ef10ba))) (q (q (w 0x1440ab80db00e2 0x1abc3b940a984b6 0x245c4f2867e8163 0x244c42e891d121a) (w 0x2a8c3c788fe8173 0x2ddc21a88fb120a 0x2e621a80b903aa 0x118c2f5873f0971)) (q (w 0x2a405887650172 0x1e040058833109a 0x2a4c01184410f0a 0x2542f980970aa6) (w 0x3142ae8459008a 0x1c843848b45021e 0x36c02880050a7a 0xa6038802902ae))))))) (q (q (q (q (q (q (w 0x1c616082c30331 0x93c15e82bb0331 0x69c0cc407180e2 0x2dac0c482c70592) (w 0x58c6348a5d04a6 0x143bd87bb0966 0x12e43da822c812b 0x2bfa04bc45b08be)) (q (w 0x2a62aa855709ae 0x2c62bf837b0fe9 0x96c43a8b7f1159 0xc6413d81ee8173) (w 0x10dc29e8281012e 0x246418a879c812f 0x25c05ec86f03be 0x11408780050a7a))) (q (q (w 0x24544d7891c812f 0x100c48e40f1923e 0x21ca07bc91f122a 0x232c43a886b0806) (w 0x1eec07bc2b701ee 0x1dec37787250e56 0x33b4196876d0346 0x15542ed80db018a)) (q (w 0x7e404b84b70b1e 0x120c129825503ee 0x1c2421a843d090a 0x11453f810f000a) (w 0x26845a287210aba 0x175424085770a7a 0x266a04bc7710ab6 0x224448c89870856)))) (q (q (q (w 0x16340018a0b023f 0x1dc404b85530aae 0x11453f80050e12 0x1c842ae845b168a) (w 0x1b7c19a40978a7a 0x5f4140831903de 0x282c00185570a7a 0x116c29e858f0b2a)) (q (w 0xbc439280f68243 0x7e419681b50dde 0x43c490879b03ee 0x1de43df87af01b6) (w 0x1db40d18005018a 0x10d424284830bb6 0x15542a980f519da 0x25c3b880bd0242))) (q (q (w 0x29fc08780050e12 0x2d14390855d008a 0x12042bb853d1342 0x25e3b3855b0baa) (w 0x2f657f866b1a69 0x77c37788a5000d 0x7e43e683b106f6 0xcd419b87df0fba)) (q (w 0x60008319088e 0xae4172855f1231 0x94418a8317044a 0x2f40fe87e3066e) (w 0x1dc40008aff0cd6 0x43c00287090aa2 0x1c842ae804514fe 0x163c04b8b450a7a))))) (q (q (q (q (w 0x1c411640018b2a 0xc5c1968165049e 0xe0c1bf819880e3 0x1c603886ef0fea) (w 0x8b4196827b0fe5 0x6d40c4825304aa 0x1e8c005879b00e2 0x3143bc87af0ef6)) (q (w 0x268c27e8007000a 0x157402280c50f02 0x72a038c0050e42 0x1dec18b832d05be) (w 0x2f600287790f5e 0xe0c1bf85d90331 0x1e6c05e86ef0fea 0x140628781000e))) (q (q (w 0x282c4d184fd00e2 0x3d40018771023e 0x16342c780010aae 0x11453f80050e12) (w 0x2d1429e87210aba 0x1e344354001812e 0x168c48e4071922a 0xf2c44240bd921a)) (q (w 0x23ca07bc5a31682 0x2f407b887306d2 0x2bc2038c25b00e2 0x1fec43a885106d2) (w 0x2f608785d50ab6 0xcb4377872500e2 0x94c12a861903ee 0x1c243cd81b50312)))) (q (q (q (w 0x14f453f80050e42 0x3d406280db008a 0x10d40d1876d0ee2 0x13442ed84a918d2) (w 0x157402280f515fe 0x155406280970e42 0x14f42a98005168a 0x14401480010e12)) (q (w 0xccc18a848681ef 0xae41788293052e 0x1c40fb8251044a 0x6d40c480bd0e5e) (w 0x29fc08787090f36 0x143bd87c10a7a 0x3dc0d1876d0ee2 0x10d457f84d10bb6))) (q (q (w 0x154c06d80c501ea 0x1438480010aaa 0x14f4390855d008a 0x1440148097168a) (w 0xa2000c0290ece 0x76444b40718ee2 0x7341b784211662 0x1c243e580a71882)) (q (w 0x8412a82db0a7a 0x1443b6867d003a 0x1c400080270aa2 0xa42cc85970b1a) (w 0x6ac26885da80e3 0x14052879b15fe 0x19f40228023018a 0x2d142a9855d0046)))))) (q (q (q (q (q (w 0x14429e87210e12 0x1c400080270052 0x8e245887c8003 0x1f24405876f0761) (w 0xc5c3c2877b1032 0x165c22182a10632 0x233c19b83310b2a 0x29fc00285550aae)) (q (w 0x1a2a038c70903fe 0x217c49782a10eda 0xc40c85950aa2 0x2d140228071000a) (w 0x25e29e87210aba 0x29612a87d71241 0xa4c15085810931 0x30540598879142e))) (q (q (w 0x2940c481b50bb6 0x1fa40ff810f0f36 0x1143bc87af1032 0x3940028003000a) (w 0x2d14022807101ea 0x110454987210aba 0x14401480970aa6 0x1db400087090a7a)) (q (w 0xe01487670052 0x1fe440887ad0459 0x17ac3b682b9008a 0x8046a78c1704a2) (w 0x166433e801d0042 0xa402887090b2a 0x2d1400180270002 0x7629e87210aba)))) (q (q (q (w 0x2540498d1d0301 0xe040b186ef0e56 0x12e428e85eb0fae 0x6ac2ed84f5182a) (w 0x2c3c0879b109a 0x1143c287fd0fd2 0xdbc1a2400b800a 0xa4549800a8043)) (q (w 0x154c221867d0882 0x15740008709003a 0x314028853d0e42 0x1db40018027168a) (w 0x601487670052 0xce41ca8d2916b9 0x118414040038d1e 0x16c4402400b886e))) (q (q (w 0x260188008803b 0x247c43a88cd112d 0xea4198402784b6 0x1ac468d402983f2) (w 0x4a445f40318bde 0x24e094882880e3 0x2d8455c8b710246 0x26343db871d063a)) (q (w 0x25612d890710ea 0x182204bc5070da1 0x38c2cf40a58df2 0x21745c8889e814f) (w 0x1dbc01889968167 0x260205ec98f130e 0xc448240c598aa 0x106a071c8fd11fe))))) (q (q (q (q (w 0x96c1b781e71602 0x47e34e821c81ef 0xa42090c25b07d1 0x96c4d6414384b6) (w 0x58612d8a4282af 0x220a0b1c25b1215 0x96c54e416584b6 0x5ce12d8a6c82df)) (q (w 0x297a0bac25b0775 0x96c558417984b6 0x60612d8b0a82fb 0x2a2a0c4c25b15dd) (w 0x96c58f419184b6 0x65612d88b88327 0x2dfa0ccc25b1431 0x96c53141b584b6))) (q (q (w 0x75612d8b788397 0x2b920efc25b16e1 0x96c5d941ef84b6 0x4612d801083f7) (w 0xbda100c25b1421 0x96c00a420784b6 0x5e12d8016802b 0x1fda113c25b128d)) (q (w 0x96c495424784b6 0x94e12d86cc84a3 0x2d6213bc25b178d 0x96c5ec427b84b6) (w 0xa0e12d8c588503 0x2c82148c25b11e5 0x96c1db429584b6 0xa6612d8b36852f)))) (q (q (q (w 0x233214dc25b16d1 0x96c49d429d84b6 0xa8612d8494853f 0x2932151c25b0949) (w 0x96c67442b984b6 0x8c612d82308577 0x29e215ec25b17ad 0x90c000425b84b6)) (q (w 0x1cec4e28bf88003 0xb0e3b3899a8583 0x1022038c12300e1 0x2cb469142c782fa) (w 0x222a164c31d07de 0x2d0a165c1d903ce 0x57c0aa89e5021e 0xb862cb868485bb))) (q (q (w 0x155a172c01111b1 0x5c41440a7814e 0x5c00a882e85cf 0x14442c42ef8022) (w 0x73c44a40518002 0x1ae40be42f1923a 0xc3e1da82a085ef 0x8d418dc65d1019)) (q (w 0x23bc644885c8657 0xbcc0c0432f8e12 0xdd61f7841f0836 0xdfe0f0837b86ce) (w 0xfd4502830f0b71 0xbdc20c430f916a 0x199c525812102de 0x48217bc307011a)))))))) (q (q (q (q (w 0xe0620f84210782 0xbec0be81210835 0x34121c0c38105e6 0x21da1c1c08d0cce) (w 0x2d605a888b03ae 0xb921c2c22f02f9 0x482172c017002a 0xe4620d842105f6)) (q (w 0x198c10686930c15 0xe7607982ca8733 0x198c10686930c19 0x58c18f82a0873f) (w 0x1c6c1e283450692 0xe861dc82a082c7 0xe9e0e88a050722 0x27ea1d5c373113a))) (q (q (w 0xf1418782818502 0x4400b8812861f 0x484150841e875f 0xec61c883c90772) (w 0xec2140c3c50501 0x1ccc15743b783ce 0x1fc4150820113f2 0xf1423489f105e6)) (q (w 0x75404842018e36 0x67466042af8e36 0x50c191839306ae 0xd8c028419d84b6) (w 0x199463543bb86ca 0xf7e32c8ce687bb 0xb9e008801505cd 0x23ea1f0c5751801)))) (q (q (q (w 0x269a1f1c86901de 0x4bc117882902ea 0xffc4ea8357026a 0xcac4ca43e9863a) (w 0x2e12201c45908be 0x1832202c575011a 0x210a203c6630d1e 0x11842b144098d36)) (q (w 0xe0e2ba83828857 0x10de43980ef1209 0x2a5442980f310b5 0x111e3b788ea8883) (w 0x2b2a234c6671915 0x23ac4ab848386d6 0x22dc1f488968917 0xdb40f0838087d3))) (q (q (w 0x12660428812892b 0xf7a24ec7691225 0x77a252c71d0422 0x1c6104820f00e2) (w 0xf345598581183d 0x8cc41344ab863a 0x77c2c080d106ae 0x62c0c28345055a)) (w 0xc2c9a7063a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,57180443811881),(1,76473450452714097404715028),(2,548888),(3,222108194734179),(4,98967322140813),(5,2150158273491421285300415744196626),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,9335137992515777699993),(16,7121289988698641997972),(17,702644009537273884),(19,1134975280113483800),(20,238715522013962260),(23,9002961468658854166676),(24,132506655170726),(25,544759510679549850211432243333),(33,8412530502476195242009),(40,756688307261988949),(45,522476387627212868),(55,97867676246166),(56,67706635115482811259363424),(59,123160135041180),(72,1098981675319500948),(73,9297848146915528573052),(74,9297825614070897082392),(75,8892393620597372477639),(76,130307162087580),(77,104465551245351),(82,9261364533069216522436),(83,19275956104581807240535029031027056646),(84,19275834390316237638592738916032364548),(85,12885696596),(86,113260906021007),(88,1837536825943236669),(89,864790638552662040),(90,869283245211238428),(91,454899300049461268),(92,69219120609620348250325016),(94,747656368861511745),(97,72845344589573134576918664),(98,76473782494109624810995808),(99,139104395632813),(100,139101174407332),(101,106114013405334),(110,1071983720276877513),(113,6641575525653079162932),(120,8117432151737895780416),(123,8301904131263621701780),(132,98966516727957),(134,69823878703367138647023751),(143,76473302878739515617616004),(144,12953575596),(152,968378385436033183),(155,981897982156210240),(160,138550545489972),(161,12483674284),(163,8301719428143025152019),(169,4401797920247911455337558224027788),(171,1139540462862049430),(176,8302007725051375820960),(177,9334921797192333467796),(178,1040435979876663446),(179,1139544860976062652),(183,76171219038349435975631020),(185,139100905914525),(186,103915996954781),(187,5926295195463740730509714334062016273215951430443208492154884),(188,623995533130310267332200071364),(189,125351037239326),(190,106115557138606),(191,125906229469332),(192,106115557081245),(193,8301958157414907936913),(194,36557664572250159663063899325414408256),(195,4462669911486872350414054800638092),(196,9335083931726922555552),(199,14610298723676822274079),(200,76171219038349435975893196),(201,869295894964732061),(202,132504104640672),(203,1085494518957662409),(204,105015844151461),(205,56631627014151),(206,41542715774407843716866627408034537624),(218,139101174472878),(219,711647912471830561),(220,9003029036946714640556),(227,1008927826928844958),(228,7181434910),(229,139100905971886),(230,869278299288141848),(233,8892199942722308792465),(234,139100905996469),(239,101167217868950),(247,101167016542358),(248,138554573168781),(249,5704802357),(250,9335065929974206136480),(253,1085494516138713224),(256,76472859994754359898742944),(259,106115355779217),(268,8707908163811694452869),(275,15101165703),(276,463926292795170823),(277,1324083581899038726),(278,1324114368627269638),(280,1040433780048076967),(290,1026875694917058584),(291,132507124637873),(292,16980517039),(293,14610330271413866733609),(294,105565196886068),(296,1139543209829400757),(297,9335151512110216233144),(301,855785095814258838),(315,132504104681649),(316,1040449724912705683),(317,1085473625417883808),(319,139102985756733),(320,9335137974922451001513),(321,132506654875825),(324,968378385838686361),(326,4353900032388126728239),(327,995359295028215876),(328,139101174431904),(330,1085473625417711773),(331,869295893823856785),(332,1139534413736378513),(333,73751596299995726814290097),(334,12953297049),(335,9335178535359059845294),(336,106115355779241),(337,76473450484245343721824413),(343,1139511872942579860),(348,981897982156251301),(349,71939646596761015184359593),(350,1139543209829449917),(351,9335047902374241239068),(352,1139531664151019548),(353,16912310369),(355,869294245563105428),(356,8486371569801694085280),(357,869283249036984348),(359,1139510222869659781),(361,69822882502617717389164677),(366,261367433284748183976510384318536250703936),(367,14610298719827592028177),(368,563003285574426644),(370,981897982156111924),(371,1135026966690889852),(372,119688268305299409180672066),(375,1035947774888738918),(376,8855162322339282550812),(379,5111763976135344678574598200303769),(384,125359158239364),(390,3837251556495415607321),(391,626455997338415888533306605598),(393,4868352767089857822715825561403528),(397,1085494517078237350),(405,132506654916777),(407,58035080853966462424596544),(408,32988905898004),(412,1139543212245614780),(414,869295895098876039),(416,56631627399206),(417,60480052568102),(418,846777897163456660),(421,3394583752918373408805),(423,9334921797192333394068),(426,70124745022643199228035236),(442,869295894494970013),(444,9335137994715271078064),(445,106114214789277),(446,123708480487454),(447,123708011520157),(448,869295895300350112),(449,8892344063958235553945),(450,869298644079419559),(453,4462669916623847844076646281920645),(454,9003029036947452944562),(456,869298094524932256),(460,9003096601389706879145),(462,58336611337101117405700117),(463,1085493417432424617),(464,1139516821281841321),(466,1085473625686139025),(467,9334921797191528079513),(469,76471679344578599114407966),(471,8043708269822064246824),(472,1139516820946231456),(473,106115020243110),(475,9335065917328412975257),(477,833265443845890133),(490,864795044384989340),(491,1130533811484336284),(494,4949474980584754675682891867127956),(495,9003051565391419875492),(496,68009493705636830541693076),(497,8264952076524132671509),(499,71637415128356456089854150),(500,76169115852785212729835548),(504,4353927054535982620742),(513,76171218727541678595973191),(514,8892344063958369771673),(515,9335137994714465509540),(516,76473302878760408888573976),(529,9298244508218461790415),(533,4353823459647911280647),(534,108311694327940),(535,109411205955716),(536,116008275722372),(537,124804368744580),(539,8855247886883912065045),(540,4612154448320548937801),(543,3837377671030823256069),(544,810733705034899477),(546,3837283095438648746009),(547,131952670154792),(548,11953940565911115702276),(553,112163609419908),(554,1139543210634780829),(555,119860593524820),(562,8295797712875854511016283685928964),(563,12027664488512367419398),(564,8892393616748611764393),(565,1080983771162443888),(566,8781695141208057831625),(569,1139514621720789020),(573,963883583378350214),(574,1035941177416278150),(575,1035945575865442438),(577,8301940149613870915732),(579,97868078956694),(581,594279226837983090544078290984),(582,8449455565305607004329),(586,1013416031178530973),(587,8707894637619850805385),(588,60754721230774898969853992),(590,123158188236896),(594,1040457421158785193),(597,475426103619779880366706786332),(600,522476387627212836),(602,106115624247446),(604,15053020595190753755202),(606,112709740839044),(608,8781690634858912858263),(609,113809252466820),(611,104465954152614),(612,120406322233476),(613,604186074354943536044875022504),(614,106115019497557),(635,4353900032388126875727),(636,66498004443764564337590336),(645,70126110225834137407889544),(647,626471412765983507184493068453),(651,47834460635158),(655,2271892347914856037619194541916176),(661,7969916788280344584325),(669,3726625148993387438100),(674,463918595274121235),(678,119861130453138),(684,50583239688212),(690,139104060407996),(695,9335097462319832539309),(702,16980492460),(704,1564844),(717,85770296369245),(722,108312969494662),(730,1085495069049110703),(733,591805464962424588981524570308),(736,1135039063399170237),(750,64987179224159200287596694),(752,35062686146501874832449572),(758,1139543212245352635),(760,562997787881611289),(762,99516943638678),(770,887308094182588581),(771,98962489376798),(774,1062977070777794724),(777,1071984270166614182),(782,35667370430758769427931209),(784,522468140417458244),(786,139104396042430),(788,131404995559591),(821,247610980067397176060280905734),(824,391835709247488007),(829,1139542662556663982),(832,123707943551006),(834,50583374045204),(835,19608222563471558257265569583452962820),(837,13429788193594314162220),(849,1080994217999302833),(850,1135039063399170220),(851,1135037413527748780),(861,8892393620597305114799),(862,127008962560169),(866,1080995317645164718),(874,70124486754715918436475046),(880,981902380337037398),(881,5838888982),(902,4612194981816908292169),(903,563007134804648013),(918,292763115253374996),(924,9003029041897000100018),(940,4280027464058251157529),(942,1044962122311188615),(954,869295895099048086),(955,4280081520999218257940),(956,1769950938648330244),(957,1787965337157812228),(958,869298094524981415),(960,1823994134176776196),(961,139104060145843),(962,1842008532686258180),(963,1099002568590901426),(964,178283314408939000453610389508),(969,6641260259931911823383),(971,105565196656692),(972,65289927187903518518485139),(974,106114818711702),(975,157906472250942118679331564756369712275462),(976,833250047998459944),(978,131953475461172),(980,134703127666838),(984,3252519),(988,14352044320389790793794),(989,1783483730447679532),(990,1819512527466643500),(993,14499618272979467206722),(994,2515281263158786803703400460992540),(999,6641260259934126637081),(1004,328785314934104084),(1010,138552894521374),(1014,761196308224704647),(1015,14610298737421724516418),(1021,16913006689),(1025,3837359656632179695633),(1028,8560329680133324923046),(1030,1085495069048881318),(1031,80273342496875),(1033,756685010740740136),(1038,130305551278212),(1039,1026900988382969956),(1040,900800198816596040),(1042,80273342496852),(1043,864771401797632064),(1044,1134987379439861884),(1045,1080944183911415920),(1046,963850593599782998),(1047,1035908187637710950),(1051,711654512695975969),(1052,8523413684433733386406),(1053,104466155503782),(1057,981897982155882520),(1067,1040457422434017449),(1071,3984965149812410720297),(1072,684627416702812184),(1084,59380540940324),(1088,138553565610014),(1100,1071984270167023791),(1104,7084108205846123741208),(1105,1085494517548261552),(1110,139103590645948),(1113,35667591764660558150385714),(1117,1085494517548261569),(1118,382843355748802580),(1119,1008886589873487968),(1121,3726625152843020312601),(1122,3984965149814021595204),(1123,76472970796818191319736488),(1124,75868950649410937341124720),(1127,3984965149811403989012),(1132,810728206269186100),(1144,132506655170758),(1153,69521536122089341953712148),(1165,123706332741662),(1168,88859885123832280323784710),(1169,127006546526383),(1171,864775251229179968),(1175,3837377668281373466665),(1176,131956831232073),(1177,125357748199465),(1179,19275956037725488262696618093675855876),(1182,19275956037725488262696618095085256710),(1183,1080925486777049109),(1185,5132046386041928847735396098187420),(1209,869291496448458911),(1215,109409326522450),(1220,1139540463197888669),(1224,596757224529202736931106128008),(1232,56630687973449),(1234,104465954152598),(1235,6936804533563372576901),(1236,64877025206294),(1237,382835107532316694),(1239,139104396026076),(1240,4612208489316315996180),(1241,4279914870218672021529),(1242,8744567407048492089396),(1243,1067421288924741716),(1244,9297884160865784561694),(1245,139104663273524),(1246,139104597278908),(1247,1080963422814216220),(1249,139102986404021),(1250,139102986444981),(1251,139102986346669),(1252,977365238222061640),(1253,977365238222078024),(1254,137455128600766),(1255,7121154849370249412638),(1256,101166211129494),(1257,131956495745054),(1258,101167016435862),(1259,8597047484457519939624),(1260,76473561187228334476247236),(1261,101715093749800),(1262,101709120864280),(1263,1044962122311188649),(1264,126459138875433),(1265,8523364151435908554902),(1266,8006751703237483102272),(1267,139104597409980),(1268,238707824627228694),(1269,1026943867390058592),(1271,106115691282516),(1273,8892344074403931488409),(1274,8006589573650897764380),(1275,262470492037476332793191841836),(1276,1031430430090764457),(1277,8892199942722308997289),(1278,6936804533563641110676),(1279,1085497268139065519),(1280,9335137996365947601071),(1283,855785095612776583),(1286,1139548159779184797),(1287,1026940575633997924),(1289,101715093651496),(1290,833251703238492188),(1293,101715094102056),(1294,1139543210634739869),(1295,47834460618772),(1296,1080989265095893016),(1298,69822882570179958338142340),(1299,1139511872942481556),(1300,855785096015585430),(1302,6641553030194527731764),(1303,725163659089313856),(1304,7895931627206777421888),(1305,72846340790327503502999688),(1306,725165861937872960),(1307,139102986403949),(1308,9335137999664684245200),(1309,1085473625417785504),(1310,522464290582978580),(1311,8523301086745796616327),(1312,8892402627796627202245),(1314,139104060407987),(1315,131951596412952),(1316,72846340749789059542712456),(1317,8560158544446727987336),(1319,9335137996364538290345),(1320,7969862734086948462728),(1321,72845197092194933510815880),(1322,9334921797191997825177),(1323,454896551270359060),(1324,522463190534496276),(1325,1315888263552517321281495897825792200317911044),(1326,2150190453584585897409895756611588),(1328,623994324093810174514053849224),(1331,70124486732194071404748933),(1332,76473561146694288360972484),(1333,9335097462319832735908),(1335,126457260343401),(1336,1126034062429536443),(1337,4949492321115697447244426442874962),(1338,3837377660034230853670),(1341,9335151503865624019122),(1342,4280059003001081602077),(1343,436895898602479645),(1344,131947838316574),(1345,463926291520200745),(1346,8412616123095850721344),(1347,72846562326915467196104877),(1348,1085498367650955437),(1350,16845750444),(1351,57430765635247113562521640),(1352,626428188391663516322424594473),(1353,454914145604223049),(1354,810733700538114069),(1355,8412616103304641421340),(1356,4280059002999135305748),(1357,869298093920936096),(1359,626470203840285489743847989396),(1360,184665178586136593),(1361,8412616116498780954676),(1362,8892402627794478932049),(1363,83015275585556),(1364,8449437547607555735699),(1365,73751264213560905472090245),(1366,1098981675319500964),(1367,32988906012692),(1371,8855139778500810186773),(1372,9002839869819446468756),(1373,382835108740366361),(1374,9335097462319832473764),(1375,887272903971323924),(1376,436899746691997728),(1378,16443621569),(1379,10134151238),(1380,4280099517803394138117),(1381,68009493773195773224362132),(1382,1126004373065261210),(1383,81915763957782),(1384,16980492478),(1385,238708374114467845),(1386,1040437078246555688),(1387,436896998315434013),(1388,562996686222671901),(1389,671100122327326802),(1390,564561111289186329257218555968),(1391,554661821920362761248994148500),(1392,47834460315673),(1395,1085498367650930864),(1398,1085495067438293168),(1401,4612208482718910226452),(1404,963857191877664901),(1406,3837386660635610390535),(1407,247610980104290664207699984388),(1411,626473226745202354682075955220),(1412,711616575517696023),(1414,454910297112084500),(1415,68916151280401209981665300),(1416,58035228545009892223819799),(1418,109413756452999),(1419,139101979844796),(1420,569517707998579925212902785177),(1421,6161744005855139651682),(1422,7969822193993922060423),(1425,9335065929974206242976),(1426,69520245219349387025907865),(1428,522470889196527684),(1429,7969822190145161576581),(1431,7084364959959796064320),(1433,35667370430758769629257801),(1434,1040435979876712623),(1436,106115221569702),(1437,846777897163235461),(1438,126457259827241),(1439,562997787881611284),(1440,1139548160853319868),(1442,5839167510),(1443,1022420481855627428),(1444,1022418282630906004),(1445,137451705606319),(1446,1139544861311647922),(1448,8892402626148500578480),(1450,73752924623199418436657316),(1451,3837283095438514528273),(1453,131956697014313),(1456,8449437547608159715461),(1457,131403989008559),(1458,139100570402991),(1459,101167217893526),(1461,4353927054535982620710),(1463,869295894897623190),(1465,1134975279308193816),(1466,463926292795432998),(1467,12953493654),(1469,130854635815084),(1472,562996688168853533),(1473,1135011022027219100),(1474,72846082639502610793832584),(1475,15973466291),(1476,1071984270167023814),(1478,16913399873),(1479,131954817966121),(1481,623994321104915166432152141844),(1482,9298185943824139460677),(1484,562996688168656916),(1485,1867893),(1486,8486403092793753395252),(1487,1085497268139516080),(1488,1085497268071956649),(1489,8560118005452407775367),(1490,1080989266974941236),(1491,131956697792617),(1492,1135039062794535017),(1493,131956831232101),(1494,15302295669),(1495,1026930678283706420),(1496,1135032463845720169),(1498,1085494515803168934),(1499,810732055700734004),(1501,132506655146153),(1502,132506655170729),(1503,3837138962656105013265),(1504,454896551270432809),(1505,869295894964854944),(1506,9002857885867424759941),(1509,262468981064678267941168398340),(1510,436895895045480456),(1511,2542540875548331019047138395537585344434839625),(1512,1080994217999442085),(1513,98966516703367),(1518,88520819679252),(1519,9261364504478491115668),(1521,302093037177410952383628197925),(1522,1098984424568430756),(1523,1139544860908814523),(1524,25390246441303524251942918),(1525,9335178535360200810684),(1527,16913399905),(1528,869287647956426902),(1531,137455128264879),(1534,7895909072374262341653),(1537,328785314934104086),(1539,1035925232349929606),(1542,6604483882421530148946),(1543,1765472634030112814),(1544,307042983687519092713074475052),(1545,1013430876934627488),(1549,1098984424568430740),(1550,16912228436),(1552,1139542110049312935),(1553,1135025313731870844),(1555,16980492481),(1556,1013427577728630870),(1557,127006546477225),(1558,118210385412126),(1559,1085495069048881321),(1560,1085494518219350185),(1561,4353900032388327940143),(1562,382828510462550021),(1563,4280131071041889673252),(1565,2353021987840693798823959604543492),(1566,13423403159),(1567,119861130453143),(1568,869298644079050780),(1569,139101174407316),(1570,106115490054320),(1571,126458200121478),(1572,1085495069048963248),(1574,4280131071041889673284),(1575,32038674249289998237229062),(1576,65289410719601851297374341),(1577,9335178535359395365025),(1578,1139548160853319900),(1579,65289410679062857581273238),(1582,6227608346210064836291588935745451496490587640208394081583108),(1583,8892375604549595537584),(1584,1080989266169634856),(1585,7969961822626411495574),(1586,68009493773195773224362134),(1590,9335178535359664062637),(1591,10134151253),(1592,81919790997589),(1593,106115221569686),(1594,58337681387912967379746973),(1595,73753367372096930460377261),(1596,1080956276592681000),(1597,9003074085041173471396),(1601,292751019887214600),(1603,69520355926838725850808488),(1604,4280059003001081602073),(1605,8892393620598513279152),(1606,454914145604149268),(1607,8560118009301034016903),(1609,8560262138234817019975),(1610,238708374383042582),(1611,436895897662758932),(1612,1135008822265348120),(1614,8412679160296561352741),(1616,1044962122311262409),(1617,869295895099072681),(1618,972895731106496665),(1621,1040432680939102358),(1622,7084401001952498221200),(1623,9298059812248247607377),(1624,382841706011574301),(1625,328801260268757000),(1626,1008926177124515936),(1628,76473450290564717798989977),(1629,9335137999664684048585),(1630,8449478083853298245780),(1634,7121298999746992775313),(1635,139103590424749),(1636,1139544861244301469),(1637,972895731106570390),(1638,328780366661992465),(1639,70124818773587398310961287),(1641,9335137996365947863216),(1642,8560329707622726180999),(1643,8560118009301034123397),(1644,8892393620597372362921),(1645,702607724915138581),(1646,184665178586120209),(1647,968373436022988947),(1649,8892402629995650343087),(1650,8744747577974843482260),(1651,9003056070092773687460),(1653,968389931314954393),(1655,391830761847857172),(1657,1139543212245295261),(1658,391848903789715476),(1659,1049465172316979241),(1661,1031423832416788613),(1662,1067465272343003277),(1663,16913006705),(1665,414377899526103069),(1666,72846340934460285912645768),(1668,8560329682881567031432),(1671,65289410679057909309161607),(1672,7969898764533436194951),(1674,139625333820366856),(1675,8781690634857906225303),(1676,1648379043718479911),(1679,106115221471382),(1680,968375086901149849),(1681,8486358059002610696360),(1682,7969822190145161552008),(1683,382835107062530056),(1685,108308070047764),(1687,71939609680750471044972631),(1688,55616491367525793297137797),(1689,2150190453584401461496005454520324),(1691,382843355748802585),(1692,91816603738213),(1693,15089828501747556081668),(1696,8486371573100229017768),(1701,4612208491515607687241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968465 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff42c0817513f9 0x616255818482eb 0xab6046857502b5 0x89411a8b751329) (w 0x8345aa82688957 0x1bdc37f85751546 0xd741ad815d0b02 0x236421a823300f2)) (q (w 0x3e407f8557176e 0x12b60ed836b01b6 0x22fa259c129140d 0x50a25bc0f901fe) (w 0x9b4269c2f505fe 0x45c4f444d58cce 0xcd41cb8c5c89b7 0x110c2f5877b0632))) (q (q (w 0xdfc42e43978aae 0x6940a244dd90a6 0x2352283c11709e7 0x21fa28ec87b053a) (w 0x2a122a8c1e703b6 0xb7456589170d7a 0x175429e808301fe 0x117c35e891685bb)) (q (w 0x315c486455f950a 0x12042af458393ca 0x116416e89270b06 0x47421542dd8baa) (w 0x100e2018b8c8857 0x157e38e82111559 0xfde1fd83f70285 0x2421d0c3a112e5)))) (q (q (q (w 0x11cc63880918e36 0x73442e43fb87d2 0xfec07486848b3f 0xfee3b3859f00a2) (w 0xa1411a82530d89 0xd6412d8bf10dee 0x17441f7819f15a2 0xfec197889d120e)) (q (w 0xfee3b380510a7a 0x14f41dd8367065d 0x31044fd45a380a2 0x225c48f8bef02ea) (w 0x5d4239809082eb 0x168c57083fa8123 0x5d63b887670b3e 0x2c421f4cae107d1))) (q (q (w 0x2d1408783fb96ee 0xec44834473863a 0x167c239832f0b73 0x5d4028853d0b46) (w 0xfa20bac7710ece 0x165c2c680510582 0x30ac36242c18b32 0x142437b82f3060e)) (q (w 0xf2c56889bd0832 0x23bc483887d07de 0x16642c680510582 0x5d60ba85970b3e) (w 0xb061dd836711dd 0x5d63b8805102ea 0x106417982fb0339 0x31bc12d419d87de))))) (q (q (q (q (w 0xfbc397819d0792 0x32221f4c55b10ea 0xfa41d844738e12 0x1d9c23989dd10ea) (w 0x144000853d065e 0xf2c0ce432f8652 0x21d4429872f0522 0x7ec44743e990ba)) (q (w 0x168e4e782f1039e 0x168c48b81fb1239 0x17400f8a5b0eda 0x46408b81a30296) (w 0x225a2d1c53d0e42 0xec412d82a118ea 0x175e1f783590646 0x2aec48b802514b5))) (q (q (w 0x2c444e88315046a 0x155c2d185d7113e 0x43c08b811903e6 0x156c1f480ef168a) (w 0x14439087090a7a 0x16542cc85970b1e 0x245a1f4c175065e 0x275c32f844314b6)) (q (w 0x21022d1c90d0a7a 0x174045814b0386 0xd9c48685a30946 0x157421a800b08b2) (w 0x46408981f30aae 0xfa44ee8b4501de 0x14f4197858f0b2a 0x14400087210e12)))) (q (q (q (w 0x5d42ea855b0af2 0x133446a41758ee2 0x21f2197c00111a6 0x24448389051972) (w 0x2463b6813f1142 0x2ce09f830f0165 0x2dcc05983ab11dd 0x5fc17b40b3827e)) (q (w 0xbde4838bef195e 0xfbc18382bd0831 0xbdc0b18905061f 0x23ba17bc76d03c6) (w 0x16e21d5c91f055e 0x6ac2ed82f70702 0x277406d80910756 0x4fc3b3832f0002))) (q (q (w 0x22840ec80228123 0x2ddc4834023827e 0x2cc048855485ef 0x1c2429e87670eda) (w 0xcbc09f800113ba 0x8c1d882f68123 0x16644508b45021e 0x277419780910b2e)) (q (w 0x2252011c13f0002 0x2fba048c897061e 0x2440ec83b1052a 0x15da048c76d0ece) (w 0x5540ac804b0932 0x29fc06d887b03b2 0x1e741ae83250aaa 0x14f42ad88d507de)))))) (q (q (q (q (q (w 0x44ee85d50e12 0x29fc048404b827e 0x14242e940b38a7a 0x160412d430f95a2) (w 0x199c4d0890c84b7 0x16ac09b43e98a7a 0xf4c0ab8a1d0933 0x14bc09b45778d2e)) (q (w 0x6fc44f88410b96 0x176c2bb887f0356 0x293c369850d0a06 0x1a5c5d0891707d2) (w 0x247c48e825b05fe 0x12c3b3876d0166 0x44ee8b45021e 0x764148404b827e))) (q (q (w 0x277446a88ed10f6 0x277404840b3827e 0x24600080b3027e 0x24740dfc69702ad) (w 0x21fc3b68c6f04b6 0x16640598091123e 0x8c025858d0b2e 0x8e09f800113ba)) (q (w 0x1e142fb80b10ddd 0x1b6c16881ca8097 0x1a542948cbb0eaa 0x2b2402540918e36) (w 0x12e2ab8337066a 0x26a011c02302e9 0x23940a18b6b0646 0x15f431286a90d72)))) (q (q (q (w 0x26bc0df88e30b02 0x9cc15585648137 0x2c633382ff0d2e 0x21a2011c7710045) (w 0xc741fd417589ba 0x43c5bb885d021e 0xfee3c9885a87d3 0x8c1608b4507d2)) (q (w 0x1c416342c180a2 0x2ce41c0822f03ce 0xab456e42c7863a 0x14f434280db02fe) (w 0x2ddc4898b770e12 0x1e841978b45021e 0x31bc12d43e98002 0x23bc1f7841f05f6))) (q (q (w 0x43d0832f145a 0xb1c0a683808aef 0x4040c2414d96ee 0x13e20c2c171146a) (w 0x21fc2d083ab165e 0xfa42c6814d030a 0x43d0832f0aee 0x21d20a6c0230582)) (q (w 0xabc0c2c8b7022e 0x2b6c087831d13aa 0x1c2429e8769168a 0xf72160c14d00a2) (w 0x271c0c242c78422 0x43c18e825b13aa 0xb042c68769168a 0x216a0c2c051029a))))) (q (q (q (q (w 0x61601181850f9e 0x6145a283bb07f5 0xc9446c41858046 0x5545ce80831956) (w 0x284c25687ed055a 0xb060ed88d30a7a 0x77c03883cf068d 0x1c638d8371063a)) (q (w 0xcbe2e585d11969 0x260c5a2810f00e1 0x204a038c00111c2 0x16f42d680fb002a) (w 0x271c55c8aab0b8a 0x23b418e81df0e36 0x1c6c5ca43ab8002 0xc740ef817f1572))) (q (q (w 0x43c384853d0aa6 0x43c0008a13055a 0x14f450983ab15b6 0x2d1408780010e12) (w 0x5340c2876900e2 0x2e742ae417f8046 0x1c6434e86110bde 0x154c21a8aa3041a)) (q (w 0x234c39087090a7a 0x234c12d89070002 0x2b6c15641df8002 0x284c5a2810f03be) (w 0x446987090a7a 0x6143b4817f11f6 0x26920bfc023029a 0x1c6c0878b67053e)))) (q (q (q (w 0x44768b450e5e 0x14c433386d883bf 0xf7611988288757 0x2542fa84ab12b1) (w 0x77c15682af027e 0x1c45a2810f0b1a 0x8c0a6876902fe 0x1c600081851426)) (q (w 0x26f204ac3dd0be9 0x40c04a871b03aa 0x2d14087807101f6 0x16340008a1303be) (w 0x5340c2876902fe 0x116c00580a680e3 0x2562c987090a7a 0x155c21a85e5093d))) (q (q (w 0x15d406d815d014f 0x25447a808d055a 0x157422c82c110fa 0x1439087090a7a) (w 0x450988d3027e 0x23ec303811d0236 0x5fc0388b45021e 0x26e2038c023030a)) (q (w 0x26f420b877b05d2 0xcdc2318395004a 0xc5437b897b155e 0x96c4ea823505f6) (w 0x24b4489836717e2 0x11cc2c6800111c2 0xffc384853d0aae 0x94054411d9156))))))) (q (q (q (q (q (q (w 0xcdc025845f029b 0x275411a831512f6 0x155c496872113a2 0x12a0bfc7090a7a) (w 0x19941af8979062a 0x212a0c2c92d04be 0x174045814b0382 0x155c21a81850946)) (q (w 0x25ec35e8978830b 0x7564a6845f0876 0x4743b4817f030a 0x1574455845907fe) (w 0x45c08c81130aae 0xf8c2398b45021e 0x14f42ad857910d2 0x1c419487210e12))) (q (q (w 0x476011800111c2 0xb2c44584b715bd 0x14f45c0417f86e6 0x260c1e48418830b) (w 0x12cc17d817f030a 0xdcc2ad83ef04b6 0x31bc00088e11226 0x25343338aec82ff)) (q (w 0x16342d58a93196a 0x6fc17f8a1d12f2 0xf4c3b789811682 0x1cbc29e80f31116) (w 0x23841b5810f04b6 0x1a843ad41858002 0x17441ca86f7196a 0x22ac3cf89d50b96)))) (q (q (q (w 0x96c397813f125a 0x77e2c6836b021e 0x155419b804b0299 0xf4c3ad42af8aae) (w 0x25e444587190d3a 0x1eec4fb83970b26 0x894231861f0d56 0xc5c655835b12f6)) (q (w 0x260415783150dd6 0x24b4240808d0162 0x43c12d82930e5e 0x46c26b858d06d6) (w 0x6142aa855703be 0x157402287691306 0x4470853d0e42 0x4740bf8b450e12))) (q (q (w 0x155c0ea80710046 0x44708709030a 0x15743b4898308b2 0x5fc5a2853d0e42) (w 0x2c60118071023a 0x1372062c72f0189 0x2f8a08ec0ef01e6 0x5fe55783370e82)) (q (w 0x6160878c731621 0xcdc0bf802502ed 0x5de2138721155e 0x6140bfc3670d01) (w 0x5d408b8177062a 0x15540118b810b22 0x47429e8b450aae 0x1c2403880b100a2))))) (q (q (q (q (w 0x21dc05a837a82ef 0x5d408b85c7113e 0x25418a82ae816b 0x109c3908113030a) (w 0x14f43848555008a 0xec41e4819c82eb 0x5d442e88750e5e 0x43c08e855b04b6)) (q (w 0x277408b817e823b 0x40bb80b5023a 0x2c40288b450046 0x1c8429e855d00e2) (w 0x210c34a8a46816b 0x291a08ec5c50b7a 0x4740ab4175837e 0x3bc22088750b62))) (q (q (w 0x1da408780b10652 0x47603880b5168a 0x89411a861f10d9 0x16042be835f0d52) (w 0x5d60ba86eb062a 0x12c1ca88ad10d5 0x15542c681f3066a 0x197c406404b90ea)) (q (w 0x1dbc4368873046a 0x943bd87ef08c6 0x164c04a833110c6 0x12c0ba88530746) (w 0x1440588875028e 0x11422c81f3021e 0x2d14390855d0ed2 0x155c2aa84d70b1a)))) (q (q (q (w 0x1c405a853d023a 0x1af44ca404b8e12 0x187c4574147972a 0xd7c3548225046a) (w 0x1bac18a85810afa 0x5d434b8a8082eb 0x5d638481f3055e 0x10ec45786bd02f5)) (q (w 0x21dc0ab817508be 0x43c02888810b8e 0x15743b4804508b2 0x15542c685570e42) (w 0x44c08b853d0e12 0x2d408e804b168a 0x5d601180710162 0x97c11a899112a1))) (q (q (w 0x2a041ed835906be 0x1ef403982e30816 0x1e0452d80b70f16 0x9402e866b0ef2) (w 0xc5418b83310296 0xe8c2c980950376 0x45c08981751962 0x155c26b84350096)) (q (w 0x1c242ad811d0aaa 0x43c02880230002 0x1574022845903e6 0x2d45a2853d0e42) (w 0xdec486404b80e2 0xa744474051910a 0x2a4c12286bd122e 0x116c230877b05d2)))))) (q (q (q (q (q (w 0x1429e845908be 0x2b2c028855d027e 0x1c8429e89db0a3a 0x3d407280db0002) (w 0x12c03880f30aa2 0xc9465540518162 0x48c1c5892680e7 0x55c672825a816b)) (q (w 0x17142de8137016a 0xa442e382bf10fe 0x4fc05989db004e 0x3cc02880b58aa2) (w 0x1c4011800101b6 0x1572028c04b0162 0x1c2429e855705ba 0x14744ed837b0e42))) (q (q (w 0xbec20f40e58aa2 0x39443f411d87de 0x1474637825b023a 0x2e0400089db0aa2) (w 0x12c05880710a7a 0x1a8412d40e580a2 0x16f4493813702ae 0xafc43f80ff0b8a)) (q (w 0x2d405980270522 0x9e4ed813f0aa2 0x235447681e70521 0x1c2405340b393b6) (w 0xc4a053c575011a 0x311c56a81fb0cbe 0x2341568bd3014e 0x44ed853d0ab6)))) (q (q (q (w 0x31b2053c1e703ca 0x1554587858d0e32 0x31bc12d80a7016b 0x14f40f3891f0e5e) (w 0x405989db0e12 0x1cbc24080b4814f 0x96c08e891f0b06 0x2cc0538b45021e)) (q (w 0x14f44ed802702e2 0x14407280010e12 0x2c403883290046 0x26c22340278096) (w 0x23b443d85b100a3 0xcac44a409b8e42 0x221422f876f111e 0x11640ed8a15055a))) (q (q (w 0x16c46728156814f 0x2d620189588167 0x117c1928cab111d 0x2d405988850032) (w 0x1fb412d81550106 0x26c05383e106d6 0x36c3b4810f0002 0xbfc369401981e6)) (q (w 0x157204dc65d0d62 0x2d1429e87210032 0x1c4058804b004e 0x1ef417180ba8033) (w 0x2dc03a84f509fa 0x1dec054878b0fde 0xcc401287790f02 0xe8c2c98095062e))))) (q (q (q (q (w 0x21ec41e811b1962 0x135c02280051236 0x1c2429e85570aaa 0xc1c18a9680eb) (w 0x163444b876f112a 0x14f42ab84350aaa 0x2112001c1db0e12 0x1dbc171884f0706)) (q (w 0x2dc3de818f0816 0x943c0877b0152 0xc5c198879f0016 0x32c41d185930632) (w 0x76c0f280750006 0x4fc00280010346 0x10d42aa8769008a 0xe384853d0aae))) (q (q (w 0x21ea053c015075d 0x15542c6810f00a2 0x447687090032 0x2d1429e87210ed2) (w 0x15d424f4051804e 0x1d446d80890a66 0x1440b881a9012a 0x14000891b0236)) (q (w 0x15540228459027e 0x643848557086a 0x2d1429e87210aba 0x1c4058804b004e) (w 0x15d41b5815c80a3 0x43c1be8075811a 0x326463289588113 0x3e40c34095827e)))) (q (q (q (w 0x2cc1e982b30b7a 0xc541ac83f902ae 0x2240c6811b055e 0xdac12d813f000a) (w 0x14f42aa858d012a 0x43c03a8885021e 0x5ec1ca88ac8113 0x2562c680050f3e)) (q (w 0x32ac14f87191309 0x1cbc1b5835916ca 0x1e0400386ef062a 0x15fc0a380950236) (w 0x116c21d843d0f8a 0x14044848108be 0x11422c810f027e 0x155c2aa84d70b1a))) (q (q (w 0x32ac4a840078a7a 0x1d43f7846306d6 0xcc400580250ef6 0xe8c2c983150632) (w 0xc02880071962 0x114087813f000a 0x2d14390855d0ed2 0x135c01180b10096)) (q (w 0x14f400c85570aaa 0xe3848071004e 0x277a002c31d1955 0x1e32f8cab0dfe) (w 0x2e417865f13bd 0xeaa00cc23506ad 0x8e18386670b76 0x9e0eb83a10721)))))))) (q (q (q (q (q (q (q (w 0x27e433282a104e5 0x3b43c2404b8422 0x2c410405181c2 0x289c446400b8866) (w 0x8446734071931a 0x1a3c38c80a480eb 0x1a044cc550cc6 0x32e44424007944a)) (q (w 0x256486895912ae 0x263a052c2770839 0x19d411282350c3e 0x43c1ad80b18cee) (w 0x239c3908b450167 0x1b8a05ac0010006 0x19dc33c86ef0166 0xc741dd80b48167))) (q (q (w 0x2ca05ac0031202 0x239c33b8679181a 0x14f438487210002 0x1dc40e440b38006) (w 0x21bc48c80ef19ea 0x2d40598a1b06ce 0x6000800311ce 0x1834001c1f10071)) (q (w 0x2d615385808167 0x127a05dc35704d2 0x46e29380e5889a 0x47618e8ca302f9) (w 0x2af20a3c47f0941 0x1ad43164155841a 0x5de29b85e682eb 0x5fe34786630c15)))) (q (q (q (w 0x50a0c2c69d0285 0x79c1004187957a 0x197c23a850a831f 0x12345a381868353) (w 0x9bc13982cd0396 0x61e108808d0cca 0x6fe04180791051 0x20720e4c81d0c15)) (q (w 0x756307860b006a 0xd1418f82090285 0x2aa421641df8692 0xbd45a841f1858e) (w 0x112c30642018d72 0x2d1c0ea42458d22 0x1ae40b7425f997a 0x52149c181078e))) (q (q (w 0x16b4172429d88de 0x76c44a429f8b4e 0xafe06d84370916 0x1994109844f0c19) (w 0x84c22780030583 0xb1e58a842e8007 0x27da16ec6591a11 0x347a171c59d0b22)) (q (w 0x5841c142e986ce 0x1b6a0b0c531080a 0x48c1ad43138a52 0xcde0f083748657) (w 0x10821bac1810721 0xdd21bdc1d90302 0xbcc20f437583b2 0xdd60ec837507e6))))) (q (q (q (q (w 0x34221bec66519a9 0x1be40bf438b8cbe 0x1aea1c8c71918aa 0xe5e1df817309a6) (w 0x1cc4292852d0571 0x31541c889430112 0x22f40a683308113 0x1cbc0ce414d8e2e)) (q (w 0x1f120cec3670762 0x16cc24c43918a2a 0xebe28c8b568743 0xeee2f581ff0bf5) (w 0x1d8a1dfccc70241 0x2a821edc72f0a12 0x70c66e43dd8386 0x9543d8824a87c3))) (q (q (w 0x1df4691424b9242 0xa449e425586ae 0xcc413f88ce8053 0x106c154812084ff) (w 0xf2c0ec8a5513ce 0xfee391861c87d3 0x4821ffc2d70d89 0x18944f384038d2e)) (q (w 0x114c1e48b16882f 0x182430580370c0a 0x17bc38c868f0caa 0x764080834e884f) (w 0x10f60428d30869f 0x183a223c2cd0c61 0x47e38c8609023e 0x1ac431284030da5)))) (q (q (q (w 0x86c30744038506 0x2c5c229445b889e 0x279a231c21b08c3 0x2e40da85850812) (w 0x48456883db0d7e 0x19144358719198e 0x1cec436840310e6 0x1b6a05cc0010c6a)) (q (w 0x9dc22582b90a46 0x102630586090e62 0x11be46d84271265 0x11ce470864b12f1) (w 0x236a245cb5b18c1 0x194444a448d971e 0xa84138449990f6 0x17b437c84088957))) (q (q (w 0x102634787191682 0x47a256c6350805 0x5400b8011085a 0x13ac1df83db0b0a) (w 0x1c642f789bd13ce 0x47e31a84ad0916 0x6d4259c6bf15a1 0x47c256848b077e)) (q (w 0x14f453f8894823f 0x191453f888c896f 0x25e225bc53d096e 0x12dc26ec9810c8a) (w 0xdcc1ba83b103ce 0x26f42c2830e896f 0x2602187c719077e 0xc3a27cc373076e)))))) (q (q (q (q (q (w 0xdcc1d383b103ce 0x100c2ad84b7061f 0x1afc31643a78c6a 0x9ac11185ef096f) (w 0x6d4150823119ae 0xdcc1d383c90772 0x88e1948635023e 0xee40da827713fd)) (q (w 0x19444c9868f1682 0xe9e397863513c2 0x223c0f38a7f12f5 0x23941b983750762) (w 0x14f405c8223074e 0x192c46940b98002 0x1944439422391fa 0x194446944fd90b2))) (q (q (w 0x10244c94509920a 0x142e31a89e10ca2 0xf6c0f381d1038d 0x122c1df89c50312) (w 0x146608f836f095a 0x14641d3c3a711c9 0x14761878ba48a33 0xd3c4e2809913cd)) (q (w 0x100c28e871b031e 0xd3e1b986350ab6 0x61c1408bab1309 0x14761b9895111fe) (w 0x8c447a808d04e1 0xf241dc83c50542 0x14641b9851d069e 0x1cec2ad80b90b3e)))) (q (q (q (w 0x118a05cc0010c6a 0x109c3058609078a 0x238c38c85ef0d1e 0xd3e31a8a6f11d6) (w 0x1a3c10984610c11 0x109e38c85ef02fe 0x12b45d3830f10e5 0x140c29c430f8ab6)) (q (w 0x1b4c0f381e309c2 0x1a3c19c84210db6 0x21b44c2830706e6 0xd3c31a830f1262) (w 0x1204329864f0c92 0x21ac667847a861f 0x1b4c15d868f09fe 0xc1c0da86b50db2))) (q (q (w 0xaee1dc83c90462 0x1186090812302c9 0x22544828a7f09f1 0x14f42ad82bb10e6) (w 0x6d215dc3c50796 0x24c44c283071402 0x19241a7830f0576 0x2e424086530c9e)) (q (w 0x264a05cc0010c6a 0xf7a15dc8e50ca2 0x94a187c44f0426 0xf7e1f782550dee) (w 0x218c439840910d5 0x23ac20488e288c7 0xc1c622450391b6 0x2644de451986e6))))) (q (q (q (q (w 0xdd438c85d513ce 0xdcc28c898b09f2 0x431a84630a06 0x4321863f0c72) (w 0x49c5b740998172 0xb5c369412783a2 0x6d434784638956 0x25444682a1011a)) (q (w 0xee439d887b112a 0x1a3c4bc40958796 0x12ac16b83ab0da6 0x190c4ee44f9811a) (w 0x280228cc0b90002 0x21cc43581b50542 0x238a28ec3b910b2 0xedc4a645379402))) (q (q (w 0x9dc29b8ad709f2 0x431c86430c6a 0x23411784aa89f3 0x6d427c895711d6) (w 0x18fc32186350772 0x146428e80950002 0x18fc32186350132 0x25605c80010c72)) (q (w 0x2340da82a108c5 0x234c3d08905136a 0x1cec04a88f510b6 0x18d404c83c50772) (w 0x431c863f0c86 0x1be453940958172 0x1a3c19c8b410b1a 0x190400040998e32)))) (q (q (q (w 0x100a04ac0b9012a 0x48425940b98cb6 0x10221dcc1b50792 0x2d9464344038cc2) (w 0x10261b0831d07de 0xde2231c367004d 0x2f7451443798a62 0xc6405444b38762)) (q (w 0x11bc5c740a983e6 0x11be321824312a2 0xca4237811f0a15 0x11be00086430486) (w 0x23d448284030445 0x11bc26686510486 0x47c1d342238002 0x190c11183c5023f))) (q (q (w 0x29a111c0010486 0x54410446f8d2a 0x2a3a266c0170022 0xc7422d856f0242) (w 0xaec2f783611886 0x1c6c31a88db11c6 0x12b431c83a689f3 0x31121d3c6350a06)) (q (w 0x156c0ce44ad86ce 0xdb41404503827e 0x428183a68a17 0xe9c0ce88ea874f) (w 0x47a1d3c13f0ab6 0x18fc09f855b033a 0x13e228cc001074e 0x4fc2ad8519033a))))))) (q (q (q (q (q (q (w 0xe9c322863f0d8e 0xe9e04a82230002 0x12ce1b381210965 0x18fc2be86b911d5) (w 0x40da84b3023e 0xf2c54a83c90446 0x47e04a83a7078a 0x88e4c5863f1309)) (q (w 0x6d21d3c2b70051 0xc1c21386d30d6a 0x2ebc48288ff136a 0x9da213c6350e76) (w 0x84412f44f98bda 0x140c04a425f86da 0x193c3298649069e 0x140e000811f0902))) (q (q (w 0x140c1e484b30369 0x190404a842701de 0x193c3298649069e 0x256000811f0902) (w 0xdb412f82811315 0xd3c04a871b078a 0x194c32786490c6a 0x25608f84810002)) (q (w 0x1b4c39886b3026d 0xaac1528b171682 0x17bc30584cb0c12 0x247448b87190d1e) (w 0x192c3288643122a 0x250a08fc6350486 0x114c26f84e70546 0x17bc0bf86090426)))) (q (q (q (w 0x245448b868f0e32 0x193c3248641123a 0x47c46a86350902 0x2344ee81fa82ff) (w 0x243408f88d510ba 0x97e04a800102fe 0x21fa140c3970741 0x2d042c6828114fa)) (q (w 0x18e448a80f10d1e 0x1cec29e825f122e 0x235447786350e12 0x254000872f023e) (w 0x1a5c04d40f18d8e 0x245c04dc6b10afa 0x408f88d50c72 0x1a3c583425f812a))) (q (q (w 0x3bc12f89150e32 0x23bc384853d01e2 0x12da078c0950e5e 0x29a212fc1430462) (w 0x152c09b82818896 0x328412f83270e06 0x17bc187882702aa 0x245448b871906fa)) (q (w 0x3c448e86450c7e 0x23540bf890d0e5e 0x2540008635023e 0x31c358857c81e3) (w 0x431c8917023f 0x1b420aac0f1012a 0x50c09b86b50a46 0x1a3c5a085ed0e62))))) (q (q (q (q (w 0x1b4c249844682ff 0x5fc0e586b50da2 0x17bc2b786090896 0x194c321890d122e) (w 0x5fe347871b0c6a 0x1b6c610849b09a9 0x190417a890d0da6 0x2d0448b81cb077a)) (q (w 0x101c30586f90bde 0x1a3c0bf88d50422 0x431a8155122a 0x556078871b012a) (w 0x50c11886c10c59 0x5fe3988733026e 0x10d4384828f0ead 0x2af40bf871b00ea))) (q (q (w 0x1d62f7821114d6 0x2af403a83bd04bd 0x245448b82110bde 0x1944322863f11aa) (w 0x14f40788155123a 0x1d604a80010c6a 0x1b4a04ac07d0351 0x1acc23640f1854e)) (q (w 0x5fe16686d282ab 0x5cc1e986b90af9 0xa3e31e8c368353 0x182a0bfc2d702fd) (w 0x1d6a151c4cb054a 0x31ea187c7310b56 0xe54198434f8caa 0xe5e15b89f686fb)))) (q (q (q (w 0x1d4a0c2c7330309 0x15921e9c69b0b66 0x16c40b98757030a 0x109e35f8898830b) (w 0xe4c06b858b0a99 0x33f206bc32314e2 0xc7467d444789de 0x161b1800488db)) (q (w 0x2e8a122c6610489 0xdac647449386d6 0x12ce3b889be8937 0x116a0b1c36d02c5) (w 0x196c0aa445b8e3a 0xf4e38c83d282ab 0xa6a214c4291795 0x1c54564429b881a))) (q (q (w 0x12de3918b32881b 0x1d62212c42515fd 0x1c4c6a544cb8e2e 0x4761b6811c89ab) (w 0xe02025c36d0095 0x78414a438186da 0x63e1b9818e852b 0xdd20c3c371030d)) (q (w 0x21c001437186e6 0xdd61b383b08007 0xcba0b0c57502c1 0x1c640c2432f8b8e) (w 0xec638b8a98830b 0x7c2164c3610591 0x1c4c2fe41f18e3a 0x146631e8a748a07)))))) (q (q (q (q (q (w 0x30ea1ddc63d0775 0x1c8c232451d8e26 0x14de38b8b0688cb 0x12da14dc3610535) (w 0xd9c51d44b78c76 0x15461b482908a73 0xeea230c36908c1 0xf2c14943bb8e2a)) (q (w 0x15de21d8a908527 0x52a2bfc43b1619 0x1b422c1c1c100d2 0x1a8c210458b8b76) (w 0x15c12d44218eaa 0x10140fd8a4f08fe 0x163e2e2808d0a62 0x72a2c9c66113b1))) (q (q (w 0x14b458b86d10d6a 0xd3c304821b08a6 0x1a3c38d86550bde 0x16565f589e6869f) (w 0x14c4347809708fd 0x163a04bc665170a 0x345c1af458f8cce 0x109c11d86bf0cae)) (q (w 0x16042f780d70286 0x198404880768b2f 0x2463978cf318aa 0x167e44280f311e9) (w 0x168e47f80f3111d 0x36c4398a27156d 0x175e19185968b73 0x23922ecc93311b5)))) (q (q (q (w 0x17b64f088e30c72 0x17d6470864312f5 0x17de31f864311d5 0x1cbc21381cb0b2d) (w 0x17bc2b7831d0e36 0x122c2fb82bb0adf 0x19444c045978c6a 0x192447145fd91c2)) (q (w 0x12322ffc9330bb2 0x238a246cb8f18f2 0x1b42302c6490ca6 0x2d0429881cb0d72) (w 0x246347872f0122 0xae22ebc5d70285 0x1a7455e8609061e 0x17bc38c81730bae))) (q (q (w 0x11aa15cc4270e5e 0x16f4053430f8b7a 0x2b5c2fe830f0ca2 0x156c65082b90932) (w 0x18d424685ef0502 0x17dc15d848b0e32 0x265a15cc0010a12 0x1d22ebc8e70ca2)) (q (w 0x192c05345fd8ee2 0x11cc2e285bd141e 0x18d43588cbb0bfa 0x430285d90bda) (w 0x18d41518b9e8bb3 0x17bc34787190002 0x5fc0ba42a38bb2 0x1a3c2f780990396))))) (q (q (q (q (w 0x18d4384853d0546 0x17d204cc5d90002 0x1d400080990ee2 0x5fe37f83588133) (w 0x1adc1778643014d 0x26bc36885a70b5a 0x1a3c31a8a6f0a62 0xa8c048834e8c0b)) (q (w 0x176400086350c0a 0x26615c80918132 0x4048855b0b2d 0x116428b40918132) (w 0x157422c8c2e8133 0x431a87210a7a 0x18e447f42a38122 0xdac12d42b991fa))) (q (q (w 0x165e4f5897a869f 0xa8c03a80010ee2 0x21b2302c5c70bb3 0x15840878117069e) (w 0x25444578531149e 0x1c8429e86490c72 0x181e04880010c6a 0x43c08b834f10d5)) (q (w 0x253c2988a4f0ac2 0x181c4c2817b0c82 0x24431a87210a7a 0xa8c30285d50002) (w 0x16344d745618bb2 0x1766384853d0aa6 0x222a302c08d1491 0x279c0d4858d14fa)))) (q (q (q (w 0x1c2429e85fd135e 0x17f62b0868f0e32 0x1d42fe877111f5 0x181e2e282ee8bfb) (w 0x185e4d785a70b5a 0x1a3c38c872f0a6d 0x23414e80968a6f 0x11042cf89f5080a)) (q (w 0x16b42d8853701e6 0x185c32089af0b4e 0x244000853d0ab6 0x17f42ea82a30ac2) (w 0x22435b829e812f 0xde436882f5030a 0x23fc32088f50a62 0x1a3c15185fd012e))) (q (q (w 0x100400086350ac2 0x21b2044c09100ea 0x176204bc86b0c72 0x2241088407086a) (w 0x50a044c0910ac2 0x61638d81cb17ce 0xa76324863912a1 0xa744a786411309)) (q (w 0x5c0088432853b 0x1bc45a429f802a 0xabc21283150c8a 0x43c08c8113003e) (w 0x439081450296 0x155c2aa84d703e6 0x145d287090a7a 0x33d40a2810f046a))))))))) (q (q (q (q (q (q (q (q (w 0x7140008ba70902 0x16e43228070800b 0x3a45d2806f86c6 0x1cec00280db01de) (w 0x4510809100ea 0x2eac11140058112 0x191467a88b480e3 0x33d40bd41138002)) (q (w 0x1426e85c70226 0x2240008a2100e2 0x1cec037400580ea 0x3bc5d280e901b6) (w 0x22404880051442 0x191444a40058002 0x10d4649406f911a 0x431a8a1f0a2e))) (q (q (w 0x1bfc191825e8227 0x46611a858106ae 0xdac1378271054a 0x2340388635046a) (w 0x2240488001174e 0x1dc44c04005800a 0x18fc47f417b8ede 0x2240bd41f3920a)) (q (w 0x25fc35e422380ea 0x14f4002809104bf 0x33d44e942a38e42 0xc3a157c08900ea) (w 0x23425385210a4e 0x255c15788730aea 0x24c411180910c6a 0x2241518a1f086a)))) (q (q (q (w 0x240c03a42af8002 0x2f4a187c0010c7e 0x11fc1568c6503b6 0x128c0898521021e) (w 0xdac2ba808d094e 0x18fc4a8830f10da 0x156c50f8435055e 0x24c411180910c6a)) (q (w 0x44e00080890546 0x168c43681db0905 0x3cc15f863f12a2 0x7cc08980db01de) (w 0x90c00082a31262 0x44e11180890122 0x614117835506ad 0xc74108860d0ea2))) (q (q (w 0x2afc2af83cf06c6 0x24431a87090a7a 0x6160008113000a 0x76e4ab863f12a1) (w 0x61c43980e90309 0x12cc151893112ae 0x22400281130ede 0x1600080750122)) (q (w 0x24da03ac1ff04fd 0x1c5405b8331040a 0x2461f783da8113 0x26f2089c1dd0325) (w 0xe9c0da41858772 0x64e18a835e830f 0x233a111c23b0285 0xa8e341827f8c96))))) (q (q (q (q (w 0xab62d385ad08ad 0xabe219842f13bd 0x287215fc1c11999 0x12fc2e9430f8352) (w 0x48c03943558976 0x4840b2407386d6 0xcc418c8be882cb 0x13644f383950666)) (q (w 0x7fc43c82290d06 0x8a638580051506 0x105a1bcc2d70cf5 0x140436b43a78772) (w 0x101e34183ba879f 0x294a20bc50508f5 0x1062241c373011a 0x9c2259c30706e6))) (q (q (w 0x22e11781ed0116 0x135e183836d0831 0xd1e1b68209068d 0x13661e481210579) (w 0xa9e34b82a70dad 0xfea28bc0e70295 0xfee35489a10dd2 0x1d520edc93103b5)) (q (w 0x7fc43c868309b2 0x23da290c8dd0e5e 0xe9c4b085210812 0x18944b04521800a) (w 0x1a0c34b887913de 0x12dc3548ac48aaf 0x25843588ac48ac3 0x148600285210ac2)))) (q (q (q (w 0x158618384d90959 0x1db448789670a42 0x25244ae80050ee2 0x115a290c00512be) (w 0x1d4c34a859f8b7a 0x168e2e282ad0e5e 0x3c62be80f10ac9 0x12dc14786a90d06)) (q (w 0x171415689610cda 0x2e6c2d189bb03fe 0x257c46e85211292 0x14b4153428f800a) (w 0x16f434b84570aca 0xab414786b10afa 0xa3e00285210b8a 0x10ac2ae84850495))) (q (q (w 0x17ec0a186e906ee 0x159434186a110be 0x7fc4b083b90d7e 0x115c35488f7096e) (w 0x16f456888a7138a 0x2441f785c7055a 0xa3c4b3876f121e 0x1c84290896311ba)) (q (w 0x2e6c4af89490c92 0x14b422b424b800a 0x1a5c17f85bd0dae 0x258425b86a90afa) (w 0x26e002809b0b8a 0x219406d8507114d 0x63c0b18887004e 0x9e002849506da)))))) (q (q (q (q (q (w 0x21944e284db11ed 0x229c5178887055a 0x171c1ba837f0122 0x26c4b3876f121e) (w 0x144af89490496 0x2a7a04dc5210baa 0x13645a0416381b6 0x1db448789670e5e)) (q (w 0x2574002809b0ee2 0x1714156418f800a 0x1a6c22b424b935e 0x24415685bd0ea6) (w 0x26c147c7190e5e 0x259a153c005031e 0xa9c487876f0496 0x26e0c7809b000a))) (q (q (w 0xf720c7c373076d 0x894423835f021e 0x15940e38b6b074a 0xda437b855710ca) (w 0xf7c354822903fe 0x102426c8ad111ee 0x2e44b0809107de 0x1c843b6864b12ce)) (q (w 0x257404d84810ab6 0x2e6002895f11ba 0x259c1df82bd0805 0x26c05c895d0eda) (w 0x39c19840b9800a 0x141ca81a9110e 0x2e4055422983fe 0x259a05cc00512ba)))) (q (q (q (w 0x2e44ae876d0ac2 0x144ae80ab000a 0x159434a84568157 0x24426c82ad0b7a) (w 0x167a05cc0ab000a 0x12044e481e71646 0xf2c0b1424b8baa 0x136c443807503c2)) (q (w 0x229c4e2886511ee 0x2442e382ad0496 0x237404d895f0c8e 0x1405c89670156) (w 0x2e60558005051e 0x348c112815106bd 0x32b436b87610a32 0xbac34a856507aa))) (q (q (w 0x7942de884708ae 0x243c46e801d13e6 0x26ec38d86f70a62 0x18542e282ad0b46) (w 0x21e41148a36803b 0xab404d801d10ca 0x168c4dd81ff0b8a 0x2e4487876f12ce)) (q (w 0x144af88dd0156 0x1ac45448580803b 0x744b0865b0c4a 0x26c3b789670a62) (w 0x1405c890f0156 0x1b4435b82ac803b 0x26dc4d785310cc2 0x17cc39d876f12ce))))) (q (q (q (q (w 0x1405c890f003a 0x4200ec0ab0136 0x5462e280b98b7a 0x136c432836b0b1d) (w 0x1a542b281a9110e 0x229c15685bd08ae 0x142ad85c70b8a 0x26e00e809b0156)) (q (w 0x2ac04d89bb0b45 0x136c443409b800a 0x2194231837f114e 0x743b7890f031e) (w 0x720b1c0050156 0x23da013c0ab004e 0x1dbc487802702c6 0x9e002809b12ce))) (q (q (w 0x21e204dc1e702c1 0x49a055c5650d06 0x8fc1ab412786d2 0x18e0318ad282c3) (w 0x263a0b1c76f132d 0x303a0c7c675096e 0x12dc5ba87c3058a 0x21c415418f831e)) (q (w 0x18e448a41e580fa 0x18fc44a4229922e 0x190447a424b911e 0xf9441d428f91fe) (w 0x39c01442a78956 0x148c29480108053 0xb16032843e855b 0xbae22f85450d0d)))) (q (q (q (w 0x131a1bbc3e51599 0x4621dbc23506c6 0x30c44b843d586d6 0x239c4c7899712a6) (w 0xf7e09689e287bb 0x1db4201c5c312f9 0x18ac54381428813 0x1be439a87370b6a)) (q (w 0xfbc35882830ec6 0x254c42b89868857 0x265c2eb864f0c8a 0x25c42048996887f) (w 0x239c32989528813 0x10fc3588bbd01ba 0x248c0be841881bb 0xfbc20483610506))) (q (q (w 0x3bc4b1443f931e 0x2ec1a24463828a 0xc7411a820f06c6 0x58c08f82c28177) (w 0x2ddc48c85c312fa 0x25f208fc971131e 0x58e48c85c30ee2 0x7fc258436392e2)) (q (w 0x10242158655130e 0x140a1b1c98f06c6 0x6c40a244b18876 0x36c087812d10de) (w 0x36c2798890896f 0x21bc4078b61020a 0x43c09681330276 0x2f448c44c7863a))))))) (q (q (q (q (q (q (w 0x22c4263836106a6 0x25c44c3811f0272 0x239c5dd8408817b 0x2f4480870b06c6) (w 0x263c4c385ef01ba 0x197421540bd92e2 0x239c0b1898f0812 0x2f4383897106c6)) (q (w 0x192c32483dc81bb 0x239a1a9c0bd0c8a 0x25f402e80430176 0x5142e1814901b6) (w 0x22c4437880f035e 0x4e409681330276 0x10fc08f8919021e 0x17cc1a980dd1202))) (q (q (w 0x2ee4c78971017a 0x25c205ec1b108c5 0x94c1ff40dd8ad2 0xfbc568809106ba) (w 0x1c643b8811f9232 0xd8e30a83538586 0x1ebc05e81110ef1 0x11c4e8822b1162)) (q (w 0x239c1f883430162 0x19cc43c820503fe 0x1c7c49c867504fa 0x8ae31c85c312fa) (w 0x9f618e8d3906b5 0xd8c4c3822b1202 0x170c4be867501ba 0x9f206ec9710176)))) (q (q (q (w 0x1164631422b8cea 0x7fc47383f10162 0x18e4115890110f2 0x2c638f86750ce6) (w 0x18540588353130d 0x4e426388b08163 0x22c408780bd1202 0xb3c16140bd8272)) (q (w 0x22c402184b711ce 0x4cc09d880f0272 0x12145f4422b92e2 0x52402d83f10082) (w 0x24040a280ef01be 0x261c38386390456 0x4e445881b1017a 0x25f406e80b1021e))) (q (q (w 0x19d4257871f0b86 0x261a02dc0bb12e2 0x24044738b410776 0x265c1b0836709b2) (w 0x1cbc3b8876d1232 0x16c05d86730586 0x16e4b8840310de 0x47a058c36902c5)) (q (w 0x4b43b889190f52 0x2c620180b10c2a 0x2c42e182c312f9 0x16e4b880bb00b6) (w 0x1552058c6b31711 0x1ba42ae40bb94b2 0x34cc19940bd89ee 0x1dbc4ba40dd849e))))) (q (q (q (q (w 0xe8c45e40df9222 0xd9c514411f81e6 0x1bb418c814c82c7 0x8ae1e48564829b) (w 0x1447c427d8d2e 0x1441242c391ee 0x61e1ca8186859f 0xd5a199c0cd16ed)) (q (w 0x106427c83110efa 0xc741e282170242 0xa661b082990192 0xc4601385c312b5) (w 0xd9c2078a290369 0xd8e21d8c4c86a7 0xd4a0cec5c30339 0x68c074819d154e))) (q (q (w 0x219c1bf83751112 0x67618880050b86 0x36c0778c4311f1 0xa6428743bb800a) (w 0x67438d80c9078a 0x25b41858cd28533 0x18d4328864b12ea 0x22240c389e687bb)) (q (w 0x237c47c89291312 0x24437041878e32 0x16f40c3869b07ff 0xf447c871700b6) (w 0xeec14c814b028a 0xc44002819d10ce 0x16f42d683fe830f 0x25b403a8311000a)))) (q (q (q (w 0x252c29983dd030e 0x52c033806d1092 0x219c1dd819d11be 0xc44002829911f2) (w 0x6942e388a8830f 0x1443389891112 0x25b20c3c1870622 0x1b8434d83dd84fe)) (q (w 0x67446f85bd0122 0xa6447c88670776 0x61c3418311000a 0x17bc1118632830f) (w 0x36c6218a94833b 0xa660338d148447 0x15420c3c5c3030d 0x115a0c3c18703ce))) (q (q (w 0x23c2188c6e1000a 0x7a406043bb882e 0x23c402c80308183 0xf400f842880b3) (w 0x5140a585590aaa 0xfc0208622803f 0x9da01ec19b0292 0xc8c10340418646)) (q (w 0x124c04182ae840f 0x1cc1b5823504de 0xabe002895c84df 0xffe2e685c905c9) (w 0x1222201c0011049 0x1dda204c4f708ba 0x1a6c308443f8e12 0x118e3978b4088bb)))))) (q (q (q (q (q (w 0x100a242c5410aa9 0x3bc29d44af8c9e 0x131e0e08cdc896f 0x13ce18e871b1699) (w 0x38607080ed0f01 0x130c2e1876d1969 0x100a076c4bd0992 0x130c07686e10ca2)) (q (w 0x2a201c4c9097a 0x204c21780010c7e 0x3b437088250806 0x12bc26184bd0992) (w 0x130c25e80ed0dc2 0xf5c308400b8992 0xd8419e8b7687af 0x4a4416433d863a))) (q (q (w 0x10ec4ad44038246 0x28f2257c5d51396 0x102a27cccb101e6 0xa362f5828d1866) (w 0x102e38985e10aa5 0x194030872305d5 0xd2440481de80c3 0x2c623b80b080cb)) (q (w 0x77e3ba83230285 0x62175c4df0dad 0xd9c11a84ab0646 0x39c1d6833089bf) (w 0x141e329830c8a07 0xe42224c4d10891 0xc1c13543918a22 0x149c53044d186da)))) (q (q (q (w 0xb0622782c1094e 0x143e56c86ed1701 0x1b6a189c6990625 0x15b2290c6910cc6) (w 0x13841724523824a 0x2f32172c5850a02 0x4cc46c452780da 0x11641f845338276)) (q (w 0x154e1828a668a83 0x10622abc1810839 0x2f0c1bd455d8082 0x1ad40b7456983b2) (w 0x10aa0b7c181078e 0x432188ff0c6a 0xa0c45183fe8b1f 0x168e2e188fa8b3f))) (q (q (w 0x170c129814111f5 0xfbc09683590dee 0x94e2c788f906d2 0x10a427bc4f70bb5) (w 0x10fc2c6805f0dd2 0x88c2b2887d0296 0x241c15e869508aa 0x133c0d88c350ece)) (q (w 0x173c1ff88fb113a 0x163c47c89010b86 0x1c7c129885b0c86 0x23ea02fc8ff07de) (w 0x11540a042238ece 0xffc47d852710fa 0x23d4129885b0b86 0x163c47c805f0b3e))))) (q (q (q (q (w 0x5062948c5e80bf 0x94e47a864f1209 0xaf647c800111ed 0x10a6478805908f5) (w 0x23ea21fc769120d 0xefc1ed458f8eda 0xf6e096879c877f 0x167e161876d0b45)) (q (w 0x13c22dac5c30585 0x33622dcc44d013e 0xb0a2e9c8d30cce 0x17c2e945a38b46) (w 0x23dc3cb859f120a 0xb0c1ff85290d2a 0x167e2d1859f120a 0x2c22e9c30b1989))) (q (q (w 0x13643cb40b18caa 0xb0c1ff86950aca 0x1b5a2ebc5b511f6 0x234c25983070ec2) (w 0x1dc4477805f09b2 0xb9416183ff0d2a 0x16d447d85d711ee 0xc94099835a85cb)) (q (w 0x2214080886287ff 0x13d405e45d791ea 0x4a40918824817b 0x18c461e835e8bb3) (w 0x178632e82350c26 0x5a41af80ad0341 0x39c44440ad8646 0x63a0b4c8f910ce)))) (q (q (q (w 0x4543bd418f8c2a 0x11d43ae41a18222 0x17f62c080d68bf7 0x8ec44c82d906bd) (w 0xd7c1c385fc85b3 0xa1c38e831d0bde 0x17f606a85490df6 0xc741c383510691)) (q (w 0x1a940aa801686a3 0x183c30584e908a6 0x35c4d283bd0676 0xa1c007871d0bde) (w 0x152c06a85490df6 0x3541a885fc81ab 0xc740dc871d019e 0xa1c145871d0bde))) (q (q (w 0x328439a801681ab 0xd3406781d50e06 0x183c30584e90562 0x17bc11d8143042e) (w 0x35e06a871d063a 0x33c1af875f0e05 0x18b438e831d019a 0xd32067c5ef01ae)) (q (w 0x1c7410b860b0562 0x35c213814281af 0xc742f780d5019e 0x50c2a6838c819f) (w 0x75434984c5069a 0x86c22d860b08f6 0x50a06ac71d001a 0x35c1a686a5077a)))))))) (q (q (q (q (q (q (w 0x183c30581d508a2 0x10bc10d845b01aa 0x18b43158899047e 0x33c38e831d0bde) (w 0x16942fd845281ab 0x1a940bc860b0436 0x2a34381854d097e 0x33c38e831d0bde)) (q (w 0x5e606a86b10ade 0xd40ea85fb0859 0x17bc10b80d70c1e 0x35e067871d063a) (w 0x116c23d417982f2 0xb643178057085e 0x17bc0bc823b0d82 0x35606a80cf063a))) (q (q (w 0x20aa0bcc71d18ed 0x1b4659400b8016 0xac623c875c8373 0x441de86b30d49) (w 0x1694228834d0c16 0x1c742f7842d006a 0x3b4358882a85b3 0x1ce416c860f0436)) (q (w 0x18ac11d80d70286 0x33c38e831d0c5e 0xb662f780d50562 0x8ec0ba874d0d49) (w 0x1ce42a381430e06 0x754228834d0022 0x10bc10d860f0c16 0x33c38e831d01ae)))) (q (q (q (w 0x11dc23885ef0562 0x11aa067c0d505b2 0x152438184770e6a 0x33c32a8479085e) (w 0x35638e85ef063a 0x2d3206bc69f0b01 0x12fc06a41758a92 0x2a3410b861081ab)) (q (w 0x35400b80d707fa 0x1c0c43981b9086a 0x4cc2a4836506be 0xc742f7842f07fe) (w 0x11e431384590e3a 0x255c32c88eb08ee 0x35606786570caa 0x4c40878c831169))) (q (q (w 0x151c00840d786be 0x1604464869f0e06 0x10d430880d707fa 0x1c7418e85ef0372) (w 0x86c23b862708b2 0x21cc32b895700da 0x196432a88eb08da 0xecc48e40d7819e)) (q (w 0x189c32a831d01ae 0x151c53d40d7819e 0x44228845c8263 0x35606b80d483ab) (w 0x35e38e821b03a9 0x4c406b817501d9 0x11e438e831d0bde 0x33fa06bc0d508ee))))) (q (q (q (q (w 0x189c18e835706c2 0x3b606a80d7019e 0x1c7410d84510c21 0x35406b8cfe8263) (w 0x1a7c05082b481ab 0xffc163817d042e 0xd841f581210536 0x3b406a871d063a)) (q (w 0x1842050c0cf0c4e 0x151c3c340d58b82 0x1e1c00b40d78022 0x10ba076c31d0a92) (w 0x17bc05080ed01ae 0x11dc23c871d063a 0xd6c1f6813c8143 0xc741b08357162a))) (q (q (w 0x34ec2a1856281af 0x14443ea87df0f72 0x111401284490a2a 0x1c8417681b90a0e) (w 0x4840668ab8804b 0xd8406b835706b6 0xc744328025121e 0x256c492896308b2)) (q (w 0xd942ec835a804b 0x23744a4802508da 0x18d438e831d0be6 0x33c31386590cae) (w 0xcac16340258142 0x3b618e846d06ca 0x5d618e8ab90b01 0x4145e2803507ad)))) (q (q (q (w 0x33406b842f0436 0x131461f870302ea 0xd5c58a835b08f6 0x195c38e831d0bde) (w 0x284067862701da 0x1b40dd814a81af 0x219c488894b1112 0x219a0bac00111be)) (q (w 0x5d6000817517fa 0x1c7419d83d101a9 0x219c186894a81ab 0x2444176800111be) (w 0x195c31a800111be 0x195c61e41d58cb2 0x3541a6429b819e 0x114c0ba871d01fa))) (q (q (w 0x3c009847b0976 0xaa415980be81ab 0x22a422283f70a1a 0x160c0a58849035e) (w 0x219c488894b00da 0xd7c22c800111be 0x14c02680db0536 0x3540ba8105085e)) (q (w 0x28401280d706c2 0x195c32c862701da 0x19542f7831d0c6a 0x6e44a5404d819e) (w 0x10d400088df10ce 0x116438e804d0c22 0x189c07680a1004a 0x33c31a86570cb2)))))) (q (q (q (q (w 0xf342c0404d8bde 0x1c740ba804d069a 0x3b432c86570c6a 0x9406b83610142) (w 0x33c313829b06be 0x7dc0ea404d863a 0x9406b8361009a 0x284067862701da)) (q (w 0x259c0008974804b 0x18d40508025009b 0x672012c0cf0caa 0xed40be805396c6) (w 0xc741b08c1b1572 0x20e2050c0250e3a 0x85c5f240d58e6e 0x35e38e812102fa))) (q (q (w 0x3b667f8b8d1239 0xd840b08b6301ad 0x17bc11f8633063a 0x170c48940fd804a) (w 0x5ea082c76f0eda 0x37c082891d0b86 0x2c0668164820b 0x32407e821b042e)) (q (w 0x7408283611886 0x7606786550cb2 0xd844d28b6701ad 0x5f41e08052820b) (w 0x3340058bc5076a 0xd8405080fd020a 0x33c32a871d063a 0x740764025804a)))) (q (q (q (w 0x7601280cf0caa 0x9646e800511bd 0x14e42581b31155 0x2e4a004c00909e1) (w 0x662050c9670882 0x32ac1ae82710646 0x197c137836b011a 0x1a8411540cf846a)) (q (w 0xd0468c83f081fb 0x320c47741058e3e 0x5d62fb82ba82c3 0x58a0ccc12d0805) (w 0x1c64140416387d6 0x6ce1e08346833b 0x12ba0a0c6610281 0x152429141d58ae2))) (q (q (w 0x35e1f580d68457 0x352140c71306c5 0x1c8c05e40d58df2 0xa6e21d840a817b) (w 0xb02158c0590775 0x1b403042bb810e 0xf631c803c80c3 0xb064ac86411329)) (q (w 0xb1e4ca86391319 0xf9409082a10da9 0x42a16cc235076e 0x2e04037410b866e) (w 0xaec07f8ba9174a 0xdcc692815f0216 0x18d429e8005011a 0x3fe0f385750002))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,76171182104311845520310405),(2,16979255381),(3,8523301086745326698628),(4,584374197137547174708000391333),(5,131951194325124),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,1040435979876712617),(14,15504023733),(15,2353021985120352418747715929972756),(16,7121289988698641997972),(17,40047658884367738124248332023035863209),(18,139102583586856),(19,2072663),(20,19275956037725488262696616445012549638),(23,9002961468658854166676),(24,132506655170726),(25,544759510679549850211432243333),(30,35667112162828185403334663),(32,132504104624305),(33,8412530502476195242009),(37,8449514115399096279176),(38,131955757547624),(40,15089819494548301324294),(41,8264852992934283845665),(44,132506655170695),(45,876630),(47,8892199937217837563945),(48,257522661627167865631523676169),(49,238713322386694149),(50,40546159962453105763689113651246317716),(55,1080989265364328476),(56,131956832239721),(57,127004935659667),(58,76472675126447617643716628),(59,123160135041180),(68,2150185501824687082370019671310342),(69,315819258963732817206088902115269482348696),(72,16980238529),(73,9297848146915528573052),(74,69823878770930478168055943),(75,1035953268822188056),(76,109407246131222),(77,8892344063958034227353),(80,623994321990539047947618615378),(82,8892199942722309013664),(83,981897982156013608),(84,19275834390316237638534209163440996356),(85,9335043396576060678180),(86,510088727061811315073701036176),(88,1085494519158989007),(89,5111761501465224958596606862622853),(90,12819341489),(91,454899300049461268),(92,123708884222085),(93,4280059002999605207060),(94,468430991934496847),(96,68009752068149049088393352),(97,72845344589573134576918664),(98,9335083948771768139872),(99,139104395632813),(100,139101174407332),(101,106114013405334),(103,1040442026183827606),(106,1130530513351966886),(107,125907034955957),(110,1293587518520403816936883628985798899234275332),(111,131955758202966),(112,14942245541958624911366),(113,6641575525653079162932),(114,65289669028073076425818245),(118,16913400000),(120,9335137999664952705244),(123,8301904131263621701780),(126,1139531665762689197),(127,4868335438649723012459464758059093),(130,110620845033842073299173446),(132,98966516727957),(134,69823878703367138647023751),(137,869295894964707473),(140,1044962119492403369),(141,68010047270111171421732997),(142,106115557138601),(143,382843356084346909),(144,12953575596),(147,106114617434265),(152,8707894651364148945029),(155,981897982156210240),(160,1085493418036633776),(161,12483674284),(163,4706088545150464936051577227116678),(166,2028451431934945550567630908325894),(168,15101165701),(169,4401797920247911455337558224027788),(170,1085494518957596873),(171,1139540462862049430),(176,58035080403572960555876360),(177,106114617516182),(178,1040437629144105110),(179,1139544860976062652),(180,7896017197252722999317),(183,5111763977345377460464585245327517),(185,139100905914525),(186,131956831748201),(187,8892344074404938121361),(188,8892375604550803300525),(189,16107962433),(190,106115557138606),(191,124807321944214),(192,106115557081245),(193,8301958157414907936913),(194,1139544861647274177),(195,16980385985),(196,9335083931726922555552),(199,2271884921785777626877429379833922),(200,76171219038349435975893196),(201,104464745938995),(202,132504104640672),(203,1085494518957662409),(204,84122774044758),(205,56631627014151),(206,9335097462319832735945),(208,14647012049144898576388),(212,139104395698333),(217,9002880402216092803241),(218,139101174472878),(219,711647912471830561),(220,328801260268757017),(223,9297920205609078169724),(227,1008927826928844958),(228,604184865318429931882050519172),(229,139100905971886),(230,869278299288141848),(233,8892199942722308792465),(234,8302012198407855849541),(237,131956832010345),(239,869295894830612630),(242,8855342471824217809008),(247,101167016542358),(248,567037293304356864596162691204),(249,1080990366486569012),(250,9335065929974206136480),(253,1085494516138713224),(256,8892362091551220162729),(259,106114886017169),(268,8707908163811694452869),(273,123157382930484),(275,15101165703),(276,1035953271506542656),(277,972895730300821651),(278,1324114368627269638),(280,1040433780048076967),(290,1085493418036633764),(291,132507124637873),(292,16980517039),(293,1080990364875956252),(294,105565196886068),(296,1139543209829400757),(297,1080973873812152372),(298,69520355926840925075423400),(301,101166613864598),(303,8523427179285132795986),(311,1044962118485704857),(315,132504104681649),(316,1040449724912705683),(317,1085473625417883808),(318,1139543211641413805),(319,486444288650321940),(320,3984965150914137202761),(321,132506654875825),(324,968378385838686361),(326,292185285143143903719422550048),(327,1035937877538447412),(328,139101174431904),(329,72846340947958439605567645),(330,1085491218207932573),(331,869295893823856785),(332,184664628830322705),(333,3837377681477190885412),(334,126459139653737),(335,124809201172684),(336,106115355779241),(337,1067408640581115924),(339,8560158546095726968968),(342,1085487370991116421),(343,139103254085719),(344,1085494519158980808),(348,1035953270701236276),(350,117659824619572),(351,328798508603850769),(352,1135033563357347945),(353,139102583685172),(354,3837377671030823395333),(355,1135033565236396137),(356,1035934029315375264),(357,869283249036984348),(359,1139490979067232343),(361,69822882502617717389164677),(364,8560329687830376128681),(366,8523427187534893187208),(367,14610298719827592028177),(368,563003285574426644),(369,2535563671855448907461402672087084),(370,1139543208956731444),(371,1135026966690889852),(372,106114214838422),(373,8892402629995449065648),(375,1035947774888738918),(376,8855162322339282550812),(379,1135013219036790836),(384,125359158239364),(391,139104395829405),(392,1139530566855147724),(393,8892375591354986004653),(397,1085494517078237350),(407,13691510880),(408,32988905898004),(409,106115020005523),(411,1013416031379857565),(412,1139543212245614780),(414,12953493639),(417,60480052568102),(418,846777897163456660),(421,3394583752918373408805),(423,94569342640278),(425,9334921799940307165334),(426,123159665287326),(440,106114214764697),(442,139101174309024),(443,1126006022332702874),(444,9335133496614678151335),(445,7121271971552024567961),(446,103907405889556),(447,123708011520157),(448,106115020169376),(449,8892344063958235553945),(450,869298644079419559),(453,8523301086745326813320),(456,20605326109423714648438051064108302364),(459,433311053604868139712348897324),(460,9003096601389706879145),(462,58336611337101117405700117),(463,1085493417432424617),(464,9335047910077265846336),(466,1085473625686139025),(467,1139544862318452929),(469,8892402623947866505385),(471,3837359656632179826705),(472,414377898519330836),(476,139103724642493),(479,139103590539457),(487,1085498367919382704),(489,1139548160047816861),(490,1044962118687072409),(493,118210453455001),(494,68916667410933452959457300),(495,1040449725517078681),(496,436871705521192977),(497,8264952076524132671509),(499,71637415128356456089854150),(500,9335151485721332916377),(504,4353927054535982620742),(509,1076417492459118665),(511,118209849376915),(514,8892344063958369771673),(515,1067409743314067497),(516,35667149065323535231688772),(518,454892702778163205),(523,117661167575174),(528,42041906573286160531265475046471565472),(529,9298244508218461790415),(530,30225949719762040749342724),(532,8892371100950370828488),(533,132506722296001),(534,108311694327940),(535,109411205955716),(536,116008275722372),(537,124804368744580),(539,8855247886883912065045),(540,4612154448320548937801),(542,60755311558116503454924933),(543,138550545227828),(544,810733705034899477),(547,130302598054029),(553,112163609419908),(554,1139543210634780829),(555,119860593524820),(560,1040437628338643091),(561,139104396026044),(562,1012666085185398941849200246788),(563,12027664488512367419398),(564,8892393616748611764393),(565,1080983771162443888),(567,76473450488741795584081960),(569,1026943871617933408),(574,1035941177416278150),(575,1035945575865442438),(577,8892235973167320187033),(578,522468140014272531),(579,97868078956694),(581,131956697530473),(582,131954818482281),(585,1044928033289609351),(586,1013416031178530973),(587,8707894637619850805385),(588,1080956280015495196),(589,1044931881915850887),(590,123158188236896),(594,1040457421158785193),(597,70124818818631641123307656),(598,106115489988777),(600,3837377684775725768740),(601,8892199942722308874393),(602,106115624247446),(603,3726625148993387438105),(604,15053020595190753755202),(606,112709740839044),(608,8781690634858912858263),(609,113809252466820),(611,292756517445337105),(612,120406322233476),(613,382838957635182617),(614,981897982156275784),(616,72846340790325854235574436),(617,132503634845865),(618,563005484866117705),(619,8892199942722308972713),(620,139104395731133),(621,391842306719981593),(622,1080989269927731296),(623,8560329687830778683528),(633,139103389237429),(635,292185285143130410514874228768),(636,4280027468456700321821),(638,1080956279747059736),(641,562979092895604761),(644,1080962877890568244),(645,1139543209829376169),(647,68725181423645),(651,238708374383042568),(652,3800484171886811750438),(654,262473817100029646078455365636),(655,2271892347914856037619194541916176),(656,8892362082205639770281),(659,3579051196402905620505),(661,7969916788280344584325),(665,968372886065676340),(667,76473450452639872719429652),(668,132504104542368),(669,3726625148993387438100),(672,7342335626572550955109),(674,463918595274121235),(680,139101174235289),(681,70124818809616195195641989),(683,7121298993149788815517),(684,50583239688212),(686,8892199942722308997299),(687,125906699329705),(688,139104395731113),(690,139104060407996),(692,869295894964707481),(699,76468284715779237832204329),(702,16980492460),(703,454910297112125460),(704,1564844),(709,4888645092304779284478619689754820),(711,123157382832180),(713,76473561187226685007274180),(714,1139548161054449852),(715,1035953273654026336),(717,85770296369245),(719,139101711269940),(721,139100301295668),(730,139103321882676),(732,71334740861516989435453573),(733,591805464962424588981524570308),(745,8892199942722308776081),(747,7379368705414207340568),(750,64987179224159200287596694),(752,8892402627246334394537),(758,126459139391593),(760,562997787881611289),(762,1035951070872674400),(765,1044962122311213191),(767,125357748715625),(770,596757224049510816075285299353),(771,1035951623984742502),(784,522468140417458244),(786,139104396042430),(788,131404995559591),(824,391835709247488007),(829,1139542662556663982),(837,13429788193594314162220),(851,1135037413527748780),(862,127008962560169),(866,1080995317645164718),(880,981902380337037398),(902,4612194981816908292169),(903,563007134804648013),(918,292763115253374996),(956,1769950938648330244),(957,1787965337157812228),(960,1823994134176776196),(961,139104060145843),(964,178283314408939000453610389508),(971,105565196656692),(972,65289927187903518518485139),(974,106114818711702),(978,131953475461172),(1004,328785314934104084),(1010,138552894521374),(1021,16913006689),(1025,3837359656632179695633),(1039,1026900988382969956),(1040,900800198816596040),(1042,80273342496852),(1043,864771401797632064),(1044,1134987379439861884),(1046,963850593599782998),(1047,1035908187637710950),(1051,711654512695975969),(1052,8523413684433733386406),(1053,104466155503782),(1057,981897982155882520),(1071,3984965149812410720297),(1072,684627416702812184),(1084,59380540940324),(1113,35667591764660558150385714),(1117,1085494517548261569),(1118,382843355748802580),(1119,1008886589873487968),(1121,3726625152843020312601),(1122,3984965149814021595204),(1123,76472970796818191319736488),(1132,810728206269186100),(1144,132506655170758),(1169,127006546526383),(1175,3837377668281373466665),(1183,1080925486777049109),(1215,109409326522450),(1235,6936804533563372576901),(1236,64877025206294),(1237,382835107532316694),(1239,139104396026076),(1240,4612208489316315996180),(1241,4279914870218672021529),(1246,139104597278908),(1249,139102986404021),(1250,139102986444981),(1253,977365238222078024),(1254,137455128600766),(1258,101167016435862),(1261,101715093749800),(1262,101709120864280),(1267,139104597409980),(1268,238707824627228694),(1273,8892344074403931488409),(1276,1031430430090764457),(1277,8892199942722308997289),(1286,1139548159779184797),(1287,1026940575633997924),(1296,1080989265095893016),(1300,855785096015585430),(1304,7895931627206777421888),(1305,72846340790327503502999688),(1306,725165861937872960),(1308,9335137999664684245200),(1310,522464290582978580),(1311,8523301086745796616327),(1312,8892402627796627202245),(1314,139104060407987),(1317,8560158544446727987336),(1320,7969862734086948462728),(1321,72845197092194933510815880),(1323,454896551270359060),(1326,2150190453584585897409895756611588),(1335,126457260343401),(1336,1126034062429536443),(1343,436895898602479645),(1345,463926291520200745),(1346,8412616123095850721344),(1348,1085498367650955437),(1350,16845750444),(1354,810733700538114069),(1357,869298093920936096),(1361,8412616116498780954676),(1362,8892402627794478932049),(1363,83015275585556),(1367,32988906012692),(1376,436899746691997728),(1378,16443621569),(1379,10134151238),(1381,68009493773195773224362132),(1383,81915763957782),(1384,16980492478),(1386,1040437078246555688),(1392,47834460315673),(1395,1085498367650930864),(1398,1085495067438293168),(1401,4612208482718910226452),(1404,963857191877664901),(1406,3837386660635610390535),(1412,711616575517696023),(1420,569517707998579925212902785177),(1421,6161744005855139651682),(1422,7969822193993922060423),(1426,69520245219349387025907865),(1428,522470889196527684),(1429,7969822190145161576581),(1434,1040435979876712623),(1436,106115221569702),(1437,846777897163235461),(1438,126457259827241),(1439,562997787881611284),(1440,1139548160853319868),(1442,5839167510),(1444,1022418282630906004),(1445,137451705606319),(1448,8892402626148500578480),(1456,8449437547608159715461),(1457,131403989008559),(1461,4353927054535982620710),(1467,12953493654),(1469,130854635815084),(1472,562996688168853533),(1473,1135011022027219100),(1475,15973466291),(1482,9298185943824139460677),(1484,562996688168656916),(1488,1085497268071956649),(1491,131956697792617),(1492,1135039062794535017),(1494,15302295669),(1495,1026930678283706420),(1496,1135032463845720169),(1498,1085494515803168934),(1499,810732055700734004),(1501,132506655146153),(1503,3837138962656105013265),(1504,454896551270432809),(1511,2542540875548331019047138395537585344434839625),(1512,1080994217999442085),(1519,9261364504478491115668),(1527,16913399905),(1531,137455128264879),(1537,328785314934104086),(1539,1035925232349929606),(1544,307042983687519092713074475052),(1545,1013430876934627488),(1550,16912228436),(1553,1135025313731870844),(1555,16980492481),(1556,1013427577728630870),(1558,118210385412126),(1562,382828510462550021),(1566,13423403159),(1568,869298644079050780),(1570,106115490054320),(1571,126458200121478),(1572,1085495069048963248),(1575,32038674249289998237229062),(1576,65289410719601851297374341),(1577,9335178535359395365025),(1578,1139548160853319900),(1605,8892393620598513279152),(1606,454914145604149268),(1610,238708374383042582),(1611,436895897662758932),(1614,8412679160296561352741),(1616,1044962122311262409),(1618,972895731106496665),(1623,9298059812248247607377),(1624,382841706011574301),(1626,1008926177124515936),(1629,9335137999664684048585),(1636,1139544861244301469),(1637,972895731106570390),(1645,702607724915138581),(1646,184665178586120209),(1647,968373436022988947),(1649,8892402629995650343087),(1653,968389931314954393),(1655,391830761847857172),(1659,1049465172316979241),(1665,414377899526103069),(1666,72846340934460285912645768),(1671,65289410679057909309161607),(1672,7969898764533436194951),(1680,968375086901149849),(1681,8486358059002610696360),(1682,7969822190145161552008),(1683,382835107062530056),(1685,108308070047764),(1687,71939609680750471044972631),(1689,2150190453584401461496005454520324),(1691,382843355748802585),(1696,8486371573100229017768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968465 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d401a80990945 0x574087815f0002 0x18ba01ac57503ce 0xd40058b1d00ae) (w 0x15d431a815d1a4a 0x5d424585ef03ce 0x267a01ac00101fe 0x126204cc8ed0ca2)) (q (w 0x2640ac80f91702 0x21403d800b0246 0x79c2ba853d006a 0x400280ff0a12) (w 0x740ba403586d2 0x2a03dc0010916 0x12c6928071012a 0x314403d808d1596))) (q (q (w 0x15d40f3803506de 0xcdc08340358002 0x1bcc317407b806a 0x12ac1da807b00ca) (w 0x1c423a8237147e 0x18d4005807d0096 0x2bca032c36d0002 0x2ea424a806f01d2)) (q (w 0x140f8807b9442 0xd4000853d0e12 0x1f6032801306da 0x14f4384800500f5) (w 0x18fc4ca407b8002 0x6cc0b18142812b 0x33403d871d13f2 0xd4032832100fa)))) (q (q (q (w 0x21c025807a80cb 0x422032c03500ca 0xd9c0328035066e 0x1f61bf844080f7) (w 0x92c31f8b811329 0x40f9837f0142 0x28629e8709000a 0x17ec21780d31671)) (q (w 0x17bc35e8007046a 0x19431a80a106ce 0x1ba003c001006a 0x1c5d48b3f06fe) (w 0x1401a806500fa 0x82c09040078002 0xc038838b09be 0x141b38007010e))) (q (q (w 0xe03d80010c6a 0x1d1c19a86710299 0x1d9447589410aaa 0x264240853d0e12) (w 0x142407785f3000a 0x13f40ba848b003a 0x3b401a80010006 0x2544cf4003800a)) (q (w 0x27e411884d0800f 0xd62f781790422 0x2634880090489 0x54008842f11e1) (w 0x1ac43684065802e 0x18d40aa80650d22 0x17bc00185310002 0x160441d406f8b7a))))) (q (q (q (q (w 0x134c130825700f7 0x112c1228141073e 0x16f400185c505ce 0x1bc4ca864311da) (w 0x29a03ec0050002 0x2b8445740958b8a 0x1bc436806f0b8e 0xa9412280a68143)) (q (w 0x2a2464586b705fe 0x322a069c5310d26 0xd7a076c69305fe 0x1284191835904ba) (w 0x311c2168143027a 0x171c11380170022 0x20ec26940f98b8a 0x9140a0825704c2))) (q (q (w 0x190c069853101f2 0x226a07cc2010c6a 0x160407c885915c2 0x18d42ad80d30b8e) (w 0x190c2de806f0006 0x162a050c0010142 0x4da069c44b0d22 0x25404d84050a0a)) (q (w 0x156c321876901a6 0xc29880010c6a 0x15d403e85bd00de 0x34c303407d8142) (w 0x16f4050857500fa 0x431a855b00de 0x108a037c0030a62 0x1bc0008635000a)))) (q (q (q (w 0xa4c20e407d8006 0x5f426b409583c2 0x254447850f11fe 0xb1c34c86b90242) (w 0xc1c36d83ab000a 0x431a806f0bda 0xbba04ac0030a62 0x1f603e80950b7a)) (q (w 0x25c00285f1058d 0xc03785ed0136 0xdfc44640958002 0x17b403e8639012a) (w 0x8a203ec06f0002 0x1bc163807d0ed2 0x23b203ec001000a 0x245204ac98d0c96))) (q (q (w 0x312414188d50c96 0x25e31a80950ed2 0xe0c3588a410321 0x25e2988635012e) (w 0x217404dc2831891 0x1404b88750ed2 0xc29880010c6a 0x18b2037c07d00de)) (q (w 0x25e37c8a8d059a 0x312404b85810ec5 0x14c400086350d62 0x2a2204bc07d0006) (w 0x14c403e80970d62 0xe00086350006 0x13340328649141d 0x16f454485250a5a)))))) (q (q (q (q (q (w 0x114a032c6350d62 0x1b6c292852d0172 0xa7417f8693073e 0x19631a806514de) (w 0x14841838769122d 0xa744ca82ef0a5a 0xac42ff407d94de 0x243204bc6b10bc2)) (q (w 0x14b429083070ed2 0x1f43208959099a 0x16f404b8a6f053a 0x142ad85810b8a) (w 0x196000800300ca 0x123429e872104bd 0xc03281db174e 0x4400540658002))) (q (q (w 0x129410881c880fb 0x23b204bc5ef0e3a 0x23d2050c9590ca6 0x7446940b9803a) (w 0x329205cc0b90ca6 0xd5a069c42f0862 0x244207cc3610242 0x26ca07fc90f00ca)) (q (w 0x82083c711075a 0xe640a1410b8206 0x5360bf8a29027b 0x4f637f83230279) (w 0x5361ac83230299 0x8444fc82a104d5 0x70c428415586da 0x5760de8c9482b3)))) (q (q (q (w 0x5e603285c312ed 0x3bc5a2810f05ed 0x275437b814c82ff 0xb1c32188ed06ce) (w 0xfbc45b842b132a 0x5fc0a2810f022e 0x1944c187fb17de 0xb9a08bc0010c6a)) (q (w 0x60435c8ae70b96 0xfd40e9830b0ba2 0x5341b38098829b 0x70c4288635052e) (w 0x6f444b81c5123e 0x260c08b81b1116e 0x96a08bc00100ca 0x24c249849b054a))) (q (q (w 0x1fec4c140939052 0x21d41b9814d80ca 0x1814003417f822e 0x64631a826f0582) (w 0x8340498073058d 0x1ce31a81910416 0xc1c0c8c21304e5 0x1c16381bf0126)) (q (w 0x1cc1a783d50246 0x40bf814d0c6a 0x23c2003c11710ea 0x254321899512fe) (w 0x400388ed0132 0x33ba003c53d0e42 0x196c23f407381de 0x1c0cb89768127))))) (q (q (q (q (w 0x17bc050809912d2 0x2544768643132a 0x25dc0038968812b 0x4ac09288288133) (w 0x53613d8bee8143 0xba0bfc6f117bd 0x16240b6402f8dea 0x5360a687fa8367)) (q (w 0x260c0bcc17912d1 0x4ac2b98d0e837b 0x5341b787fa8257 0x6f20a6c1791306) (w 0x32bc2ed41798ff6 0x6fe5bb8178837b 0xb9c28680e5195d 0x15ac2e485cd0bb6))) (q (q (w 0x25dc0df80a1029e 0x16640f181a3000e 0x260c4b481d9112e 0x2860a6817903ce) (w 0x25dc05085730379 0x16640f181a3000e 0x260c4b481d9112e 0x2860a6817903ce)) (q (w 0x396240813f0af5 0xd841e185f3179d 0x90c021896b03c2 0x23e406d864d0be6) (w 0x2444074888901de 0x5240228050829b 0x12e428f81c1098e 0x1c3c26a88c309ea)))) (q (q (q (w 0x1b421d864d0372 0x10c4b889290eca 0x1162f984b711f2 0x14660981f50dc1) (w 0x1564461853f0721 0x16c40bb89750afe 0x68c0dd88491112 0x24a4072814b098e)) (q (w 0x25ac036843b12e2 0x17cc25b88f90086 0x22220bbc04512ee 0x1c6c0bb80e91992) (w 0x10c4b5804512ee 0x1162f984b711f2 0x1cc4028414d829a 0x3943ec81a3141a))) (q (q (w 0x23e41e885b1029a 0x24420bbc977096e 0x16340284179808a 0x69445485590b7e) (w 0x10ec1e2814b0346 0x25ac0bb888900da 0x39425b88f90086 0x5e42f98977029a)) (q (w 0x230c28685e680a3 0x16342d0888903c2 0x25ac028843b0ab2 0x12dc47c85f30086) (w 0x534022891101ca 0x14611a82a6808b 0x39615984ef0d4d 0x53647c806511ed))))))) (q (q (q (q (q (q (w 0x241a0bbc76f11dd 0x5e63b2858f0b6a 0xb4a0d2cb631a45 0x1bdc09e41b98416) (w 0x1964106826e827b 0xba43d288ee8377 0x6f611a835b176a 0x125c047802d0431)) (q (w 0x9ac16e82fd0552 0x15c08c820d0376 0xb611a86bd0cb2 0x15e17d82bf11dd) (w 0x1244047caa311ed 0x23d4482851b175e 0x9ac32e81bd005a 0x1fc42d883f00ae))) (q (q (w 0x43c11a805d0106 0x5da02bc8f5037a 0x7ec134890505f6 0x58444e407f846a) (w 0x586192812f1672 0x15c5db88d910b6 0x8d403f805d0092 0x236202bc1bd021e)) (q (w 0x43c02e804902c2 0x23ba03fcbb710b6 0x7ec482876f095a 0x82c15582a500fe) (w 0x15e0de823500ae 0x1bfc1918c3d1071 0x8d402b85810032 0x2ce41264019837a)))) (q (q (q (w 0x4640dc88d9064a 0x167c32f810d120e 0x8d40de802d0032 0x23bc2cf843e8033) (w 0x5da016c01906ce 0x241400cc01906ce 0x17e4552848880af 0x23d42c082ff011e)) (q (w 0x17842f48bad11fa 0x1ac418d865d08b2 0xb411a80571776 0x17cc00c80e280af) (w 0x6630a823500ae 0x641298031175d 0xaf200cc02d046a 0xb600c88d30c96))) (q (q (w 0xaf2018c6550855 0x2a3453840578a12 0x10ac126407f8286 0x241c00c865700ae) (w 0x15e01688fd0586 0x23f402b80b90579 0x88a016c019005a 0x1dac47740578b86)) (q (w 0x2e60bc8904811f 0x170c47d805f011d 0x23dc05c8625120e 0x66016801911a6) (w 0x6600c83ef0f2d 0x23ec03285c311f1 0x241a00cc8f70032 0xb63b487710b46))))) (q (q (q (q (w 0x23e0b1813d06b1 0x53205cc0870321 0x48405c808f0a66 0xd9c31a828f01da) (w 0xae401688ef060e 0x6447f864311a6 0x234c02f88f68033 0x6402b82bc80bf)) (q (w 0x61c4838765120a 0x17a00cc02d11de 0x1db448389050ac2 0x23bc00c88fb0ece) (w 0x19746244019805a 0xce4463402d860e 0x17e1b7827a80af 0x107c12386cf0b75))) (q (q (w 0xc42047c3ef06d2 0x30a205cc5bd0b8a 0x61c4b540e38b8a 0x4362e286e081db) (w 0x37a08cc5a70b5a 0x25ac3b28977030e 0x1b8209ec9750eda 0x16b4368814d8d6e)) (q (w 0x315434785310b4e 0x18e4320896d1296 0x5320b0c72f0c6a 0x198451c85a70b5a) (w 0x536298872f18aa 0x22205cc5ad0171 0xe5400c828d01de 0x1d4c2b2803d0e36)))) (q (q (q (w 0xc444548695035e 0x171443385bd0b8e 0x25b42f580b913e6 0x24a44b8895b029a) (w 0xf60b0871f0e5e 0x304429f88b30c41 0x22f42048203065a 0x10ec14084b105ca)) (q (w 0x256c2bd871b072a 0x1a542f387530aca 0x24a437084cf0a5a 0x252c397873b0d8e) (w 0x17142de896d0bd6 0x1c7c4b68707007a 0x1b5a01ec11902c2 0x46462a4089816a))) (q (q (w 0x2242b240b98e5e 0x14b42d680898d2a 0x16f435885c50dc2 0x2e401e896f0c4a) (w 0xf609e81871222 0x217c02fc05f0031 0x252c4ad843b0af6 0x1b5c2ff88df0d06)) (q (w 0x1ac414188bb005a 0x46629685e712da 0x32740a6c1950031 0x1a0c43c853902ef) (w 0x5dc43c417992da 0xb7c424417792da 0x2bf404e80dd0ef6 0x13c4433816901d6)))))) (q (q (q (q (q (w 0x75418c83170662 0x2a0c5e08c9d086a 0x1d1434481950032 0x24a44b888df02ee) (w 0x25bc0bc896d0c72 0x244429685e70232 0xf44bb87050ed2 0x244409e8539027a)) (q (w 0x38c01e89770ed2 0x16bc2d4810c813b 0x222407983b081bb 0x32744ad858d01ba) (w 0x1da4488809d0a72 0x53409e803d12ee 0x25dc3b48911027a 0x2d4420b409d807a))) (q (q (w 0x1ac414188f100b2 0x107c0208b2481bb 0x6b4454404186d2 0x212403385c70296) (w 0x13ec1cb40eb8616 0x164430f86230302 0x155469988890b3a 0x1bb40fc81fd1702)) (q (w 0x2abc19884cb0dd6 0x3bc075841d072a 0x1c7c321804110ce 0xc400c88df12de) (w 0x25c40ca83ef0a72 0x2744ad87051252 0xf44bb87691222 0x5f400c4031827a)))) (q (q (q (w 0xc2c5df8848807b 0x2d0420e8c9d05b6 0xd8443384d90032 0x237c32182910aa2) (w 0xfbc312896f0e5e 0x1d9c488897706ea 0x4f4018896b0ee2 0x1364055896e8063)) (q (w 0xfbc2b08625193a 0x26bc4b689c50032 0x1d3c1e781c68083 0xe9c358828307ea) (w 0x3cc646409d8c4a 0x1e2428985da8157 0x5a466e884881d7 0xe940e78d4110ce))) (q (q (w 0x1d8c0e386b903a2 0x158404888df09b2 0x1cbc020809d07de 0x10601881a3030e) (w 0x1044ba876d01d9 0x14c432d809a8083 0x2764fc80188137 0x5a2011c5310045)) (q (w 0x5240a5810f16ee 0x3b643388df00ce 0x1b8427485e30045 0xc1c234866715da) (w 0x100451881a301da 0x21240f0876512ea 0x16f430a803103d2 0x1044bb876712d6))))) (q (q (q (q (w 0x4740b4814a8047 0x1a40768307095a 0x25d40d180231296 0x28c443381e10eca) (w 0x25ac0f488490802 0xc402089770ece 0x237c022895a8047 0x25b42f2894b005a)) (q (w 0x8c4b780dd0136 0x25ac518897510ce 0x1044bb87670eca 0x222011c0310802) (w 0x171437085e50bbe 0x11631285bd0d62 0x3cc05c8c9d0e59 0x2b4435c81731112))) (q (q (w 0x644ad8565016a 0x37c34a87530e36 0x1dc44b585ad0e5e 0x8c488876912ee) (w 0x2e42a0896c8113 0x1144b781610e3e 0x25ac3b489770062 0x8c06f89110ee2)) (q (w 0x252c21d84f881bb 0xc240f580dd080a 0x1ae40b988890112 0x2b442e380190d52) (w 0x1d4c4ad80b50e36 0x1cbc2d686950aca 0xc405c896d0e0e 0x1dc44b5876912ee)))) (q (q (q (w 0x38c01180df1222 0x8c488877112d6 0x169c2d686e08113 0x1ae40e58c5281bb) (w 0x6438d80c70afa 0x1dc44b580df0062 0x24443b489770e5e 0x256c45e80c78046)) (q (w 0x25b403a88de81c7 0x252c21d80e281db 0x1dc44b580b912da 0x37c488876912ee) (w 0x3b2071c95b0046 0x222407980e308d2 0x1a542b2839502e6 0x3744ad85bd0dc2))) (q (q (w 0x25bc0b080b90b8a 0x1da44bb8031008a 0x37c488877112d6 0x92406380890046) (w 0x244406f876912ee 0xf1400c40238046 0x1160138c1c8063 0x252044c59912d1)) (q (w 0xf6204ac2430ece 0x2b44142828b0226 0x69412a8d23059a 0x5ba05cc3ef06ae) (w 0x144b340c78822 0x37e275846a81bb 0x170c4ba806512cd 0x3b62e4801081c7)))))))) (q (q (q (q (q (q (q (w 0x1082086cbef1301 0x279c0c4872f09d6 0x2fbc38d83c5137a 0xefc2c280de8227) (w 0xe4a06fc9bd13ce 0x4660a18121151a 0x279c4e28bd10689 0xc741ed413d878a)) (q (w 0x3745f741498032 0x5240b4c97502c3 0x5be046804a8293 0x2d820bbc00112cd) (w 0x4ec099800b159e 0xc741b084b5021e 0x21cc0ba804d01ae 0xe140aa401d803a))) (q (q (w 0x742af866501af 0x5f420a808a803b 0x132045c3610786 0x292c07c404d87fe) (w 0xc741b0804d03ca 0x269c2a981ec82f3 0x4cc5bb4189841e 0x2c4b3800112ea)) (q (w 0x22c0bc82330312 0xd840c682d900e2 0x96419983448117 0x13631a8361009a) (w 0x6410780c917dd 0xcf400c40c99302 0x5e4064800a82f3 0x32408e804c8193)))) (q (q (q (w 0x640a4801d0116 0x1364ab89810346 0x13447581610085 0x640a48873003a) (w 0x760d1898112ae 0x213a026c71901bd 0x22e47581dd07c2 0x104c19a83150171)) (q (w 0x2e619483950772 0x1344c581ff0761 0x1664475870b0172 0x24fc045889512ce) (w 0x2fbc49f808b03da 0x2604439801d031a 0x33ac314856c8117 0x15cc1f78ad10196))) (q (q (w 0x2fbc06e8975025a 0x22e4c089570116 0x332c3628c2717dd 0x33c0b185731302) (w 0x1c043ce40b9825a 0x26040b4812d0172 0xc8c15084188173 0x58c0c083ef06b2)) (q (w 0x43c4d540c986ce 0x3260d180c9019f 0x68c1a9810f1929 0x7b41828bef095a) (w 0x6344b380c9112a 0x7404580b910e6 0x1a2a00ec98112ae 0x20543d7822d04ea))))) (q (q (q (q (w 0x6843bc827f049e 0x262c2458c3503fe 0x185420e804d05b6 0x1cec4a0867b036a) (w 0x133c1f7837511d6 0x3744ba85c908d6 0x13608a81110122 0x107418a8395155d)) (q (w 0xa1416882d7090e 0xfbc568810f009a 0x259c49f81b1028a 0x13600e8981021a) (w 0xc9413c85491631 0x4ac2ee8b2b0016 0x259a045c12d0ae6 0x25d4390810f1352))) (q (q (w 0x5d205cc3690116 0x10f40058233047e 0x429e8a7f112a 0xc944b3808b12ea) (w 0xda405c879d0196 0x26044ab804d10e6 0xb64038404d803a 0x5dc1b086350916)) (q (w 0x641b0811280e3 0x764c0801d009a 0x26040e8808b02d1 0x3744d88116809b) (w 0x173c4ba408b8e12 0x41c4cf80dd0173 0x2ddc4ea8019062a 0x32645a840105e2)))) (q (q (q (w 0x3244c0829117dd 0x32645a804d10e6 0x12e0f2804b00e1 0x23ac4b380950001) (w 0x22a025c0dd0096 0x1c64b38873086e 0x4e409789750096 0x22d44c0804d0192)) (q (w 0x7405c88b48097 0x12c1b0836900e2 0x764ab8981003a 0x142025c3610031) (w 0x72026c3670cbe 0x157412a405181c6 0x6454a8cda80e3 0x2560328b088117))) (q (q (w 0x11fa05cc3030625 0x12ec29884a10136 0x326226800d0056 0x23744af83ad14ad) (w 0xca40458065110e 0x198406482448117 0x31a064c0230116 0x36c4b0818b0cb6)) (q (w 0x257c0ff827f10f2 0xf7446f40c791ba 0x784063800301de 0x16e400486830007) (w 0xd9c06485af013e 0x170c04c844d0a62 0x51a004c329030e 0x343338087009a)))))) (q (q (q (q (q (w 0x322026c44d0976 0x14c40268009052a 0x260c385c30132 0x136432806f10cd) (w 0x21468280930235 0x113425d800d0aea 0x229c14c884680df 0x24e032809511ba)) (q (w 0x6540eb8af916ed 0x1bc02680090032 0x3bc1d840098b86 0x144004815080df) (w 0x222403288868013 0x1b840328456813f 0x170c2de85c5018f 0x32e09984bc8193))) (q (q (w 0x3764b7806512c1 0xa64424409b8136 0x24e04988a911be 0x294a060c30b0181) (w 0x134060809306ce 0x4d402a804f0092 0x12608785310252 0x64027c08b0045)) (q (w 0xc2c0c181950282 0x61c04c809303d2 0x11a42f183e68117 0xc1c33385210a72) (w 0x344066804d0116 0x12f423f8123025e 0x14c404d86150092 0x96a024c10f0976)))) (q (q (q (w 0x22e1b386670172 0x1b5c34180e50005 0xa5420e81810d72 0x6402781e10b5e) (w 0x26429883ef16ee 0x1462001c141030e 0xd7c46f896d044a 0x8741918095048a)) (q (w 0xc2c18182770126 0xfbc06e800305b6 0x1240458b770032 0x22ec04740939176) (w 0x79c2ba89f309ce 0x23e2988093009a 0x12f418184610481 0x3444093841f06ba))) (q (q (w 0xfb4045857506d2 0x2b4027409383ae 0xc0c13b821d048a 0x24c02680030616) (w 0xfb40eb81950032 0x61c04c808b011e 0x3242e180490976 0x252a001c0510012)) (q (w 0xc4a480650b86 0x261b48c448007 0xf24024c76712b1 0x2562004c3030012) (w 0x1c2026c76709b2 0xda4026804f8966 0x1a026c0090242 0x4b44a580050ece))))) (q (q (q (q (w 0xda400481648117 0xc4a6808b009a 0x2522004c94900a2 0x253c00c81ff00de) (w 0x1c446d8b4106c2 0x189426c85610e5e 0x253a026c86307de 0x26bc2b288db0546)) (q (w 0x15a045c4d90ac2 0x15e1b0850b078a 0x6404580ef1291 0x218c026858d00ae) (w 0x253402880090092 0x35c2af40098006 0x13605088748093 0x301a02bc2150215))) (q (q (w 0x22e20c84d70506 0xd540408133117d 0x198407286a7017e 0x23e29a86d90dae) (w 0x25ac049c00112b9 0x23c0f6812d012b 0x1ae449182d50bea 0xf040be811d082a)) (q (w 0x2ce40cf808b0786 0xfbc13d8b77067a 0x282047c31d06c2 0x204065409b8ece) (w 0x39435380bf06aa 0x14d436c86d70cc2 0x2ddc0cf809b03da 0xf041e1836104f6)))) (q (q (q (w 0xb5411c83b504ee 0x2ce4047817d05ae 0x2ce2040c31d06c2 0x2041f7833d0116) (w 0xd84004800300a2 0xd841288019063a 0x102004c0510032 0xabc4b54041804e)) (q (w 0x23e2c6806e8103 0x2cd204dc4510021 0x10c00c40ad87d6 0x1417080068087) (w 0x5c00a807c8173 0x3062d585b300fb 0x92064c3c30031 0x172423740258b9e))) (q (q (w 0x136404880410aca 0x1db43b388eb11da 0x29a066c58d0197 0x23b42d985ab0122) (w 0xfc2053c7670196 0x6ac074801f1582 0x277447185ed099e 0x1dc354889b0e3e)) (q (w 0x1c2447280711682 0x13643978ad1004a 0x23ac47688dd0c4a 0x239c3b687670196) (w 0x3341f785d50802 0x237200fc0a710f6 0x962e188df00ca 0x52a00fc01f11c2))))))) (q (q (q (q (q (q (w 0x7c46a407181de 0x7e01288e10ee2 0x9635c8ce30ec5 0x62053c1010031) (w 0xdbc00c40cb8642 0x9b419f8270819b 0x37e104801881af 0x62071c3490031)) (q (w 0xf0400c40e5876a 0x4061a2801881d3 0x6207dc0fb0031 0x1c6c00c41038206) (w 0x43638e80188217 0x62089c36d0031 0xc7400c4117841e 0x47618f80188237))) (q (q (w 0x62093c2110031 0x86c00c4129842e 0x4be194821c8257 0x62099c3290441) (w 0x292c00c413594a2 0x5265bb8018828f 0x620a8cb3b0031 0x2d8400c41618396)) (q (w 0x5965a4801882c7 0x620b4c3291705 0x271400c41759386 0x5f6620801882ef) (w 0x620c1c2510031 0x1e6400c418999be 0x42619481088317 0x620c6cc510031)))) (q (q (q (w 0xca41f140f781ee 0x65616480188323 0x620cfc3290881 0x8400c41a18702) (w 0x69627980188043 0x6201ac0350031 0x25c00c41318262 0x3e607c8018812f)) (q (w 0x620aac1550031 0x5fc00c40a18142 0xbe017801882ff 0x62024c0490031) (w 0x15c00c404d809a 0x22e045801880af 0x620b7c16f0031 0x35c00c413d827a))) (q (q (w 0x110c51e840c8033 0x18b4573829e81af 0x1cdc08e8702835f 0x146028891c836b) (w 0x28a0dcc76512cd 0x78c07484470262 0x8401c816503b2 0x4ac0c68085089e)) (q (w 0x140034131819a 0x1e38b80ba800b 0x112c34886610c11 0x5960cc81488177) (w 0x1b4a0c6c2f90831 0x13a05acad1016a 0x4844fd404f86d2 0x5660ac88748333))))) (q (q (q (q (w 0x244a0ddc1ad1155 0x1adc3b48aed048e 0x1cd405d8cb4837b 0x11c62740bb8df2) (w 0x6fe0798006808f 0x3cc65886ed0a6d 0x35e07a80d68383 0x7a07ac34b0535)) (q (w 0x45c08041c386e6 0x18ec14041138226 0x2741188154838b 0x30403b409d8cb2) (w 0x1c6448e8185077e 0x5561b98a328183 0x2262cd8089112d 0x2ca0e3cd031129))) (q (q (w 0x1d944c0409b8136 0x2843b186b90167 0x5fc018803d081e 0x3340af80370202) (w 0x60c09e40378206 0xab424f413d8216 0x72414d894c8393 0x1d944c0856b0b92)) (q (w 0x7dc08b897908e6 0x127c386894c8393 0x1afc4c0856b12f6 0x28c27287630d72) (w 0xe4074803d081e 0x16840e4810102fe 0x25e401b813d0142 0xb2c0f1813512ba)))) (q (q (q (w 0x40c066815b02be 0x9a4337809a806f 0xb5c35f86b90b92 0x7a01cc7630d86) (w 0x103c01c409b84e6 0x404018803d082a 0x4c40b1812b0dfa 0x40c066815f006e)) (q (w 0x107c0a7856c806f 0x1b0c35f82d108fa 0x3a401e81210ec6 0x544042802f02fe) (w 0x40c06680370056 0xbe02f80b28057 0x58c0fb829b12f1 0x1ae43b186fd02fe))) (q (q (w 0x7c32987651302 0x48401e8103019a 0x32444585a101d2 0xb5c3b140378142) (w 0x20c179826902fe 0xf40908037022e 0xde08180cd01d2 0x15c09080cd0835)) (q (w 0xb2c2d0829a8073 0x4ac4bc84730072 0xdc010811303ee 0x8201bc1030142) (w 0xdc018813d0256 0xac4e58103019a 0x8c2e1802312ba 0x7c01a881e8057)))))) (q (q (q (q (q (w 0x19043298649105e 0x2a01ac00b0c6a 0x3340f3818b00be 0xc407140378ae2) (w 0xbc05040398216 0x22fc07d80cb0072 0x8c0158037019a 0x15e07281b2805f)) (q (w 0x33410f81990165 0x17240b640858042 0x38c0868085050e 0xbc51a81d100ae) (w 0xe405081890802 0xdc45f80fb0196 0xae066802b0046 0x42c018816702ed))) (q (q (w 0xac0068164805f 0x1da01bc7670057 0x42c0bb802f07d2 0x175406680370142) (w 0x1d9c050402b8056 0x1bc437e80e2806f 0x1d943b3898080af 0x11cc06f8198810b)) (q (w 0xdc4c0895d0002 0x1d94051c02b019a 0xe4050802101ee 0xe606680e3021a) (w 0x4840a18b4b0831 0x2cc09480a28167 0x33402b86c70306 0xe408e802101ee)))) (q (q (q (w 0x32632880928147 0x47406680570165 0x21405040398072 0x33401c8129027a) (w 0x86051802101ee 0x212a01cc6510001 0x20dc455888b034e 0x17d4024859680af)) (q (w 0x2b4024c0010c6a 0x334015895d007a 0xda042c11b0042 0xc604280210062) (w 0xf405681a10329 0x8408d803103ce 0x17c0dc4021819a 0xac03281870142))) (q (q (w 0xbc03b403183ce 0x29c3b280a102ee 0x120400480210062 0xac022895c806f) (w 0x49c0aa40318062 0x76c14e8a6f00f2 0xac41080010c6a 0x185401080fb0206)) (q (w 0x43208031006e 0x261201bc02b0062 0x55400c8127046e 0x1e401b8021060e) (w 0x76c04b8ba68033 0x194c01a801f0032 0x3ec08184810c92 0x223200cc6350042))))) (q (q (q (q (w 0x29c06d809d1732 0x51c002853d0042 0xac01c801f00f2 0x76c0b78984806b) (w 0xe4322801f006a 0x3ec081800b003a 0x19431a80370042 0x25ea00ec0190056)) (q (w 0x19400280370ece 0x8dc24140358056 0x2e44788472806f 0x8406d8475006e) (w 0x7401a802b00ca 0x745cc85d6803b 0x14f401080db027e 0x660158019000a))) (q (q (w 0x19400c80b9117d 0x8407d810301b6 0xc401580010056 0xa0c27f86d88003) (w 0x195447886b10852 0x19545738cb48033 0x138436b401d8162 0xae2e68cb48043)) (q (w 0xa0c5d0802d09c6 0x2b401e402d8b92 0x7b2018c04b0832 0xd620f8359025a) (w 0xd41b4851710d1 0xd61e3888b00ae 0xda4099803303d9 0xd420e8419056a)))) (q (q (q (w 0x1394297884b00d6 0x7c34c86d709c2 0x8ec260835e8067 0x1cdc018803300fe) (w 0x1bc437c86fb0dfa 0x2534141801d0ec6 0xb42e68cb51176 0xfbc2e786b10b92)) (q (w 0x6465080ba803b 0x1be4378801d0caa 0x6635883ef0ec6 0x2b9c62485011969) (w 0xfbc3b187350506 0x11cc049402d8d62 0x197400e896b0032 0x13843684019805a))) (q (q (w 0xc61b48288805b 0x24ba019c19112b9 0x10ec29d854f01ea 0x7c32580358aee) (w 0xe629d801e806f 0x1072022c3030569 0x6dc02940578242 0x17e397859480a7)) (q (w 0x20b42b980371041 0x20b4069881f059e 0x164a01bc825059e 0x15cc069406b8e32) (w 0x130c25e84c90622 0x199c00f40799052 0x209c2b0801e810b 0x22fc037877103fe))))))))) (q (q (q (q (q (q (q (q (w 0x10b4035881f0b86 0x1334219807910c2 0x12f426483110016 0x1be41288290986) (w 0x2c3b88561104d 0x163403a801f1052 0x20bc45f863900de 0x218407781970b86)) (q (w 0x1334035881f00f2 0xc4421684330016 0x130c25e88290992 0xe440f406b904a) (w 0x209c26c84630ac2 0x3bc414800b0ee2 0x9f201cc06b104a 0xdcc1b881990b6e))) (q (q (w 0x209c26c8463006e 0x175401c88430ee2 0x12f441484c90016 0x170c188400b8986) (w 0x22fc26184bd0992 0x732005c8290016 0xe7400040378002 0x1ae1f9818c8073)) (q (w 0x3e2037c3f317ed 0x1c5c06b40758236 0x25e31c810480f3 0x7a04ec2fb003d) (w 0x82c00f40a185fe 0x29e183801e8147 0x7a056c663003d 0xd9c00f40b18cba)))) (q (q (q (w 0x2e6184801e8167 0x7a05dc2f5003d 0x23400f40cb84c6 0x20e041801e811b) (w 0x7a066c36b003d 0x99400f40d384ce 0x36e117801e81af 0x7a06fc235003d)) (q (w 0x8cc00f4087810e 0x38e1218240803f 0x4ca07ac243025d 0x10cc0d240f78486) (w 0x1d9c414800b0862 0x3e600f88268017 0xd5a027c3ef009d 0x70c2b440fb970e))) (q (q (w 0x22fc2e180c68203 0x12f426484c30016 0x150c23288228017 0x151422f818f012e) (w 0x10e424782c5017a 0x1c24242406180c2 0x2a637680a8812f 0xfe0cd803f1a4d)) (q (w 0x1e0205ec0cd1a41 0x50a063c0e1090a 0x2ce205dc0a10176 0xd72066c0df0166) (w 0x244a00fc01f0276 0x1d943b489810032 0x386270856481bf 0xc8c1ae80db0285))))) (q (q (q (q (w 0x260a081c1ef0b02 0x4162ad8081093a 0x260a086cb811115 0x44e2ad808101be) (w 0x41400c80c91301 0x25ec32180928193 0xc943ce40c98192 0x15a429e810c820b)) (q (w 0x18fc4c080a712ba 0x42ad80811306 0x3240e1811312f6 0x48c08240938126) (w 0x260c049849c8193 0x25ea049c55b0102 0x764c08913003a 0x1a5436880b501c1))) (q (q (w 0x173435885c9196a 0x6142c28cb481c3 0x1c64489894d033a 0x13740bd864f0bde) (w 0x2042e680e11302 0x41631a80df1306 0x2d435c817300ed 0x1282086c4630d1e)) (q (w 0x32c089c4a70ace 0x14a42258141048a 0x3164c080c5021a 0x504065c5c91969) (w 0x1da40de8913014e 0x165c31a80c51306 0x253431f89810c86 0x316082897b0c82)))) (q (q (q (w 0x1cc1c481a300ad 0x161c0da88ab0e06 0x257439a8143065e 0x32d430186930c02) (w 0x37c57686b90b2e 0xabc049898310d2 0x8a06fc4e90c6a 0x1b6448980df018a)) (q (w 0x20206fc6350db6 0x4363b48983018a 0x43448980a701be 0x45e082897a81bf) (w 0x24c2bc411d8c86 0x414062896b0b76 0x47405380df0db2 0x37e08689130c6a))) (q (q (w 0x22ac02481ad00e5 0x25740498869065e 0x212c08280c512d6 0x244c06f85290a6a) (w 0x190408b4049821a 0x45a024c049129a 0x12602489810c7e 0x173438c805f0195)) (q (w 0x172404040738772 0x1a0c04785648127 0x21a401981ff04fe 0x1bd437b83df019a) (w 0x24c65a802f00be 0x25e41dc85cd12ba 0x1d944c1808100e6 0x23e0bd89131302)))))) (q (q (q (q (q (w 0x14ec43480390aa1 0x1bdc066895d096e 0x172465a802f00be 0x1cc4bc83b90b9a) (w 0x244c047894d0102 0x26043b2898302f6 0x204017802a80e7 0x260c2e680808057)) (q (w 0xc2047c9810eca 0x244c1f78c2706f2 0x1d944c1808102f6 0x64a062c0731302) (w 0x27a455780df821e 0xe541e5888b01ce 0xd7c067895c820b 0x17c20e86f70346))) (q (q (w 0x19ec16882d7020a 0x173c45583ef184e 0x21a404085c90056 0x17240478cb5018a) (w 0x244c4c1808100e6 0xae4c0817b0eca 0x2dac01f858d018d 0x32d434a856500f2)) (q (w 0x20c42e486a912f2 0x173461384630e3e 0x1b1c496801d0ee6 0x1c2c040873b0802) (w 0x1364024802b12ba 0x12c0c1401d8056 0x13a00ec02b003a 0x74434802b0032)))) (q (q (q (w 0x257200ec02b09b2 0xc5400083350072 0xc8c13b841f0f3a 0xda409683ef0f3a) (w 0xb8a01cc3950e0a 0x188c30f82b709f6 0x2cc112818103f2 0x16841ac835f1116)) (q (w 0x1c19883150dd6 0x24b407784cb066a 0x25741f7839512fa 0x212a01fc01912f6) (w 0x68c0d6805d0186 0x257407781451a4e 0x1bc39a85cd196a 0x27a4445818105f2))) (q (q (w 0xfc08781391156 0x644bd871f0e0a 0x36a01fc03910d2 0x1d40d1810f1806) (w 0x3a40a68149007a 0x21a4363803f0012 0xd5a01cc9830072 0x12c08d81790116)) (q (w 0x154071403f87de 0x9dc181807b03be 0xfbc20c806b014e 0x222c2e9884a8097) (w 0x52a02acc950532 0x212c019c0670066 0x19e434805d8ba6 0x19c44583ad0051))))) (q (q (q (q (w 0x68c4558055022a 0x38c15b8a9b0b9e 0x64382897d125a 0x37c083402990d2) (w 0x1744454055992a 0x2cc014886900aa 0x64027803f0096 0x173c0dd402987de)) (q (w 0x68c20e830b1096 0x2cc1f7803300ab 0x13c434803f0096 0x2a44ae40338032) (w 0x41c28187d903fe 0x176031870501ce 0x222c2e980331095 0x154014803b00ba))) (q (q (w 0x21a401f804b0166 0x260c01c83ef009e 0x36c03a40198032 0x252014c0e9007a) (w 0x74024802b0032 0x58427080248033 0x1cbc34a805f0ea6 0x96065801d8216)) (q (w 0xce4c180810b9a 0x1cb40ff81c112f1 0x222a01cc95d01e6 0x24c65a8039061e) (w 0x2042e689130066 0x2c407040339306 0x173418780ca8073 0x1564c180811116)))) (q (q (q (w 0x173c029828d008d 0x1aa405c834307e2 0x1a542948cbb0db6 0x253406580850e3e) (w 0x3cc21d8317016e 0x1541d1811f1962 0x25742e6897d12f2 0x204019803912f6)) (q (w 0x5ca01cc9131306 0x2b405a888b0d72 0xe434784630382 0x260c4ae80331226) (w 0x260c04085cd004a 0xac00c89130ed2 0x172409b40198092 0x13642e6801d004b))) (q (q (w 0x16340df890e8057 0x26bc1d0887f072a 0x118c01584d90b9a 0x11f404684a68067) (w 0x2a142ac40398456 0xe601c8573008f 0x3641c78b1b06bd 0xe442e8109154e)) (q (w 0x1aa42e78327106e 0x1b6c36880bb0172 0x1c7c31c86150a92 0x21fc07989150bd6) (w 0x32344864039921e 0x243c0798039010a 0x4dc34a801d09c2 0x163401989150b92))))))) (q (q (q (q (q (q (w 0x1262e683a110fe 0x172409b86950059 0x12448b86b10162 0x2c01985cd0602) (w 0x4dc34a80f0805b 0x173435880b10b92 0x2c69580388093 0x243c43f859901e6)) (q (w 0xe429480468073 0x5cc43f80f30b32 0x245c2e680b50d72 0xe6487801d0d2a) (w 0x21fa029c0f3192d 0x2174092805302ae 0xe40428a851a6e 0x744878565072a))) (q (q (w 0x94024800b0d2a 0x9601985cd005a 0x7fc07985990761 0xb4187887e805b) (w 0x172409b801d121e 0xcc2e68915004a 0x80c2048c10804b 0x17ac14d88c51652)) (q (w 0x2cc02540398876 0x1563b084188093 0x11405f81ed00ad 0x1540e180d701a6) (w 0x15e05386d70db6 0x189406880e3090d 0x3dc02281210232 0x1e0c27084ed00ae)))) (q (q (q (w 0x1a5422a802f0aca 0x2bc26c800b0066 0x942e7872f00de 0x172400b40258b9a) (w 0x962e6800b004a 0x17604280870225 0x159427084ed00ad 0x2bc34a84d908aa)) (q (w 0x15e2e6872f00de 0x11a031c395000d 0x28c050809b010a 0x4b404189db0206) (w 0x444075851c808f 0x5740a58039022a 0xb40d5804710ba 0x21fc38f80f30b32))) (q (q (w 0x245c1148c2d121e 0x1c2c00d8909122a 0x1724008830f099e 0x14ac67b401b8b9a) (w 0x1b6c0f681530ad6 0x13b413b80a506be 0x1e0c1bb80e309c2 0x13c02b816b0aca)) (q (w 0x173c03784d907de 0x4434a830f0036 0x1734397805b0b92 0x8c012800f0066) (w 0x1dc43b68767004e 0x74076400f8032 0x8c01285cd001e 0x3e00c8771004e))))) (q (q (q (q (w 0x2c456a80bb035d 0xfe4187887f005a 0x243c00e86250d62 0x6e2e485cd122a) (w 0x136414180210ac9 0x4400dc6950036 0x9400786b10b92 0x9c01180330b9a)) (q (w 0x52007c0190ee2 0x173435885c90036 0x1b6c06b80548037 0x11418180f70dae) (w 0x5ac27084ed0232 0x7422a85650f06 0x173c01984bf0d2a 0x7626c872f00de))) (q (q (w 0xec410284f70a39 0x860d585eb0e3e 0x74012c5c90029 0x3c00680130b9a) (w 0x643b880270046 0x21fc1d08156803b 0x21e4341890f005a 0x1a01cc1ff0276)) (q (w 0x2f443f819f0b32 0x3400980f90352 0xe42b28a45072a 0x173448a801b122e) (w 0x4c34a80248027 0x1a5403b40138b9a 0x3cc0108c2c8073 0x4c2c683a110fe)))) (q (q (q (w 0x245c11489190076 0x173401989150036 0x279c1d080388027 0x4c085802b02ea) (w 0x1734007801d121e 0x643b880270046 0x21441f785d2801f 0x21d2009c0ef07c2)) (q (w 0x6e0248013009e 0x4e43a80130091 0x5e43b3801b0ff5 0x1fec36b86b1003b) (w 0x7600e87fa8043 0x2ec45ca83af0161 0x7435880590da6 0x14a4297895910a2))) (q (q (w 0x52010c7670042 0x26401085c90b9a 0x8600c8767001e 0x2dea012c8bb0049) (w 0x172400a86990242 0x2643fd801d0d62 0x11e406a402b8ece 0xa140378033847a)) (q (w 0x842e6802b003a 0x1d9c00787fb0132 0x6c0bc401d8032 0x1d9c3fd801d0506) (w 0x1b5a00dc00f0032 0x2144ca898d080e 0x2b9c01281410a52 0x184200ec5c9002a)))))) (q (q (q (q (q (w 0x3d467b869105d6 0x34dc43a402195ce 0x840568101172a 0x54573801d0066) (w 0x172437886f90b9a 0xf1c17c86b900de 0x6c1ca818102fa 0x26400687fb02e2)) (q (w 0x3600c8767001e 0x6e1f780b3003d 0x10c026401d8132 0x7e002898d005a) (w 0x3cc0038395009d 0x164293803710ea 0x2244ac801d003e 0x12a4233401d912e))) (q (q (w 0x297421287e10c46 0x156404b87790dd2 0xe6c1d881fd14fe 0x1c7c07980070752) (w 0x1644ca81790c86 0x266c4a2801f0be6 0x6c24080050076 0x340448897003a)) (q (w 0x3c3fd87670132 0x640078c1d0032 0x1e2e482e6800b 0x3600c800f1839) (w 0x1bc3b186b101c5 0xc4096879d0dfa 0x6e04c887507de 0xc2c0a08aed000d)))) (q (q (q (w 0x7633083e110a2 0x4e30a837d0025 0x4c4ca865b0855 0x263400f81ff112e) (w 0x120400480ef003a 0x1f92004c13f0132 0x264077814b0362 0x149c0be401380da)) (q (w 0x244ac8013007e 0x1d9c3b6800d0036 0x1400c800f0ff6 0x2b9c2e682e68013) (w 0x29c35880b10b92 0x7144c6400d8132 0x4e4ac86830d22 0x1c400dc03d0091))) (q (q (w 0x14bc428815900d2 0x2b9c35c80130db6 0x25642e485cd05ce 0x344ca8099014e) (w 0x2cc0ef401d827e 0x1b6c274805d1846 0x7e05383130a52 0x7a010c5c90131)) (q (w 0x841738ae70d72 0x740538aed0132 0x1b5c35c801a803b 0x4c40188510a5e) (w 0x265405385cd05ce 0x4e04c85c912b2 0x4c69b83950091 0x18d40568085172a))))) (q (q (q (q (w 0x3ea006c00d003a 0x25a2009c6b901b6 0x1fec0048767001a 0x1062006c019001e) (w 0x3cc0e1812100c6 0x6e0538101112e 0x2145768313000d 0x2e540294007814e)) (q (w 0x1064155809b015a 0x70c003889707de 0x2a003c0a70202 0x6c00380830192) (w 0x4044b480990112 0x29c006803710ea 0x3c3fd80050012 0x302002c0190ece))) (q (q (w 0x24741dc871900be 0x213c1038418800f 0x1a41f780b3019a 0x1c4c584b70296) (w 0x22d40d880510772 0x24745f780410b9e 0x64002876d0ee2 0xa14362400781de)) (q (w 0x24461380b30206 0x1c3ec8145021e 0x22d40d8805101de 0x24745f780410b9e) (w 0x64002876d0ee2 0x17342e4807c800f 0x1044398007005e 0x1db43b8891d17de)))) (q (q (q (w 0x71a003c0050032 0x3f404e837b0b1a 0x260e18001050a 0x106c0ec80531129) (w 0xd40e180090242 0x2aa004c43b0002 0x241e588950b32 0x262c5d385c900fa)) (q (w 0x6fa004c0010902 0x1d4c44a83950b1a 0x1f434d83d300be 0x14400487190b92) (w 0x45f780410e5e 0x1dc4002891d000e 0x1042e680190eda 0x145f78771123a))) (q (q (w 0x144b380190eda 0x170c000c0190eda 0x1e0138023000b 0x1404c876901fd) (w 0x182004c0070002 0x362f5864108be 0x8c04c80650371 0x170c007c0070002)) (q (w 0x5400540198002 0x155a005c011002e 0x1a6436b401183c2 0x2b1c0ef40158a5a) (w 0x3740b4830308be 0x12c14a841f0046 0x1c1b481e70b86 0x241f786c70006)))))))) (q (q (q (w 0x219200bc0190002 0x27c03288a709b6 0x440eb80050046 0xfbc0598013083e) (w 0x5c00480010032 0x1a441fd86d6800b 0x2494432800d12be 0x8c04c80dd00ca)) (q (w 0x1c0028b3d0b86 0x2c29686c70006 0x400485bd0b8a 0x91a002c0170032) (w 0x170c01180dd07f6 0xc00280a7167a 0x400c80090d8e 0x1b5c3488cf6800b))) (q (q (w 0xf413b86b915ce 0x1401f80e50052 0x16f42e2800b0a5a 0x1600c80010012) (w 0x5403f823b1a5d 0x1bec37e80230506 0x273456285c30df2 0x171400580050d62)) (q (w 0x2400083ef0b7a 0x1b1c00740058032 0x120400480010006 0x85c3000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h60 h64 h81 h91 h106 h111 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1968465 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,Z1606,Z2573⟩,⟨⟨Z180,Z3947,Z180,Z180⟩,(R u21 Z1057 21),Z1818,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z497,Z4044,Z497,Z497⟩,Z1222,(R u111 (R u101 Z1986 101) 111),(R u121 Z2944 121)⟩,⟨⟨(R Z695 u142 142),Z4137,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u21 Z1464 21),(R u37 Z2285 37),Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z933 u81 81),(R Z1658 u128 128),(R Z2617 u179 179)⟩,⟨⟨Z292,Z3967,Z292,Z292⟩,(R u21 Z1085 21),Z1867,Z2799⟩,⟨⟨(R Z538 u27 27),Z4079,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u121 Z1271 121),Z2042,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z771,Z1511,Z2348,Z3428⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3903,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z985 u81 81),Z1729,(R u60 Z2655 60)⟩,⟨⟨Z404,Z3993,Z404,Z404⟩,(R u21 Z1140 21),(R u101 Z1892 101),Z2851⟩,⟨⟨Z566,Z4095,Z566,Z566⟩,Z1329,(R u57 Z2074 57),Z3168⟩,⟨Z794,Z1537,(R u111 Z2413 111),Z3547⟩⟩,⟨⟨⟨Z150,Z3927,Z150,Z150⟩,Z1026,Z1774,Z2685⟩,⟨⟨Z463,Z4025,Z463,Z463⟩,Z1189,(R u101 Z1933 101),(R u57 Z2921 57)⟩,⟨⟨Z621,(R Z4117 u106 106),Z621,Z621⟩,(R u91 Z1421 91),(R (R (R Z2193 u44 44) u47 47) u171 171),(R u127 (R u111 Z3257 111) 127)⟩,⟨Z819,(R (R Z1575 u27 27) u63 63),(R u111 Z2466 111),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,Z920,(R u64 Z1626 64),Z2588⟩,⟨⟨Z185,Z3951,Z185,Z185⟩,(R u85 Z1064 85),(R (R Z1839 u44 44) u164 164),Z2771⟩,⟨⟨(R Z508 u106 106),Z4065,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1227,(R u111 (R u101 Z1998 101) 111),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z722,Z4143,Z722,Z722⟩,(R u85 Z1478 85),(R u111 (R u101 Z2317 101) 111),Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,Z946,(R u37 (R u1 Z1677 1) 37),Z2639⟩,⟨⟨(R Z326 u5 5),Z3971,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1106 85),(R u37 Z1873 37),Z2806⟩,⟨⟨(R u91 Z546 91),Z4083,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1288,Z2049,(R u57 Z3112 57)⟩,⟨Z780,Z1517,Z2359,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3908,(R u65 Z116 65),(R u65 Z116 65)⟩,Z995,Z1737,(R u60 Z2661 60)⟩,⟨⟨(R u1 Z415 1),Z4001,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1145 21),(R u101 Z1898 101),(R u64 Z2874 64)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z4103 u106 106),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1337,(R u121 Z2106 121),Z3178⟩,⟨Z801,Z1541,(R u127 (R u111 Z2420 111) 127),Z3601⟩⟩,⟨⟨⟨Z159,Z3931,Z159,Z159⟩,Z1036,Z1788,(R Z2694 u124 124)⟩,⟨⟨Z472,Z4029,Z472,Z472⟩,Z1195,(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨Z647,(R Z4122 u106 106),Z647,Z647⟩,(R u91 Z1426 91),(R u111 Z2203 111),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z823,(R u127 Z1583 127),Z2488,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,Z1643,Z2592⟩,⟨⟨Z190,Z3955,Z190,Z190⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z1844 u44 44) u164 164),Z2791⟩,⟨⟨Z513,Z4069,Z513,Z513⟩,Z1231,Z2017,(R u57 Z2953 57)⟩,⟨⟨Z735,Z4149,Z735,Z735⟩,(R u85 Z1488 85),Z2335,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3891,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,(R u101 (R u65 Z1703 65) 101),(R Z2645 u123 123)⟩,⟨⟨Z360,Z3975,Z360,Z360⟩,(R u85 Z1111 85),(R u37 Z1878 37),(R u127 Z2837 127)⟩,⟨⟨Z551,Z4087,Z551,Z551⟩,(R (R Z1309 u28 28) u154 154),Z2054,(R u121 Z3137 121)⟩,⟨Z784,Z1524,Z2371,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3916,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1013 u28 28) u148 148),Z1757,(R u60 Z2665 60)⟩,⟨⟨(R u65 Z443 65),Z4013,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1159 85),(R u37 Z1906 37),(R Z2906 u128 128)⟩,⟨⟨Z597,Z4107,Z597,Z597⟩,(R u91 Z1372 91),Z2135,Z3204⟩,⟨Z809,Z1545,(R u127 (R u111 Z2428 111) 127),Z3609⟩⟩,⟨⟨⟨Z163,Z3935,Z163,Z163⟩,Z1040,Z1799,(R Z2699 u124 124)⟩,⟨⟨Z477,Z4036,Z477,Z477⟩,Z1206,Z1957,(R u121 Z2931 121)⟩,⟨⟨Z671,Z4127,Z671,Z671⟩,Z1434,Z2256,(R u64 (R u60 Z3283 60) 64)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1587,(R Z2537 u81 81),Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3817,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z928,(R Z1654 u128 128),Z2610⟩,⟨⟨Z284,Z3961,Z284,Z284⟩,(R u21 Z1080 21),Z1854,Z2795⟩,⟨⟨Z521,Z4073,Z521,Z521⟩,(R u57 Z1245 57),Z2029,(R u121 Z2977 121)⟩,⟨⟨(R (R Z748 u47 47) u143 143),Z4155,(R (R Z748 u47 47) u143 143),(R (R Z748 u47 47) u143 143)⟩,Z1503,Z2342,Z3412⟩⟩,⟨⟨⟨Z87,Z3897,Z87,Z87⟩,(R u91 Z979 91),Z1724,(R u60 Z2649 60)⟩,⟨⟨(R Z377 u136 136),Z3981,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1130 21),(R u37 (R Z1888 u5 5) 37),(R u127 Z2841 127)⟩,⟨⟨(R u91 Z557 91),Z4091,(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R Z1314 u28 28) u154 154),Z2059,(R u121 Z3150 121)⟩,⟨Z788,Z1530,(R Z2378 u106 106),Z3519⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3922,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1019,Z1765,Z2677⟩,⟨⟨Z455,Z4021,Z455,Z455⟩,(R u85 Z1170 85),(R u37 Z1911 37),(R Z2910 u128 128)⟩,⟨⟨Z614,Z4112,Z614,Z614⟩,(R (R u91 Z1390 91) u123 123),(R (R Z2143 u44 44) u170 170),(R Z3208 u128 128)⟩,⟨Z815,Z1551,(R u64 Z2451 64),Z3635⟩⟩,⟨⟨⟨Z175,Z3941,Z175,Z175⟩,(R u21 Z1049 21),Z1811,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z486,Z4040,Z486,Z486⟩,Z1217,(R u37 Z1962 37),(R u121 Z2939 121)⟩,⟨⟨Z684,Z4133,Z684,Z684⟩,(R u21 Z1452 21),(R (R Z2272 u106 106) u124 124),Z3319⟩,⟨Z894,(R u127 (R u91 Z1592 91) 127),(R Z2562 u178 178),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3745,(R u1 Z6 1),(R u1 Z6 1)⟩,Z901,Z1620,Z2584⟩,⟨⟨Z181,Z3948,Z181,Z181⟩,(R u21 (R Z1059 u5 5) 21),Z1819,Z2753⟩,⟨⟨Z499,Z4045,Z499,Z499⟩,Z1223,(R u101 Z1987 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z719,Z4139,Z719,Z719⟩,(R u21 Z1467 21),(R (R Z2299 u47 47) u173 173),Z3326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z934 u81 81),Z1659,(R Z2618 u179 179)⟩,⟨⟨(R Z297 u69 69),Z3968,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1102 u150 150),Z1868,Z2802⟩,⟨⟨(R u91 Z541 91),Z4080,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u121 (R u91 Z1274 91) 121),Z2043,(R u57 Z3013 57)⟩,⟨Z777,Z1512,Z2353,Z3445⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3904,(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,Z1732,(R u60 Z2656 60)⟩,⟨⟨Z405,(R Z3995 u106 106),Z405,Z405⟩,(R u21 Z1141 21),(R u101 Z1894 101),(R u127 Z2852 127)⟩,⟨⟨Z567,Z4096,Z567,Z567⟩,Z1334,(R u57 Z2076 57),(R u64 Z3172 64)⟩,⟨Z795,Z1538,(R u127 (R u111 Z2414 111) 127),Z3559⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,Z1027,Z1782,Z2686⟩,⟨⟨Z466,Z4026,Z466,Z466⟩,Z1190,(R u101 Z1934 101),(R u57 Z2922 57)⟩,⟨⟨Z622,(R Z4118 u106 106),Z622,Z622⟩,(R u91 Z1422 91),(R (R Z2194 u44 44) u171 171),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨Z820,(R (R Z1579 u27 27) u63 63),(R u111 Z2468 111),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3765,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R (R Z1627 u28 28) u160 160),Z2589⟩,⟨⟨Z186,Z3952,Z186,Z186⟩,(R u85 Z1066 85),(R (R Z1840 u44 44) u164 164),Z2777⟩,⟨⟨(R Z510 u106 106),Z4066,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1228,(R u111 (R u101 Z1999 101) 111),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z723,Z4144,Z723,Z723⟩,(R u85 Z1481 85),(R u101 Z2320 101),Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3870,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z957 u27 27),(R u37 (R u1 Z1678 1) 37),(R Z2641 u123 123)⟩,⟨⟨Z331,Z3972,Z331,Z331⟩,(R u85 Z1107 85),(R u37 Z1874 37),Z2813⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,Z1294,Z2050,(R u57 Z3124 57)⟩,⟨Z781,Z1518,Z2365,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1001,Z1750,(R u60 Z2662 60)⟩,⟨⟨(R u1 Z420 1),Z4003,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1154 u151 151),(R u101 Z1901 101),(R Z2882 u184 184)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4104,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1338,(R u121 Z2109 121),(R Z3183 u190 190)⟩,⟨Z803,Z1542,(R u127 (R u111 Z2424 111) 127),Z3603⟩⟩,⟨⟨⟨Z160,Z3932,Z160,Z160⟩,Z1037,Z1796,(R Z2695 u124 124)⟩,⟨⟨Z473,Z4030,Z473,Z473⟩,Z1199,(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨⟨(R Z666 u69 69),Z4124,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u91 Z1428 91),(R u111 Z2214 111),(R u64 Z3280 64)⟩,⟨Z824,(R u91 Z1584 91),(R u57 Z2490 57),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,Z1644,Z2593⟩,⟨⟨Z261,Z3956,Z261,Z261⟩,Z1076,Z1845,Z2792⟩,⟨⟨Z516,Z4070,Z516,Z516⟩,Z1232,Z2020,(R u57 Z2954 57)⟩,⟨⟨Z736,Z4150,Z736,Z736⟩,Z1496,Z2336,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3892,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z970 91),(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123)⟩,⟨⟨Z372,Z3976,Z372,Z372⟩,(R u85 Z1112 85),(R u37 Z1879 37),Z2838⟩,⟨⟨(R u91 Z554 91),Z4088,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R Z1310 u28 28) u154 154),Z2055,(R u121 Z3138 121)⟩,⟨Z785,Z1525,Z2375,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3918,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1014 u28 28) u148 148),(R Z1760 u106 106),(R u60 Z2667 60)⟩,⟨⟨(R u65 Z446 65),Z4017,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1166 85),(R u37 Z1907 37),(R Z2907 u128 128)⟩,⟨⟨Z598,Z4108,Z598,Z598⟩,(R u91 Z1375 91),(R (R Z2138 u44 44) u170 170),(R Z3205 u128 128)⟩,⟨Z811,Z1546,(R u111 Z2430 111),Z3613⟩⟩,⟨⟨⟨Z164,Z3936,Z164,Z164⟩,Z1041,Z1800,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z478,Z4037,Z478,Z478⟩,Z1213,Z1958,(R u121 Z2932 121)⟩,⟨⟨Z677,Z4128,Z677,Z677⟩,Z1437,Z2258,(R u64 (R Z3288 u63 63) 64)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u127 Z1588 127),Z2541,Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,Z929,(R Z1655 u128 128),Z2613⟩,⟨⟨Z287,Z3963,Z287,Z287⟩,(R u21 Z1081 21),Z1857,Z2796⟩,⟨⟨Z525,Z4074,Z525,Z525⟩,(R Z1256 u27 27),Z2030,(R u121 Z2979 121)⟩,⟨⟨(R (R Z749 u47 47) u143 143),Z4158,(R (R Z749 u47 47) u143 143),(R (R Z749 u47 47) u143 143)⟩,Z1506,Z2345,Z3424⟩⟩,⟨⟨⟨Z88,Z3898,Z88,Z88⟩,(R u91 Z980 91),Z1726,Z2650⟩,⟨⟨(R Z378 u136 136),Z3983,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1131 21),(R u101 Z1889 101),Z2842⟩,⟨⟨(R u91 Z558 91),Z4092,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1325,Z2064,Z3158⟩,⟨Z789,Z1532,(R u111 Z2409 111),Z3521⟩⟩,⟨⟨⟨Z139,Z3923,Z139,Z139⟩,Z1022,Z1770,Z2679⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,Z1182,(R u37 Z1912 37),(R Z2911 u128 128)⟩,⟨⟨Z615,(R Z4114 u106 106),Z615,Z615⟩,(R (R u91 Z1391 91) u123 123),Z2170,Z3209⟩,⟨Z816,Z1553,(R (R (R Z2457 u44 44) u47 47) u176 176),Z3637⟩⟩,⟨⟨⟨Z176,Z3943,Z176,Z176⟩,(R u21 Z1050 21),Z1813,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z488,Z4041,Z488,Z488⟩,Z1219,(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨Z687,Z4134,Z687,Z687⟩,(R u21 Z1456 21),(R (R Z2273 u106 106) u124 124),Z3321⟩,⟨Z896,(R u91 Z1596 91),(R Z2563 u178 178),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,Z903,(R u64 Z1621 64),Z2586⟩,⟨⟨Z182,Z3949,Z182,Z182⟩,(R u85 Z1060 85),Z1822,Z2764⟩,⟨⟨Z502,Z4046,Z502,Z502⟩,Z1225,(R u111 (R u101 Z1995 101) 111),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z720,Z4141,Z720,Z720⟩,(R Z1470 u157 157),(R u111 (R u101 Z2304 101) 111),Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,Z936,(R u37 (R u1 Z1666 1) 37),Z2627⟩,⟨⟨Z308,Z3969,Z308,Z308⟩,(R u85 Z1103 85),Z1869,Z2803⟩,⟨⟨Z542,(R Z4081 u106 106),Z542,Z542⟩,(R u121 (R u91 Z1277 91) 121),Z2045,Z3105⟩,⟨Z778,Z1513,Z2354,Z3470⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3906,(R u1 Z103 1),(R u1 Z103 1)⟩,Z990,Z1734,(R u60 Z2658 60)⟩,⟨⟨(R u1 Z408 1),Z3997,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1142 21),(R u101 Z1895 101),Z2855⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4099,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1335,(R u57 Z2080 57),(R u64 Z3173 64)⟩,⟨Z796,Z1539,(R u127 (R u111 Z2416 111) 127),Z3560⟩⟩,⟨⟨⟨Z156,(R Z3929 u106 106),Z156,Z156⟩,Z1030,Z1785,Z2689⟩,⟨⟨Z469,Z4027,Z469,Z469⟩,Z1193,(R u101 Z1935 101),(R u57 Z2923 57)⟩,⟨⟨(R Z643 u5 5),(R Z4119 u106 106),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1423 91),(R (R (R Z2195 u44 44) u47 47) u171 171),(R u64 (R u60 Z3275 60) 64)⟩,⟨Z821,(R u91 Z1580 91),(R u111 Z2470 111),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1634,Z2590⟩,⟨⟨Z187,Z3953,Z187,Z187⟩,(R u85 Z1068 85),(R (R Z1842 u44 44) u164 164),Z2778⟩,⟨⟨(R Z511 u106 106),Z4067,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1229,Z2011,(R u57 Z2951 57)⟩,⟨⟨Z724,Z4146,Z724,Z724⟩,(R u85 Z1482 85),Z2329,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3871,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z962 u27 27),(R u101 (R u65 Z1692 65) 101),(R Z2642 u123 123)⟩,⟨⟨(R Z349 u69 69),Z3973,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1108 85),(R u37 Z1875 37),(R Z2830 u63 63)⟩,⟨⟨(R u91 Z548 91),Z4085,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1296,Z2051,(R Z3129 u63 63)⟩,⟨Z782,Z1519,Z2369,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3913,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1010 u28 28) u148 148),Z1751,Z2663⟩,⟨⟨(R u65 Z434 65),Z4006,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1156 85),(R u101 (R Z1904 u69 69) 101),Z2889⟩,⟨⟨Z592,Z4105,Z592,Z592⟩,Z1339,(R Z2112 u106 106),Z3193⟩,⟨Z805,Z1543,(R u127 (R u111 Z2425 111) 127),Z3604⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,Z1038,Z1797,(R Z2697 u124 124)⟩,⟨⟨Z474,Z4032,Z474,Z474⟩,Z1200,(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨⟨(R Z668 u69 69),Z4125,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1431,(R Z2220 u123 123),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z825,(R u91 Z1585 91),Z2511,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,Z926,Z1646,Z2594⟩,⟨⟨(R Z270 u5 5),Z3957,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1077 21),Z1846,Z2793⟩,⟨⟨Z517,Z4071,Z517,Z517⟩,Z1235,Z2023,(R u57 Z2955 57)⟩,⟨⟨Z741,Z4152,Z741,Z741⟩,Z1500,Z2340,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3895,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z971 91),Z1712,Z2647⟩,⟨⟨(R Z375 u136 136),Z3977,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1128,(R u37 Z1882 37),Z2839⟩,⟨⟨(R u91 Z555 91),Z4089,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R Z1311 u28 28) u154 154),Z2056,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z786,Z1527,(R Z2376 u106 106),Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3919,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1015 u28 28) u148 148),(R Z1762 u106 106),Z2674⟩,⟨⟨(R u65 Z447 65),Z4019,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1167 85),(R u37 Z1908 37),Z2908⟩,⟨⟨Z612,Z4109,Z612,Z612⟩,(R u91 Z1384 91),(R (R Z2140 u44 44) u170 170),(R Z3206 u128 128)⟩,⟨Z812,Z1547,Z2435,Z3632⟩⟩,⟨⟨⟨Z165,Z3938,Z165,Z165⟩,(R u21 Z1044 21),Z1801,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z479,Z4038,Z479,Z479⟩,Z1215,(R u37 Z1959 37),(R u121 Z2933 121)⟩,⟨⟨Z678,Z4129,Z678,Z678⟩,(R Z1446 u124 124),Z2267,Z3317⟩,⟨(R u21 (R u1 Z849 1) 21),(R u127 Z1589 127),Z2547,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z930 u81 81),(R Z1656 u128 128),(R Z2615 u179 179)⟩,⟨⟨Z288,Z3964,Z288,Z288⟩,(R u21 Z1082 21),Z1865,Z2797⟩,⟨⟨Z530,Z4075,Z530,Z530⟩,(R u121 (R u91 Z1265 91) 121),Z2034,(R u121 Z2981 121)⟩,⟨⟨Z751,Z4159,Z751,Z751⟩,Z1507,Z2346,Z3425⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3900,(R u1 Z90 1),(R u1 Z90 1)⟩,Z981,Z1727,Z2651⟩,⟨⟨Z400,Z3987,Z400,Z400⟩,(R u21 Z1132 21),(R u101 Z1890 101),(R u127 Z2849 127)⟩,⟨⟨Z560,Z4093,Z560,Z560⟩,Z1326,(R u57 Z2067 57),(R u64 Z3161 64)⟩,⟨Z790,Z1533,(R u127 (R u111 Z2411 111) 127),Z3524⟩⟩,⟨⟨⟨Z141,Z3925,Z141,Z141⟩,Z1023,Z1771,Z2680⟩,⟨⟨Z460,(R Z4023 u106 106),Z460,Z460⟩,Z1187,(R u37 Z1913 37),(R u57 Z2916 57)⟩,⟨⟨Z616,(R Z4115 u106 106),Z616,Z616⟩,(R (R u91 Z1392 91) u123 123),(R (R (R Z2191 u44 44) u47 47) u171 171),(R Z3210 u128 128)⟩,⟨Z817,Z1556,(R u111 Z2462 111),Z3639⟩⟩,⟨⟨⟨Z177,Z3944,Z177,Z177⟩,(R u21 Z1052 21),Z1814,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z491,Z4042,Z491,Z491⟩,Z1220,(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨Z689,Z4135,Z689,Z689⟩,(R u21 Z1458 21),Z2276,Z3322⟩,⟨Z897,(R u127 (R u91 Z1597 91) 127),(R Z2565 u178 178),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,Z908,(R u64 Z1622 64),Z2587⟩,⟨⟨Z183,(R Z3950 u106 106),Z183,Z183⟩,(R u85 Z1062 85),Z1825,Z2770⟩,⟨⟨(R Z507 u106 106),Z4048,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1226,(R u101 Z1996 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z721,Z4142,Z721,Z721⟩,(R u85 Z1475 85),(R u111 (R u101 Z2313 101) 111),Z3328⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,Z943,(R u37 (R u1 Z1672 1) 37),Z2630⟩,⟨⟨(R Z323 u5 5),(R Z3970 u106 106),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1104 85),Z1870,Z2804⟩,⟨⟨(R u91 Z544 91),(R Z4082 u106 106),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u121 Z1280 121),Z2048,(R u57 Z3111 57)⟩,⟨Z779,Z1514,Z2358,Z3471⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3907 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,Z1735,Z2660⟩,⟨⟨(R u1 Z411 1),Z3999,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1144 21),(R u101 Z1896 101),Z2859⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4100,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1336,(R u121 Z2102 121),(R u64 Z3174 64)⟩,⟨Z797,Z1540,(R u127 (R u111 Z2418 111) 127),Z3598⟩⟩,⟨⟨⟨Z158,Z3930,Z158,Z158⟩,Z1035,Z1787,Z2692⟩,⟨⟨Z471,Z4028,Z471,Z471⟩,Z1194,(R u101 Z1936 101),(R u57 Z2925 57)⟩,⟨⟨Z645,(R Z4120 u106 106),Z645,Z645⟩,(R u91 Z1425 91),(R u111 Z2201 111),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z822,Z1582,(R Z2487 u128 128),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,Z923,Z1635,Z2591⟩,⟨⟨Z189,Z3954,Z189,Z189⟩,(R u85 Z1073 85),(R (R Z1843 u44 44) u164 164),Z2790⟩,⟨⟨Z512,(R Z4068 u106 106),Z512,Z512⟩,Z1230,Z2016,(R u57 Z2952 57)⟩,⟨⟨Z725,Z4148,Z725,Z725⟩,(R u85 Z1487 85),Z2330,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3872,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z967 91),(R u101 (R u65 Z1698 65) 101),(R Z2644 u123 123)⟩,⟨⟨(R Z352 u69 69),Z3974,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1109 85),(R u37 Z1876 37),(R Z2832 u63 63)⟩,⟨⟨(R u91 Z550 91),Z4086,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1305,Z2053,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z783,Z1520,Z2370,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3914,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1011 u28 28) u148 148),Z1754,(R u60 Z2664 60)⟩,⟨⟨(R u65 Z441 65),Z4009,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1157 85),Z1905,Z2892⟩,⟨⟨Z596,Z4106,Z596,Z596⟩,Z1340,Z2124,Z3201⟩,⟨Z806,Z1544,(R u127 (R u111 Z2427 111) 127),Z3608⟩⟩,⟨⟨⟨Z162,Z3934,Z162,Z162⟩,Z1039,Z1798,(R Z2698 u124 124)⟩,⟨⟨Z475,Z4035,Z475,Z475⟩,Z1201,(R u101 Z1941 101),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R Z670 u69 69),Z4126,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1432,Z2254,(R u64 (R u60 Z3282 60) 64)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u127 (R u91 Z1586 91) 127),(R u121 Z2516 121),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,Z1653,Z2606⟩,⟨⟨(R Z272 u5 5),Z3959,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1078 21),Z1848,Z2794⟩,⟨⟨Z519,Z4072,Z519,Z519⟩,(R u57 Z1242 57),Z2028,(R u57 Z2956 57)⟩,⟨⟨(R (R Z746 u47 47) u143 143),Z4154,(R (R Z746 u47 47) u143 143),(R (R Z746 u47 47) u143 143)⟩,Z1501,Z2341,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3896,(R u65 Z71 65),(R u65 Z71 65)⟩,Z972,Z1723,Z2648⟩,⟨⟨(R Z376 u136 136),Z3979,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1129,(R u37 Z1885 37),(R u127 Z2840 127)⟩,⟨⟨Z556,Z4090,Z556,Z556⟩,(R (R Z1312 u28 28) u154 154),Z2057,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z787,Z1529,(R Z2377 u106 106),Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3920,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1016,(R Z1763 u106 106),Z2676⟩,⟨⟨(R u65 Z450 65),Z4020,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1168 85),(R u37 Z1910 37),(R Z2909 u128 128)⟩,⟨⟨Z613,Z4110,Z613,Z613⟩,(R (R u91 Z1389 91) u123 123),(R (R Z2141 u44 44) u170 170),(R Z3207 u128 128)⟩,⟨Z813,Z1550,Z2450,Z3633⟩⟩,⟨⟨⟨Z174,Z3940,Z174,Z174⟩,(R u21 Z1046 21),Z1808,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z480,(R Z4039 u106 106),Z480,Z480⟩,Z1216,(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨⟨Z681,Z4131,Z681,Z681⟩,Z1447,(R (R Z2270 u106 106) u124 124),Z3318⟩,⟨Z883,(R u91 Z1591 91),Z2551,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3822,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z932 u81 81),(R Z1657 u128 128),(R Z2616 u179 179)⟩,⟨⟨Z291,Z3966,Z291,Z291⟩,(R u21 Z1083 21),Z1866,Z2798⟩,⟨⟨(R Z533 u27 27),Z4077,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u121 Z1268 121),Z2035,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u111 Z757 111),Z4163,(R u111 Z757 111),(R u111 Z757 111)⟩,Z1510,Z2347,Z3427⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3901,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z982 91),Z1728,(R u60 Z2652 60)⟩,⟨⟨Z402,Z3990,Z402,Z402⟩,(R u21 Z1133 21),(R u101 Z1891 101),(R u127 Z2850 127)⟩,⟨⟨Z565,Z4094,Z565,Z565⟩,Z1328,(R u57 Z2070 57),(R u64 Z3162 64)⟩,⟨Z792,Z1536,(R u111 Z2412 111),Z3546⟩⟩,⟨⟨⟨Z149,Z3926,Z149,Z149⟩,Z1024,Z1773,Z2683⟩,⟨⟨Z462,Z4024,Z462,Z462⟩,Z1188,(R u101 Z1932 101),(R u57 Z2918 57)⟩,⟨⟨Z617,(R Z4116 u106 106),Z617,Z617⟩,(R (R u91 Z1393 91) u123 123),(R (R (R Z2192 u44 44) u47 47) u171 171),(R u127 Z3252 127)⟩,⟨Z818,Z1561,(R u111 Z2465 111),Z3641⟩⟩,⟨⟨⟨Z179,Z3946,Z179,Z179⟩,(R u21 Z1053 21),Z1817,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z496,Z4043,Z496,Z496⟩,Z1221,(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨⟨Z690,Z4136,Z690,Z690⟩,(R u21 Z1462 21),(R u37 Z2284 37),Z3323⟩,⟨Z898,(R u127 (R u91 Z1598 91) 127),(R Z2567 u178 178),Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
