import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2657443 : Store4 := (node (node (node (node (node (lf 57349) (lf 311318) (lf 15638077617) (lf 57349)) (node (lf 3422740499) (lf 117111747322053) (lf 3244363) (lf 3422740499)) (node (lf 303139) (lf 114363102445710) (lf 15771959336) (lf 303139)) (node (lf 1925295) (lf 1153045214430625952) (lf 1925295) (lf 1925295))) (node (node (lf 2483101701) (lf 4094124061) (lf 2023651) (lf 2483101701)) (node (lf 117110136283283) (lf 127007486189767) (lf 3219847) (lf 117110136283283)) (node (lf 88255274378863047984037892) (lf 14430150867) (lf 15033958464) (lf 88255274378863047984037892)) (node (lf 385063) (lf 8707908163813707907236) (lf 385063) (lf 385063))) (node (node (lf 13355786375) (lf 851282596235411612) (lf 7248511036) (lf 13355786375)) (node (lf 10134659209) (lf 110514274869385) (lf 10469531676) (lf 10134659209)) (node (lf 6912532487) (lf 1098999269653364884) (lf 1925187) (lf 6912532487)) (node (lf 106114751766697) (lf 7047274597) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 11342585993) (lf 1597507) (lf 3326245) (lf 11342585993)) (node (lf 8117414157133615890572) (lf 1053962173398220994) (lf 14228414548) (lf 8117414157133615890572)) (node (lf 97318121824421) (lf 6241820701) (lf 1925334) (lf 97318121824421)) (node (lf 33538661720085) (lf 15638012073) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 1106053) (lf 12953526441) (lf 140753327751344) (lf 1106053)) (node (lf 12013723795) (lf 125907571875973) (lf 3211601) (lf 12013723795)) (node (lf 1351843) (lf 14027448521) (lf 109963242962996) (lf 1351843)) (node (lf 3288703013) (lf 6913040483) (lf 3288703013) (lf 3288703013))) (node (node (lf 11074084997) (lf 4362575917) (lf 1859763) (lf 11074084997)) (node (lf 12147925125) (lf 127008023109831) (lf 98965710602256) (lf 12147925125)) (node (lf 125906229469349) (lf 14430134419) (lf 13422362691) (lf 125906229469349)) (node (lf 11745419407) (lf 1892455) (lf 11745419407) (lf 11745419407))) (node (node (lf 13356032135) (lf 4362567728) (lf 3227907) (lf 13356032135)) (node (lf 87970997764232) (lf 1044945627757707400) (lf 14362574876) (lf 87970997764232)) (node (lf 127004935774343) (lf 118211594469526) (lf 15034024008) (lf 127004935774343)) (node (lf 11879653521) (lf 57731273269289) (lf 11879653521) (lf 11879653521))) (node (node (lf 86321394720901) (lf 811075) (lf 3244331) (lf 86321394720901)) (node (lf 1318945) (lf 6241755205) (lf 15436374118) (lf 1318945)) (node (lf 8560118009301034123428) (lf 121510733455517) (lf 126459138850916) (lf 8560118009301034123428)) (node (lf 32988905898004) (lf 1941613) (lf 32988905898004) (lf 32988905898004)))) (node (node (node (lf 1204359) (lf 12819341499) (lf 679987) (lf 1204359)) (node (lf 46732801122323) (lf 8412634141899923931268) (lf 3228003) (lf 46732801122323)) (node (lf 1351717) (lf 15101206729) (lf 125356405981236) (lf 1351717)) (node (lf 7315365933) (lf 59930162520101) (lf 7315365933) (lf 7315365933))) (node (node (lf 13221798021) (lf 4094074909) (lf 16443547829) (lf 13221798021)) (node (lf 117110136283269) (lf 8486430125394151096454) (lf 14362476560) (lf 117110136283269)) (node (lf 6641602578041397330052) (lf 50583239802948) (lf 1753155) (lf 6641602578041397330052)) (node (lf 35737416622097) (lf 468430992672604198) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 40134925950981) (lf 106115557105825) (lf 3350935) (lf 40134925950981)) (node (lf 101165808386184) (lf 1695949) (lf 15771861020) (lf 101165808386184)) (node (lf 26940786663461) (lf 1108003719927611542) (lf 14363033684) (lf 26940786663461)) (node (lf 434227) (lf 7047028777) (lf 434227) (lf 434227))) (node (node (lf 44533509398537) (lf 1859779) (lf 3244337) (lf 44533509398537)) (node (lf 10805813393) (lf 14027432133) (lf 11274838056) (lf 10805813393)) (node (lf 8560118009301034107016) (lf 121510330736797) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9002857885867424759972) (lf 15906676941) (lf 9002857885867424759972) (lf 9002857885867424759972)))) (node (node (node (lf 1597587) (lf 35738222026805) (lf 2007267) (lf 1597587)) (node (lf 10182836931262867980292) (lf 56629748359175) (lf 3211631) (lf 10182836931262867980292)) (node (lf 55528894308389) (lf 8265082710607389065360) (lf 13087801408) (lf 55528894308389)) (node (lf 15906349229) (lf 486445941139210276) (lf 15906349229) (lf 15906349229))) (node (node (lf 2617434119) (lf 106115557138605) (lf 7315628093) (lf 2617434119)) (node (lf 188423) (lf 468414498119122952) (lf 10940022812) (lf 188423)) (node (lf 3154452519) (lf 50583239688212) (lf 15301640259) (lf 3154452519)) (node (lf 11215841098488869093392) (lf 9076843046387410583718) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 13490004103) (lf 7121298999747529801888) (lf 3293467) (lf 13490004103)) (node (lf 119859250954395) (lf 1794255) (lf 548899) (lf 119859250954395)) (node (lf 468400752277372964) (lf 1126020867820241050) (lf 15772319828) (lf 468400752277372964)) (node (lf 12550840499) (lf 15638257833) (lf 12550840499) (lf 12550840499))) (node (node (lf 7674638256168252850312) (lf 55531042054213) (lf 3227975) (lf 7674638256168252850312)) (node (lf 123708011454621) (lf 15906480325) (lf 14362673192) (lf 123708011454621)) (node (lf 1532077) (lf 123709890896033) (lf 1532077) (lf 1532077)) (node (lf 9002857885867424645268) (lf 24562679854) (lf 9002857885867424645268) (lf 9002857885867424645268))))) (node (node (node (node (lf 548869) (lf 106115288703145) (lf 140753327947984) (lf 548869)) (node (lf 10134659219) (lf 125907840344261) (lf 3293515) (lf 10134659219)) (node (lf 319523) (lf 1712209) (lf 105565196386356) (lf 319523)) (node (lf 1532067) (lf 140752589553824) (lf 1532067) (lf 1532067))) (node (node (lf 4630585349) (lf 35738221977645) (lf 2023635) (lf 4630585349)) (node (lf 10537312389) (lf 127008023060679) (lf 85771570872336) (lf 10537312389)) (node (lf 99517413531813) (lf 14698586323) (lf 125357211287616) (lf 99517413531813)) (node (lf 11879702695) (lf 9003056068993060733092) (lf 11879702695) (lf 11879702695))) (node (node (lf 10134610055) (lf 12819316910) (lf 17248821441) (lf 10134610055)) (node (lf 10805764233) (lf 128106595147913) (lf 13087506460) (lf 10805764233)) (node (lf 88859811084653856798556166) (lf 1098995421161226388) (lf 1925315) (lf 88859811084653856798556166)) (node (lf 11879686313) (lf 57731273498665) (lf 11879686313) (lf 11879686313))) (node (node (lf 13490069641) (lf 565315) (lf 3309863) (lf 13490069641)) (node (lf 270359) (lf 5436448837) (lf 1753251) (lf 270359)) (node (lf 128104984289447) (lf 1567303803253391388) (lf 15302656100) (lf 128104984289447)) (node (lf 32988906012708) (lf 1941739) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 1204357) (lf 105565532881064) (lf 140753059315888) (lf 1204357)) (node (lf 7748434236364146507923) (lf 125908377247941) (lf 3227987) (lf 7748434236364146507923)) (node (lf 1368227) (lf 15101206735) (lf 116560312827956) (lf 1368227)) (node (lf 4094042157) (lf 13060754226330580041762) (lf 4094042157) (lf 4094042157))) (node (node (lf 13221568645) (lf 4362575901) (lf 1728691) (lf 13221568645)) (node (lf 14295408773) (lf 118211393151111) (lf 9664225296) (lf 14295408773)) (node (lf 125905424130181) (lf 1744981) (lf 13423370312) (lf 125905424130181)) (node (lf 12819226767) (lf 6913024071) (lf 12819226767) (lf 12819226767))) (node (node (lf 7305658333200028598407) (lf 4362567712) (lf 3252619) (lf 7305658333200028598407)) (node (lf 101165808402580) (lf 1044949476249747592) (lf 15033663516) (lf 101165808402580)) (node (lf 783718705347707014) (lf 135254360342678) (lf 125357748158536) (lf 783718705347707014)) (node (lf 12953460881) (lf 7047258185) (lf 12953460881) (lf 12953460881))) (node (node (lf 918828892453707908) (lf 1614019) (lf 3309867) (lf 918828892453707908)) (node (lf 4362346525) (lf 7315497029) (lf 1925283) (lf 4362346525)) (node (lf 8560081976655523119240) (lf 123709890928845) (lf 15772450916) (lf 8560081976655523119240)) (node (lf 99517816152213) (lf 7315693645) (lf 99517816152213) (lf 99517816152213)))) (node (node (node (lf 1335431) (lf 12819325083) (lf 6577340466) (lf 1335431)) (node (lf 29139004465157) (lf 8412670170696942895236) (lf 3342691) (lf 29139004465157)) (node (lf 29140078370853) (lf 123709085524113) (lf 126455917625396) (lf 29140078370853)) (node (lf 11879686309) (lf 486445941139456068) (lf 11879686309) (lf 11879686309))) (node (node (lf 1105927) (lf 4094009373) (lf 16443416757) (lf 1105927)) (node (lf 7822230220957683957892) (lf 1646665) (lf 15033565200) (lf 7822230220957683957892)) (node (lf 8412490009117514285188) (lf 50583239802900) (lf 1753283) (lf 8412490009117514285188)) (node (lf 35737416605737) (lf 1108013067185963206) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 40134926016521) (lf 141300197728433) (lf 3178773) (lf 40134926016521)) (node (lf 3959660571) (lf 1679555) (lf 11275624488) (lf 3959660571)) (node (lf 22542605918217) (lf 14832853203) (lf 15034122324) (lf 22542605918217)) (node (lf 3959857203) (lf 15638257893) (lf 3959857203) (lf 3959857203))) (node (node (lf 2951623176328392572936) (lf 1613893) (lf 3350935) (lf 2951623176328392572936)) (node (lf 12953329821) (lf 14832771277) (lf 13087604776) (lf 12953329821)) (node (lf 1342104577880981538) (lf 1008927827197264028) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 9002857885867424759956) (lf 15906676909) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 873787397950718084) (lf 4362575931) (lf 2007251) (lf 873787397950718084)) (node (lf 10537312403) (lf 1468213065706651654) (lf 3342703) (lf 10537312403)) (node (lf 55528088969221) (lf 1728595) (lf 109964048269376) (lf 55528088969221)) (node (lf 1433647) (lf 128108474179749) (lf 1433647) (lf 1433647))) (node (node (lf 4764917767) (lf 106115557138589) (lf 884828) (lf 4764917767)) (node (lf 14429642899) (lf 468418346611163144) (lf 92369446043676) (lf 14429642899)) (node (lf 2751782919) (lf 121510330671253) (lf 15302418532) (lf 2751782919)) (node (lf 106114751783081) (lf 1108013067185733798) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 9731907717) (lf 9445602264933595545760) (lf 3178789) (lf 9731907717)) (node (lf 1286173) (lf 1925327) (lf 1335363) (lf 1286173)) (node (lf 468396903785332744) (lf 1810525) (lf 1835222) (lf 468396903785332744)) (node (lf 12148170899) (lf 15638241481) (lf 12148170899) (lf 12148170899))) (node (node (lf 7674638256168252833928) (lf 46734143692805) (lf 3342663) (lf 7674638256168252833928)) (node (lf 12953329809) (lf 13758931085) (lf 15033761832) (lf 12953329809)) (node (lf 1925293) (lf 140752589652176) (lf 1925293) (lf 1925293)) (node (lf 409638) (lf 17248919761) (lf 409638) (lf 409638))))) (node (node (node (node (lf 155655) (lf 12953526453) (lf 140753327947952) (lf 155655)) (node (lf 10403094675) (lf 125908377215173) (lf 3342667) (lf 10403094675)) (node (lf 417827) (lf 184723389906960) (lf 12080144436) (lf 417827)) (node (lf 1925307) (lf 1153045214430625952) (lf 1925307) (lf 1925307))) (node (node (lf 2483200005) (lf 35738221977629) (lf 2023603) (lf 2483200005)) (node (lf 12147990677) (lf 118210990497927) (lf 10939924496) (lf 12147990677)) (node (lf 125905692598437) (lf 14295916691) (lf 126456722931776) (lf 125905692598437)) (node (lf 12819243183) (lf 9003074083391570215076) (lf 12819243183) (lf 12819243183))) (node (node (lf 11208417415) (lf 1581121) (lf 3162371) (lf 11208417415)) (node (lf 12416376969) (lf 1044949476249747652) (lf 109961632350236) (lf 12416376969)) (node (lf 96218610196615) (lf 1098999269653250196) (lf 116561655005256) (lf 96218610196615)) (node (lf 106114751766673) (lf 7047274569) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 13490266249) (lf 581699) (lf 3162411) (lf 13490266249)) (node (lf 188431) (lf 6241787981) (lf 1835171) (lf 188431)) (node (lf 128104984289445) (lf 123709890978005) (lf 15436873830) (lf 128104984289445)) (node (lf 32988906012692) (lf 1925347) (lf 32988906012692) (lf 32988906012692)))) (node (node (node (lf 1335429) (lf 1531963) (lf 811091) (lf 1335429)) (node (lf 1220629) (lf 125908377182341) (lf 3178845) (lf 1220629)) (node (lf 1466531) (lf 123709085556937) (lf 14362771508) (lf 1466531)) (node (lf 7315267629) (lf 15504023779) (lf 7315267629) (lf 7315267629))) (node (node (lf 13221601413) (lf 33538661785629) (lf 9224480056518695862450) (lf 13221601413)) (node (lf 14295670933) (lf 127008023044231) (lf 13087408144) (lf 14295670933)) (node (lf 125906229502117) (lf 51132995624981) (lf 14227767363) (lf 125906229502117)) (node (lf 1450033) (lf 6913024039) (lf 1450033) (lf 1450033))) (node (node (lf 1122313) (lf 4362469408) (lf 3293443) (lf 1122313)) (node (lf 101165137297544) (lf 1044949476249731208) (lf 125354795368476) (lf 101165137297544)) (node (lf 1035923583015338118) (lf 1108003719927611542) (lf 126457259802696) (lf 1035923583015338118)) (node (lf 7084346957107568115856) (lf 7047258153) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 1140973575) (lf 1630403) (lf 3326251) (lf 1140973575)) (node (lf 4362346513) (lf 7315628109) (lf 98967321215016) (lf 4362346513)) (node (lf 8560118005452542083208) (lf 123709890928797) (lf 15772467302) (lf 8560118005452542083208)) (node (lf 134702322458773) (lf 7315693613) (lf 134702322458773) (lf 134702322458773)))) (node (node (node (lf 1597575) (lf 16845889723) (lf 2023669) (lf 1597575)) (node (lf 46732801187861) (lf 8412670172895966150788) (lf 3309933) (lf 46732801187861)) (node (lf 55528357437477) (lf 14027399313) (lf 15772057652) (lf 55528357437477)) (node (lf 12684992677) (lf 486445941139456036) (lf 12684992677) (lf 12684992677))) (node (node (lf 1543577607) (lf 106115557187765) (lf 16577781975) (lf 1543577607)) (node (lf 1237015) (lf 40136939708425) (lf 126453501706256) (lf 1237015)) (node (lf 8412526040113556504708) (lf 46734747664404) (lf 1835075) (lf 8412526040113556504708)) (node (lf 26941055115281) (lf 1108013067185963174) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 9731907719) (lf 141300197728417) (lf 3227925) (lf 9731907719)) (node (lf 1270046982634954770) (lf 1925325) (lf 12080930868) (lf 1270046982634954770)) (node (lf 26940786663433) (lf 16846135515) (lf 125358553464916) (lf 26940786663433)) (node (lf 483379) (lf 128108608659625) (lf 483379) (lf 483379))) (node (node (lf 2951695242168969052172) (lf 46734412161093) (lf 3178821) (lf 2951695242168969052172)) (node (lf 15100813469) (lf 15906513101) (lf 109962437656616) (lf 15100813469)) (node (lf 1433773) (lf 995415378645057692) (lf 1433773) (lf 1433773)) (node (lf 9002839869819446395028) (lf 1067481769849749676) (lf 9002839869819446395028) (lf 9002839869819446395028)))) (node (node (node (lf 1089541) (lf 33539064504349) (lf 2007219) (lf 1089541)) (node (lf 12147925139) (lf 1468229558381068294) (lf 3252619) (lf 12147925139)) (node (lf 55528894275589) (lf 5704933395) (lf 116561118134336) (lf 55528894275589)) (node (lf 3288719399) (lf 9003074085041039229124) (lf 3288719399) (lf 3288719399))) (node (node (lf 10134560903) (lf 103915996946589) (lf 884796) (lf 10134560903)) (node (lf 14429642887) (lf 468418346611146760) (lf 98966515908636) (lf 14429642887)) (node (lf 6912548903) (lf 1098999269653364932) (lf 15435874371) (lf 6912548903)) (node (lf 11879702697) (lf 1108012517094375590) (lf 11879702697) (lf 11879702697))) (node (node (lf 11342520453) (lf 9445602264933327044768) (lf 3195173) (lf 11342520453)) (node (lf 51129505521685) (lf 1794243) (lf 1597603) (lf 51129505521685)) (node (lf 468400752277372936) (lf 6241820749) (lf 15302574180) (lf 468400752277372936)) (node (lf 1482805) (lf 15638241449) (lf 1482805) (lf 1482805))) (node (node (lf 1543675923) (lf 55531042086981) (lf 3162443) (lf 1543675923)) (node (lf 15100813457) (lf 14027448519) (lf 125355600674856) (lf 15100813457)) (node (lf 1433763) (lf 123709823778976) (lf 1433763) (lf 1433763)) (node (lf 409622) (lf 17248886993) (lf 409622) (lf 409622))))) (node (node (node (node (lf 9518817198302440767492) (lf 12416622761) (lf 129757943038128) (lf 9518817198302440767492)) (node (lf 10403111059) (lf 117111478853765) (lf 3178833) (lf 10403111059)) (node (lf 811043) (lf 123709085573321) (lf 13087703092) (lf 811043)) (node (lf 1053944579064430754) (lf 1859683) (lf 1053944579064430754) (lf 1053944579064430754))) (node (node (lf 10000343173) (lf 4362575925) (lf 1859795) (lf 10000343173)) (node (lf 14295474325) (lf 127007083520135) (lf 92368640737296) (lf 14295474325)) (node (lf 99517145063557) (lf 14698602707) (lf 15772155968) (lf 99517145063557)) (node (lf 12819226791) (lf 9003074085041038983332) (lf 12819226791) (lf 12819226791))) (node (node (lf 13355901063) (lf 35738221944865) (lf 3187075) (lf 13355901063)) (node (lf 828750302433935496) (lf 936859236700815496) (lf 116558702215196) (lf 828750302433935496)) (node (lf 127005338443943) (lf 135254360342726) (lf 14362935368) (lf 127005338443943)) (node (lf 12953460905) (lf 7047274537) (lf 12953460905) (lf 12953460905))) (node (node (lf 7379454313395251101828) (lf 680003) (lf 3195179) (lf 7379454313395251101828)) (node (lf 17593931055118) (lf 7315529805) (lf 15302156388) (lf 17593931055118)) (node (lf 6789194545579406164104) (lf 123709890977949) (lf 1925344) (lf 6789194545579406164104)) (node (lf 29140413874196) (lf 2056427) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 1597573) (lf 32989308665882) (lf 811059) (lf 1597573)) (node (lf 29139004465171) (lf 7822338331541218279556) (lf 3318163) (lf 29139004465171)) (node (lf 1859747) (lf 15101206733) (lf 15033860148) (lf 1859747)) (node (lf 7315234853) (lf 1876069) (lf 7315234853) (lf 7315234853))) (node (node (lf 13221666949) (lf 4094074925) (lf 16443547861) (lf 13221666949)) (node (lf 117110136348821) (lf 7896134315035445444742) (lf 116557896908816) (lf 117110136348821)) (node (lf 125906229436549) (lf 51132995510293) (lf 14228676692) (lf 125906229436549)) (node (lf 35737416622121) (lf 6912794663) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 40134925950983) (lf 35738154827808) (lf 3326211) (lf 40134925950983)) (node (lf 101165808402568) (lf 22146547778) (lf 126454307012636) (lf 101165808402568)) (node (lf 1384489) (lf 135254360244374) (lf 15772221512) (lf 1384489)) (node (lf 1466419) (lf 57731139051561) (lf 1466419) (lf 1466419))) (node (node (lf 44532435656713) (lf 1728707) (lf 3178801) (lf 44532435656713)) (node (lf 35736342732817) (lf 7315496973) (lf 105564391079976) (lf 35736342732817)) (node (lf 8560118009301034123400) (lf 123709890863261) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6936804533563976614036) (lf 1639370194458083372) (lf 6936804533563976614036) (lf 6936804533563976614036)))) (node (node (node (lf 1335443) (lf 1548349) (lf 2056437) (lf 1335443)) (node (lf 46732801122309) (lf 1630279) (lf 3342701) (lf 46732801122309)) (node (lf 29139809902597) (lf 15101206673) (lf 12885450816) (lf 29139809902597)) (node (lf 15906218149) (lf 468429893160960036) (lf 15906218149) (lf 15906218149))) (node (node (lf 4764803079) (lf 103916399665309) (lf 16846119099) (lf 4764803079)) (node (lf 188435) (lf 468418346611163204) (lf 15771762704) (lf 188435)) (node (lf 1368103) (lf 414377900465750036) (lf 1835203) (lf 1368103)) (node (lf 35737416572945) (lf 1044962122311188646) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 11342520455) (lf 141300197695665) (lf 3293461) (lf 11342520455)) (node (lf 120407060603027) (lf 1695939) (lf 12886237248) (lf 120407060603027)) (node (lf 57727649128487) (lf 14832853147) (lf 126458065109076) (lf 57727649128487)) (node (lf 417811) (lf 15638257865) (lf 417811) (lf 417811))) (node (node (lf 7674638256168252850316) (lf 55530505183301) (lf 3211591) (lf 7674638256168252850316)) (node (lf 123705863938193) (lf 14832738501) (lf 116559507521576) (lf 123705863938193)) (node (lf 1417379) (lf 141302345474257) (lf 1417379) (lf 1417379)) (node (lf 9002857884217955877012) (lf 843823) (lf 9002857884217955877012) (lf 9002857884217955877012)))) (node (node (node (lf 1409359877) (lf 4094124085) (lf 2056439) (lf 1409359877)) (node (lf 14295408787) (lf 118211393167559) (lf 3187075) (lf 14295408787)) (node (lf 88253503491431971867082756) (lf 1522262859110170642) (lf 14362869824) (lf 88253503491431971867082756)) (node (lf 401455) (lf 9003074085041039229092) (lf 401455) (lf 401455))) (node (node (lf 11208302727) (lf 864795044787617948) (lf 753724) (lf 11208302727)) (node (lf 117657878806662) (lf 114912455614661) (lf 105563585773596) (lf 117657878806662)) (node (lf 6912598055) (lf 990909030104334484) (lf 15436636262) (lf 6912598055)) (node (lf 106114751783057) (lf 1908841) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 13490004101) (lf 9445602263833815416992) (lf 3309861) (lf 13490004101)) (node (lf 8117414157133615939732) (lf 1925339) (lf 13423108168) (lf 8117414157133615939732)) (node (lf 468400752277356552) (lf 51132995575837) (lf 15436791910) (lf 468400752277356552)) (node (lf 29140480991253) (lf 128108474212521) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 3422724115) (lf 97926681079912863791333380) (lf 3195211) (lf 3422724115)) (node (lf 15101075617) (lf 13893165199) (lf 126455112319016) (lf 15101075617)) (node (lf 1532079) (lf 140752589652128) (lf 1532079) (lf 1532079)) (node (lf 3355754518) (lf 17248886961) (lf 3355754518) (lf 3355754518))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e22b7c0eb0495 0x7ca0f7c1ef083a 0xe9a0fcc23b040a 0x7ea1d0c3a10832) (w 0x4840b983a78272 0x111c225845b08d2 0x107600384450892 0xcfe1a2841b067d)) (q (w 0xd3a1a2c1d103f9 0xa7c1a4c3490846 0x15c61438342869f 0x81427745738162) (w 0x2b41a04575840e 0x15e6250847e8aef 0xe5a1bdc31106f5 0xf7c1ce457b881a))) (q (q (w 0x15fe151834c8afb 0xcf22c0c1d103cd 0x10cc2bb45838502 0x4a42b581868aef) (w 0xd222c2c1090246 0x2b42634587854a 0x10940f94589897a 0x7060e081868b17)) (q (w 0x13b22c6c1c704bd 0x13b22c7c4f7015a 0x15d62ba85030412 0xb3c235848f0905) (w 0x76c0f9459182e6 0xa9400d45938142 0x5cc228846c8b2b 0x165e190834088db)))) (q (q (q (w 0x142a2ccc40f072d 0x16262c480a5014e 0x166e16482f10595 0x140a2cec193030d) (w 0x16522cfc50f01fe 0x3fc28f459584da 0xe241cb45a18ab6 0x3d407985208b47)) (q (w 0x169e07a80c88b4b 0x5ca2d4c4110669 0x69c121446b88d6 0x29406845ab8422) (w 0x71c0b745ad81e6 0x18c06445af87c2 0x16ce1ad843e8b63 0x16d60d381a304b1))) (q (q (w 0xe8a2dbc0a301a1 0x10dc21645b9850a 0xb3c2bc8498886f 0x4440ac457987f2) (w 0x120424e84488b77 0x78a2dec2cf000e 0x7440fd45bf83a2 0x113e228844e8b83)) (q (w 0xe4a228c1db0115 0x5622e1c331081a 0x9e428d45c58232 0x9e419845c78a46) (w 0x112c22480068b93 0x79c20883328893 0x102c17a83f48897 0xc9c21b4405880a))))) (q (q (q (q (w 0x142413c85108817 0x172e175843a886f 0xb3a234c46902e5 0x8d40c344818902) (w 0x8f411b81868b9b 0x173e0ca81f2847b 0x11162238445000d 0xe8a223c5bb0745)) (q (w 0x18403c45bb851a 0x1746190834a80f3 0x17322e9c06501a1 0x72403c45cd8472) (w 0x1756139833e80f3 0xcca2ebc2fd06f9 0xc4416345d986c2 0x177619383468bb7))) (q (q (w 0x177e13c857b0669 0x16422f0c361087d 0xc2c1c145e387ee 0xc3c1b783848bcb) (w 0x17a61b3837e8bcf 0x32a2dbc05f0b6d 0x9722f5c0cf004e 0xa40f745ed8346)) (q (w 0xf1c2a645ef804e 0x1dc03345f187a2 0x17842ab406b80d6 0x16760d2859c80ef) (w 0x7c22f9c0ad0685 0xef22fac4190852 0xc842f945f7886a 0x113c00345f98866)))) (q (q (q (w 0xf4c21a83b8889f 0x14c15e45fb871a 0x17fe0bf823e8bfb 0x1806218812f03e9) (w 0x2fa2e7c5cf03e9 0x1782301c00b0012 0xe241d846058456 0xd0c14281328c0f)) (q (w 0xf5c165460983ea 0x5fc120460b8622 0xe341d9417f82ea 0x183e01583428c1b) (w 0x133a153c2a70c15 0x76c05f460b8456 0xac613682b08c23 0xa52157c26d055d))) (q (q (w 0x9ac147429584d6 0xa461358290851f 0x52a149c26b0525 0x42c0a6414b8216) (w 0xfd61f183f4829b 0x4c2099c1090265 0x42409a41318212 0x1676084859c826b)) (q (w 0x50a0fcc0a503f1 0x99c18f41438206 0x9fe131827e863f 0xa7214dc2650535) (w 0x40408f429d84ca 0x4860808120823f 0x16e22d6c2050b59 0x10bc2dd45b9885e)))))) (q (q (q (q (q (w 0x17ce21985f28b77 0x1a080c1010839 0x11940b94007889a 0x5ce2338172883b) (w 0xb3a226c47d059d 0x120c167446588fe 0xb3e24282ce88cf 0xe2a18fc48b063d)) (q (w 0x124c1c5447d8922 0x107624f841c8717 0x1172226c49f0899 0x12840b9445d8942) (w 0x1196250846482e7 0x11e222ac49d08a9 0x127418f4479893a 0x11f624e847c863f))) (q (q (w 0x116222bc48f08ad 0x123c0034459891e 0x119e2478466800f 0x6a230c47308c1) (w 0xb5c00d44738a86 0x9be137801a85af 0x6a135c26b0035 0x9b400d426184c2)) (q (w 0x9c6138801a84db 0x6a169c2d30035 0x13cc00d42dd85ba 0x120e29d801a88ff) (w 0x6a242c52b0035 0x146400d448b8a5e 0x1246299801a891f 0x6a249c53f0035)))) (q (q (q (w 0x141c00d449d8a6e 0x1286256801a893f 0xb8200dc4c30035 0x137417040198032) (w 0x3e00782e0895b 0x12b200ac01505c1 0x13ac23942e189d6 0x98626d826088e7)) (q (w 0xe2a138c10f04e1 0x41c23e438b820e 0x11f6269847e820f 0x121223fc4e70905) (w 0x1384245448389be 0x122e26b848e890b 0x124a247c4e30921 0x139424e449189d2))) (q (q (w 0x127626a849e8927 0x6a24fc4a50941 0x16640f1401b8972 0xa9a252c1190943) (w 0xf342a542a780b2 0xa1416644ad87a2 0xa2416644c387b6 0x79226bc3db0622)) (q (w 0x76c0fa44dd83a2 0x49c0fa44e18252 0x89c11584bc89cf 0x141e192826a89e7) (w 0x144228cc33f0aee 0x15ba295c5090796 0x8942b7452f8456 0x14ce18e85bc844b))))) (q (q (q (q (w 0x7bc29bc111072d 0xce4198808d081a 0x14fe2d481e48a77 0x7160e281bf030d) (w 0x4ca2a1c08d0669 0x4f41d841938326 0x5400c848a8b33 0x2d41a545a9801e)) (q (w 0x184e110843e8b7b 0xcc22b9c4330ae5 0x121a30ac26704c6 0xa8c1a34487889a) (w 0x103c1d84617886a 0x6760ce82008c33 0x170a0c5c18b0881 0x10fa13ec3eb04fa))) (q (q (w 0xe241c944418436 0x187615183b28c37 0x9aa1c8c3910825 0x10e41cc461f8062) (w 0x188e10d824a8c43 0x11fa312c02502b5 0x189e0078019002a 0x187a0c5c18d0315)) (q (w 0x149c2d4461f8212 0xb8c17385c28b53 0x170e14b834885c7 0x18a61a182f706e5) (w 0x10ea315c01904d9 0x12541f7462d85ce 0x126c1fc446788ce 0x3c00a848e892b)))) (q (q (q (w 0x1822317c5610032 0x10cc0ed80a10b9e 0x4f40ad46098ae6 0x185e19086168c63) (w 0xf5c319c2a30595 0xd0c17b82908c6b 0x2c05086378682 0xbdc00782908c73)) (q (w 0xd3231dc3410686 0x85c21f463d855a 0x18aa320c53b0c7f 0x9b2315c29f054a) (w 0xa5416446438142 0xac16242958b36 0x4f40ac459b8596 0x191e05a82008c8b))) (q (q (w 0xca413746498692 0x6c60d8824c8c97 0x9320cec19d0499 0xfac1c9464d833e) (w 0x1854296427784ee 0x19461f5843a8c9f 0x14a2329c13f03f5 0x19561328263056e)) (q (w 0x10f232bc18f023d 0x2a40684659844e 0x190232ec05f0cb7 0x85c2d9464184f2) (w 0x198613c82b88cbf 0x9ba331c05b01a1 0x16c23e466580b2 0xc41cd813280b7))))))) (q (q (q (q (q (q (w 0x32c01e80d08737 0x34412a81ee8ccf 0x9fa12ac02b0062 0x4ca13fc44508ea) (w 0x4b41cf41338b9e 0x28c23e447587e6 0xe341cf45cf8136 0x19061e586408cd3)) (q (w 0xcf2335c3210699 0x9e41cb466d8642 0x19c6142833c8cdf 0x62e114818b049d) (w 0x7ea339c3110705 0x1632081c103020a 0x84c2ce41058406 0xd02109c25f04b6))) (q (q (w 0x187a2c6c33d005e 0x16760f781f303b6 0x137233ac1d10825 0x10541a046778462) (w 0x85c12546798696 0x3d430284c08cf7 0x19fe05a83448cfb 0x7ba340c2a10765)) (q (w 0xdf2341c2070252 0x130232ac6550606 0x1a1e07a86858a5e 0x1872344c30b06f9) (w 0x3b4126461d886a 0xed2346c1b70d17 0x3c130416182c2 0x1852347c30b0032)))) (q (q (q (w 0xdb4342461586b6 0x138230ac6150a5a 0xf4415c44e18862 0xd32342c26304ca) (w 0x9a42094691886a 0x1a4e133850503a2 0x15fa34ac1970261 0x9942cc457f886a)) (q (w 0xc3c347459984d2 0x84e10981ee8d1f 0x1a5e094820303dd 0x79234cc2850685) (w 0xbdc1a1469b8462 0x18a41a0469d8682 0x1ee0e4807a8c53 0x9321e4c3c90b31))) (q (q (w 0x1504347469f836e 0x1a8607c83808d1f 0xd2a351c36b067d 0xd22023c347008e) (w 0x10bc34c42ab8556 0x99c2a180c88d33 0x2f42c3454384c6 0x141427984dc8b0f)) (q (w 0x1a9629680ad014e 0x1a92353c0bd0a61 0x150e0648543011a 0x13402b868509e1) (w 0x13c22a1c6a70a86 0x81405943c98792 0x193a059c0cf0192 0x145a342c35b06da))))) (q (q (q (q (w 0x1a3a343c0ff0d0e 0x28428c468f802a 0x150c097861f051e 0xfec294839f073a) (w 0x136c1be8311061e 0x10c41bf84430a2e 0x2b4142833e87f7 0xfee34383fa8a87)) (q (w 0x1a9618886870709 0x110c28b867d06f9 0x109c2bb852d0d4a 0x1952296c31107f6) (w 0x14a41e286558d0e 0xfec1c6853d0a5a 0x14f41e4852887f7 0xfec1e983db07ba))) (q (q (w 0x145c34f84aa8793 0x13c407480ff01fa 0xca404543fb86fa 0x12ae05d809d03b6) (w 0x6f420e820d030d 0x47c203845b0386 0xec41f4818f0342 0x13c41f083970726)) (q (w 0x18d429e83c10b32 0x150426d82650a62 0x9a4131800309b2 0x14e4032831103ba) (w 0xe18883fb0792 0xc29483cb0ca9 0x145a001c3c90a72 0x1a1426080ff0a5e)))) (q (q (q (w 0x69c12e420d8006 0x3bc12743b182d2 0xc2c2a0868e8793 0x193c1b2838305e6) (w 0x83430a85170886 0xaaa001c00306b6 0x17c26b420d817a 0xfee05a80c88557)) (q (w 0x32222dc3250d31 0x1a4a260c0b5009a 0x2d40fe40038006 0x136602f82c689af) (w 0x11a28bc0ff0705 0xca42bf4529864e 0xf6c14282c48a5b 0x14d229ec29f0612))) (q (q (w 0xac41a340038006 0x14d634e837305b2 0x166607980a501bd 0x19b22cbc0ad0b2d) (w 0xc9c1a54615850a 0xe8c34a839c864f 0xdf231ac41b084e 0x27c22d464f8622)) (q (w 0x195602c80ce88b7 0x7d2336c3f30741 0x7d233ec0ad0866 0x1a162188129013a) (w 0x1212343c2270495 0x192a347c09d0152 0x10d41a4834b055a 0x4a40ec81f08c97)))))) (q (q (q (q (q (w 0x7060dd81c08d27 0xed41db8435055d 0x1a5617682ce855f 0x1a7e0488097089d) (w 0x10f4012844f0d29 0x1a960f1843f03ca 0x160a30ac42f0c29 0x12641fc458386d6)) (q (w 0x10cc05884e68933 0x1a9e188840689cf 0x7d2354c2a30bf5 0xbac15b46ab8856) (w 0xbe617c828e8d5b 0x56a357c0ff04b9 0xdb42bb46b1809a 0x2b42e946b38642))) (q (q (w 0x182235ac0ff0ba7 0x8d43494609864a 0x5ba349c2030862 0x17520b7c1c707b2) (w 0x17406845d5811a 0x181a35cc2090d6f 0x2ec29646078782 0x3f418b83828a5b)) (q (w 0x1af604685808d77 0xe2a083c269020d 0x2b4347426984d2 0x165e21985968717) (w 0x1662338c42f0ce1 0x81c34245998476 0x18e621986388d0b 0x1942304c0170c11)))) (q (q (q (w 0x3b40d8465186ba 0x146605685188363 0xec212ac02f04a9 0x10841dd43b18376) (w 0x76c34243b7876e 0x18e619286388777 0xb8a13ec35d04f9 0x81412a42e385ca)) (q (w 0x18b61ae862c84ab 0xa56164802f0529 0x1702342c1190b01 0x4740f3468f827a) (w 0x79e081827e823b 0x190a13fc56b0c4d 0xcc2313c3410162 0x262321c35d0b96))) (q (q (w 0x1116081844508a6 0x32a229c0a90cc5 0x19f2331c0bb013a 0x4ce05684330266) (w 0x14d235fc0ff01a1 0x180c0b385cd028e 0x334314825105be 0x3421980d10b1a)) (q (w 0x8ec212805d0012 0x15cc056812703de 0x139e10284e70856 0x7ca29ac1c702cd) (w 0x440ed85190cbe 0x139c27280ad0866 0x2f42ad4011840a 0x8140568057019a))))) (q (q (q (q (w 0x4627380110926 0x540078019093d 0x8a421f44e7896e 0x28427086388a33) (w 0xf402083488143 0x10d415185dc807b 0x138608185e28083 0x113a299c1030a65)) (q (w 0x40c224444f8206 0x1e08180068893 0x11b2235c10308d5 0x40c234446d8206) (w 0x1076081841c88d3 0x16420b9c10302e5 0x40c35245918206 0x40e081869e8bc7))) (q (q (w 0x50e00384630285 0x6400780150925 0x113c16744638ace 0x4fe09f85c08c07) (w 0x322314c0ff0709 0xd8a34fc0bd007a 0xd221b1c44d091a 0x1972226c64b0562)) (q (w 0x7841cc448d840a 0xe6613c83cb066a 0x10d40a482ad0771 0x1a9603e84448cbb) (w 0x180a1fcc19f07f1 0xbc068460384ea 0xcfa360c28f0056 0xb1a361c2870156)))) (q (q (q (w 0x1b16143833f004e 0x1582363c1c70a01 0xc44201461d8c3a 0xf44363440387c6) (w 0x1b2e1d0856a8d93 0x17ca366c11902bd 0x199c0f9859d0856 0x582367c433015a)) (q (w 0xeca0b0c3e502ca 0xe6c368c3b50092 0x76c1a1861f02c2 0x7bc0f984250856) (w 0x58621983e502f6 0x15821cdc3e50da1 0x10d42b046d3855a 0x196e2f7865a8dab))) (q (q (w 0x34236bc13d02b9 0x1b1a36cc0cf0106 0x14c36b46c7878e 0x100c23146db8a9e) (w 0xb7c16d82d507b6 0x110c23144038db6 0x72c27386c70806 0xb7c16d82d5035a)) (q (w 0x2f423944038a02 0x15aa363c6d9019e 0x4f410044038806 0x1b5a36dc0b50db3) (w 0x1a1428a46dd8786 0x344363808d0152 0x100c280804d01fe 0x14040d685670dba)))))))) (q (q (q (q (q (q (q (w 0xb5416d82df0c5e 0x4f42e246858806 0x6b434282050a2a 0xf0e28084030786) (w 0x1afa201c5730265 0x71c1e145c58156 0x1a1635a80108787 0x7bc1d2802f051d)) (q (w 0xf941f182d50862 0x1b1e08c85148d6b 0x153c13f80530d99 0xb541df83d707a6) (w 0xe7a13fc2df05b6 0x4641da856b082a 0x5740af81370222 0xf8c0d686c900a6))) (q (q (w 0x71c28081cb09ce 0xb7c1f283c30ada 0x153a364c2d505b6 0x15b41f286c90c3a) (w 0xe6c0a5461d8786 0x9fc273439b876a 0xb6c16a81ad0396 0x18741e1856d05be)) (q (w 0x57213fc1c70a02 0x2a4239461d80a6 0xdd41bf46c9813a 0x9b432d823b04a6) (w 0xb5427580ff0cc6 0x1454102856105be 0x94e195856704fe 0xe2c2cb865f02c1)))) (q (q (q (w 0x145410282530ab2 0xf0c2b6856104fe 0x5861e1856d0da6 0x52c022803f0199) (w 0x6041de83b302c6 0x5841e1856d07ca 0x9fc28a80ad040a 0x10fc1ad857684a7)) (q (w 0x108c21281f3042e 0x81421980ad04a6 0x1782129c27f0a2a 0x9e42b542df842e) (w 0x15fc2a786b506eb 0x17642b083390636 0x52c022820506c2 0xefc0ac81110302))) (q (q (w 0xecc0b18501035a 0x156436a83bd026e 0xf941e1856d04a6 0x294268808d02c2) (w 0x134416f827f0a2a 0x156413f8515014a 0x9440f7425384a6 0x5640888253018e)) (q (w 0x11401f83bf0a02 0xecc09b81630296 0x145410286d5077a 0x6b41f2818104fe) (w 0x5860b083c30ada 0x58e124821703ed 0x1b540c083e50735 0x9cc13c86ca84a7))))) (q (q (q (q (w 0x8ac127427f87c6 0x3ac0b08527035a 0x12921c5c1610a4e 0x294064439b844e) (w 0x7341c584d101e2 0x14540c0816102f6 0x52c0ac80450232 0x158421a83bd026e)) (q (w 0xefc0d683e5009a 0x60412983d30ad6 0x2340b143c38a02 0x14cc20a8425066a) (w 0x46417183bd0a2a 0x4dc09d81110236 0xf0c0ae815f057a 0xefc0d6854107ca))) (q (q (w 0x153c13c85010a4e 0x94c1e9856b07ae 0x75c0fe416382c2 0xcd41c584450d4a) (w 0xae402780510a82 0x58c14b850104f2 0xf5c2a783d30ad6 0x14ca1c5c253077e)) (q (w 0x13e028804f0a82 0xb8c027839b0715 0x58c14b82b9056e 0xf5c2a783bf04f2) (w 0x94c1e9856b0a4e 0x922027c50102c2 0x1460b08527035a 0x3a42b3836d0701)))) (q (q (q (w 0x14411584d1049a 0xffc200804f0ab2 0x58429381ad04a6 0x15ac2c2839e809f) (w 0xf941f181850302 0x934071820080a3 0x58429381ad026e 0x58c36a83b482c7)) (q (w 0x13e02783d907ca 0x1462b5843100a1 0x9340e480ed096d 0x58e0b08527035a) (w 0x94e02b866308e5 0x1b1a171c0630595 0xe842ac856b0bf2 0xae4088827304fe))) (q (q (w 0x15aa139c3e302be 0x4440a983a10c0e 0x6b4322427f87c6 0xe7a1c0c04f0ada) (w 0xbc2b5828f085e 0x4440a9827f0c0e 0x9cc02680c90702 0x6b41f283e305aa)) (q (w 0x153c027856d078e 0x15b436d80fd0b86 0x7342b38561009e 0x14040c0817b02c2) (w 0x18640fd415382c6 0x113c23d417b827a 0xd401081d70536 0x7ec0bd81590402)))))) (q (q (q (q (q (w 0xacc1e3813d0dae 0x15b40b1850102a6 0xd62a081ad009e 0x922027c22b09a1) (w 0x10940f841538456 0x10041c14163882a 0x934074856707fe 0x5842938035035a)) (q (w 0x586236849a806b 0xf941da81370b81 0x1460288500839b 0x9ce1cb86570725) (w 0xc1213fc1d303c5 0x75c209429b890e 0xc4e189837c85ab 0xe06234813b0891))) (q (q (w 0xe2e28a84330859 0xe2a1cbc01f0891 0x2d40fe81cf03a2 0xf941f383210ba2) (w 0xf4c1ba82b88717 0x156406483b5009a 0xe2c054854f0296 0x10d432582a3055a)) (q (w 0x13ac0a7817b0ada 0xd2414b83e50302 0x17ac12942b98ac2 0xae42808207019e) (w 0x113c24a42538ac2 0x75c2a086db0276 0x2d410081a103fa 0x2f405d8473003a)))) (q (q (q (w 0x140410386b68573 0x2ec36484730572 0x94e2b08253017a 0x3a407a804f0495) (w 0x972027c52704a6 0xf423942538886 0x94a15cc0cf0bd6 0x13c07f82050486)) (q (w 0x13e01a81850302 0xe406e810306c5 0x13740fe824b0d2a 0x10fc17681d10b82) (w 0x15042938227087a 0x3762b3804f0a2a 0x134235819f02bd 0x24404b80c9000e))) (q (q (w 0x6062a0808d03c2 0x10fc1ad844306fd 0x4ec358418581fe 0x2340f081810192) (w 0x192c347856c8303 0x74426b84eb0146 0xb0c16083a084a7 0xe9420d834a8583)) (q (w 0x1134158802b086a 0x44408c856b0582 0xf941f182db09d6 0x10d42e842c18692) (w 0x6042b685590587 0xb040ad8581027a 0x94c34f80c9009a 0x13c28a81d109ae))))) (q (q (q (q (w 0x32c04d82b88303 0x13440c085010412 0x614117821f0462 0x3fc0e8856109ae) (w 0x159c027851501ba 0x376071824a809f 0x1420c0c3170811 0x1461df83d10796)) (q (w 0x159c01a83e30d4d 0x1442a7804f077e 0x1a9c2a74051809e 0x159c01a83e3078a) (w 0x73201ac04f077e 0xd42b68561086a 0x14428a804f077e 0x17040a881e2806b))) (q (q (w 0x16e2027c1d10492 0x9e42bd405187b6 0x61620a834a82a3 0x112204ac0950ced) (w 0xfb421e41cd812e 0x8c15a81e684a7 0x79e11482528047 0xf5c129c3110589)) (q (w 0xae610d843c856b 0x402160c01f0c49 0x40608c81d10226 0x9fa16dc35d0901) (w 0x45c2c0427f843e 0x8140f74375812e 0xe6e0c7815e8717 0xe861c683d30739)))) (q (q (q (w 0x10120c3c035030d 0xd411e43a5806a 0xf0e01a85cc847b 0x712007c035001d) (w 0xd400a41c5806a 0x6601a8018802b 0x18aa1f1c0350c75 0xd410943e5806a)) (q (w 0xd601a81c08427 0x70607980ff0995 0x7e21f3c00f0939 0x5424841f98862) (w 0x412200c00f0032 0xf9a202c23b01f2 0x11ce00c83e7802a 0x4961ee81250cd9))) (q (q (w 0xec609483b10785 0x11ee007801908f9 0x11aa240c4150b15 0x12ea10cc2190446) (w 0xc5c03d42238456 0x4442d1407b81fa 0x26c0518492890f 0x6400a801a8147)) (q (w 0x3f4251449b801e 0x5423d44a381ea 0xe661cc843c88f7 0x59a202c4430809) (w 0x180a0b3c14500ae 0xb9415b427b84f6 0x29411e81ee85cb 0xe7c01782f8847b))))))) (q (q (q (q (q (q (w 0x10940fa802f8746 0xdbc00c42f98842 0x17d401744b786ce 0x12dc1f344d18d2e) (w 0x10841d143e786ce 0x68c0a64421882a 0x13ae1ae859089af 0x5a21c2c30f0709)) (q (w 0x402280c1090216 0x6b40af4101822e 0x98e131827a8a2b 0x9ee101812909a1) (w 0x19a21dbc2a1076d 0x1c10c44d187a6 0x44e08981e28a4f 0x1a121dbc3d7076d))) (q (q (w 0x18403d4541840a 0x153e1eb868080f7 0x1112133c2670a65 0x81c2e944458006) (w 0x15661e386d68a67 0x189a011c2650045 0x105417c42658866 0x9ee218827a85f3)) (q (w 0x8a1d8c2030761 0x9e419a4023806e 0xc34183800e8ac3 0x159e25684f4861b) (w 0x12b42b383cb09f9 0xafc178828e8acf 0x14441e08512857f 0xf2c1e0854c8ad7)))) (q (q (q (w 0x152c1e285688a9b 0x6bc126454d8a9a 0xe3409585ba8adb 0x874116846a8257) (w 0xbc61788290845b 0xb8400a801904d5 0x17022bdc28d0516 0x17540f4457f8272)) (q (w 0x12520f4c119094a 0x24c003449588da 0x100a116c22d011e 0x472201c423084a) (w 0x1942d740938126 0x48c0f8411d8412 0x5e412145858406 0x14c259458b82ea))) (q (q (w 0x16e6170826e8b5f 0x1b3a2ddc063058d 0x15406345cd840a 0x42c08e84de8ba7) (w 0x1c6038824e89bf 0x93e28983c50a11 0xc4a2eac0ab0c69 0x1074237431381ee)) (q (w 0x2c4300441d8372 0x11be19083468163 0xd1a300c4430d41 0x4e41c046038836) (w 0x34e069820e8703 0x83e19f85d50679 0x52a175c2eb07dd 0x17561da83b30092))))) (q (q (q (q (w 0xac20d3c1a70bd9 0xa7c1a345ed808e 0x9ac1f282b48c33 0x5400c800f0802) (w 0x189618784728803 0xcf2301c4150c05 0x44a313c57b06d6 0x10ac1a34113845e)) (q (w 0x9bc1a3462b884a 0xc5c1be463584da 0x14d231dc35b0926 0x43c1dc42038406) (w 0x138c21a82a30216 0x19161b382e08a6b 0x17da280c1c70a01 0x19122fbc10f0216))) (q (q (w 0x10d41da464586de 0x13a4085810f0caf 0x10cc0fb465b89c6 0x89c11584d50b12) (w 0x1214084810d042e 0x19a60098017001a 0xd8a172c2e905c9 0x10f42b7836385da)) (q (w 0x122c26d8669087e 0x19a60098017001a 0x19141bf83fd06f9 0x14bc27284b901ea) (w 0x4c00680170916 0x138c27485f70552 0xf5c29a43fd8cb6 0x14d6112801a8973)))) (q (q (q (w 0x16422fbc3c702f5 0xd740d781b303aa 0x4f421f824903f6 0x7d410b820708fa) (w 0x136c084810d03ee 0x1354334848b07fa 0x6ce00b8013001a 0x5c245852f0035)) (q (w 0x17da322c013001a 0x294322465b8b86 0x18c24f464589aa 0x92c07480ed01a2) (w 0x19b6009800d002e 0x18ec12580ed093d 0x120c32084e501ea 0x7bc10b823f0cda))) (q (q (w 0x122c0c1810902ee 0x5de009800d002e 0x181c14b86470699 0x5dc103847d027a) (w 0x105420d843108fe 0x5c24786450366 0x13543348013001a 0x1a3c23e417787fa)) (q (w 0x5c009800d07fa 0x8fe11384dc8367 0x86400381410b81 0x11c40dc421989b6) (w 0x92c0a0844901da 0x53c26d81890b82 0x25c10c85bf0366 0x744329823f0122)))))) (q (q (q (q (q (w 0x5dc334848b07fa 0x92400b8013001a 0x8fc04880970432 0x19a424583fd0ca6) (w 0x5c009800d03a2 0x19fc1a4414182ee 0x62604881cc82ef 0x1420d9c31d0665)) (q (w 0x145a028c10f0212 0xd2427282b105fa 0x137c0a080130566 0x1a3c0fe84d3016a) (w 0x7441d4814109c6 0x50422184e4821f 0xbf4158410f821e 0x96c32f837e8373))) (q (q (w 0x90c27280ff0886 0x504102817d0306 0x1244087c10f09aa 0x60e1b6833e82fb) (w 0x5f20e6c36506fd 0x5f60098017001a 0x42408682050cf9 0xdac1b282e08213)) (q (w 0x866219833c821b 0x8cc0da839b0879 0x8fe0558342836b 0xe6e04e80a9091d) (w 0x123a1fec3610c81 0x7f2238c05700ba 0x544198407d80fa 0x136e154860c82a3)))) (q (q (q (w 0x137e21a82a9068d 0x139619083650cf1 0xe021c2c36b0709 0xa8c15a4517843e) (w 0x8fe143823e856b 0x141a0c1c0a70305 0x199c06883410056 0x141e07a836d0306)) (q (w 0xdca303c0bb0699 0x3a1b9c2d105b2 0x1a8a1f2c3e5053e 0xd94239428b8516) (w 0x90e10882428c1b 0x18ee05e80bb0939 0xdfa312c30b0c49 0xf9e2f285e707ce))) (q (q (w 0xdfc2f283850c19 0x194e02985588c8b 0x11a334c1d50701 0x27c098849d0842) (w 0xc8421783430156 0x143c2cf86448843 0x10414084728cdb 0x19e619084df056a)) (q (w 0x185429e85830c19 0xc8433c856b085e 0x10bc31384728a7b 0xc9c04183408ad7) (w 0x4ac24e856b06ca 0x137c21784ed0cba 0x14ac1e88435071a 0xc8429e8509049e))))) (q (q (q (q (w 0x20c1a543bf877e 0x192c044842c8a7b 0xc8429e834106aa 0x2261c68435085e) (w 0xe821aac43509b5 0x1b0c31d44db87e2 0xefe1df850e8a7b 0xd0a005c00b0111)) (q (w 0xc8404f80890af6 0x4ac24e8089885e 0xd541c684d50cba 0x18f416e412b87a6) (w 0xa342bd863b0112 0x22621a832109aa 0x10bc1d083f30841 0xd54095808907a6))) (q (q (w 0xc44287408987a6 0xd9c279843e8257 0xfce287835b0c4a 0x97410881250481) (w 0x71c2ba825f0d82 0xd9c092c50309da 0x142429583d10c4a 0x143c1bc837705e6)) (q (w 0xfce287831107e6 0xfce1f983bf0a19 0x10da210c43508dd 0xaec15b8053024a) (w 0x10d41a384f3052e 0xd4c285850d087e 0x1424254836506ce 0xde418883170c4a)))) (q (q (q (w 0xbcc1ad830306ee 0x15ba15dc50f07e6 0x494288434789e6 0x138413a827d0bfa) (w 0x1414297843f0466 0x4ac28482f30606 0x191428583170952 0xde41f384bd0c26)) (q (w 0x144c1f9850f06ee 0x190a092c35b0576 0x4ae0fe84e10822 0xd5213ec05f0cc9) (w 0xdc14e42bb87a6 0xdfa1a9c2b7057a 0xcc21aac383024a 0xab4348437784c6))) (q (q (w 0x72c221818086f3 0xd941f282c68303 0x13543618287024a 0xd2427283e48397) (w 0x72c24e863b013e 0x14f40c241cb89aa 0x143c0e5836b0b06 0x18ec32d41858642)) (q (w 0x614032805f09da 0x1aa0c2c6170a26 0x32c1aa820904ae 0xd1c0bc85030b3e) (w 0xd041b684bd01b2 0x1ae24e809f0116 0x1ac045c0ab0c1d 0x6e416882d905fe))))))))) (q (q (q (q (q (q (q (q (w 0x105421284350562 0x1ae19083490696 0x12f422183470a05 0x30c01583550306) (w 0xae01e806b0c76 0x143c01580590309 0x1ae1a384bc8057 0x344105806900f5)) (q (w 0x914055850f01fa 0x354073406980d6 0x11ac22c800700da 0x3b40d8824b0452) (w 0x1ac06d80690952 0x14140fe81d503ae 0xfb41ca4069803a 0x144c0448511022a))) (q (q (w 0x7540eb813d0702 0x15d40fe8201081e 0x7428280f301a2 0xefc03485030156) (w 0x1b601580b50c76 0x22421e83ed0a21 0x4f41c085130466 0x7f410081d503ae)) (q (w 0x167c06885750a0a 0x2ac00e806d097a 0xac05a863b00d2 0x140c221866c80d3) (w 0x29c2d3406d8a1e 0xac287806d00d6 0x13cc125402b80d2 0x1b607b837c80d3)))) (q (q (q (w 0xb601682fb051d 0x1ee28e822b098d 0x12ca044c43108e9 0x67c2bc40ab81da) (w 0x1964061c2ed0492 0x11ea06ac227087e 0xb22073c36506d6 0x3ce136826b07ae)) (q (w 0x30e21f80c30879 0x3de1fc819f02c1 0x8a4124818d0879 0x10ec17386ac822b) (w 0x10cc2c9416185ca 0x61611c858482f3 0x19820c6c3290c0d 0xb8420041b98796))) (q (q (w 0x54613c81508397 0x19ca107c42f041d 0x136a12bc44301fe 0x68c2ea42b18506) (w 0x12ea0d1c407076a 0xc2c18042d181ea 0x10f40c785be85b3 0xa0c0e5418f845e)) (q (w 0xea415a82bb0082 0x5d60ba85fe8507 0xb8605d80bd0925 0x4a40d1c2bf0345) (w 0xe3421a83b3025e 0x10c41e983a109a2 0x75408a8380857f 0xc0fe820103ae))))) (q (q (q (q (w 0xb9e2f6860285cb 0x8b62df822d0b01 0x15da171c2a305c5 0x1922176c32306ca) (w 0x1aaa17dc17b052e 0x10cc056808b0052 0xccc18e82628053 0x2f432a43338672)) (q (w 0xd36213834c8703 0xf0430d4383877a 0xd7420685c8872b 0xd84199427784ee) (w 0xf0607a837c877f 0x12a2173c41b05cd 0x19342c843e78d1a 0x1a20c5c6230316))) (q (q (w 0x140c28780e901ea 0x584076818a80d3 0x142403c824f0952 0xd3c14b82ff0552) (w 0x4941ad85050692 0x143c1b7836708e6 0x4ac24a407980d6 0x4ae311819d024b)) (q (w 0x8a410081a10249 0x1e405a843f0436 0xac285850506b6 0xf142e1816080f3) (w 0x188c24a8591016a 0x45407681b10256 0x14141be83170952 0xae015850b0a1e)))) (q (q (q (w 0x1e4015864f0a11 0x140c034850d0a1e 0x143c18b83e68057 0xaa40bd851280d3) (w 0x741724079852e 0xd24092c0b50c76 0xdbc1b3847300f2 0x12a407e837d00d6)) (q (w 0x14341e880690d1a 0x17dc28940698a1e 0x4941a482970546 0x13b428680690a12) (w 0xbea015c5030056 0x532034c13d078e 0x110c1aa406b807e 0x143c01582450b3e))) (q (q (w 0x1b61b6806c8057 0x2341df82570a8d 0x2b42a880a50992 0x274054848f0066) (w 0x49612285a080f3 0xec41d2412b820a 0x11c20a6c239038e 0x2b400886bf0c72)) (q (w 0xf742ae83fd0aa2 0x69c08e8547029a 0x8ec1e184c9024a 0x4610284e30256) (w 0x4600884430ab5 0x3dc00f83c50579 0x11ac19c862d000e 0x9340cf84eb0b22)))))) (q (q (q (q (q (w 0x2e407182630c46 0x1642003c115016e 0x10440ea81a10c86 0x45400381fd0402) (w 0x4761e1802a800f 0x172a092c6930055 0xf4c044412b85d2 0x2f41bc4089871a)) (q (w 0x62e0eb8668829b 0xc020cec21f087d 0x4ac23341a7853e 0x112c0c881190672) (w 0xb5a11cc43b087e 0x8a42364027804e 0x7a62d981e8849f 0xf8a0ccc19907e9))) (q (q (w 0x95401542e589be 0x40c16d833284ab 0xc33a8269020e 0x7f40c582008207) (w 0x89c02741078006 0xc11785168317 0xba629d802a84d3 0xbee048809704d1)) (q (w 0xbfe27a827909ed 0x16e2180c30d0b35 0x88c277430d801e 0xd5611584c88447) (w 0xc6c26f43a58a3e 0x5b41c385368763 0xc321c3c1490cba 0x214135430d802a)))) (q (q (q (w 0x21619e858d06b2 0x11f211dc23b0055 0x16b405285ef0cce 0xf0e12b84fa877f) (w 0x83a180c0410601 0x16f40fe420f850a 0xac1f3c1d107c7 0x10d426f80e70aee)) (q (w 0xd1c25d43ed8642 0x175c07f80f509de 0xc842bb83410c06 0x13bc111856e868f) (w 0x110c2f243f38976 0xd1c1b683f301fe 0xd0420a82e6868f 0x39e190834701ce))) (q (q (w 0x29c0e8869b0975 0xcac073808d0b1e 0xb9e359802a81cf 0xdfa057c0af0055) (w 0xb461ad836105a2 0x34433380bb00b5 0xaa02dc0fb0196 0x76c01540a5814a)) (q (w 0x816102802a83b7 0xaa13dc3d504f5 0x8ac2d443478b9a 0x48c01543d58936) (w 0x7c60f8802a8247 0xaa0fac1f50055 0x8d401541f383e6 0x2b6056802a846b))))) (q (q (q (q (w 0xaa0fbc1f70055 0x27401541ef83de 0x2a6054802a813b 0xaa1fac4330055) (w 0x7b401543f98862 0x81e103802a83db 0x902093c1270055 0x7ac015424183ba)) (q (w 0x7660ec802a83d7 0xaa11bc2370055 0x4b401541298252 0x4be097802a825b) (w 0x4c2105c1dd0415 0x77409a413183ba 0x10062bb802a826b 0xaa218c5ad0055))) (q (q (w 0x17cc01544338bde 0x112e2fc802a886f 0x5fa22cc5f50055 0x1844015417f83ba) (w 0x11b631c802a88d7 0xaa237c6090055 0x150c01544738ae6 0x1276341802a88eb)) (q (w 0xaa082c1050055 0x84c01544a98b3a 0x12ae255802a8427 0xaa25ec5990055) (w 0x165c015445188a2 0xeee1dd802a89ab 0xaa132c2650055 0x114c01544db8cc6)))) (q (q (q (w 0x1396320802a88a7 0xaa050c0a10055 0x150401541338266 0x13ce299802a89db) (w 0xaa246c48d0055 0x7e4015416382c6 0x1016202802a83f3 0xaa240c4810055)) (q (w 0xbe4015423d847a 0x6160c2802a85f3 0xaa201c4030055 0x42401542038406) (w 0xe2e1c5802a8213 0xaa10cc2190055 0x2c4015417982f2 0xbb6176802a8163))) (q (q (w 0xaa15fc2bf0055 0xff401540298052 0x1e603c802a87fb 0xaa1cdc39b0055) (w 0x22401540118022 0xefe1df802a8113 0xaa0eec1dd041d 0x45c134402b84f6)) (q (w 0x170426e8581016e 0x2e42f1420f868a 0x97c1a28217016e 0x440e88443038e) (w 0x4607f85310412 0x1e425e82050425 0x17f4197820f0476 0xc5c2a384b107a2))))))) (q (q (q (q (q (q (w 0x110c30082570606 0x3fc1ad83610992 0x83e00884f90aa2 0x95c10284e50a8d) (w 0x10fc0c8853108ce 0x84e2a8820f0876 0x38c03a815500e5 0x10440fe81fb01ca)) (q (w 0x84c316864305de 0x604258801109f2 0x1544107843b07d2 0x170417d823880e7) (w 0x4427c853100e6 0x462a8820f087e 0x7da039c32d087d 0x8dc0fb4075842e))) (q (q (w 0xd5c06c40e583b2 0x55610d824e81b3 0x14920c0c0ff0919 0xdf422180e90d0e) (w 0x994020831106f6 0x13a419080470bba 0x2f41a4420f8082 0xd042c380848427)) (q (w 0x13a41078415083e 0x69a020c3210082 0x20c021c4910086 0xa7c36284150682) (w 0xd3c18384df0c32 0x2d42e840838642 0x10541408219068a 0x72a042c3210b06)))) (q (q (q (w 0x10604280830082 0x1b0c04f810f04d9 0x19ac06085da8107 0xc84023808304d6) (w 0x104087809f0d86 0xcf42c3826a8107 0x27c0878083082a 0x20e02083210d86)) (q (w 0xa1c020810f04d5 0xd0420a8047067e 0xd62020c3210106 0x10400c8327010e) (w 0xd0420a84170c32 0x10619080850106 0xd3a041c231087d 0xdac1b280190176))) (q (q (w 0xf401340858082 0x10a013c33b058e 0x13a40138343050e 0xd3c18880850082) (w 0xc8414f860309be 0x9c2b882d68087 0x43c14f86030642 0x2140208043041a)) (q (w 0x8c422540278622 0x3c24d826b087e 0x2140138015021a 0xd6c1b2836b06da) (w 0xebc32440278082 0x3f42294041852e 0x105421281f48087 0x4ec05c81fe810b))))) (q (q (q (q (w 0x9e43108150810f 0x6fc07d8258813f 0x147c2d083468183 0x10fc1ad8400821b) (w 0x1684333410f842e 0x10ac19280b1091e 0x43410280ad021e 0x44433740b18a3e)) (q (w 0x43e0d085c0821b 0x2b41dd847101a1 0x138c283855a82a3 0x2c20d3c0ad07f2) (w 0x69e0d384c90ade 0x7f425880b50ba5 0x4bc0e7848f0d1a 0x85c0f781f302f2))) (q (q (w 0xfe40a884f9034e 0x12720a8c0b1015a 0x3a405880ad0cf6 0x1a34258417982a2) (w 0xd5405841bf81e2 0x5e427c81a7037e 0x332058c0b102a2 0x7f425880b500aa)) (q (w 0x73c0ed848f0d1a 0x7bc0f984f9025e 0xe9202ac3f9093a 0x85c1228055014a) (w 0x54605280d080ab 0x3ac25884c900c6 0x1c2a380e901da 0x1542a885310496)))) (q (q (q (w 0x442ad40558162 0x15605880550a3e 0x130a031c0a70d31 0x2c622d805104fa) (w 0x3ae17983090619 0x5e622d83230162 0x5e60bc83db03b9 0xb2417a82fd0619)) (q (w 0xa1421783df0afa 0x14413e8323084e 0x5e60bc80b108b6 0x2c40bc80eb08e9) (w 0x9b2058c45b0646 0x16616682c500b2 0xd6c03180830995 0xf6c02c83110ce2))) (q (q (w 0x14422d842f047e 0x14614280b1086e 0x13e401383ed01cd 0x3fc1bf405989f6) (w 0x66c2bc40638886 0xfa421d835d0296 0x16427b83a909e2 0x10d41c683b50da2)) (q (w 0xe7c01881a28107 0xecc02c8083073a 0xfe2018c435071a 0xed409b80310b82) (w 0xc61e98435071a 0xd4a041c31d05a9 0xfdc27f40b188ee 0x3d411140e78062)))))) (q (q (q (q (q (w 0x18c168837f087e 0xe5a031c05909ee 0x58418e82bd0532 0xfbc19c83310c5a) (w 0x3ae1e2843b05d6 0x125c075835d09c1 0x86c114815508d2 0xd7408a846681d7)) (q (w 0x13bc075843d087e 0x39c27d80630886 0xe3c02c84f709e2 0xf02018c03109fe) (w 0xd8425d84fb0622 0xc427a805909ee 0x129c0d6868a80c7 0x13ec1888313080e))) (q (q (w 0xf0c11183c309de 0x10fc21d83e907b6 0x13e401884f500c6 0x18e13a84668063) (w 0x10ec21f82330672 0xc41ad838f09e2 0x16427b84f50976 0x199c097806681cf)) (q (w 0xe2c07f805b01a2 0x85c11582230aea 0x39c04684bb012a 0x10fc02c84f709f2) (w 0x1a02dc03106b6 0x13d402c84f709e2 0x15d40ed83be81cf 0x40a075c4ef03f2)))) (q (q (q (w 0x11a409f84ff0762 0xe3c27883330312 0x16427b803106b6 0x170401c83448207) (w 0x3ac10f81030073 0x13e421d82170322 0x39c27780f9087e 0x16c1b7836708f6)) (q (w 0x13ec27a803106b6 0xdbc1b3847a80b7 0x1362073c4fb0062 0xd3c05d847d0512) (w 0xf0c1f940eb860e 0xf94075410380b6 0x40c1b7836701ce 0x16c27d84f90b0e))) (q (q (w 0x10fa018c4d30062 0x187c1e1820b00ea 0x11f402f85b7058e 0x180c05d862b0b9e) (w 0xf94183834f041a 0xd6c1b7836708f6 0x3d432780f509a6 0x1194058405b89f6)) (q (w 0x16432884f680eb 0x159a058c03109fa 0x179c23d40e78062 0x89c29f40eb8bca) (w 0x77c03983908207 0x40e08181e100e7 0xc1421c80ed0495 0x8401282bd0672))))) (q (q (q (q (w 0x1194230848904e6 0xe542d18103059e 0x13d427b84f10712 0xc427e805905fe) (w 0x3b6058805b01ce 0x4010829d0371 0x1194230847704e6 0x13c4206866f059e)) (q (w 0x16417f84f509ee 0x3b4058803109fa 0xe42010c05b01ce 0x117c22b809900fe) (w 0xbfc06d839304e6 0xc427e8561004a 0x13d402c84f701ce 0x1f404c407f80b6))) (q (q (w 0x79c08f845f08ae 0x9406d807f081e 0xc427e80210ac2 0x16c27a805909ee) (w 0xa74002809880fb 0x1616d845508f2 0xa72037c06f00e1 0x1bc0dc80050002)) (q (w 0x11e42448353060a 0x1f404f82db08ca 0x13c401085610662 0xbfc27a80db09ee) (w 0x2c401884fd00b2 0x602d80e701da 0x10f425080730a7d 0x16417f84f7044e)))) (q (q (q (w 0x16c073803109fa 0x17a407540018002 0x13bc27d80f90886 0xfcc000c4f90002) (w 0x8ac2ba40058786 0xd8404a843f09ca 0xc427e800509ea 0x425d805909ee)) (q (w 0xa3a002c2090003 0x4ec1bb4021825e 0xc60fe82010822 0x129202cc0390285) (w 0xdc222405b813e 0x7e15e82b7003e 0x7a201bc0ff0d71 0x13cc050406f879e))) (q (q (w 0xa423580bf0266 0x4435f80cb0cce 0x1542ad85a100f2 0x19aa014c205048a) (w 0x9c13582e1054a 0x144201846f08e6 0x112c084820509da 0xc6420440718642)) (q (w 0x66407d825106e6 0x12a406886bf0862 0x18dc004808b04aa 0xc8405683f5040a) (w 0x1c426a844b05ee 0x36425540718052 0x12a4135823b046a 0x112c26a83f50212)))))))) (q (q (q (q (q (q (q (w 0x332039c0ad040a 0x2b410280bd007a 0x1cc146807080f3 0x1c6014844b00f2) (w 0x7ba039c3eb0af1 0x3440e0807985be 0x1ca03ec0a9040a 0x80421d813d0272)) (q (w 0xc1b080010ac6 0x3440e0807d024e 0x2a410280cd016a 0x5c400040738aa6) (w 0x1cc097807880fb 0x2a410280d10382 0x178426540738aa6 0x10cc03cc2170476))) (q (q (w 0x1c42a9820500e6 0x80409e857880e7 0x85c000843f06ba 0x34219811d0336) (w 0xf440da810680ff 0x1fc2578545098e 0x2d402684330476 0x10c00080cb01a2)) (q (w 0x1cc01b80ff0302 0x814001801d0152 0x18fc082401d80e2 0x1aec1bf806706b6) (w 0x6a01bc44301fe 0x41420282170bc2 0xc7401840438886 0x6c05a85d906c2)))) (q (q (q (w 0x34421880b3011a 0xacc0218001006e 0x81407f84db090a 0xc433984828063) (w 0x81407f84db0886 0xc426d84928063 0x8140148071003a 0x1204194834a806f)) (q (w 0xdc0e083610c7e 0x124c04e82e10aa6 0x1c400e8031040a 0xab41a4401d8052) (w 0x88411984e08063 0x15241e2843f02c2 0x15941098297054a 0x2f400183610062))) (q (q (w 0x5ea018c5530382 0xc400e4037878a 0x158a018c0710052 0xf2c2b280010056) (w 0x158a021c3c507a2 0x10a40f9406787fa 0x44428a40738832 0xf4403c81ef04b2)) (q (w 0x31c02680570002 0x7c203fc549040a 0x57c20d842b0222 0x13402b800106f2) (w 0xffc1dc408b817a 0x26622c82ad086a 0x16ba033c3f900cd 0x4dc0ec815d038a))))) (q (q (q (q (w 0x1524009809903e2 0x17ea04cc001035a 0x4440c98159026e 0xab400480010132) (w 0x5941c34009835a 0x158c0ec827903e2 0x19c004802b006a 0x96c12c81ad0116)) (q (w 0x132c2a480130086 0x8141c0807f014a 0x154c03c80bd0aa6 0x12cc32980008013) (w 0xae0d680c10376 0x132c0ec806703e1 0x444259823d038a 0x4f42ac815900a6))) (q (q (w 0xd61e281ad040a 0xd403fc1c70001 0x159403c82590056 0xe042a480130012) (w 0x121a004c553040a 0x7642b181f104f2 0x1241a8402b824a 0x6140b182030856)) (q (w 0x19c01581870246 0x15c06380a50996 0xe042a480bd0026 0xd7c011402b840a) (w 0xccc2b0833502b6 0x7cc0f8808d0222 0x4342b1402380ce 0x8c26581f9047a)))) (q (q (q (w 0x2040e7840f0822 0x4f401b820103f6 0xcc009802b0002 0x8e10283810a92) (w 0x31c039803f0779 0x2f410280a50057 0xaa01ac2ad086a 0xab421a80bd040a)) (q (w 0x10b418d85d88057 0xe340968187042a 0x7b40f585df0ac6 0x4c088802b011a) (w 0x152401a84cb086a 0xba015c2050702 0x1ce22c83f907a6 0xba408d835f04cd))) (q (q (w 0x158c13c85610bbe 0xac1c5808d00e6 0x159401980350996 0xe042a480430046) (w 0xae2a98009040a 0x402b814902dd 0x10c01185650056 0x154c10283810a92)) (q (w 0x10d415683828047 0x18c4000402b817a 0x2019c04d00ae 0xdc2b180358252) (w 0x12c04682970bbe 0xce0888033018e 0x19c0fd81cf03e1 0x29400084cb027a)))))) (q (q (q (q (q (w 0x1594019838b02ce 0x16d40d581a50056 0x10c00480bd0046 0x154c10283810a92) (w 0xa4038801d0062 0x26038855300f2 0x3fc05e803d019d 0xa400e8009040a)) (q (w 0x2740ed81f48013 0x8e25c80f2803b 0x18a2014c0570001 0x141a015c36f061e) (w 0x5b40004031814e 0x8e29680228067 0xf61f5812b0729 0x5f2021c3150b75))) (q (q (w 0x5f2025c26b0972 0x9ac08582710cae 0x19e1e9817c80af 0x18a202bc26b00ae) (w 0x9ac0a0836b0886 0x15c17882930522 0x1402025c48f0096 0x5f40a083d90412)) (q (w 0x12c24940578002 0x1c61f080008097 0x2039c1c30001 0xf7400040798246) (w 0x22e1ef80008103 0x2046c3d90001 0x6f400040998392 0x1860308000813f)))) (q (q (q (w 0x2032c0650001 0x49c000405d80ba 0x29e0a280008143 0x2058c1470001) (w 0x5a400040b3840e 0x60b58000817b 0x4c205fc14f0295 0x53c10540c1829e)) (q (w 0x80405a844c818f 0x346248813d05ae 0x3661ed808107a6 0x36e1fc80350745) (w 0xf5417380070909 0x9841228493087a 0xfa416b82dd05a6 0x9c402583f9073a))) (q (q (w 0x2424540e781b2 0x65c06040e781ce 0xea415980d08183 0xe8c060839c81a3) (w 0x3441d984908183 0x9c407380c1082a 0x34606c826d0096 0x36406d826d02ed)) (q (w 0x36e06882710096 0x344241825308c5 0xb74169826d0096 0xb22073c0d905ae) (w 0x36c24180eb80ca 0x9b402580d901ce 0x120c03880ea81b3 0x122a06dc26d0096))))) (q (q (q (q (w 0x39e1308009000e 0x148c28d80510a39 0x974108824081d7 0x60c07f844304be) (w 0x122c1e4849e81db 0x8c40d6807f0132 0x12c24981830036 0x124c0c1853481e7)) (q (w 0x162c12e40f98096 0x1407f844301da 0x124c07980f90916 0x60c24940ed8096) (w 0x12c03782310036 0x19c060401b81da 0x6c23f842f01a2 0x123c07682710096))) (q (q (w 0x1a3c30b84908037 0x123c076801b0906 0x50413783428037 0x6c05683f50012) (w 0x39c06d401b8096 0x240a0801b090a 0x10c003848280cf 0x12c130868d09ce)) (q (w 0xb74169826d090a 0x24245814105ae 0xaba003c0670036 0x5f435483d30576) (w 0x11fc24780d90216 0x9e402d404384e2 0x12c0be82b50906 0x1c08c83cd090a)))) (q (q (q (w 0x6e00d8043091e 0x10d405a86d90921 0x6c13686350692 0x18ba00dc493091e) (w 0xb4c16e82d702ee 0x1c00d805704da 0x6e0cf841c800f 0x8040ea81a10929)) (q (w 0x18ca021c1e703fa 0xfd40fb404b8622 0x1cc04f818680af 0x19403882ca80b7) (w 0x1be02e85c480cf 0x9fc0f280250241 0x11740b9821f03a6 0xd0432f81f2804b))) (q (q (w 0xa34225407387ea 0x34605b85268183 0x11b40ed803503e9 0x28a06cc3f50166) (w 0x28e06580cf0052 0x33e03e84d70065 0x1f2055c0ab0499 0x29c01f818700f2)) (q (w 0x1e60ca8134807f 0x29e04680b10769 0x3c00a8019000d 0x14c0db8558801f) (w 0x66020817a802b 0x1061558587000d 0x14e00280ff04bd 0x2f2058c0050d5d))))))) (q (q (q (q (q (q (w 0x4c003403f807e 0x3a006c017001a 0x4e2f281cd070a 0x17942f4802b001d) (w 0x16ac058401781fe 0x1fc0028053017a 0x174003402b811a 0x264030807c81b7)) (q (w 0xfc06d807c80c3 0x29411e80e5013e 0x2cc1fc801d0102 0x2cc02a403f806a) (w 0x39607a8150813f 0x39201fc00d007d 0x33a073c0650166 0x7d2024c0330092))) (q (q (w 0x29c017818703b2 0xe34044803507f2 0x6ca053c08d001a 0x67423440918122) (w 0x24600180910892 0x4e41a280d1009d 0x13e0e880870b82 0x102a068c459005d)) (q (w 0xe9c11640ed83b2 0x13040ae40f383a2 0x74408940f98402 0x40e004852281f7) (w 0x4161eb831505c5 0xfd419080ad0d39 0x3c607885b0820f 0x5a084c4430025)))) (q (q (q (w 0xda400740178886 0x8bc234410b86e2 0x18c21d410d843e 0x340c340638672) (w 0x46600682d68227 0x2a08dc00d0c95 0x34018400b801a 0x47600685948063)) (q (w 0xc02006c00d00b5 0x2dc224405b8546 0x11c08c40b98172 0x2f4035807c808f) (w 0x10fc1b1843c80d7 0x35600180d4817b 0x37611380dd0689 0x78a02cc0590b81))) (q (q (w 0x4428f41198722 0x2c412180528023 0x1262058c07f0886 0xe3c0c7810f004a) (w 0x42607f8108804b 0x26e04d80d701bd 0x1bc02980790055 0x44002807f0886)) (q (w 0x156c2af80d50a3e 0x234032804a8057 0x2c40bf80528097 0x14e00b807f0886) (w 0x17241cc84390231 0xf9c18d83210a3a 0x14c291851b03a2 0xac06a804b086a))))) (q (q (q (q (w 0x4c11880768057 0x5c07f8443099e 0x4e01580dd0a4a 0x19dc049808f00b1) (w 0xae08781d10006 0x132c0e0867f0145 0x35429080050056 0x1601280130ac6)) (q (w 0x40d680990155 0x25c19c400180e2 0x2e418f835d0256 0x178c10f810d09c2) (w 0xe41d680b70826 0xfdc00185c103fa 0x16002818f03a2 0x32a009c0dd0a41))) (q (q (w 0x13c25181170d7a 0x1400182250d1a 0x4c00280c70cfe 0x14942f5811a8027) (w 0x7440fe868f016a 0x16940028013018e 0x87406940258026 0x7f407980b70202)) (q (w 0x1400181d1010e 0x4c01284bf0057 0x17c29680068027 0x9402d8022804b) (w 0x1434785648047 0x8e1538022804b 0xe62ab8095099d 0x13e00981090049)))) (q (q (q (w 0x9400b868f0071 0xb0c02780050026 0x2e416d40258cfe 0xdd404383450122) (w 0x74400185530afe 0x131a01cc00501f6 0x5e009802b002e 0x21c1bf835b0121)) (q (w 0x5c1ba84430afe 0x3fc00280fb03a2 0x4e01280390026 0x14009818b0a3d) (w 0x4c084855a800b 0x4c2ad4005800a 0x5c06e8010802f 0x11a002c013000a))) (q (q (w 0xd405980d9010a 0x3041908051015a 0x1a42b24011800a 0xaa40c680068027) (w 0x3b200bc435029a 0x14a40034025800a 0x304042801d001e 0x4605680b30022)) (q (w 0x42015c005013d 0x41c002803507f2 0x182a008c02b000a 0x10fc034856505ce) (w 0x5c2bd4039800a 0xc840a680070016 0x2e00280c10896 0x1426a835b0072)))))) (q (q (q (q (q (w 0xdf41d285b2802f 0x12c418580fd00da 0xdb43444015802a 0x5406183a501ea) (w 0x151c176828b001e 0x4400180170ab6 0x560028051015a 0xf4400580190a49)) (q (w 0xe3c00a80eb0a3e 0x22005c0110656 0x2e0058011800a 0x562b686230929) (w 0x33a00bc0050165 0x147a00cc00700ba 0x7ba01cc0050012 0x1400583f901a2))) (q (q (w 0xfc0348550808f 0x131a027c0050016 0x2428e804f0a5e 0x12ba027c0050016) (w 0x1ec12580ef00c2 0xd4059803f098e 0x1400580090a3a 0x18bc10b809a80a3)) (q (w 0x4dc0ab83b70492 0x193c2a2405381ea 0x166005855301ea 0x38409c802d088d) (w 0x86c11480f7092a 0xacc1e880c3042e 0x147400183f900b2 0x155c1e9838d0012)))) (q (q (q (w 0x294005855301ea 0x6a416c402d800a 0xa9c15083b7017e 0x134401083a080b3) (w 0x3c02c843b07d2 0xb41ad836f06ce 0x2c2ab855307f2 0x1ec0614021800a)) (q (w 0x155c1e980510042 0x2c004851d009e 0x7d2004c0050006 0x140fb4021800a) (w 0x13e00280ae805b 0x2a2028c0050139 0x140ed405b800a 0x17e00283f480bb))) (q (q (w 0x762030c00507f1 0x142c4406d800a 0x1de002857480df 0x135203cc00508a1) (w 0x1426d407b800a 0x21600284e480ff 0xb9a043c00505f1 0x14056408d800a)) (q (w 0x24600282be811f 0xe6a049c00507f9 0x140444095800a 0x25e00282ec8113) (w 0x15204cc0050149 0x1401a4055800a 0x7e002801e806b 0x7204dc0050141))))) (q (q (q (q (w 0x1401f401d800a 0x27600280e6807f 0x1ca04fc00501c9 0x1402b4073800a) (w 0x286002810280af 0x62002c005014d 0x5c00e808b0b0e 0xba045c03500c2)) (q (w 0x2c0458087069a 0xa401980450092 0x5c030801d0032 0x1b4010802b006a) (w 0x64014807d001a 0xea40308017003a 0x13aa006c081006a 0x66114821b0362))) (q (q (w 0xcda010c4b706f9 0x1384224812b0582 0x75401d84eb08d2 0x80408a80830822) (w 0x5ec1fb83ab03f6 0xa609e83c70a3e 0x3403480030022 0xb0419a400d8012)) (q (w 0x190c1678263089e 0x7ec14c841103ae 0xbe1e3813d006e 0xb3c0aa84670879) (w 0x940cd81128067 0xfc415c800f092a 0x148408a809107d2 0x22400882bb086a)))) (q (q (w 0x1842b2855b071a 0x54a012c00d0016 0x5d4267806b035a 0x1040438047000a) (w 0x20400b803f003a 0x440058061006a 0x86c1148494800b 0x1a3425a401d8186)) (w 0xd605d805101e2 0xd4267860b0bc1 0x1ac2830082 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67707262237224572247613480),(1,67),(2,8449622213879478624296),(3,9798992004),(4,1876052),(5,1876181),(6,1876071),(7,14631420108),(8,193),(9,126458871341097),(10,459402899072819232),(11,1515560),(12,3431477239966549385233),(13,261235719375486992),(14,56079522734126),(15,31435023117832310143229970),(16,8301971695152227655827),(17,1044962122244219081),(18,1876192),(19,123709488275657),(20,7896071211306696851497),(21,15369682984),(22,1098981675118133396),(23,463917495762829353),(24,1099002018432221341),(25,3689691124601836650540),(26,567044548003062720095882584105),(28,1753152),(30,6913040461),(33,56081871544342),(36,70126183936239890450153512),(37,1040455223410761768),(39,14295474325),(40,1220755),(41,2576042361118626642345150803773506508432941095),(42,15369683128),(43,959370086669648020),(44,1040455222873890857),(45,1220741),(46,1466515),(47,2007253),(48,2007269),(49,30226540074121396855603220),(50,13490004008),(51,114362699792424),(52,14429249577),(55,9999908892),(56,15638011944),(57,959382181700321428),(58,31435834806101151821889602),(59,12415664168),(60,945840594210685075),(61,14765711573),(63,118209849327763),(66,828717862948085833),(70,123709488275613),(71,1745045),(72,1062976521022136532),(73,828717862478225437),(74,14362517638),(75,15101288661),(76,1286293),(77,11074052136),(78,123708548292648),(79,123707407442056),(80,15301640256),(94,46183918043164),(95,95668719894569),(97,56079522734140),(109,80273543839784),(124,5903624693509733556262),(130,127008023060625),(133,121510330744989),(138,532525),(142,968384434159108228),(149,630853),(169,4362469405),(170,224854490456110),(243,6778527789),(315,468429892288618569),(330,70126110207819738898407560),(333,44535321739280),(339,127008694149255),(341,125909182521477),(344,1099005318041018569),(349,127008962699471),(359,27381039170),(368,123159731953796),(370,4949479940505972895971164999450772),(403,135254628819094),(466,117660630351933),(475,127007486189734),(497,135254360342578),(509,87970863448087),(528,127008023158982),(544,6174548027),(598,125357748199465),(624,463912547490676780),(652,6174548013),(663,532509),(678,126459139653737),(679,1108012517094449353),(700,56080193830958),(739,8412616123095850721344),(752,5704744989),(760,126457259827241),(770,5704785949),(773,1035913683047817277),(782,3837251556495415623697),(785,4362559520),(790,5704917069),(791,119861130412236),(801,5704925261),(803,1237030),(808,6778691661),(819,101165808386183),(838,4362412049),(872,1108013067185963143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2657443,get4 s2657443 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2657443 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x4e407a809901f1 0x30c00e860b035e 0x66c05f40378be2 0xc1da86d1003a) (w 0xe341e984350077 0x140018035006e 0x16004800d004a 0x3c10080b5064d)) (q (w 0x2441da83f1026e 0xe341e982bb086a 0x3400580050a4a 0x44401640058022) (w 0x6bc09c821702b2 0x14a005c01d0186 0x54c00784c906ce 0x147c09b8157076e))) (q (q (w 0x3e15380070022 0xb607a86470191 0x1e406b80590c5d 0x254211802d018a) (w 0x82016c2a7000e 0x15407a802d0a9e 0xc4403082b1071a 0x8615382ab000e)) (q (w 0x8426483a50bc1 0x1c02e800b001e 0xa9c15882ab012a 0x4428f800300c2) (w 0x24002855f0056 0x2a004c00d004a 0x30c21283a50132 0x242a383d10076)))) (q (q (q (w 0x157c28f838d07a6 0xc03080050056 0x1382002c011001a 0xc7400f4009822a) (w 0x190c095862d00c6 0x2e08a803306ba 0x42c2b282a90841 0x14641f584cb09c2)) (q (w 0xd6c21d852f0882 0x1484002856300f6 0x362a980030ab6 0x14402d811d0529) (w 0x140388065019a 0x26c09b8000801f 0x3c05a82e10402 0x6a000c01700ca))) (q (q (w 0x93412586230032 0x10c0ea80088033 0x21400c80e303fa 0x1524004c1e70ca2) (w 0x158c19580170002 0x4140094001800a 0x5407180428027 0x15240f3802f0033)) (q (w 0x434684b30026 0x3400285630006 0x1a000c55b0a42 0x4400040078136) (w 0x12405d80068003 0x1c4032800f054a 0x5c013831100ce 0x23429784cc800f))))) (q (q (q (q (w 0x14bc005400d800a 0x15341fb800d0aaa 0xea403480070a96 0x284000855d0a72) (w 0x25c172400b800a 0x17c1908027011e 0x199c06d400d800a 0x264007c09f00fe)) (q (w 0x1814266801381ea 0x40068555002e 0xf5c011401b800a 0x80404c83fa803f) (w 0x57426680e9009a 0x6bc09c822b049a 0x7c256801d0186 0x28400585690036))) (q (q (w 0x142ae85390002 0xb3c0aa80bc8017 0xc1fb803d0a5e 0xc2010c32b0037) (w 0x1322011c05f002e 0x14bc012c4cf001a 0x2c00080230042 0x6e00d800a8043)) (q (w 0x44402781cf00ad 0x4e40ac802503f6 0x7412382170456 0x79c00d80150186) (w 0xc0008021079a 0x3a00ac32b0016 0x5c263806f01ea 0x4e00b8012801f)))) (q (q (q (w 0x1312003c04b000d 0x2c297800f0012 0x1c0008013002e 0x3e00a80010006) (w 0x132404e80090a8d 0x5c00580010a5e 0x54001800f0aa2 0x79c03480188013)) (q (w 0x62007c0090016 0x79c12280030052 0x3c2a8800b0012 0x73c1f14009802a) (w 0xc840478073084a 0x4c25f80930a3a 0x4403b80070a36 0x67c30e40078002))) (q (w 0x1d42bc829b0272 0x147428d85c704ee 0x1a4292800d003e 0x1c1e680010006) (w 0x2c00480390022 0xa 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  intro h15 h27 h28 h44 h60 h62 h63 h64 h76 h91 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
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
  have u55 := (R (R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u47 := (R (R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u39 := (R u55 (R u47 (R u37 Z1972 37) 47) 55)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u63 (R u47 (R u15 Z2392 15) 47) 63)
  have u45 := (R u63 (R u47 (R u15 Z2398 15) 47) 63)
  have u43 := (R u63 (R u47 (R u15 Z2401 15) 47) 63)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2657443 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u120 Z2904 120),(R u1 Z3 1)⟩,⟨(R u1 Z420 1),Z1749,Z3665,(R u1 Z420 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2009 u111 111) u119 119),Z4029,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1068 85),(R Z2485 u111 111),(R u85 Z1068 85),(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z38 1),(R u62 Z1510 62),(R u121 Z2936 121),(R u1 Z38 1)⟩,⟨Z495,Z1797,Z3868,Z495⟩,⟨Z906,(R u121 Z2093 121),(R Z4070 u48 48),Z906⟩,⟨(R u55 (R u21 Z1142 21) 55),Z2590,(R u55 (R u21 Z1142 21) 55),(R u55 (R u21 Z1142 21) 55)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1551 u126 126),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u65 Z118 65)⟩,⟨(R u76 Z593 76),Z1848,Z3947,(R u76 Z593 76)⟩,⟨(R u27 Z956 27),(R Z2166 u108 108),Z4092,(R u27 Z956 27)⟩,⟨Z1219,(R u60 Z2649 60),Z1219,Z1219⟩⟩,⟨⟨(R u76 Z184 76),Z1659,Z3496,(R u76 Z184 76)⟩,⟨Z723,(R u101 (R Z1904 u69 69) 101),Z3996,Z723⟩,⟨Z1016,(R u62 Z2348 62),(R Z4128 u43 43),Z1016⟩,⟨Z1305,(R u120 Z2692 120),Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u76 Z1437 76),(R u120 (R Z2909 u119 119) 120),(R u65 Z19 65)⟩,⟨(R u65 Z446 65),Z1754,Z3690,(R u65 Z446 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 Z2043 120),Z4038,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1077 21),(R u57 Z2490 57),(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u62 Z1515 62),(R u121 Z2943 121),(R u65 Z64 65)⟩,⟨(R u76 Z499 76),Z1808,Z3901,(R u76 Z499 76)⟩,⟨Z924,(R u121 Z2106 121),Z4079,Z924⟩,⟨(R u85 Z1167 85),Z2594,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z3321,(R u65 Z130 65)⟩,⟨(R (R u76 Z613 76) u108 108),(R Z1868 u108 108),(R Z3951 u43 43),(R (R u76 Z613 76) u108 108)⟩,⟨Z972,(R (R Z2218 u108 108) u111 111),(R Z4105 u48 48),Z972⟩,⟨(R u120 Z1227 120),Z2657,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1678 1) 37),Z3521,Z284⟩,⟨Z777,(R u37 Z1910 37),Z4004,Z777⟩,⟨Z1037,Z2362,Z4141,Z1037⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2753,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1475 85),(R u57 Z2928 57),(R u65 Z25 65)⟩,⟨Z469,Z1761,Z3769,Z469⟩,⟨Z883,(R u120 Z2054 120),Z4042,Z883⟩,⟨(R u21 Z1085 21),Z2548,(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u62 Z1519 62),(R u121 Z2981 121),(R u65 Z71 65)⟩,⟨Z505,Z1814,(R Z3908 u43 43),Z505⟩,⟨Z930,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z4083 u43 43),Z930⟩,⟨Z1190,(R (R Z2618 u59 59) u179 179),Z1190,Z1190⟩⟩,⟨⟨Z157,Z1646,Z3328,Z157⟩,⟨(R (R u76 Z617 76) u108 108),(R u101 Z1889 101),Z3956,(R (R u76 Z617 76) u108 108)⟩,⟨Z990,(R Z2222 u111 111),(R Z4114 u43 43),Z990⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u60 Z2667 60),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z372,(R u101 (R u65 Z1704 65) 101),Z3547,Z372⟩,⟨(R u76 Z814 76),(R u101 Z1932 101),Z4020,(R u76 Z814 76)⟩,⟨Z1041,Z2373,Z1041,Z1041⟩,⟨Z1336,(R u120 Z2791 120),Z1336,Z1336⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1501,(R u121 Z2932 121),(R u65 Z32 65)⟩,⟨(R Z480 u12 12),Z1775,Z3820,(R Z480 u12 12)⟩,⟨Z898,Z2059,Z4066,Z898⟩,⟨(R u85 Z1111 85),(R (R Z2567 u58 58) u178 178),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1537,(R u62 Z3178 62),(R u1 Z102 1)⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R Z1842 u44 44) u164 164),Z3942,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u27 Z941 27),(R (R (R Z2143 u44 44) u58 58) u170 170),Z4087,(R u27 Z941 27)⟩,⟨(R Z1205 u56 56),Z2644,(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u76 Z176 76),Z1653,Z3447,(R u76 Z176 76)⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1895 101),Z3989,(R (R Z668 u69 69) u79 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2325 u111 111),Z4119,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u121 Z1268 121),(R u120 Z2680 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z404,Z1726,Z3645,Z404⟩,⟨Z819,(R u101 Z1937 101),(R Z4024 u43 43),Z819⟩,⟨(R u85 Z1062 85),Z2476,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1340,(R (R u55 (R (R Z2829 u39 39) u53 53) 55) u56 56),Z1340,Z1340⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1431,(R u120 (R Z2906 u119 119) 120),(R u1 Z7 1)⟩,⟨(R u65 Z434 65),Z1750,Z3668,(R u65 Z434 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,Z4035,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1069 85),(R (R Z2486 u108 108) u111 111),(R u85 Z1069 85),(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z39 1),Z1511,(R u121 Z2937 121),(R u1 Z39 1)⟩,⟨(R u76 Z496 76),Z1799,Z3896,(R u76 Z496 76)⟩,⟨Z920,(R u121 Z2096 121),Z4071,Z920⟩,⟨(R u85 Z1156 85),Z2591,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1605 u79 79) u91 91) u127 127),(R u120 Z3310 120),(R u65 Z125 65)⟩,⟨(R u76 Z596 76),Z1854,Z3948,(R u76 Z596 76)⟩,⟨Z959,(R Z2167 u108 108),Z4094,Z959⟩,⟨(R u120 Z1221 120),Z2651,(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R u76 Z185 76),(R u37 (R u1 Z1666 1) 37),Z3505,(R u76 Z185 76)⟩,⟨(R u47 (R u15 Z731 15) 47),(R u37 Z1906 37),(R Z3998 u43 43),(R u47 (R u15 Z731 15) 47)⟩,⟨Z1022,(R (R Z2351 u45 45) u48 48),(R Z4133 u48 48),Z1022⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 (R u85 Z2736 85) 101),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1442 u91 91) u124 124),(R u120 (R Z2910 u119 119) 120),(R u65 Z21 65)⟩,⟨Z455,Z1755,Z3701,Z455⟩,⟨(R u85 (R u65 Z868 65) 85),(R u120 Z2045 120),Z4039,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1078 21),(R Z2511 u53 53),(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u62 Z1516 62),(R u121 Z2944 121),(R u65 Z65 65)⟩,⟨(R u76 Z500 76),Z1809,Z3904,(R u76 Z500 76)⟩,⟨Z925,Z2117,Z4080,Z925⟩,⟨(R u85 Z1169 85),(R u55 Z2606 55),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z139,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z3322,Z139⟩,⟨(R (R u76 Z614 76) u108 108),(R Z1869 u108 108),(R Z3952 u48 48),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z983 u91 91),(R (R Z2219 u108 108) u111 111),Z4106,(R Z983 u91 91)⟩,⟨(R u120 Z1228 120),(R u60 Z2661 60),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1692 65) 101),Z3524,(R Z298 u69 69)⟩,⟨(R u15 Z780 15),(R u37 Z1911 37),Z4008,(R u15 Z780 15)⟩,⟨Z1038,Z2366,Z4143,Z1038⟩,⟨Z1322,(R u62 Z2770 62),Z1322,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1487 85),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z26 65)⟩,⟨Z476,Z1762,Z3774,Z476⟩,⟨Z894,Z2055,Z4043,Z894⟩,⟨(R u85 Z1103 85),(R (R Z2562 u58 58) u178 178),(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨Z88,(R u62 Z1520 62),(R u121 Z2982 121),Z88⟩,⟨Z510,Z1818,(R Z3909 u48 48),Z510⟩,⟨Z932,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z4084 u43 43),Z932⟩,⟨Z1193,(R Z2641 u119 119),Z1193,Z1193⟩⟩,⟨⟨Z160,Z1647,Z3412,Z160⟩,⟨(R u15 Z621 15),(R u101 Z1890 101),Z3982,(R u15 Z621 15)⟩,⟨Z992,(R u101 Z2307 101),(R Z4115 u48 48),Z992⟩,⟨(R u57 Z1242 57),(R u120 Z2674 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R Z375 u136 136),Z1712,Z3613,(R Z375 u136 136)⟩,⟨(R u76 Z815 76),(R u101 Z1933 101),Z4021,(R u76 Z815 76)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R Z2379 u126 126),(R (R u21 (R Z1059 u5 5) 21) u53 53),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩,⟨Z1337,(R u120 Z2792 120),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u62 Z1504 62),(R u121 Z2933 121),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z486 76),(R (R Z1787 u39 39) u43 43),Z3825,(R u76 Z486 76)⟩,⟨Z899,Z2064,Z4067,Z899⟩,⟨Z1129,Z2583,Z1129,Z1129⟩⟩,⟨⟨(R u1 Z103 1),Z1538,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),(R u1 Z103 1)⟩,⟨(R u76 Z542 76),(R (R Z1843 u44 44) u164 164),Z3943,(R u76 Z542 76)⟩,⟨(R u27 Z944 27),Z2161,Z4088,(R u27 Z944 27)⟩,⟨Z1213,(R Z2645 u119 119),Z1213,Z1213⟩⟩,⟨⟨(R u76 Z178 76),Z1655,Z3488,(R u76 Z178 76)⟩,⟨Z671,(R u101 Z1896 101),Z3991,Z671⟩,⟨(R (R Z1013 u28 28) u148 148),Z2329,(R (R Z4124 u43 43) u48 48),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u121 Z1271 121),(R u120 Z2685 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z405,Z1727,Z3651,Z405⟩,⟨(R u76 Z820 76),(R u101 Z1938 101),(R Z4025 u48 48),(R u76 Z820 76)⟩,⟨(R u85 Z1064 85),(R (R Z2482 u108 108) u111 111),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R u120 Z2899 120),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u76 Z1432 76),(R u120 (R Z2907 u119 119) 120),(R u1 Z9 1)⟩,⟨(R u65 Z437 65),Z1752,Z3670,(R u65 Z437 65)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z2035 u39 39) u48 48) u56 56),Z4036,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1073 85),(R Z2487 u108 108),(R u85 Z1073 85),(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1512,(R u121 Z2938 121),(R u1 Z43 1)⟩,⟨(R u76 Z497 76),Z1800,Z3899,(R u76 Z497 76)⟩,⟨Z922,(R u121 Z2100 121),Z4072,Z922⟩,⟨(R u85 Z1157 85),Z2592,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1606,Z3317,(R u65 Z128 65)⟩,⟨(R u76 Z599 76),(R Z1865 u108 108),Z3949,(R u76 Z599 76)⟩,⟨Z968,(R Z2169 u108 108),Z4103,Z968⟩,⟨Z1222,(R u60 Z2655 60),Z1222,Z1222⟩⟩,⟨⟨(R u76 Z187 76),(R u37 (R u1 Z1672 1) 37),Z3517,(R u76 Z187 76)⟩,⟨(R u47 (R u15 Z742 15) 47),(R u37 Z1907 37),(R Z4000 u48 48),(R u47 (R u15 Z742 15) 47)⟩,⟨Z1028,Z2356,(R Z4134 u48 48),Z1028⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 (R u85 Z2745 85) 101),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1447,(R u57 Z2926 57),(R u65 Z22 65)⟩,⟨Z459,Z1758,Z3742,Z459⟩,⟨(R u85 (R u65 Z873 65) 85),Z2048,(R Z4040 u43 43),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1080 21),(R u121 Z2516 121),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1517,(R u121 Z2945 121),(R u65 Z68 65)⟩,⟨(R u76 Z501 76),Z1811,Z3905,(R u76 Z501 76)⟩,⟨Z927,Z2124,Z4081,Z927⟩,⟨Z1182,(R u55 Z2607 55),Z1182,Z1182⟩⟩,⟨⟨Z141,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z3325,Z141⟩,⟨(R (R u76 Z615 76) u108 108),(R Z1870 u108 108),Z3953,(R (R u76 Z615 76) u108 108)⟩,⟨(R Z988 u91 91),(R Z2220 u108 108),Z4107,(R Z988 u91 91)⟩,⟨Z1229,(R u60 Z2662 60),Z1229,Z1229⟩⟩,⟨⟨(R u15 Z305 15),(R u101 (R u65 Z1698 65) 101),Z3525,(R u15 Z305 15)⟩,⟨(R u15 Z785 15),(R u37 Z1913 37),Z4017,(R u15 Z785 15)⟩,⟨Z1039,Z2368,Z4149,Z1039⟩,⟨Z1334,(R u62 Z2771 62),Z1334,Z1334⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1488 85),(R u121 Z2930 121),(R u65 Z27 65)⟩,⟨Z478,Z1763,Z3816,Z478⟩,⟨Z896,(R u120 Z2056 120),Z4045,Z896⟩,⟨(R u85 Z1107 85),(R (R Z2563 u58 58) u178 178),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1527,(R u121 Z3039 121),(R u1 Z90 1)⟩,⟨Z512,Z1822,Z3911,Z512⟩,⟨Z934,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z4085 u48 48),Z934⟩,⟨Z1194,(R Z2642 u119 119),Z1194,Z1194⟩⟩,⟨⟨(R u76 Z172 76),Z1648,Z3415,(R u76 Z172 76)⟩,⟨(R (R Z643 u5 5) u45 45),(R u101 Z1892 101),Z3984,(R (R Z643 u5 5) u45 45)⟩,⟨Z995,(R u101 Z2310 101),Z4116,Z995⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2677,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R Z377 u136 136),Z1723,Z3632,(R Z377 u136 136)⟩,⟨(R u76 Z816 76),(R u101 Z1934 101),Z4022,(R u76 Z816 76)⟩,⟨(R u85 Z1060 85),(R Z2380 u126 126),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1338,(R Z2804 u126 126),Z1338,Z1338⟩⟩⟩,⟨⟨⟨Z35,Z1506,(R u121 Z2934 121),Z35⟩,⟨(R u76 Z488 76),(R (R Z1791 u39 39) u43 43),Z3854,(R u76 Z488 76)⟩,⟨Z903,(R u57 Z2074 57),Z4068,Z903⟩,⟨(R u21 Z1130 21),Z2588,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1543,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R u65 Z116 65)⟩,⟨(R u76 Z547 76),(R (R Z1844 u44 44) u164 164),Z3944,(R u76 Z547 76)⟩,⟨(R u27 Z945 27),(R Z2164 u108 108),Z4089,(R u27 Z945 27)⟩,⟨(R u120 Z1215 120),(R Z2646 u119 119),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R u76 Z181 76),Z1657,Z3489,(R u76 Z181 76)⟩,⟨Z684,(R u101 Z1898 101),Z3992,Z684⟩,⟨(R (R Z1014 u28 28) u148 148),(R u62 Z2346 62),(R Z4125 u43 43),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1288,(R u120 Z2686 120),Z1288,Z1288⟩⟩,⟨⟨(R u1 Z408 1),Z1729,Z3661,(R u1 Z408 1)⟩,⟨(R u76 Z821 76),(R u101 Z1985 101),Z4026,(R u76 Z821 76)⟩,⟨(R u85 Z1065 85),(R (R Z2483 u108 108) u111 111),(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R u120 Z2902 120),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u76 Z1434 76),(R u120 (R Z2908 u119 119) 120),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z443 65),Z1753,Z3689,(R u65 Z443 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2042,Z4037,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2488,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u62 Z1513 62),(R u121 Z2942 121),(R u65 Z63 65)⟩,⟨(R u76 Z498 76),Z1801,Z3900,(R u76 Z498 76)⟩,⟨Z923,(R u121 Z2102 121),Z4074,Z923⟩,⟨(R u85 Z1166 85),Z2593,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1620,Z3318,(R u65 Z129 65)⟩,⟨(R u76 Z612 76),(R Z1866 u108 108),Z3950,(R u76 Z612 76)⟩,⟨Z969,(R (R Z2217 u108 108) u111 111),(R Z4104 u43 43),Z969⟩,⟨(R u120 Z1226 120),(R u60 Z2656 60),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z190,(R u37 (R u1 Z1677 1) 37),Z3519,Z190⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),(R u37 Z1908 37),Z4002,(R (R (R u15 Z745 15) u31 31) u143 143)⟩,⟨Z1036,Z2359,(R Z4136 u48 48),Z1036⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 (R u85 Z2746 85) 101),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u57 Z2927 57),(R u65 Z23 65)⟩,⟨Z465,Z1760,Z3756,Z465⟩,⟨(R u85 (R u65 Z875 65) 85),(R u120 Z2051 120),(R Z4041 u48 48),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1083 21),Z2541,(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u62 Z1518 62),(R u121 Z2980 121),(R u65 Z70 65)⟩,⟨Z504,Z1813,Z3907,Z504⟩,⟨Z929,Z2135,Z4082,Z929⟩,⟨Z1187,(R u55 Z2613 55),Z1187,Z1187⟩⟩,⟨⟨Z151,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3327,Z151⟩,⟨(R (R u76 Z616 76) u108 108),(R (R (R (R u37 (R Z1888 u5 5) 37) u39 39) u45 45) u53 53),Z3954,(R (R u76 Z616 76) u108 108)⟩,⟨Z989,(R (R Z2221 u108 108) u111 111),Z4109,Z989⟩,⟨Z1235,Z2663,Z1235,Z1235⟩⟩,⟨⟨Z371,(R u101 (R u65 Z1703 65) 101),Z3545,Z371⟩,⟨Z791,(R u37 Z1915 37),Z4019,Z791⟩,⟨Z1040,Z2370,Z1040,Z1040⟩,⟨Z1335,(R (R Z2776 u53 53) u56 56),Z1335,Z1335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1500,(R u121 Z2931 121),(R u65 Z31 65)⟩,⟨Z479,Z1765,Z3817,Z479⟩,⟨Z897,(R u120 Z2057 120),Z4065,Z897⟩,⟨(R u85 Z1109 85),(R (R Z2565 u58 58) u178 178),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1532,(R u121 Z3150 121),(R u1 Z92 1)⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R Z1839 u44 44) u164 164),Z3913,(R u27 (R u15 Z524 15) 27)⟩,⟨Z936,(R (R Z2142 u58 58) u170 170),(R Z4086 u48 48),Z936⟩,⟨Z1199,(R Z2643 u119 119),Z1199,Z1199⟩⟩,⟨⟨(R u76 Z175 76),Z1650,Z3418,(R u76 Z175 76)⟩,⟨Z651,(R u101 Z1894 101),Z3988,Z651⟩,⟨Z996,(R u101 Z2311 101),Z4117,Z996⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u120 Z2679 120),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z403,Z1724,Z3644,Z403⟩,⟨Z818,(R u101 Z1936 101),Z4023,Z818⟩,⟨(R u85 Z1061 85),Z2475,(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨Z1339,(R u63 (R u55 Z2824 55) 63),Z1339,Z1339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u62 Z1507 62),(R u121 Z2935 121),(R u1 Z37 1)⟩,⟨(R u76 Z489 76),Z1796,Z3866,(R u76 Z489 76)⟩,⟨Z904,(R (R Z2086 u43 43) u45 45),(R Z4069 u43 43),Z904⟩,⟨(R u55 (R u21 Z1133 21) 55),Z2589,(R u55 (R u21 Z1133 21) 55),(R u55 (R u21 Z1133 21) 55)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1550 u126 126),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R u65 Z117 65)⟩,⟨(R (R Z564 u79 79) u91 91),Z1845,Z3946,(R (R Z564 u79 79) u91 91)⟩,⟨(R u27 Z954 27),(R Z2165 u108 108),Z4090,(R u27 Z954 27)⟩,⟨Z1216,Z2647,Z1216,Z1216⟩⟩,⟨⟨(R u76 Z182 76),Z1658,Z3495,(R u76 Z182 76)⟩,⟨Z720,(R u101 Z1901 101),Z3994,Z720⟩,⟨(R (R Z1015 u28 28) u148 148),Z2347,(R Z4126 u43 43),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1296,Z2689,Z1296,Z1296⟩⟩,⟨⟨(R u1 Z414 1),Z1735,Z3663,(R u1 Z414 1)⟩,⟨(R u76 Z822 76),(R u101 Z1997 101),Z4027,(R u76 Z822 76)⟩,⟨(R u85 Z1066 85),(R (R Z2484 u108 108) u111 111),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u120 Z2903 120),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
