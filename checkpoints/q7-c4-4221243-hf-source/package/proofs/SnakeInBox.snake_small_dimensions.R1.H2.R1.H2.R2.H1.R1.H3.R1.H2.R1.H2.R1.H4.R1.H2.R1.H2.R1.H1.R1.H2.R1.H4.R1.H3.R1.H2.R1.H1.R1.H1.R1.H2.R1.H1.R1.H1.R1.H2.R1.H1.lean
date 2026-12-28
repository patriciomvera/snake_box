import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1545710 : Store4 := (node (node (node (node (node (lf 155653) (lf 127005875298439) (lf 5302181903) (lf 3227973)) (node (lf 92918464454789) (lf 106114751766673) (lf 106993846205060452603936802) (lf 3506559)) (node (lf 47830836371475) (lf 106115288703129) (lf 8523735143) (lf 15033958496)) (node (lf 8191210140627843104918) (lf 1728707) (lf 140204578824383) (lf 8191210140627843104918))) (node (node (lf 2483200005) (lf 8560118005452542083208) (lf 6510223433) (lf 3490133)) (node (lf 9961448981879765196806) (lf 1482805) (lf 13208364209916567371846) (lf 125354526933016)) (node (lf 18143619768341) (lf 16845889723) (lf 1007733) (lf 139651399532616)) (node (lf 88521223381137) (lf 56630687899719) (lf 3482023) (lf 88521223381137))) (node (node (lf 2617319431) (lf 15906250925) (lf 1777753) (lf 3228003)) (node (lf 10109040946669330530323) (lf 34638441930775) (lf 7047274569) (lf 16912728094)) (node (lf 119307280490633) (lf 139100905971885) (lf 958565) (lf 119307280490633)) (node (lf 55528088969221) (lf 99135754527527676485861384) (lf 3326241) (lf 55528088969221))) (node (node (lf 40134925950983) (lf 12819226791) (lf 6510321741) (lf 3457393)) (node (lf 83417800140907063963435012) (lf 9076653869361651826838) (lf 15638012073) (lf 125356405981236)) (node (lf 1286173) (lf 140200551866551) (lf 8523833403) (lf 1286173)) (node (lf 56628003282983) (lf 1925327) (lf 3473717) (lf 56628003282983)))) (node (node (node (lf 1204357) (lf 1384489) (lf 16040730831) (lf 3408201)) (node (lf 110512261111941) (lf 1466419) (lf 57731139018789) (lf 12886081552)) (node (lf 47832446984199) (lf 12416622745) (lf 131407143362735) (lf 1925312)) (node (lf 53328528793625) (lf 6778593349) (lf 2072801) (lf 53328528793625))) (node (node (lf 10000343173) (lf 1433773) (lf 114912724066449) (lf 3424599)) (node (lf 96217938911367) (lf 93091568007182266614972436) (lf 128108608413863) (lf 86871887822876)) (node (lf 31338296188949) (lf 1548349) (lf 1007667) (lf 125359358771296)) (node (lf 303139) (lf 98531217785703672605851654) (lf 3178761) (lf 303139))) (node (node (lf 4764917767) (lf 12684992653) (lf 53332287348809) (lf 3457381)) (node (lf 14161207443) (lf 11437233557518980268054) (lf 7047258153) (lf 1573027)) (node (lf 7969822190145161576596) (lf 1564735) (lf 2023655) (lf 7969822190145161576596)) (node (lf 125905692598437) (lf 119310502109321) (lf 3326247) (lf 125905692598437))) (node (node (lf 22541666230281) (lf 16040452239) (lf 1135030266232520908) (lf 3391859)) (node (lf 86321931657349) (lf 31339772813337) (lf 1941739) (lf 12886392886)) (node (lf 6936696433977169445004) (lf 9371810785588751548590) (lf 9372081034554964132026) (lf 6936696433977169445004)) (node (lf 56628540137479) (lf 7315497029) (lf 3408183) (lf 56628540137479)))) (node (node (node (lf 1597575) (lf 89464347826477860678582308) (lf 16040845519) (lf 3244363)) (node (lf 110512261243017) (lf 3959873587) (lf 107598678058756990325784612) (lf 92369177608216)) (node (lf 100615985504407) (lf 4228358203) (lf 7449944145) (lf 15033983072)) (node (lf 53328528744465) (lf 97926681079912863791333380) (lf 3162371) (lf 53328528744465))) (node (node (lf 11074117765) (lf 1053944579064430754) (lf 1531287651155116100) (lf 3318163)) (node (lf 114910844690577) (lf 101716973625493) (lf 8781695141208057757862) (lf 12886179868)) (node (lf 84628054252200188107210760) (lf 103916399665309) (lf 2023651) (lf 126459138850916)) (node (lf 1368227) (lf 927851487757353094) (lf 3178773) (lf 1368227))) (node (node (lf 13355786375) (lf 3288719399) (lf 15101272265) (lf 3424615)) (node (lf 1220629) (lf 101717107859607) (lf 128108608659657) (lf 2064419)) (node (lf 10404369013426501156891) (lf 69823216672799) (lf 2023641) (lf 10404369013426501156891)) (node (lf 125906229502117) (lf 8560262142083443769480) (lf 3522857) (lf 125906229502117))) (node (node (lf 79791760605864921497911300) (lf 26941055115281) (lf 1585320401323098192) (lf 3187075)) (node (lf 702645114753925252) (lf 101717107974313) (lf 1941613) (lf 125356540198966)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 16980484285) (lf 8117414155484147122316)) (node (lf 100617059377319) (lf 14832738501) (lf 3178813) (lf 100617059377319)))) (node (node (node (lf 1089541) (lf 97318121824421) (lf 5436465225) (lf 3457359)) (node (lf 112710479126669) (lf 12148170899) (lf 1062977070777794724) (lf 13087473688)) (node (lf 711652314142883974) (lf 12819341499) (lf 1657385143260479536) (lf 123158724870216)) (node (lf 106113677910173) (lf 918844288368394372) (lf 3293443) (lf 106113677910173))) (node (node (lf 13221798021) (lf 4094009381) (lf 188022394642502) (lf 3473761)) (node (lf 7674638256168252850316) (lf 828761849185206420) (lf 1908841) (lf 16912711708)) (node (lf 119307817394327) (lf 106115557138589) (lf 2056371) (lf 139653412798566)) (node (lf 29140078370853) (lf 40136939708425) (lf 3162395) (lf 29140078370853))) (node (node (lf 13356032135) (lf 7449600047) (lf 14967070875) (lf 3178861)) (node (lf 1677893637) (lf 7010591510958326464662) (lf 128108608430249) (lf 16912810024)) (node (lf 120407194837147) (lf 106115691372719) (lf 1777849) (lf 120407194837147)) (node (lf 8412490009117514285188) (lf 1679555) (lf 3260715) (lf 8412490009117514285188))) (node (node (lf 92919001325703) (lf 97318524493969) (lf 12986944727638820388896) (lf 3383707)) (node (lf 47830433718291) (lf 12953526455) (lf 139104127590573) (lf 1572931)) (node (lf 87421577519247) (lf 581699) (lf 210015244730430) (lf 87421577519247)) (node (lf 127005875314855) (lf 1695823) (lf 3326271) (lf 127005875314855))))) (node (node (node (node (lf 155655) (lf 6715398561535624495238) (lf 12322920481182758518798) (lf 3227975)) (node (lf 110510650499205) (lf 106114751733905) (lf 15504023779) (lf 3539327)) (node (lf 47832446984211) (lf 12953526453) (lf 8523735119) (lf 15302393956)) (node (lf 8191210140627843072142) (lf 1859779) (lf 2089213) (lf 8191210140627843072142))) (node (node (lf 4630683653) (lf 8560118009301034123400) (lf 53331750363153) (lf 3539285)) (node (lf 87420906365063) (lf 93089501971846011145191444) (lf 13208364209916567371814) (lf 126454038577176)) (node (lf 18143619768329) (lf 12550824091) (lf 958563) (lf 15301640278)) (node (lf 106113677893785) (lf 47833655336967) (lf 3514795) (lf 106113677893785))) (node (node (lf 4764803079) (lf 12684992677) (lf 6510288983) (lf 3342691)) (node (lf 10134659219) (lf 34638307581975) (lf 7047274537) (lf 12080930868)) (node (lf 119307817394313) (lf 139100905971869) (lf 7852564533) (lf 119307817394313)) (node (lf 88255274378863047984037892) (lf 119310502125765) (lf 3178789) (lf 88255274378863047984037892))) (node (node (lf 40133315338245) (lf 11745419407) (lf 6510321693) (lf 3482023)) (node (lf 86321931657363) (lf 9076653868811560468630) (lf 893035) (lf 126455917625396)) (node (lf 51129505521685) (lf 105015642808479) (lf 16980599003) (lf 51129505521685)) (node (lf 30239321546759) (lf 1794243) (lf 3506485) (lf 30239321546759)))) (node (node (node (lf 1335429) (lf 22542605918217) (lf 14966972615) (lf 3424585)) (node (lf 92919001391241) (lf 3691421747) (lf 59930162274341) (lf 13087408144)) (node (lf 87421443301523) (lf 12953526441) (lf 1144045712696787118) (lf 2064576)) (node (lf 53328528793617) (lf 4899512325) (lf 2072769) (lf 53328528793617))) (node (node (lf 11074084997) (lf 1532077) (lf 1008921229322191048) (lf 3473751)) (node (lf 113811198828687) (lf 93091568025196665124454420) (lf 127008828350631) (lf 10940022812)) (node (lf 84628054144109948558278664) (lf 1423171021246398492) (lf 811059) (lf 126458870415456)) (node (lf 319523) (lf 127007486189767) (lf 3227913) (lf 319523))) (node (node (lf 4765048839) (lf 15906349229) (lf 53332287348761) (lf 3539301)) (node (lf 12013756563) (lf 11437260579666835849238) (lf 57731139051561) (lf 1335382)) (node (lf 7969822186296669536392) (lf 69823216705591) (lf 2023607) (lf 7969822186296669536392)) (node (lf 99517145063557) (lf 8560262142083443769540) (lf 3375401) (lf 99517145063557))) (node (node (lf 40134926016521) (lf 1450033) (lf 1144037465621479630) (lf 3506547)) (node (lf 99516339658901) (lf 31339772715033) (lf 1958123) (lf 13087719478)) (node (lf 8117288054694580748428) (lf 9371810785588751483038) (lf 16980599021) (lf 8117288054694580748428)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 3473719) (lf 88858040197222780681601030)))) (node (node (node (lf 1335443) (lf 89464347826474012186542088) (lf 16040714383) (lf 3293515)) (node (lf 7379454313395251101828) (lf 3691405331) (lf 1062977070778040516) (lf 98966247473176)) (node (lf 100615582834823) (lf 4094124083) (lf 7449747505) (lf 2064451)) (node (lf 10625473221738958618640) (lf 125907840344261) (lf 3187075) (lf 10625473221738958618640))) (node (node (lf 13221601413) (lf 3288703013) (lf 1531287651155116052) (lf 3375457)) (node (lf 6493974569610265067656) (lf 103915996881045) (lf 9076843046387410583718) (lf 109961632350236)) (node (lf 84628054252200188107194376) (lf 139100906021045) (lf 2023603) (lf 16913301604)) (node (lf 1466531) (lf 1035941177349128326) (lf 3375385) (lf 1466531))) (node (node (lf 11208351879) (lf 4228259887) (lf 15101272217) (lf 3457383)) (node (lf 1677893651) (lf 105015642841255) (lf 128108608659625) (lf 2064547)) (node (lf 10404369013426366930962) (lf 11732412989545260630046) (lf 2023609) (lf 10404369013426366930962)) (node (lf 125905692565637) (lf 8560262142083443753096) (lf 3162411) (lf 125905692565637))) (node (node (lf 84122371432583) (lf 3288703017) (lf 12986944727638820388896) (lf 3219847)) (node (lf 810731505810817156) (lf 101717107974297) (lf 7315693613) (lf 126456051843126)) (node (lf 8117414157133615890572) (lf 12953460897) (lf 1139548160517701820) (lf 8117414157133615890572)) (node (lf 96218610196615) (lf 15906480325) (lf 3244349) (lf 96218610196615)))) (node (node (node (lf 1409359877) (lf 128104984289447) (lf 6510223439) (lf 3375445)) (node (lf 95118293049477) (lf 12550856883) (lf 1892455) (lf 109961363914776)) (node (lf 819738705199775878) (lf 12685107355) (lf 1657385143260282928) (lf 125357748158536)) (node (lf 88521357598865) (lf 1026932878448541828) (lf 3326211) (lf 88521357598865))) (node (node (lf 7231862348606289805445) (lf 7315365933) (lf 1540279456911376406) (lf 3490145)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 7047274597) (lf 139648446742556)) (node (lf 119307280507017) (lf 139101174472885) (lf 1859795) (lf 2064491)) (node (lf 55528357437477) (lf 99135754527527676485877828) (lf 3326235) (lf 55528357437477))) (node (node (lf 7305658333200028598407) (lf 11879702695) (lf 14698569883) (lf 3309933)) (node (lf 3556974613) (lf 9076653869361651925158) (lf 15638241481) (lf 12886376500)) (node (lf 102814874558611) (lf 106115691372703) (lf 135255501242552) (lf 102814874558611)) (node (lf 8412526040113556504708) (lf 1794253) (lf 3309867) (lf 8412526040113556504708))) (node (node (lf 110511187370119) (lf 106114751783057) (lf 15101206689) (lf 3408255)) (node (lf 47830836387863) (lf 12416639145) (lf 1067481769849749676) (lf 1597632)) (node (lf 105014032031895) (lf 811075) (lf 210015244632126) (lf 105014032031895)) (node (lf 127004935774343) (lf 5436465223) (lf 3350935) (lf 127004935774343))))) (node (node (node (node (lf 9518817198302440767492) (lf 8486285992611741450374) (lf 14027448519) (lf 3342663)) (node (lf 92919001325701) (lf 864788446912544936) (lf 8634112179769926238370) (lf 85771570872336)) (node (lf 47830836371463) (lf 101716973658265) (lf 8523735087) (lf 15436611686)) (node (lf 1318945) (lf 1613893) (lf 2089185) (lf 1318945))) (node (node (lf 4630814725) (lf 8560118009301034107016) (lf 6510223377) (lf 3359063)) (node (lf 96217938927759) (lf 93091568025198314593337380) (lf 13208337187768711561254) (lf 16912678936)) (node (lf 31338296188951) (lf 16845856923) (lf 958515) (lf 1925206)) (node (lf 106113677893777) (lf 56630687948871) (lf 3547567) (lf 106113677893777))) (node (node (lf 2617368583) (lf 11611185293) (lf 5973401673) (lf 3375461)) (node (lf 14161191059) (lf 11437260579666835947558) (lf 57731273269289) (lf 12215148598)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 958517) (lf 6789122479188201341064)) (node (lf 99517413531813) (lf 119311039013063) (lf 3227943) (lf 99517413531813))) (node (node (lf 22541666164741) (lf 16040452263) (lf 139103053766813) (lf 3539313)) (node (lf 99516071190675) (lf 1515577) (lf 909419) (lf 16912908340)) (node (lf 103914386186389) (lf 140200551833775) (lf 16980598971) (lf 103914386186389)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 3522869) (lf 56628540153895)))) (node (node (node (lf 1597573) (lf 26940786663433) (lf 16040714439) (lf 3457353)) (node (lf 110511187435657) (lf 3959857203) (lf 107598678076773038304280644) (lf 16912613392)) (node (lf 100615582834835) (lf 12953526425) (lf 7449976913) (lf 17047224446)) (node (lf 53328528777241) (lf 6778626117) (lf 1843393) (lf 53328528777241))) (node (node (lf 13221568645) (lf 1532079) (lf 119860928987282) (lf 3490135)) (node (lf 97317584773261) (lf 93091568025198314593222676) (lf 9076870068535266394310) (lf 92369446043676)) (node (lf 84628054252200188107210772) (lf 106115557187765) (lf 1666398940121808946) (lf 16913268832)) (node (lf 811043) (lf 127007083520135) (lf 3211535) (lf 811043))) (node (node (lf 10134560903) (lf 15906218125) (lf 6510288921) (lf 3359079)) (node (lf 14161240211) (lf 11437260579116744491030) (lf 7047028777) (lf 15033720928)) (node (lf 7969822190145161576584) (lf 69823216705567) (lf 17114783927) (lf 7969822190145161576584)) (node (lf 125906229469349) (lf 8560226109437932765320) (lf 3408169) (lf 125906229469349))) (node (node (lf 40134926082057) (lf 26941189333009) (lf 1843297) (lf 3252619)) (node (lf 99516071190661) (lf 31339638497305) (lf 1925347) (lf 109963377180726)) (node (lf 8117414157133615939732) (lf 12953575613) (lf 16980599005) (lf 8117414157133615939732)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 3506487) (lf 88859811084653856798556166)))) (node (node (node (lf 1597587) (lf 89464347826477860678582280) (lf 1712209) (lf 3342667)) (node (lf 86321394720901) (lf 12282405043) (lf 1062977070778040484) (lf 100065759117336)) (node (lf 100615985488019) (lf 4094124059) (lf 7315529777) (lf 2064579)) (node (lf 88521357631641) (lf 125907571875973) (lf 3227907) (lf 88521357631641))) (node (node (lf 11074183301) (lf 4094042157) (lf 1531287650886516756) (lf 3408225)) (node (lf 7674566190327676371080) (lf 846777897163571364) (lf 9076870068535266164902) (lf 125354795368476)) (node (lf 101715094462613) (lf 139100906021021) (lf 2056419) (lf 139653278580836)) (node (lf 1859747) (lf 1646665) (lf 3424537) (lf 1859747))) (node (node (lf 11208417415) (lf 7449485359) (lf 14564270233) (lf 3506535)) (node (lf 3556941843) (lf 100617327796375) (lf 15638257865) (lf 17046986878)) (node (lf 87421711769747) (lf 106115691405495) (lf 1908953) (lf 87421711769747)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 3195179) (lf 125906229436549))) (node (node (lf 92918464454791) (lf 3288670225) (lf 1585320401323098144) (lf 3416479)) (node (lf 810733704834072708) (lf 12416639157) (lf 13429720636300764741676) (lf 16912924726)) (node (lf 10551816850382935736334) (lf 7121298999747529801888) (lf 2089087) (lf 10551816850382935736334)) (node (lf 127005338443943) (lf 15906611405) (lf 3277117) (lf 127005338443943)))) (node (node (node (lf 2483101701) (lf 6789194545579406164104) (lf 53331750412305) (lf 3391829)) (node (lf 112710479093893) (lf 12282388627) (lf 61029942616103) (lf 10201251864)) (node (lf 819742003734659206) (lf 16845873339) (lf 1657385142991847472) (lf 126457259802696)) (node (lf 106113677910169) (lf 1630279) (lf 3350935) (lf 106113677910169))) (node (node (lf 1105927) (lf 11879686309) (lf 188022394642454) (lf 3514795)) (node (lf 7674638256168252833928) (lf 846777897163456660) (lf 57731273498697) (lf 98966650126366)) (node (lf 119307817394325) (lf 106115557073053) (lf 1859763) (lf 2064619)) (node (lf 29139809902597) (lf 99135754527523827993837576) (lf 3522847) (lf 29139809902597))) (node (node (lf 1122313) (lf 12819243183) (lf 1810525) (lf 3285391)) (node (lf 3557007381) (lf 9076653869361651925142) (lf 15638241449) (lf 109963242962996)) (node (lf 120407060603027) (lf 106115691307167) (lf 2056315) (lf 120407060603027)) (node (lf 1368103) (lf 1695939) (lf 3375413) (lf 1368103))) (node (node (lf 110512261111943) (lf 106114751766697) (lf 1859683) (lf 3441023)) (node (lf 47830433718279) (lf 12416639129) (lf 1135037413930401964) (lf 13423345736)) (node (lf 7010483411371519295630) (lf 1614019) (lf 17114718431) (lf 7010483411371519295630)) (node (lf 100617059360903) (lf 7449747535) (lf 3547567) (lf 100617059360903))))) (node (node (node (node (lf 1106053) (lf 8486322024707295297670) (lf 14966989007) (lf 3375433)) (node (lf 110511187370117) (lf 864788446912544912) (lf 1876069) (lf 10939924496)) (node (lf 47832447049751) (lf 12416622761) (lf 140203773452463) (lf 1572971)) (node (lf 53328528793629) (lf 5167980613) (lf 2089153) (lf 53328528793629))) (node (node (lf 9463472261) (lf 10994736881380318609442) (lf 114912858284177) (lf 3408215)) (node (lf 113810124972175) (lf 93091568025198314593337364) (lf 13208364209366475784230) (lf 139648178307096)) (node (lf 18143619751945) (lf 9224227824150620029082) (lf 1007715) (lf 2064470)) (node (lf 106113677861009) (lf 56630687883271) (lf 3383707) (lf 106113677861009))) (node (node (lf 2617434119) (lf 15906218149) (lf 5973401625) (lf 3391845)) (node (lf 10403111059) (lf 11437260579666835947542) (lf 7047258185) (lf 1572899)) (node (lf 7969714099905612644488) (lf 9298023808194401632412) (lf 2089207) (lf 7969714099905612644488)) (node (lf 95119098552453) (lf 119310502125705) (lf 3309863) (lf 95119098552453))) (node (node (lf 40134925950981) (lf 16040583343) (lf 139103053652125) (lf 3359091)) (node (lf 99516339626131) (lf 31339772813353) (lf 876643) (lf 139650057355316)) (node (lf 103914386186381) (lf 140200551833759) (lf 17114816699) (lf 103914386186381)) (node (lf 56628540203047) (lf 6241755205) (lf 3359031) (lf 56628540203047)))) (node (node (node (lf 1335431) (lf 57727112241161) (lf 13893165199) (lf 3195211)) (node (lf 110512261177481) (lf 3557187603) (lf 107598678076773038304280612) (lf 10939990040)) (node (lf 87421443301511) (lf 12416524441) (lf 7449976881) (lf 1597526)) (node (lf 53328528777233) (lf 6778560517) (lf 139654889996480) (lf 53328528777233))) (node (node (lf 10000375941) (lf 1532067) (lf 6241689621) (lf 3539287)) (node (lf 114910844559501) (lf 103916265447589) (lf 9076870068535266394278) (lf 100066027552796)) (node (lf 84628054252196339615170568) (lf 106115557187741) (lf 2056439) (lf 139653010145376)) (node (lf 1351843) (lf 127007486173319) (lf 3522835) (lf 1351843))) (node (node (lf 11208302727) (lf 1433647) (lf 5973286937) (lf 3408231)) (node (lf 7748434236364146507923) (lf 105015777091751) (lf 15638257893) (lf 15436374118)) (node (lf 7969822190145161560200) (lf 69823216672815) (lf 16577781943) (lf 7969822190145161560200)) (node (lf 125905424130181) (lf 8560262138234951729288) (lf 3457321) (lf 125905424130181))) (node (node (lf 79791760533807327459983364) (lf 3288719401) (lf 53332555735073) (lf 3449251)) (node (lf 99516339626117) (lf 106115288719541) (lf 2056427) (lf 123157516910646)) (node (lf 8117414157133615939724) (lf 12953575601) (lf 16980484317) (lf 8117414157133615939724)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 3522871) (lf 88859811120685952352403462)))) (node (node (node (lf 873787397950718084) (lf 89464347826477860678565896) (lf 53331750412361) (lf 3359055)) (node (lf 95118293082253) (lf 12550840499) (lf 1044961022799544484) (lf 12886147096)) (node (lf 100615985488007) (lf 8254890043) (lf 1657385143260479568) (lf 17047249022)) (node (lf 88521357631633) (lf 1026932878649893058) (lf 3252619) (lf 88521357631633))) (node (node (lf 13221666949) (lf 7315267629) (lf 12544308438262711091220) (lf 3440993)) (node (lf 7674638247921714299016) (lf 846777897163571348) (lf 9076870067985174806694) (lf 126454307012636)) (node (lf 119307280507029) (lf 106115557138605) (lf 2056403) (lf 16913317990)) (node (lf 1351717) (lf 57729259987013) (lf 3522841) (lf 1351717))) (node (node (lf 13355901063) (lf 4228243495) (lf 123159866572952) (lf 3539303)) (node (lf 1946361877) (lf 105015642742935) (lf 15638257833) (lf 12886278184)) (node (lf 102815008792731) (lf 106115691405471) (lf 1908921) (lf 102815008792731)) (node (lf 6641602578041397330052) (lf 1695949) (lf 3244331) (lf 6641602578041397330052))) (node (node (lf 110510650499207) (lf 106114751783081) (lf 1585320401054597152) (lf 3359103)) (node (lf 1237015) (lf 106115288719529) (lf 139104127590605) (lf 139650191573046)) (node (lf 88521357615255) (lf 565315) (lf 210015244730478) (lf 88521357615255)) (node (lf 100616656707719) (lf 15906480269) (lf 3211583) (lf 100616656707719)))) (node (node (node (lf 4630585349) (lf 8560118009301034123428) (lf 6510223437) (lf 3473749)) (node (lf 918828891648401540) (lf 6863008549520194945170) (lf 57731273252903) (lf 123155503644696)) (node (lf 1253401) (lf 12819325083) (lf 1657384043480219696) (lf 16913072200)) (node (lf 106113677910161) (lf 47834058006599) (lf 3449251) (lf 106113677910161))) (node (node (lf 1543577607) (lf 12685025453) (lf 1540279456911376406) (lf 3539297)) (node (lf 1543675923) (lf 1499191) (lf 57731273498665) (lf 12886196254)) (node (lf 101715094446217) (lf 103915996946589) (lf 1126035161941164210) (lf 17047715966)) (node (lf 55528894308389) (lf 99135754527527676485877768) (lf 3244321) (lf 55528894308389))) (node (node (lf 22541666164743) (lf 16040468655) (lf 6510321755) (lf 3375473)) (node (lf 3556941829) (lf 9076626847213796245654) (lf 128108474212521) (lf 123157382692916)) (node (lf 981886983952621714) (lf 105015911309471) (lf 8523833435) (lf 981886983952621714)) (node (lf 30239724216359) (lf 1794255) (lf 3391797) (lf 30239724216359))) (node (node (lf 84122371432581) (lf 97318390276241) (lf 6913040483) (lf 3473791)) (node (lf 47832447000599) (lf 106115288703145) (lf 1957999) (lf 1572950)) (node (lf 8191075032088930599054) (lf 1630403) (lf 17114718399) (lf 8191075032088930599054)) (node (lf 127005875364007) (lf 7449731143) (lf 3178821) (lf 127005875364007))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d061d084490871 0xb823a1c3a50871 0x18da16cc2d90a66 0xb72170c5b50cde) (w 0x72c15e45b5852a 0x13641e6474581de 0x191e33a86468e8f 0x16cc2d386250875)) (q (w 0xa9a3a4c44b0262 0x1d2e145854501b6 0x1d3619c8301056d 0x181c3a7c6790c49) (w 0x129429582c88ea3 0x16842d186530bda 0x79421d862b0c5a 0x179a2d0c3a1098a))) (q (q (w 0x19400247538cf2 0x77c162475580be 0x175c0e18227069e 0x16542c985970b86) (w 0x12ba0e1c0050b22 0x57a2e1c5330a7a 0xc6e0b581730636 0x1d5e21e874f0b65)) (q (w 0x17b42bc8529058d 0x18b42cf85a30cfa 0x3b400b47598c52 0x19e433b475b81ca) (w 0x1d7e3ac843c8ebb 0xc3c36b4761820e 0x162c2c487008ec7 0x16362c6870a8ecb)))) (q (q (q (w 0x8c23b3c7650e5a 0x5321abc35706ba 0x19e430d435d833a 0x10e43b5c6250ed3) (w 0x1d8e18687628edb 0x1dbe2c385830e15 0x1dbc39f858b0e19 0x1dce33c86328ee3)) (q (w 0x1dde23b87758cee 0x199e2d386670a59 0x1de632986630c55 0x18d43bdc6750c39) (w 0x1dce3b986248efb 0x18f431d477f8872 0x1a4418586968c77 0x65435846918ec6))) (q (q (w 0x1aa23b1c14d06ba 0x14cc15b46a98346 0x1ace22a86b28f03 0x5fa3c1c27d0461) (w 0x179c1624785832a 0x1e1e280857a8bcf 0x1e2622e84f10ae5 0xa8e15685250545)) (q (w 0x184a156c6790cbd 0x89c1ea85db0c62 0x1e3614c82b68f17 0x156a200c4010871) (w 0x7dc16c478f89c2 0xfb41e8479186b6 0x8f411843ed879e 0x177e33a85de8f27))))) (q (q (q (q (w 0x1e56310863d0bc5 0x1e6621a87978552 0x10d432486630c3d 0x1df423c479b8922) (w 0x1e7e1a182b68f3b 0x10da1b0c3610461 0x18f431044378f3a 0x1e862a287988c43)) (q (w 0x1e8e0d781b10441 0x15e2326c6790c99 0x176c11347a58abe 0xab615686768bb7) (w 0x13643d3c1fb0445 0x1eae13b82228f53 0x5a3cfc2950f3d 0x51a3d6c113021a))) (q (q (w 0xc3437f408d811a 0x110425485490ab6 0xdd234ec44d0d3a 0x5a3d7c26104b6) (w 0x53a3d8c0e901c6 0xfcc27e47b381d2 0x1a76221869c8f6b 0x102c22cc45908d5)) (q (w 0x10e23dbc18302fa 0x18a23dcc5a30c5a 0x1ef633e87bb8cde 0x19bc30547bf8872) (w 0x19b42ca460b8c6e 0x1f0600285d70c6f 0x124c24b824709f9 0x90412382248f87)))) (q (q (q (w 0xd0411847c589fa 0x169c31284388683 0xd0619983408f8f 0x18dc30847c9856e) (w 0x184231bc3d5000a 0xa5415c47cb8cda 0x187433a86088f9b 0x1f462c586968f9f)) (q (w 0x20411247d38d4a 0x13de27b84948103 0x8c23eac28b0589 0xda219ac335068a) (w 0xda60c1817f063e 0x33a2cdc59d0b35 0x9043da459d8532 0x73424a8225092e))) (q (q (w 0x90c1184241860e 0x16d415c82b706be 0x39c00b47b5852a 0x1f6614d853e8faf) (w 0x17b43edc63d0c59 0x1f7e063811a8fbb 0x5c3c6c0e70f19 0x39c3cf47e18e8a)) (q (w 0x1f960df82108fc7 0xa6c11847e78992 0x1fae077879e8fd3 0x151423180dd0865) (w 0x1fbe3bf84748fdb 0x1fc638183890df9 0x1a223f9c77d08e9 0x1dcc23a47f58176)))))) (q (q (q (q (q (w 0x159e2b382308fef 0x10ec3eec7dd0591 0x1fee07f828b0ff3 0x6140c487b70d7d) (w 0x3ec3a447fd88da 0x1ba43fd86da8e93 0x16de2d285b68fff 0x10c2400c42508ed)) (q (w 0x165400248038712 0x169c2f348058b2e 0x201e3b684328bcf 0x4c20c0c1570301) (w 0xe24376480980d2 0x1fa416e480b8de2 0xad2406c1b103fe 0xc8429f480f852a))) (q (q (w 0x8c4406829b1023 0x1742409c1ff0362 0x16942f745d18b4a 0x205614c80168bdf) (w 0x8c240bc2b70e8a 0x13341df481983ea 0x55c0b7481b8842 0xba414582a8903b)) (q (w 0x16942f2481f81b6 0x17963e082268b4b 0x125c01683f30731 0x1f060e68241092a) (w 0x89a410c2f50f99 0x18441ea45d78bae 0x209619c87e09047 0x8c2413c32d0461)))) (q (q (q (w 0x205c198c33f0662 0x72c40a4817860e 0x1ac240ac2bd056e 0x1982414c7090662) (w 0x20ae31c86618cc6 0x20b61c484c70775 0x20be39985830e69 0xada418c6470c11)) (q (w 0x90c15b4833806a 0x1ba417486da906b 0x151406d82a8906f 0x20ee331860c9073) (w 0x10d2065c0cb053d 0x2540b9429f8f9e 0x20fe17a880e907b 0x16d2215c42b0179))) (q (q (w 0x13e424a484185ea 0x21160c686b09087 0x12423c5290af1 0x1f822c8c5930b22) (w 0x7e436c4593860e 0x1f8617482ed0dea 0x201a424c3030e15 0x2136399884b8a82)) (q (w 0x213e35c84630865 0xce441287af0405 0x6140c6870b0d72 0xce438548518362) (w 0x35c15b86b910a7 0x2156428812d01a2 0x215242bc4c90e65 0x17b416482891092))))) (q (q (q (q (w 0x18b42d385a30b66 0x1bd407f843f0c4a 0x1640ee839d06fe 0xcc435c48558d3a) (w 0x1cf406880d7056e 0xadc01a87d690b3 0xa5417a8331107e 0x204c0e8884c8faf)) (q (w 0xd400b80c50186 0x12ac1ce883f056e 0x152417a82950d3a 0x7fc3eb86b908c6) (w 0xdfc0d880590e7a 0x2104064853e909b 0x5c1188319063a 0x1ccc24b81d503a2))) (q (q (w 0x1ae4231884d1096 0x115c1e188590fae 0x7fc17a82950ab6 0x11b42a4839d06fe) (w 0x12ac25480590362 0x1cf439387d30d3a 0x212e39387d310aa 0x1bd22e7c6630b9d)) (q (w 0xe7438582f90ff6 0x1b94393869d03ba 0x2072426c7d31096 0x26415182310652) (w 0x124c3e181b7048e 0xca41ba4247892e 0x6fc3f382a304d6 0x1a341ad82470e66)))) (q (q (q (w 0x6140c481910d82 0x3e431b42478e7a 0x4b420d805f00ca 0x1b6412384770266) (w 0x16cc2e585dd0c66 0x1ae42d381f903fe 0x118422f86250dea 0x10e43fd845d08c6)) (q (w 0x7740d8870b100e 0x151438986d10e76 0x156c22b83c301b6 0xe7442586e5109a) (w 0x12ac254846d0a92 0x91e39387d30d3a 0x209435c846308e9 0x6c40fc88510e16))) (q (q (w 0xf0e3f086e505ca 0x1f9e231818d08e9 0x1bd40ff87d70d72 0x6c41e186d905d6) (w 0x1dfc3f086e50e7a 0x1641ce837f048e 0x91e39387d30d3a 0x159a1e1c5a51071)) (q (w 0x7fc3eb456789de 0x205c10147e18362 0x67c1ba47fb8362 0x10e409487f6902f) (w 0x1fec3584129900e 0x186c21980d101ae 0x3fc21f86250b4e 0xe741bf86e90e12))))))) (q (q (q (q (q (q (w 0xbac36b47f780b2 0x1f5c35847fb8dd2 0x11d40c687090db6 0x18cc1bf81290a8a) (w 0xe7421c86250b4e 0xbb43f086da8253 0x7e436b87090d62 0x118c09486fe8faf)) (q (w 0x6c41bf81ff0fae 0x164a094c69d00b2 0x18cc3f386b11052 0x1bfc21c86250b4e) (w 0x4a441b87fb03ea 0x6c41ce837f0b16 0x1b5a094c69d00b2 0x7d42888513042a))) (q (q (w 0x11d43fb8471024e 0x169c31985cb100e 0x15dc29287ff0c4a 0x77407f82c90a52) (w 0x1ba431685a30bda 0x10e4314859f0cfa 0x5b2288c39d0d3a 0x3440c287fd0fbe)) (q (w 0x98c3aa812f0262 0x165c10186d70b2a 0xf541a186110b26 0x118c230845f0d62) (w 0x15dc281851108ba 0xb241a485290526 0x1ba43ff80ff0eb2 0x1640ee81b106fe)))) (q (q (q (w 0x1b1c2c187d30252 0x169c2d987070df2 0x18a42cf867d0c4a 0x10e431685a30bda) (w 0x91c2c586ff0ee2 0x1c0a288c39d0d3a 0x144e0db81bf092e 0xd4c3aa81890e91)) (q (w 0x19cc2cb85f70b2a 0x14141ea860f0c22 0xa342bb85790a06 0x144c41c8529051e) (w 0x151406d8435070a 0x117c35887e10db6 0x1641bf846308c2 0x1be436384ab0952))) (q (q (w 0x186c2ee87090e0e 0x167c33e86250b4e 0xe7434e84390c52 0x144e0fc86d7057e) (w 0x1b6c2a280db100d 0x11d40c686b10fc2 0x169c31985110a26 0x1dc438484390c4a)) (q (w 0x1641ce837f0dfe 0x162c3e981290d3a 0x1fcc2194129848e 0x144623187ee848f) (w 0x144e118856b0fb1 0x2052292c41507a5 0x6c40fa83070682 0x80c14a87c88b27))))) (q (q (q (q (w 0x19c42dc45958362 0x167e3b984768b2f 0x55406745a38876 0x1ba40fc86d6819f) (w 0xc2418686da8b4f 0x162c36d45b98252 0x1fd2307c6e50bef 0x11dc02e806b030a)) (q (w 0x19e430386331036 0x1bf421c84210c4a 0x165412d86d70dfe 0x1a741ce858b0b26) (w 0xec4207840507c2 0x12a42a4855b08aa 0x4a402c81b10eb6 0xce43d7459386fe))) (q (q (w 0x6143e086b90406 0x11c423b873308c6 0x19e43038633105a 0x6c438584390c4a) (w 0xdfc1ce871f0842 0x1a7425584a900b2 0x14fc086842c8b2b 0x8c418c831d0b6a)) (q (w 0x7fc41082b70486 0x164c3938595052a 0xf841ef860f0eb6 0x16e42ad84550762) (w 0x1641bf85490362 0x164e09484ab0952 0x165621c87511035 0x3742dcc463100d)))) (q (q (q (w 0x11a40b685450d72 0x159418e83250e4e 0x165437e462988da 0x16562c586d70dfe) (w 0xe143e1474980ba 0x16e62a285b88eab 0x10e23acc4630d71 0xeec30686630c56)) (q (w 0x132e1c484cb0c1b 0x1ccc3aa84cd0c19 0x1a74255839d0996 0x7e436c87270952) (w 0x1d6e03f80b48eab 0xf5c38f84210ea9 0x1d5602c837f0762 0x1254421842d0a25))) (q (q (w 0xe5c1cc80390012 0x144e216853e872f 0x8c40eb829b0012 0x124c24b856b09f2) (w 0x16e606e85b88f5f 0x132a391c7230d6a 0x16e435686b30842 0x5c422e87ee8997)) (q (w 0x614265819502be 0x90c37f8703027a 0x4f40a180090076 0x132c37f403b8456) (w 0xec04dc09b0e46 0x162c2ad81391026 0x1d541eb83970f5e 0xa840ff839d05fa)))))) (q (q (q (q (q (w 0xf7c004842d0362 0x4a42c981f90762 0x152425484ab0d3a 0x8c201dc05906fe) (w 0xb5429f86290136 0x6c4013802f028a 0x1edc0af409b85fa 0x14fc14d82d305aa)) (q (w 0x1ec40b481730ada 0x1641bf81b1066a 0x4f626587228273 0xec04d86ff0272) (w 0x103c2368009085a 0x1ebc2c1858b0ab6 0xbf43aa83d7072e 0x1641d883df073a))) (q (q (w 0x7e40ff869d0252 0x12a425585930542 0xee0d8854906fe 0x26e0aa815b06d5) (w 0x5a422e81850fdd 0xcd43d8809b02e2 0xdfc1ce81b1027a 0x4e62c1858b00b2)) (q (w 0x27c0d087490289 0x26c3c2836b0456 0x1bfc09e81390f62 0x1eb400b829d05ba) (w 0x160c1cb87af0076 0xa840d887550b16 0x102c1ef83d703fe 0xdfc1d8855b081e)))) (q (q (q (w 0x164c0fc84ab00b2 0x12a42a4839d0d3a 0x1ae201dc12905fa 0x11542ad409b832a) (w 0x12a409482fd013f 0xf841d841398a92 0x1641bf81390076 0x125c01881d68077)) (q (w 0x1a241c287f1016e 0x165402e806b0c1a 0x1bfc10482a10362 0x1084266858b0dfa) (w 0x10141ce858b0dfa 0x8a41bf83b1081e 0x6c4104820304b6 0x56c289413980b2))) (q (q (w 0x15cc27c82310646 0x1904240852d0aba 0x5b41ea86110cda 0x11840c283350f62) (w 0x1c0c358845d08be 0x20b43f6847108ee 0x181c30d86330cd6 0x189431686790c7a)) (q (w 0x108414585450872 0x1be438386e903ea 0x1bfc36b86fd0d8e 0x126c0d881390b16) (w 0x12ac254839d0a92 0xec2c981290d3a 0xec41fc83df07c2 0x1eda09cc05906fe))))) (q (q (q (q (w 0x3dc08386bf032a 0x17b43f682c90d62 0x18b433c863d0c36 0x1ba414584390c4a) (w 0x80c13182610dfe 0xb94187830d0b06 0x77409c84550ab6 0x1641ce85490362)) (q (w 0x4a434e846d0952 0x13f201dc03b0b26 0xcc24a81730496 0x1f0c3d883990072) (w 0x11dc39986b9030a 0x186c319882d0fda 0x11a431286790c0e 0xf5c1ef84390842))) (q (q (w 0x11541d887270e3e 0xdfc1ce830d0ab6 0x6c4385873d08da 0x1e743f6413980b2) (w 0xec09c413d88c6 0x12ac34e81290b26 0x14fa01dc5490952 0x1d6a094c3250646)) (q (w 0x2440a74139812a 0x156a0a1c455061e 0xcdc413415b8612 0x90e121834682bf) (w 0x1cbc169c5890e7d 0x114c0ad42d58076 0xcde2e88210864b 0x50a1cbc6790c89)))) (q (q (q (w 0x161439643e1832a 0xb5601d82d50b06 0x102e17e811105b9 0x103e154852b091d) (w 0x114e23687650b19 0x3e009800f0231 0x2ea254c0d70d5d 0x14042bb44ab814a)) (q (w 0x144e156851c8997 0x12ca2b6c66f0cf9 0x16362a484cf0906 0x164e00480070231) (w 0x20fa2cac7cf0781 0x10d2306c2951066 0x10ca308c5410712 0x57a314c43d0ed6))) (q (q (w 0x8c20afc33b0e7a 0x10d2197c32f067a 0x18b638187f10a82 0x10fa31ec3410e15) (w 0x76415a46418ef2 0x193a34ec22b052e 0x16416f46ad8cea 0x103428546af80ae)) (q (w 0x1c8e3a883bc8d67 0x19da2b6c56d0ca1 0x198c32946778ed2 0x1876356861c8ca7) (w 0x1922356c0870f65 0xa40a446498cc6 0x133c2ad4749829a 0xc6412147558a92)))))))) (q (q (q (q (q (q (q (w 0xaf2121c2b9056e 0xe74259475b81d6 0x7fc16d476983ba 0x1e760ab83268ed7) (w 0xaf23d6c7bd0879 0x18923d7c0290056 0xe2421f8491072e 0x1e4a1cbc47f0742)) (q (w 0x144259462584ba 0x1ec629e82b48f27 0x123dec53d0571 0xc641b5459b8b36) (w 0xd861b283608f83 0xb6a1b2c1d50571 0x98416f47c984ca 0x128a130c2950b6a))) (q (q (w 0x153c2da47cf88fe 0x16d413087c08fa7 0x1f5e41a82b88f83 0x47600480070239) (w 0x1f7e0ee834905b1 0x16d23f0c34905b5 0x11fc25247e786c2 0x8f414247f58742)) (q (w 0x9843da87c0850b 0x1f9a3dac295056e 0x136c37e47c18a9a 0x1fde13a868c8fcf) (w 0x14e02780530165 0xb6a31ec7090c79 0x15b42bd47fd80aa 0x194633786508adb)))) (q (q (q (w 0x10e2337c5890d49 0x17f42de47ff8742 0xf543e586008b7b 0x41c37a46018722) (w 0xe2439947cb8d82 0x9140ec48138e3e 0x15a240ac1af0062 0xdfc1d944ef89de)) (q (w 0x12161c184848767 0x10b21d8c37f0761 0xdf41cd442d8702 0xe661be83988737) (w 0x81a101c1b10405 0x6c410242078362 0x142e275850a840b 0x13f227dc4e909f5))) (q (q (w 0x6bc0ec44fd89d2 0x75e0d781d683b3 0x21020edc1af03b5 0xc8c06545698a96) (w 0xc8e0d786248197 0x1d32312c4eb0d65 0x138c27a46b381d6 0x7ae0d581ea89eb)) (q (w 0x7b20f7c1ab03dd 0xddc1c841ab8356 0xe461bc83a883db 0x1d2a1d4c4e70901) (w 0x45c3c8448185d2 0x1d2e03e87a889cf 0x20a23a6c545103d 0xbd430647918d92))))) (q (q (q (q (w 0x1ea622184388c1b 0x4e2205c54b0815 0x12f43fa41398342 0x201e22188068feb) (w 0x1f12406c54f1019 0x8bc34e44e989d2 0x4f6221813c845f 0x120d4c1a90385)) (q (w 0x16bc06040058b32 0x70e2e982268183 0x89a2ccc5d5044d 0x184c1ea42278bb2) (w 0xf5630a83d48b5f 0x100a2e9c6170805 0x190c1d444038c32 0x1756334852c8753))) (q (q (w 0x174a296c66b0a59 0x19d42ea45d38cf2 0x100e33184028bab 0x70a060c5fd0181) (w 0x19cc2cc41c38ce2 0x16ae33685aa8b33 0x180a2e2c66d0b89 0x197411345d98cda)) (q (w 0x163188004844f 0x17e22d7c6310b5d 0x17ec2dd45f98bf6 0x17262fd85c88b77) (w 0x5a2e0c5fb0b81 0xe0400b43dd87ba 0xdf61be80168703 0x5a1bfc37f002d)))) (q (q (q (w 0xf6400b43838706 0xf8e1f1801687b3 0x5a2fdc6fb002d 0x1c5c00b45fd8e2a) (w 0x184e38780168c07 0x5a30ac6eb002d 0x1c4400b46178d32 0x5e34580168c33)) (q (w 0xf9200ac01507c9 0x441f2400d801a 0xf960da84848023 0xe0a065c1b30195) (w 0xbdc27341b5836a 0x6b60d683a88707 0x17f21d4c6c90bf5 0x1b5430144858da6))) (q (q (w 0x17ee365861289cf 0x185a2fec6c50c29 0x1b3430c46038d1e 0x5e34380168c27) (w 0x16e230ac80d05b1 0x137412045b98886 0xe5e25e83968483 0xea2207c1bf081d)) (q (w 0x76225ec113021a 0x76615c87d70056 0x7e430bc54f0965 0xb1e2f782c68c33) (w 0x76a318c25d050d 0x13643a58221047a 0xe84371423d83f6 0x140437146438dba)))))) (q (q (q (q (q (w 0x1cd41c487208cbb 0xa5c01a82b48cc7 0x20540b9422f845e 0x10841e04669857a) (w 0x118c06b84368cd7 0xa5c11782b6886f 0xa0413d8230845f 0x14040f284a28cdb)) (q (w 0x107c1ea467188fe 0x14e42b946738836 0x25c04c82bb09f6 0x1f3a33ac173102a) (w 0x1e2428f467983ca 0x196c27a468788f2 0xd6c16e45af8b5e 0x1a2e22f84308cb7))) (q (q (w 0x1ac2347c45f08e9 0x15ea0cbc689032e 0x541d4469986a2 0x1e2a34ec00d0022) (w 0x11c4281856108c2 0x1b163d2857b0af2 0x1282366c4f10a2d 0x11e236ec47f0a02)) (q (w 0xd342bc441f883e 0x94c12a857a869b 0xa441a582c48dd7 0xa5417782b68df7) (w 0x13ac13283408e1f 0x14ac25244eb8362 0x12602484a48a57 0x95612a82510f9d)))) (q (q (q (w 0x1c4619d83390d71 0x12238ac33b0e1d 0xcec4074049808e 0x34c402471785de) (w 0xfac24647899046 0x11dc1fe857687d7 0xdf601c837c8f4b 0xdf23e2c3490af1)) (q (w 0x1c2434e437d835e 0x3400885fa8d3b 0xf02006c725002a 0x84a008c4770c16) (w 0x15942b9401583ba 0x182e2b686788bf7 0x15da392c237091d 0x11740b747cf89fe))) (q (q (w 0x207e2f78656901b 0x209623180d7048d 0xad22f3c5e70b95 0x11da413c1b3035e) (w 0x18d4239482985c2 0x1aac19c882688e7 0xaec40a81688d57 0x14961c28524905b)) (q (w 0xfb61f6839b079d 0x12cc25682650405 0xf9627683e48407 0x13b61e8802d0795) (w 0x15da1e5c39b0795 0x1daa3bac4750eea 0x1024285476b86c6 0x23c0ee82229067))))) (q (q (q (q (w 0x21060f882da906b 0x15d425682d5095d 0x32421642d58a8e 0x213607582b69097) (w 0x214604380ed029d 0x15ea1b5c36b05b9 0x13c3c948558d02 0x11d43b9843c809f)) (q (w 0x21662c586d88f27 0x1d0242dc74f0879 0x216436b485d8e9e 0x66c087814c90b3) (w 0x17fc0f6485f80e6 0x25c05e48618b22 0x2196290857890c7 0x12ba433c33d06e9))) (q (q (w 0x2152434c4ad0076 0x21563a085010fb6 0x512401c5411005 0x124a435c0e900fe) (w 0x1f22436c4cf0906 0x8042c647c984ce 0x152c3fe856890df 0x120c43447fd852a)) (q (w 0x174a438c549099e 0x1d3c281839f0802 0x174e3bc84a08803 0xab428b443b8876) (w 0x1e6a156c5010996 0x19b41ba47798712 0x105428e4873833e 0xefe30383be90eb)))) (q (q (q (w 0x1eca43bc0ff087d 0x13fc43847b3810a 0x1e563ca82a690f3 0xaf243dc1870f25) (w 0xf2a43ec305039a 0xb1c31743cb89da 0x1e3e187878e858f 0x23219bc3370c95)) (q (w 0x1774153408d8336 0xc0c15b487f8cce 0x66c04581449103 0xc340d181489107) (w 0x13dc1cc8496910b 0x221e2c5871289ef 0x11d23c7c4550f1d 0x120c24b4889830a))) (q (q (w 0x1e563ca84349117 0x156a446c24b09f9 0x221c37c488f89ae 0x22463bb857a910f) (w 0x51a0ecc09103b1 0xbf42ad489380f6 0x225e0fc8220912b 0x2266089807b0299)) (q (w 0x10e244dc1f905bd 0x136c44a489d86f2 0xae244ac4550a96 0x53244fc1cd01ca) (w 0x7640a548a18122 0x228e12281d683b3 0x129a452c1d70929 0x7343e644a783ba))))))) (q (q (q (q (q (q (w 0x22411047cd85e2 0x111439348a789b2 0x3fc34848a98e3e 0x97c28548ab8dd2) (w 0x73414b82b4915b 0x1e0e13b8782915f 0x27a458c54f05b5 0x61c3f9409f8a92)) (q (w 0xef2459c4630fda 0xef63fa83a10416 0x1e2a3ecc54f0fb1 0x75a3fac34b069e) (w 0xd0c35840398072 0x22de2418618916b 0x17ee11883350bf5 0x22e606a80df0b35))) (q (q (w 0x22ee3a780ff0879 0x22f601a80290439 0x108e211818b08ed 0xe4245bc4d3116d) (w 0x8fc45e48bf87f6 0x190632084a4917b 0x882460c3591081 0x4ca014c1cb0052)) (q (w 0x1f7421e406980d2 0x15b62b684a28fbb 0x162c36348c38a02 0x2316332851c8d8f) (w 0x13a2463c3f30731 0x232624a849707e6 0xcb617f832d115d 0xec2363c6c70da1)))) (q (q (q (w 0x232e25786d1881a 0x156a466c2830445 0x13ea467c54b05f6 0x64c23b48d1849a) (w 0x107e230841e91a7 0x1752255c2790955 0xfec21c45d58abe 0x235e1c2886c91ab)) (q (w 0x32c0ac84ef0a7d 0xdec0d640cb8252 0xdee17a87fc835b 0x1daa277c54910d1) (w 0x135404f476b8a9e 0x1ff6182889e813f 0x1b72338c4c30ce1 0x11141cb46dd8976))) (q (q (w 0x8f6003823c872f 0x103a271c4e30b5d 0x63421b440f8a86 0x16be25f860a886f) (w 0x12d2305c18d1049 0x1ff2258c4b10a62 0x12fc33c44b58532 0xe5e2a083968cf3)) (q (w 0x10da11ec07d0479 0x10642004437889a 0x1066226860a8803 0xf3e1e7803707d9) (w 0x182e22f846107a9 0xc4405f80490bc9 0x84415482a504a6 0x17442d287d50592))))) (q (q (q (q (w 0x1b1c0f2828b0bde 0x84411a82a48bcb 0xa2c2e885a50bca 0x179c10845e583ca) (w 0x79425f825504b2 0x2fc00242558cf2 0x124416480230092 0x177c32387530552)) (q (w 0xa2c2a185cd0b96 0x12fc0df847f110e 0xaa2011c6c703ca 0xa2c2d285e50036) (w 0x143c2474049910e 0x844024c0490c96 0x150c2ed80230426 0x95423f81e5097e))) (q (q (w 0x19e427281bf0516 0x150c02440238d8e 0x84c108867909ca 0x12623f81e5097e) (w 0x218205fc5950861 0xef424842558d8e 0x187c326883b0c92 0x11fc22288030c36)) (q (w 0x22e430543bd8a82 0x1b1c2a28803086a 0x4b63ab812c89cb 0x15dc00285050bb5) (w 0xaa4294828f051a 0x122e36384f30916 0xb122cac0ed0979 0x1282189c3110626)))) (q (q (q (w 0x179623f84a18742 0x18da182c3051099 0x10f421c80f9074a 0xe8421f45e78d8e) (w 0x40c14982c88c6f 0x16442d880e08c97 0x141c25840e18d8e 0x40c08480e08b63)) (q (w 0x8dc27140e181fe 0x132a271c5170a3a 0x144c2bd46798eee 0xfa4279878a8a27) (w 0xfa63638491091e 0xe423abc55f0aed 0x1b1c36247778c0a 0x164636385908d8b))) (q (q (w 0x20122cdc6c70b35 0x1b1c00247fd8d8e 0x176e36385da800b 0x70a2ebc6c70bad) (w 0x1b1c2cc41c38d8e 0x89e36382268b33 0x1e223c5c6c70f15 0x1b1c3fa47898d8e)) (q (w 0x1b1e36388b88feb 0x233c2ad85490de5 0x171e2e381ea900b 0x12ba412c5c305bd) (w 0x213624181f909a6 0x218627080910449 0x14bc29c81f105bd 0x15b22fdc5730bf6)))))) (q (q (q (q (q (w 0x15b623f85010976 0x1c42d4c5910b51 0x144e210851290d3 0x1de244fc4210a39) (w 0x3fc096477988fe 0x23662cd83d49173 0x236e20b839f0775 0xad43d782990c05)) (q (w 0x1ebe0df82a88c07 0x2376111802b043d 0x14f429984d9095d 0x934125817291bf) (w 0x20660d8881891c3 0x6b2471c4470879 0x23961d083a30d8e 0x1fa2178c2f1101d))) (q (q (w 0x152c16c82dd03e2 0xbcc1b247e985f6 0xe1c46c480f81da 0x226e2a7889a91cf) (w 0x1cf2474c0fb0879 0x1441d8473d8b16 0x208c2ec839080a3 0x534061814e91d7)) (q (w 0x23be0f287d491db 0x4ba478c0db025d 0x8ec01148f38b6e 0xa2c47782a50696) (w 0x172c32687530bbe 0x6fc2e68647091e 0x123a011c4bf08fe 0x8c1084337866e)))) (q (q (q (w 0x23d61d083ba891f 0x10f23bbc59b0eed 0xa6415a48f78206 0x6fc2a1848e91f3) (w 0x1ba247c4bf03ca 0x42c441406f8b52 0x14ac16244bf81c6 0x14ae29982b4858b)) (q (w 0x86610d82190931 0x1c2210dc4c50779 0x193425043bd8e7a 0x11dc33c86330a4e) (w 0x16a628084210982 0x1dd431f85290785 0x11c2226c44d08ea 0xeea33cc4210892))) (q (q (w 0x11242d447099062 0xe843df84ca8b53 0x70e0e186588e7b 0x7060e0838f0921) (w 0x196607c80fd0b35 0x175a3bac0650ff9 0x1c611c80710b56 0x140426585270945)) (q (w 0x1efe08487fc8b57 0x96612b82590945 0x10c2418c1090b35 0x10e21f5c38d07d6) (w 0xcec45a48fb917e 0x85c12881ee916b 0x196430541ef8426 0x12e025821291fb))))) (q (q (q (q (w 0x23fe2b9855d0aed 0xee600f83b904a9 0x89e19582270be9 0x12122fac5f906a5) (w 0x240e072890180f6 0xc0407583390cd1 0x3ac179879e8603 0xe2c1cf88d885e7)) (q (w 0x1ac417986e8920b 0xc5c33342f38e16 0x1ae40d18300862f 0x16ac3ef87868603) (w 0xbce17986968fbf 0xb72483c2010965 0x1f16297855d0f8a 0xd541ac81b10461))) (q (q (w 0x24261de82dd05be 0x242e1fd83ff0a2d 0xd32136c26d0bad 0x1d5c300434d8ac2) (w 0x24361d083a50a02 0x2414472855f0ccd 0x199e06a8389070e 0x6fc14581b90351)) (q (w 0x6e617986da8353 0xbce34987150d29 0xb0c19582350421 0x243e1fd847691cb) (w 0x9be139826f0bad 0x84a136c27104d9 0x175c136825100de 0x952138c8870ffa)))) (q (q (q (w 0x9ce219843507ce 0x8d611a831304e1 0x9c61c383a31209 0xf5421f81050d8d) (w 0xc4e06a838704e2 0x84a025c0430095 0x12c21f8047007e 0x11e01888a2807f)) (q (w 0x12e0d981b105b5 0x1f921c3c2750325 0x121211ac1bf046a 0xef411848a38226) (w 0xd5e1de83568463 0x90230ac3bd0c29 0xef419a4241877a 0xcc61de8330866b))) (q (q (w 0xcba3e1c3bd0f85 0xef4191432f877a 0xd861de83608647 0x1ed21a0c3bd0681) (w 0xef43e047b5877a 0x19b61de866c8f83 0x1e0a439c3bd10e5 0xef43f44783877a)) (q (w 0x17ee1de85fa8fd3 0x9b21dec3bd1031 0x1ff4037820d0df6 0xa4418b420d910e) (w 0xc5e085848484db 0xea237dc11705b1 0x238427d481981ca 0xfde0b9857307ee))))))))) (q (q (q (q (q (q (q (q (w 0x65c0cf81990d09 0xd5c3c18374832f 0x1aa60ce86a889f7 0x10fa488c4d31115) (w 0x6bc15c443f8746 0xeac3a349138366 0x42421f4915884e 0x24660e68910922f)) (q (w 0xcfc3c883611081 0xcfe364854d052a 0x5e419a82790165 0x5ae04a816b02e6) (w 0x5e61ce88b70c85 0x153635481950d7d 0x10fa321c8b70e09 0x7341784105820a))) (q (q (w 0xd8c1af8230887f 0x1e4613e88668d53 0x1a22232c4650d39 0x68423b8867884a) (w 0x38c0a4491b830a 0xbc60e282f0923b 0x1a52470c8e10ae5 0x228c37a44a98952)) (q (w 0x13e41a285729147 0x876026821c923f 0x226a490c3550461 0x14f430c4923852a) (w 0x1a92492c4d91136 0xf52179c69705e6 0x1a3c20f865907f6 0xde409080d908ee)))) (q (q (q (w 0x1c2c3cf86b08243 0x7e445849278dd2 0x13ee0ab84fa9253 0x24ae1ba827d02da) (w 0x1c5e0d787170da5 0x89237dc1f70df5 0x73419684df0f06 0x72c14c83a8865b)) (q (w 0x8c2496c2bd056e 0xd64490492f8aca 0x239e1c588e69243 0x166a0d5c5c90355) (w 0x10fa2e4c0d301b2 0x1cc436787370682 0x7ec26982208d9f 0x17560d685d489a7))) (q (q (w 0x191c3bd847f07d5 0x222e0e6888a87d7 0x153c45b86251099 0x24c604b81da909b) (w 0x60635481810461 0xd8c354833511c1 0x238629a853d05c6 0x1c8e1d087230871)) (q (w 0x208a321c6430c59 0x17520f5c1eb0b8a 0xe2c1c488e70b36 0x6bc41086c28bab) (w 0x135c46584b29047 0x1384228855a9197 0x24ce31284ae88a3 0x1242415c82b0a39))))) (q (q (q (q (w 0x189249ac7331026 0x237c16c893784ce 0x237e0fc89251136 0x18ec21e81210871) (w 0x1e7c42941218fb6 0x121231dc295056e 0x12f4089810d0e2a 0x1f5c48487b48e2b)) (q (w 0x72c38a479f852a 0x1c4435847159042 0x1e7c38a82f301ae 0xa542a582b70c76) (w 0x15d40688823057e 0xcfc38642f38c1e 0x1a5a19fc1610672 0x1ac43e080d7097a))) (q (q (w 0x23040af47c18e1a 0x72c19f87c110a7 0x152c41082b70fae 0x1b9a19fc0d1052a) (w 0xbcc19f86db0b0e 0xbc2179c0d11046 0xcfe1b186a90662 0xcfc12e821d0231)) (q (w 0xa5419881f105b6 0x7c4497421d8a96 0x12141c082db0a7e 0x97608b86a9036a) (w 0x22b41eb839b1229 0x12c42c484570c62 0xcfe26b855b0446 0x1f0607382b30439)))) (q (q (q (w 0xb6c29f81f10acd 0x1aa427381b50702 0x11442c74381822e 0x198a410c7790e42) (w 0x11f42c7879b08a2 0x208439c84d70966 0x203431446638e6a 0x18c418f80b1015e)) (q (w 0x13841e682230646 0x1de43cd8721070a 0x1ce2057c1b708fe 0x1cd433180af067e) (w 0x7dc357804d06c2 0x7141c0811906f6 0x1f0441f843f036e 0x3bc073854b052a))) (q (q (w 0xd9c025404d81ee 0x152c02686d5001e 0xb5c45e86a8801f 0x1c08980f0809b) (w 0xd0412140af8186 0xf2422b40b1856e 0x161424c855b044a 0x714490424389ba)) (q (w 0x12c43c3870485af 0x18b42bd84e109fe 0x189c3ed877b0d02 0x7dc02b834911c6) (w 0x3dc34b83a906f6 0xdec12e8118863f 0x152c14a831f1242 0xdec08c425d838a)))))) (q (q (q (q (q (w 0x97400783811242 0x1f0441f843f038a 0x39c075854b052a 0x1aac364400f81de) (w 0x20fc16b83a884bb 0x98416f833103ee 0x3bc12e800f0ad2 0x5842a5863b01ce)) (q (w 0x18b2007c29505e6 0x189c380877b08a2 0x1a5c31488e308c6 0x3dc2a587cd0e2a) (w 0x7c431e425d8d62 0x183402682db05af 0x30c057811901e2 0x152c14a825d0b2a))) (q (q (w 0x57c4908840809b 0x152c14a88810fae 0xc7e14a885284bb 0xc7c306858b0909) (w 0x13412e80c3015e 0xdb4413404d8a96 0x152c02686c90096 0x31440882308097)) (q (w 0x10fc1d481c507ca 0x2c431e860d107e 0x6c413085691246 0xa542a582df03ee) (w 0xc7c1788908809b 0x12c16f81b1009a 0xbcc14a800f0a96 0x10f43b98800801f)))) (q (q (q (w 0x194c34085aa8097 0x10f4026c62b0fb6 0x97602882228163 0x135c2e189370c31) (w 0x152c16f853d05b2 0xbce2bf85c285e3 0x1b72191c4551141 0x118c314433f8c3a)) (q (w 0x3e007860e86cf 0x138438c85891151 0x110c220854b0ab6 0x1b4a007c00f088a) (w 0x73421f821d0686 0x1b3c0ee88c2843b 0x15a413082df0692 0x162c381436d9246))) (q (q (w 0xb5a1f2c7330703 0x3c40058029063e 0x156c0618137043a 0xf9426e87cd087e) (w 0xa54291836d0a96 0xb4a16bc5410a96 0xecc1e642d38b0a 0xa1c27e83d70852)) (q (w 0x89410c8341047e 0x22401b81f103f2 0x2bc078800b0052 0x30c09b821d08ae) (w 0x1f340e6843f0ab6 0xb4c2a5882f09ba 0x8940a082428017 0xd1c39f823f0496))))) (q (q (q (q (w 0x156c18c83410662 0x13743e681cd087e 0x98416f81b1105e 0x152c14a800b0ad2) (w 0xc7c21f882e8017 0x152c16b800b0e2e 0x21e4371400b8a82 0x210a014c4cb0aee)) (q (w 0x1aa429e80af8392 0x77435e82df05b2 0x197434984a301f6 0x3dc45b878f0dc6) (w 0x10e421e839d02f2 0xa433e87bb0ca2 0x16242c186df0dce 0x152c26e855b0882))) (q (q (w 0x2c36186e50dc2 0x3c29085230a82 0x7cc111400b85f6 0xb340d5860a801f) (w 0x211c3c385030a0a 0x1f6c47140298af6 0xe7c1df40f18bda 0xd0c3ad41798802)) (q (w 0x1ec442182308357 0x89412d8341115e 0x24426f81f38442 0x6941ba4219839a) (w 0x8fe00586f4843b 0x90e26b850705a9 0xb4e04280790909 0x3ac15e83390b1d)))) (q (q (q (w 0x6c07042d58aea 0x6e1cb87790e46 0xef43c182d30445 0x163c35982970532) (w 0x71400d873709ae 0x221c2ba82d5036e 0x121c409871f0da6 0x84070401b82c2)) (q (w 0x1d3c21a84910c6e 0x1824303877b0c8e 0x8623f83a10776 0xaf43de82430661) (w 0x8c414b830481c3 0xe7438442d58662 0x7d423e85b1126a 0x6dc0e282d50486))) (q (q (w 0x8439b84d701c2 0x3ac00d873f0842 0x1c7c369888702c2 0x6e39684871026) (w 0x18d4070c4630cf1 0x1ae423188030ef6 0x8fc38f872d0036 0xfcc27e401b88a6)) (q (w 0x125c24a824b02c3 0x73426e887d0f7a 0x90e4638494847f 0xcc415e42d5892e) (w 0x14c412042d781d6 0x902182c4dd064a 0x186c32684a508fa 0xc1439684630866))))))) (q (q (q (q (q (q (w 0x121426987370742 0x1ae411f80d101da 0x8840ee825b05ae 0x73425a82d3044a) (w 0x1b4c38f873309ba 0x1ee432a401b8036 0x1cdc1d084a505af 0x8fc076848509a6)) (q (w 0x12d4169822103ba 0x1c7c39984dd039a 0x6e00d85230a82 0x81a11fc39b07a5) (w 0xae412d83cf00b2 0x24427088610442 0x1e3c2a4853308aa 0xf5c202823e860b))) (q (q (w 0xdcc385423f87da 0x16402b8223029a 0x72c1f6823f0766 0x14c42a48241060a) (w 0x13843c7809108aa 0x1b7200dc00b0036 0xe843a0862b0ca6 0xc9638086fd0e0a)) (q (w 0x1aea19cc5830e5d 0x200a1a3c4630b06 0x1c141d083470eda 0xdb62c18720868f) (w 0x135c1928339068e 0x162415e833b0356 0x88403c88ca86e7 0xd1c39043bf83ea)))) (q (q (q (w 0x160c1df83250672 0xcec299858906e6 0xaf43de82b90682 0x10d219cc1ab1226) (w 0x202c19fc3a1067e 0xdce2a086ed0de6 0xf740da88ad0959 0x89411081fb06fe)) (q (w 0x135c0ad81410f46 0x3b4072858b064a 0xcec192437f8aea 0xc961bf85490a56) (w 0x1794246850d0775 0x1c1423f83a106ff 0x187c326883b0c92 0x15041c484350c36))) (q (q (w 0x139a1b6c0d106da 0x5042c1822103f6 0x162c1b684d702b6 0xd1a0a0c0ed01ca) (w 0x14ac390872f0676 0xc940a085470a92 0xe040d583390b12 0x6ae2c586e88283)) (q (w 0xe8424887c70c89 0xc961c4854108fe 0x6c192858b0e09 0x162c37e4339836e) (w 0x6c0a08339068f 0xdb63be88028673 0x19e21f2c4631169 0x123640184058efa))))) (q (q (q (q (w 0x97425943e587ca 0x8c41de825f0a12 0xadc29e829709de 0x7140d7876507ca) (w 0xce42c586fd09ae 0x1c120d7c01b0282 0xcec2a481b7064a 0x1c6212ec01b0f02)) (q (w 0x97437e43258b12 0x5040d787810676 0x38439541af8036 0x1f3c27740e18d6e) (w 0x135c2c587010ee2 0x1dec3ae863501c2 0x10d4293847d0c36 0x15041c487790f36))) (q (q (w 0x3440758589068e 0x6c0a081b7035e 0x5063bf867881c3 0x38600d80e10701) (w 0xaf43de85710929 0x7343d181f2835f 0x1e40da84f683e7 0x73425a81f3010a)) (q (w 0x1e600d80e109ba 0xe1432f887507a5 0x1b74280879b0c9a 0x1504395872f08fe) (w 0x194c36e86b6810b 0x10e43f7862b08c6 0x18d420a868681c3 0x187c3bd83d30cc2)))) (q (q (q (w 0x118c3cd8433070a 0x38439c86bb08fe 0x2162c48541010a 0x21439485110d69) (w 0x34407582b3030a 0x88c0ec814d04d6 0xe741d9805900ae 0x6dc0e583ed047e)) (q (w 0x151c0f983050b12 0x115404f852f0a66 0x1e4270878f0122 0x1b7200dc00b0036) (w 0x11fc24886450c9a 0xe1439f85410e6e 0x534270847b07a6 0x15c399872d0122))) (q (q (w 0xfb411f839d0766 0x90418281b70396 0x24429885470a92 0x110445484e10f1e) (w 0x149428e40798886 0x191c32f826b0922 0x164327864d0446 0x8fc1ce83b30dba)) (q (w 0x150423f850107da 0x1cbc39581b70396 0x7cc2c483050e52 0xc942708091013e) (w 0x110c22280790b06 0x6e005801b0882 0x1662a08389067d 0x1cdc21084370041)))))) (q (q (q (q (q (w 0x15041c4872d0d4a 0x221c37a871f00f3 0x115c2ad84d70e66 0x21600d800b08a6) (w 0x1a9439b83a110ed 0x10d430d874f0dea 0x1c7c2a085490712 0x2c29982b901a2)) (q (w 0x21639980850036 0xe5a070c8f30c5d 0x1bd4352873701fe 0x1bd211fc549036e) (w 0x8fc2ad84d700f2 0x115c042800b110e 0x1ccc38f801b08a6 0x1bcc26b880480f3))) (q (q (w 0x1c8c0938372810b 0x1bdc042849b0b52 0x162422b86ef0b06 0x223a042c3890d2a) (w 0xe8c3c441278a92 0xeec46d846101b2 0x20ec401868b086a 0x10f4313862b0ef6)) (q (w 0x1cac35180ff0842 0x8211fc3890a82 0x16a40a0842102c6 0x150434f86a700b2) (w 0xdfa010c3a10712 0x18ac323883b0ca6 0xe8401088770c4e 0x160c093823f08fe)))) (q (q (q (w 0xe24042858908ae 0x1e400d800b110e 0x8cc28c40218a82 0x1fd41f484f300b3) (w 0x1e1c3ab81e70696 0x194c33086810946 0x1f6c1d2864707d6 0x10f421d86270c56)) (q (w 0x1c8438e850108fe 0x162422b8583024e 0x84376869b01fe 0x6c00588870a82) (w 0x149c21d402180f2 0x1cc428083a10e7a 0x115c2c181270e6a 0x1bc435080ff0b12))) (q (q (w 0x2c03c80210e36 0xdc46340218036 0xae403cc497092a 0x115a042c5310a66) (w 0x734042855b08a6 0x8600d802109ba 0x87a042c01b0d49 0x13bc1a084eb04be)) (q (w 0x1d1a0b1c7bd057a 0x22b441983d70736 0x1d2c1d684b104be 0x2120fdc07d03f6) (w 0x8c2042c01b0fa2 0xadc15e8297038a 0x3a10fc331038b 0xa6413b848500fa))))) (q (q (q (q (w 0x1ae415b8745043e 0x34406b89130e22 0xfa40db8220801f 0x10ec2d583a503ba) (w 0xd3c1a5847f0a02 0x1f40fd80290e6e 0x1d143c68485007a 0x118c22f87110d72)) (q (w 0x1c2c2a0800f0c52 0x191c32986810e66 0x189c31587db0bde 0x3fc39688e30c5e) (w 0x221c10485750dea 0x114c01084e10016 0x6243c9400f810a 0x1c2c2c3873e8467))) (q (q (w 0x16aa007c00f047f 0x7ec00286f30b8e 0x87c2fe824f007a 0x12a41a187450f1a) (w 0x15d427088870412 0x7ea120c0d11226 0xe941ea424f89c2 0x140436e83eb0eae)) (q (w 0xf412785c90e0a 0x1c0c49686270a82 0x72c07f858b11c6 0x1a0432a82bd0482) (w 0x34c06c8121116a 0x160c44380d101ae 0x1e340fd83a8807b 0x162c35887050e8a)))) (q (q (q (w 0x13842c18463116a 0x10cc2a0838083f7 0x90647186270ef6 0x13c43c5805907d1) (w 0x23fc2b081e7074a 0x140426585ab0dba 0x22d4381854108fe 0x118422f81fb0b16)) (q (w 0x1a04120845d08c6 0x1f6c32386530cc2 0x3fc47186270c56 0x1dc4443803d0356) (w 0x2c042800f0eca 0x2232007c0210036 0x14ac24b84950726 0x73427084510a62))) (q (q (w 0x166047868c807b 0x1d143c6807d0909 0x1c2c38886b9065a 0x162042c4630da6) (w 0x1c2c3c9832d0322 0x21437a80ff0da6 0x2c01e86a50e5a 0xf600780210036)) (q (w 0x734301833b0d2d 0xad419d870080b3 0x2160e686130532 0x22d4358878d0751) (w 0x23e20d5c4630b16 0x90637485fd0676 0x22d4342878d002d 0x1e4c00bc18d0322)))))))) (q (q (q (q (q (q (q (w 0x2140d5824101fe 0x224047858900b2 0x73401e81f300fa 0x2c01084e1001e) (w 0x19bc34f400b8036 0x6c00584470886 0x236a007c6e50017 0x3a00dc4010c0e)) (q (w 0x1b32005c00b0bee 0x3e438886d09fe 0x10d2010c3070015 0xe643e1403d803e) (w 0x2c18586da80b3 0x43c18b400b8042 0x2160fc82f08043 0x1212044c3a50875))) (q (q (w 0xc3c352424180ae 0x17743a788e2849f 0x232a13bc48104bb 0x152c241829783f2) (w 0x1aa43f442b380ae 0x9de07f8276856b 0x128215ec7b30909 0xe8439e852705ae)) (q (w 0x14c424b42d78a02 0xb62182c1cf072a 0xbce0fc889b05e6 0xbca18bc78f0e3d) (w 0x1d4421e42f389ae 0xc96363860b11b6 0x1a341ce84250b45 0x4740c281a107da)))) (q (q (q (w 0x138407b83e10286 0x90208ec09108aa 0x47406183cf01d2 0x476048845509c2) (w 0x894110825b040d 0x45408b8484840f 0x24ac0bd816c8663 0xce624188c882f7)) (q (w 0x30c08d800701e5 0xdc427d816e81e7 0x7c446e411b84fa 0x46a0f8c371065e) (w 0x7c40bd8375005e 0xd6c3c882b4805f 0xce4103411b8616 0x219c09e417b839e))) (q (q (w 0x5343b181850336 0x1bf4103c4550122 0x5ee26e817a84fb 0x108c22e883d0d19) (w 0x11540f8871f0cf2 0x1b043d980e90aaa 0xafc08681111146 0x7c60d186d30616)) (q (w 0x19ac1dd804309c9 0x1dec40987330036 0xed4315883b0c4e 0x5ec24243398842) (w 0x5ee087810b05a6 0x215427f88710e6d 0x5ec36083510d32 0x1f6c340800b0672))))) (q (q (q (q (w 0xd443c342d38dea 0x1d540bd87370d82 0xb4c38f8455023a 0x1fb435c81f10dea) (w 0x1f6c3bd86330d02 0x3dc21e86270e9e 0x1c2c443830b0016 0x4763b387710d4a)) (q (w 0xe843a085270ba5 0xc5c0bdc5010e7a 0xc2c2a580850e6e 0x15840e141f18b0e) (w 0x15dc11b86eb09ea 0x13fc230889f0a2e 0x1a0424388710cf2 0x1f6c19c86610c66))) (q (q (w 0x1cdc210862b0e9e 0x18c0c941c382f6 0x20ec31a866b08ee 0x166c21a861f0ef6) (w 0x182c48285c10d8e 0x1514231846108be 0x18e1cf8421110e 0x18d43bd85d50861)) (q (w 0x41c1cf806308e2 0x10f421c89170206 0x1514210817b0386 0x1ae211bc28b110e) (w 0x68c169c6c11166 0x1154048832306ba 0x7c437a82370e3e 0x2c3b886a5023a)))) (q (q (q (w 0x476385830b0ece 0x7c60c8842508f1 0x4540cc802f0909 0xbe369838306b6) (w 0x2f424389310449 0x1a343008283034a 0x17400f84150836 0x62409584771002)) (q (w 0x138401786c10b26 0x18cc38f86b9086a 0x118422f85b70ef6 0x1d3c0e1845d08c6) (w 0x238c314862f0c4e 0xc2c2a282a101ee 0x1dc438980db023e 0x1d9c005870b023a))) (q (q (w 0x46e0cc811a805f 0x1f6c32986810fbd 0x6343f941998c56 0x23a211bc7ed08c6) (w 0x46c39b86c10332 0x1b4c185802f010a 0x4743b882370d72 0x2c3b3870b0b0e)) (q (w 0x13841418834805f 0x17bc38f868d0592 0x22e431781c30322 0xa2c07f82e911c6) (w 0x1c4c3b8802f0dea 0x1c2c185811d01b6 0x1d9a017c7670016 0x1e52017c02f0886)))))) (q (q (q (q (q (w 0x23ec238411b8a8a 0x70e0c7813c823b 0x45c14bc54b052d 0x88a18bc2fb010a) (w 0xce60fc8619078e 0x236219dc1b70555 0x19aa19fc3a7074a 0x66421c429f853e)) (q (w 0x95c0f543438742 0x16ac0448757074e 0x14041f586dd0f0e 0x2c2a2820908fe) (w 0x1a0431586530c4e 0x2ba0f5c43d0fb6 0x95e2b985fb0a6a 0xaa413980250869))) (q (q (w 0x962a285df0ef6 0x10cc00084610c01 0x15143bd8025086a 0xd1e22f82708003) (w 0x23f2163c2c70879 0xdce21a8433071e 0x18021bac90f0f51 0x11dc00f84210836)) (q (w 0x19cc2cf437f8256 0x7c1dc86590872 0x1fe21c0c0fd01f2 0x12da0f4c1e9074e) (w 0x10c1dd43838762 0x182a192c3250782 0x62c40043938d8e 0x89e11c8226872f)))) (q (q (q (w 0xc921ccc3a30775 0x1bf42108679085e 0x1a5c358891b0286 0x18ac3a7883b0c66) (w 0x1d9c017858b087a 0x2c06e80d1110e 0x21617d8084864b 0x1e3c38283430df9)) (q (w 0x1a5c374854b010a 0xc941a1c0f70d22 0xbc2c1858b0412 0x190c15980848737) (w 0x1bf4316817b0e0a 0x1a5c374854b0f1e 0x162c21e86270ef6 0xe6c3b3802f0b06))) (q (q (w 0x160c2c582090686 0xe4c21842b3805e 0x95e27c82568687 0x1c12159c2b30ee1) (w 0x18b40bd81cf1222 0xe4e07481430dfa 0x42e085810f0751 0x1142dd815302e9)) (q (w 0xb34014860b0006 0x1a641a8834d0a06 0x3c382400388be 0x1bf4316842102f6) (w 0xc35f810b0646 0x18a421a83850726 0x1a5c358891b064a 0x18cc34087ed0d22))))) (q (q (q (q (w 0x17bc2de877b0cc2 0x189c315874f0fb6 0x1514104843d0c5e 0x221c3b3802f0b16) (w 0xe00582b30516 0x50405f86670c65 0x1740bc860b0cf2 0xf8421281450dfa)) (q (w 0x220c35886890a9a 0x151406880dd0d8e 0x2c14588870ece 0x824348810901ee) (w 0xc08386bf0d2e 0x3e017858b0566 0x18d421c80630cf1 0xa630d877b0e9e))) (q (q (w 0x13c4200865f0a2d 0x21c443688e709fe 0x10cc316838508be 0x5ec3828029086a) (w 0x221c2a283b50842 0x116212813c8053 0x1afc007802904f9 0x42408186910d2e)) (q (w 0x82400180f7020e 0x1d9c017858b0016 0x2442001c7710566 0x10d431681b7070a) (w 0x189c2d2877b0e9a 0x22ac374843d0c5e 0x1c1426b8127119e 0x8241da817b08ae)))) (q (q (q (w 0x3e06d811f0a8a 0x3dc04287df0e09 0x1d3c326875d087a 0xd40b5402985f6) (w 0x45c08a88970752 0x18e04786c911be 0x7ac27185270111 0x18c38285010996)) (q (w 0x6440c486890d7e 0x1ac437c8477030a 0x3c37e84e1046e 0x197c31982fb0b12) (w 0x10cc22f846108ba 0x160c37480290c36 0x151400180db0b16 0x1f6c34087670016))) (q (q (w 0x2260178771087a 0x164c2b2835f0f39 0x76c19a82310b86 0x88c13f8279115a) (w 0xec1d588df112e 0x121c0f583cd0e0a 0x4ac1bf868900ba 0x22420a846f084a)) (q (w 0x1b2437c811f0542 0x1bf427082370d62 0x16cc17d8589001e 0x118421a83850c66) (w 0xa430d843308be 0x162c2c187710dd2 0x151400180db005e 0x1c0a044c7670016))))))) (q (q (q (q (q (w 0x179c1a2838f04ae 0x1afc38282b50332 0x3dc07e80fb010a 0x1174230845f0112) (w 0xa430d84350866 0x160c2a286e905f6 0x1ac436486f901b6 0x3c37e84e1046e)) (q (w 0x16243b380030ee2 0xa6017858b0016 0x10d400f804100e1 0xb2409784810e9a) (w 0x17bc2db85a50ef6 0x18bc313834b069e 0x22e421e875f0322 0xa414580ff05d2))) (q (q (w 0xc06d8771001e 0x8242c4858b0ece 0xe017800b0a8a 0x1dec41d839909c9) (w 0x3e1c486270c56 0xe2c1c4859b0359 0xa62a2811b10fe 0x1a62017c46708c9)) (q (w 0xcea020c1070f5a 0x193402440718652 0x6fc01182a90bba 0x226173828b0a8a) (w 0x83208bc1bd0351 0x8c1098049103e 0xb9c0f281bf091e 0x4f608481e88047)))) (q (q (q (w 0x15140df83890f31 0x1d3c13884388283 0x46c01485dd0abe 0x10d2014c545054e) (w 0x188421c8433068e 0x46e2ee85e30e9e 0x186c2f7826d022d 0x14b20a9c2e70c46)) (q (w 0x117c2b082710f72 0x1fb421984350656 0x16440d685f102a6 0xaa411c81bd0b36) (w 0x40c08480290236 0xa2c17381410a8a 0xa9c11382a88053 0xd2c1a7862f0b4a))) (q (q (w 0x18a4163843d08c6 0xb9c14585450052 0x45c47282a48053 0x17442d288ef0696) (w 0xf208dc28b0bde 0x84c2f1820d0c42 0xd2c08b82a90422 0x942f485cd11de)) (q (w 0x7941458545110e 0x104c1b440258112 0x163201ec5090822 0x99c08bc2690f6e) (w 0x1f7a0a0c50b04ca 0x19343ae843d01ee 0xdb423841538e9e 0x19e20bac45d02d7))))) (q (q (q (q (w 0x1b1c3bd860b0c6a 0x3c21c83a309ca 0x6661c484210036 0xcfa0d4c4050865) (w 0x140447b84390eae 0x3543b48234835b 0xa9421c803f01be 0x17442d287bb0552)) (q (w 0x15dc341867d0bde 0x14d42ae84ef09fe 0xfe0df828b0a8a 0xf420484ed0215) (w 0xfda0edc3ab0962 0x1e5c3f641e9805e 0x33a0f5c54501ba 0x12b40da853d0a76))) (q (q (w 0x51c01e807b010e 0x76c0ee87dd01ee 0x1d82067c3ab0dd2 0x33c0f441b586a2) (w 0xf3c1d683a883b7 0x4fe09f80e901c6 0x1743448275042d 0x10f407b8147011a)) (q (w 0x17742f0874f0b9e 0x4fc0ed8329054a 0xfc0f586b10a9a 0x1b5c3b78703037e) (w 0x15642a287650006 0x6d435f828b0aae 0xb9434b82fd0dd2 0xfe2c586fd0ee2)))) (q (q (q (w 0x1a741d6809d07b1 0x9940ac81550b1a 0xbc285816d02e6 0x224a04ec6c9019e) (w 0xe74314820301ee 0x1ac406e85b908c6 0x1ba41458545013a 0x1ac204ec8710906)) (q (w 0x66c0ca8689008a 0xf40a04045830a 0xe542b8886c807b 0xf409a810b013a) (w 0xc01f8871013b 0x155c2ac876f0b12 0x1ba40da86bf008a 0x1a5c3b882e505fa))) (q (q (w 0xfe2c586fd0eca 0x9d4212811b1189 0x2342c886890be2 0x9406880dd01be) (w 0x4f43ee80f70206 0xfc382850103ca 0xc36b88870dfa 0xa2c2ac85450eca)) (w 0xbf437481b50d7e 0x162c3b882e50d2e 0x7f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,312046129140213718320489104902717883843698488456151046),(1,761166618121928791),(2,1823994134176776196),(5,761166618121920564),(6,119860593524822),(7,3824722098553589055442726520544150377799893045),(8,257520847869472037016313266184),(10,89466672332408328242364424),(11,5131905246367536240609940304306201),(13,314468205628861285083839537220),(16,1134994527540666500),(17,95043279534756350502054663560525637412382541975961604),(18,95042366073930909866841757772811200695315663488696326),(20,1416241616779893605289001917026834071224131604),(23,1139532215585603741),(28,887308094182588581),(29,127006949040225),(30,42207836934063869131951958297236725910),(31,42041825297530317698636810623371354136),(32,4685968439065587408927),(34,58034379909250394763223093),(35,98967322140813),(36,7261835529744121306507266079662116),(37,3579064714897765089297),(38,1544804498156609574),(39,9076843046387410083975),(40,113263121064073),(41,6494006103054195196039),(44,76170886956420412412067972),(49,190088477513450458103381256290000894297673258144866449),(52,693273020434064477219409002513),(55,178283313818643190094904737796),(56,93094261722744022410608660),(60,8560320698774136848533),(64,70124486732194071404748933),(66,1144041311227420822),(68,38387195256937462955843604),(77,1134995627454963740),(78,3855452365028743008247672122177405405061085070530902558303644180338463116336478748725),(79,127007083397273),(87,9335097462319832473769),(88,38387232159450953853222934),(95,287233524580115474450269896712),(96,15975105562108967944211),(101,42208100642526010571310295726876237979),(112,103668635911126749116792840),(120,170979896795158),(121,819754098429714581),(130,12617969311018196918279),(133,864778549898436740),(139,345766600163851215928876623872769630920854),(142,58492969205788484080603342740180762630),(144,129661205300310153617416213),(147,127008090030249),(148,1108009767241474203),(150,26599578017209840302211092),(156,7674552683927042113669),(158,31133086873877631727976455),(161,905316444572688532),(169,1022594089789506725320602615895),(173,1108013066178961561),(175,869298644079460514),(176,138554371514540),(177,42041541457709927084151767179805753441),(181,3726679202636625477705),(186,8153915797474206416969),(188,314468205296815384309149540360),(189,38387232159455901723058249),(192,4503148070659668846165739286274198),(203,88521356574736),(204,172881056776401581562117791389965275799573),(212,35062427851554095788269588),(213,76471347307669629107445853),(214,520008283728142271410780556255775921987588),(215,76473118411300978417762452),(218,4685869359321949069343),(220,864720818758975512),(224,107598678058756990325563397),(225,3579060207451256365073),(226,56826302738953897734586516),(235,810742502202318980),(236,4624924240484863793642370216673428),(246,11953940561512800755716),(247,49187399129987718734583325122975825926),(248,12986944727638819938321),(249,76473118411300978417803400),(253,5132014191137098403362697852493917),(257,609136625549358428175966994566),(258,1035923583082487942),(259,33400748072352929867081958159807078453),(268,626466878297995236099029745817),(269,31133566511758589951508521),(270,58337681405931764137042065),(271,55617266207346879662104724),(279,8412562077158187901096),(280,102266259734690),(281,29319845722928918089113622),(283,436897545923567641),(286,69823878703367138647023751),(287,2064510),(288,1135016517638963332),(289,70126147164357731277897860),(291,4280081524847911632916),(295,138550881624088),(298,247610980104290664207699984388),(300,13208337187768711503919),(302,169880385167382),(304,9076626847213997645974),(311,1783483730447704105),(312,262470492369504218070599090194),(313,56494542827987555073916949950638374916),(315,391846156621488153),(322,864788446912512165),(331,8523413685533043662982),(335,287233524764582911338738778120),(337,11363464596172608667668),(342,4686022493257373376592),(346,6752283043033209102486),(350,5111702065834015653545581921583238),(354,7261870192367526602089158662348838),(355,26599578044244634219462678),(361,9297870667659155800117),(362,8560320698774136848516),(363,4685941425714227765321),(364,855785096552431766),(368,2892057),(376,76775312770053954499559574),(377,9408879910273145970838),(384,623990696688986379089479933980),(386,9113736533433640099973),(393,3813571723627911055161684795295630198189580309),(395,76775312959214485637505183),(397,544759509646406076895413289100),(399,609124836972901523919157403810),(401,7416419872882147139734),(406,567037293636411775320296013960),(407,869298643609600157),(408,1135007722082852996),(410,1139514621251829917),(411,19275996696640531701629421660118761508),(412,4706091024657652984521996463636649),(415,2150190460839210870385628521054212),(416,1139514621721690274),(417,462803294968590796544291029899720534433798),(427,869299742987010207),(430,65289115531152180200521864),(432,1148522920622260386),(434,8449437547608159715461),(435,35062427833539143630241812),(437,42207978814358774201044346730741743766),(441,3791284592382776957215190446336413071793381396),(442,106398090135931332913127456),(445,104465887043719),(446,108312969494662),(447,263423248547053562919015945319663004225010168815075348),(448,9683563516621672329600662590337697026736140771337),(449,609138438938087854518983508102),(451,87044466977838252792447000),(456,12027736546106405347334),(459,1585320401054195729),(468,105562915258500),(472,113263121064070),(476,247610980067397176060280905734),(479,40878466961410820117510724451552231577),(481,15975132598552018321433),(485,70126110225837986101665990),(492,923326993851793540),(494,932334193106534532),(497,986377388634980484),(500,3969690553971082799482829887041415022196932644),(501,126034796807881184953172045),(512,15237582610421116428361),(513,15680227902597896912910),(517,855784546461016217),(519,7221300422609028972431230869250068),(524,63778184208409),(527,1585320401054572576),(529,12986944725438790098961),(533,4543769844176756042334519537270920),(534,14631461010),(543,1031427681043259561),(550,2576138395792250506296817371840537),(553,225),(556,1144037465621381275),(569,15348127969073642995744),(578,138548264091780),(581,285874471558501165472952428261786589332459518303453188),(582,3726679202636625535049),(583,314467903544836201234215338025),(595,13208620918393862373446),(597,62870599741582824055120008),(606,864791744037970052),(607,55616823417928518548480145),(613,210015244730471),(628,76171071437359852419358856),(631,1071984270166999137),(645,139654017433774),(649,38387453524888384858210352),(678,725165861937332252),(691,1148555905367113890),(692,104465887043734),(694,572013784303386662),(710,127008962560166),(715,3186971),(716,1769972931565568044),(717,1842008532686258180),(718,7748447747163028619411),(720,255042247670882120859340054550),(722,3547445),(723,1040437078246473768),(725,14094924830806664601638),(727,38387453520386983515840553),(730,9076653869361651949718),(731,3547417),(732,436896997308801053),(736,3350817),(737,1071984270166614182),(738,3252519),(743,3481897),(744,3547433),(747,1783483730447679532),(748,3252551),(749,1819512527466643500),(759,3547447),(762,15089720410960399024158),(764,3350847),(773,15053020599040051101762),(774,103366375415941),(775,1474612),(776,1531279404549349396),(778,8523251547150365327510),(779,8560329705973257527462),(780,8560329705973257527465),(784,3514709),(786,139654017376430),(788,4280059004650684334100),(790,12544812900801583972372),(800,257522661627172376928000983062),(803,3416421),(804,3481957),(805,11437373169657520111635),(806,3383655),(809,3481959),(812,15089828501747556081668),(813,74356059178275094828146838),(816,3481969),(820,4624934140076169162931527503552660),(821,99135754568064471178706952),(822,869296994543485073),(824,13208440770560342286377),(825,15053020599039849799746),(826,42041460300838040539006814173208412305),(827,3137877),(828,1585320401323089993),(839,1585320401255989280),(846,119860593524928),(852,860288145685758111),(854,65289410679057909577621637),(855,9076694401758298259591),(857,869294245831483545),(866,520009945263137000742232925061962292117548),(867,1842008535035191302),(872,131405062922374),(878,1612358492500041798),(893,7010591510957722427527),(903,869298094457921684),(904,106115557138460),(907,106115154485411),(914,881448370657337264747552546852),(928,1540287703919812681),(929,1540287703315832911),(932,7969822190145161576581),(933,8523301086745796616327),(934,1387138925356941337),(935,3383639),(937,3383607),(938,127008962707640),(939,210015244632155),(940,138548934877277),(942,3383679),(943,38386641791568705378246678),(946,2072672),(949,8523224525002509770911),(951,255),(952,126),(954,119988322751631005075972102),(955,252563344724350999821138575364),(957,3416405),(961,869296994543542434),(962,67101249760377172994998414),(963,210015244574782),(964,2150158270771006118223683948429316),(967,135253420482713),(969,3579082729849721454614),(975,628947895684105556716598509716),(976,26598877040946585889177620),(977,1044936279962443912),(978,945892580172179104599290535968),(979,70126220762169645747732615),(980,188022998622278),(981,70124818809619494066241672),(983,762606126775057607192803090452),(984,1022420481855627428),(986,5152341163862081262357426180636820),(987,628941247145531512119742349454),(989,3449175),(991,119989097627488584571437060),(993,9298203974172413624516),(994,115461676867485037076070527),(996,9076874545743393079471),(997,1135007172259405847),(1001,8523251547150365401238),(1002,11437260579666835972134),(1004,9224412492627606724791),(1005,3514711),(1006,26599578017222486363783190),(1008,9076626847213796245567),(1009,9334881264245931221139),(1010,732891939054749636707565772838),(1011,128108474138696),(1013,9334881264245931221125),(1014,1531277205525930013),(1016,125357748912197),(1018,2576128490155799620174094440783916),(1019,138548129177641),(1021,864791195288018969),(1022,1787965337157812228),(1023,1540287703315832905),(1024,1585320401054203921),(1027,4280081524847844835348),(1028,693273020434064477219409018897),(1031,8449433044008532385925),(1033,138553767559237),(1034,125355601207437),(1035,58337681405931764137058449),(1036,7084364959959661723780),(1037,99135496273106796059893768),(1038,66497856896837421320347788),(1042,609138438975003848568770707606),(1043,103366442524835),(1044,1265564827511291936),(1045,1589831148581290032),(1046,4624854909797813294788254985568404),(1048,123615875086332472095555588),(1049,139654017458350),(1051,864791196093325337),(1052,11363446580124630417433),(1053,3481929),(1055,103366375415972),(1057,9335097462319832473764),(1058,864776896871931929),(1059,210015244238899),(1060,16912949429),(1061,14631461015),(1062,9371986446864738533545),(1063,102767992528881949518528532),(1064,65289410679069454651039877),(1067,138553766780969),(1068,1376296),(1069,227055057428502),(1070,1860043277463117897),(1071,7969822189595405721735),(1073,62870636653085369849487496),(1074,210015244689470),(1076,178283314408939000453610389508),(1077,55616491367525793297211525),(1078,129757876101316),(1079,1040457421293019271),(1080,130857387728993),(1081,477902286077402023408285507729),(1084,127008961847393),(1085,29319845722928918089146390),(1090,7969862720892540469396),(1091,67),(1092,1585355586030764120),(1093,8560329707622390735017),(1096,38387453493358240134053920),(1098,125907571761305),(1100,65289410679070554162667655),(1101,8523224525002509721750),(1102,188022394642499),(1103,13577299091390355546160),(1105,9297848146915528572982),(1106,584377824689863836486870564996),(1107,69822882502617717389164677),(1112,8523251547150365376678),(1113,436897545923584029),(1114,139100905971740),(1116,26599578017222485155717140),(1117,1860035030454558745),(1119,12027736547755672788998),(1120,74356059178275094828277929),(1126,70124818809616195329859720),(1127,127557845835945),(1128,130307430383757),(1129,7140121263267714481183969459240976),(1130,1540279456911466575),(1131,129757876101189),(1136,2821379143184480994498338360671455288979800212),(1137,188022327025686),(1141,2150187984958800258232302042628102),(1142,7969822190145161552008),(1144,84628054252211732979302408),(1146,812120101642945084477869203524),(1147,1540279456911253523),(1152,9298064320797154025604),(1153,76169743042074924440166532),(1155,74357498236005667501957255),(1156,74356059178275094828253334),(1157,1657384043480211527),(1158,519972560299817521573044167515025437114372),(1161,101167217795220),(1164,1040457421158785193),(1165,106392556400977533779845208),(1166,65288783381671362860073107),(1167,9335178527112722489501),(1168,869299743725289634),(1169,8523224525002711048342),(1171,7084378486151638859804),(1172,8523251547150365376681),(1177,628947897455209185316324098214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1545710,get4 s1545710 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1545710 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf408786d10405 0x1c0c2418871011b 0xb5c38280290332 0x1afc022803f076a) (w 0xbf42ab86e9036a 0x1dbc2c4888705ca 0xc2c586d70d2e 0x9ba014c7710eca)) (q (w 0x37c06a834b0ffa 0x2242d7813d091e 0xfe280828b05ce 0x1ab425e891d0751) (w 0x1fb4358891b1132 0x1ba40a9861b0c66 0x1c1426d8703007e 0x221c22a809f0ab6))) (q (q (w 0xc2c586d70d2e 0xfe01487710eca 0x10f431a810111a5 0x3c3bd85c10b36) (w 0x1ac03080670c16 0xa7c00d862d08c6 0x1c0c3f88199091a 0x1bf42108545110e)) (q (w 0x1afc022808c801f 0x1b5c37482e7036a 0x1864388483099e 0x13e4421837d0925) (w 0x10443c2818102aa 0x120c26785090826 0x9942c640678222 0x6a2044c50b0762)))) (q (q (q (w 0x2362a280dd08c6 0x1892033c0670111 0x80443782d906c6 0xdaa033c11100ce) (w 0x9c2067c5390aca 0x1a0440d866b0eae 0x40631587db1076 0x18cc189875d0ead)) (q (w 0x1b1c3058679017e 0x151406a8101020a 0x75a05fc42102f2 0x15cc24b824d004e) (w 0xa7c22e838502e6 0xcd406780bf0352 0x17402780890a12 0x120c2678545028a))) (q (q (w 0x13e438806709fe 0x18cc09c84230d11 0x2243a784130812 0x3dc25e8113087a) (w 0x21ba05fc8710dfa 0x75c1d482290c4a 0x133c03c80e901c6 0x2fc02740cf8906)) (q (w 0x1b2444380670d7e 0x23435880cf0052 0x3c438858900c2 0x1bf416b87050dae) (w 0x1b6c01f87710eca 0xc2c5876f0d2e 0x9d4330889e8053 0x246c027c6890c72))))) (q (q (q (q (w 0x23435880290342 0x1c14007887109fe 0x1b6c01f86fd05ae 0xc2c586d70d2e) (w 0x1a22007c7710eca 0x6140d0801100d6 0x22d435880eb0cd2 0x1fc4246845d08c6)) (q (w 0x1bf421086d70e06 0x42c0ea81ae8053 0x10435f803d026e 0x1dc42c585890dd2) (w 0xc243aa84cf0ede 0xfe3b2887109fe 0x18943da886f1031 0xa5440787c9097a))) (q (q (w 0x13a030c3090d92 0x61435f84770336 0x184374803f0082 0x1084014887109fe) (w 0x1b5c3b7809f0dfa 0xc243b887650b16 0x19fc0e081ac8053 0x194c32383eb0fb6)) (q (w 0x1504338864f0caa 0x984102403f88fe 0x214444c84bd05be 0x54c3198889052a) (w 0xfc0dc86e908c6 0x11542ad84db0e06 0xa4382817b0dfa 0x221c00782a10612)))) (q (q (q (w 0xc2c586d70d2e 0x92007c7710eca 0x3dc081814901a2 0xb9c022813d0fba) (w 0x7940bd86970516 0x9628080410d7e 0x5340a4807b1031 0x2002014c8510216)) (q (w 0x1a2413a84251056 0x1b6c01481850336 0x10437e86bf004a 0x1c14374817b0a02) (w 0x15242a585510aa6 0x1dc434b86d7001e 0x3e001858b0eca 0x4b2012c1911011))) (q (q (w 0x11c2014c0fb0312 0x18d410b840f0a2a 0x1dec2e885a50c92 0x10cc09186230c3e) (w 0x6fc06d8545089a 0xb840c88068807f 0x19ca027c1911002 0x11c40f085610bea)) (q (w 0x16ac26587870eae 0x1dec326875d0c6a 0x18628084330c36 0x1b72033c2ed10b1) (w 0x1a0432a8757067e 0x4ba034c12101a6 0x18bc3a685b70416 0x1ee21e825d0fba)))))) (q (q (q (q (q (w 0x2fe06d80ff0516 0x9ba067c0e10879 0x169410b8839051a 0xd4416340d38ba2) (w 0x1694324840e81c3 0x1b5a080c6230c3e 0x3c033858b017e 0x6f406941058006)) (q (w 0x103a08dc7770bb2 0x191c34084350916 0x19402f85a50ef6 0x33c31786270fb6) (w 0x48606d8545087a 0xe3c19587fd0be5 0x10d4207823b051a 0x1dec32382a31072))) (q (q (w 0x1514341867b0b4a 0x13ba09ac1bf01b6 0x15dc2ab870509fe 0x14e42ae87c50996) (w 0x143c10b41378a6a 0x188c08081230ba2 0x15142198247007e 0x199201fc1bf01b6)) (q (w 0x15dc28b85290786 0x4041b985030836 0x4840df80db0a8a 0xdcc1fc846a8203) (w 0x60c0be862102b2 0xa8c1b180a50bc6 0x13c42b98329066a 0x4dc01f845d0202)))) (q (q (q (w 0x3dc07e80f9026a 0x1b2437c81bf0242 0x414374846d0a8a 0x65c34486b10aea) (w 0x1afc11b86d7009e 0x36c00180670052 0x54201fc58b001e 0xa9c18a81018b2e)) (q (w 0x7b414780c10bfe 0x17c3bd843504e6 0x18bc313806d00ca 0x33c12e846108be) (w 0xa42a28629087a 0x1f9c249412181b6 0x10e422f838504e2 0x1dec3dd8433086a))) (q (q (w 0x15ac09b867b0cfa 0x5209ac6f90a6a 0x1ddc2e8858d037a 0xe7431181230e0a) (w 0x6a4123806107f2 0x117401788070866 0x4142a286f90dae 0x36c00180670052)) (q (w 0x3f42c582370d62 0xe0200ac00f01f2 0xab40f741378246 0x20e42e2846f0a52) (w 0x17442d280d30266 0xd4a069c0db0b6e 0x1e1c28c856104a2 0x17e428084cb0b56))))) (q (q (q (q (w 0x242c138860b11d6 0x195c33286830872 0x117c23086f90c5e 0x9540bc860a827f) (w 0x4cc0de846f0cb2 0x4dc09f85b701a6 0x10cc21a846108be 0x3f406d80290a8a)) (q (w 0x1be411b812101f2 0x474091811a826f 0x15140d4824700c2 0x3e407e80db0052) (w 0x6f406940618872 0x184305865900ca 0x198431a84391216 0x186c30f877b0e9e))) (q (q (w 0x48407e81370c46 0x2292030c6f9046e 0x238437e85570106 0x1c1412d817b05b2) (w 0x101c43880b50172 0x5640b2846b0822 0x2940c1817d02ce 0x15cc19a834506c6)) (q (w 0x4d400a806109e2 0x1c0c09080f701f2 0x13c3448197007e 0xa435f82370d62) (w 0x1b2437c86d70aea 0x19c06d85450542 0x1ba42368003001e 0x1d943b8858b020a)))) (q (q (q (w 0xa640aa882c802b 0xf3404180770752 0xe1420a84d50756 0x11c437e86bf030a) (w 0x123411987930862 0x1ac4068845d005e 0x189c3bd80d7116a 0x121c21e874f0c66)) (q (w 0xe342808068807f 0x117401f84310e0a 0x15dc43c8704807f 0x10f43ed86810996) (w 0x17c20d878880c3 0x4c423b841f0d1e 0x18cc31785b701b2 0x19d2034c43d0e9e))) (q (q (w 0x34437c8703007e 0x35c45a86b101b2 0xfe21e86270ef6 0x11742b788d70861) (w 0x8c4284869c81a7 0x26404b815702b2 0x21c4069817302da 0x249a04cc7650d92)) (q (w 0x1f72069c6e905ea 0x264294870503ca 0x22d4358803f00c2 0x1dec0c281b50d7e) (w 0x644344843d0c4e 0x35c06980ff00d2 0x1b5c37c877101a2 0x184381403f8eca))))))) (q (q (q (q (q (q (w 0xfc034c5210a82 0x34406b80d301fe 0x5ba01fc7710eca 0x158c0ac857311a2) (w 0x36621384290d3a 0x141437487f50d89 0x147441f84f30a06 0x2d413588150a3e)) (q (w 0xea405180d90176 0x1c0c33a80ef01ce 0x4042ff40a38df2 0x7b429485610182) (w 0x28c243806104e6 0x1174230845f08de 0x1afc37c8629086a 0x18bc02786890052))) (q (q (w 0x61402f806500ba 0x1984313877b108a 0x1a043a786330c56 0x1b437e843d0fb6) (w 0x63445a86d7019e 0x1dc4001803f025a 0x5436d8765001e 0x1d942c580690b16)) (q (w 0x1f8c1d440658ee2 0x106438286b10402 0x74438185410ada 0xd040ee883f0c1a) (w 0xb7c051c3490d52 0xbd414a856904c2 0x19407b80ff0dd2 0xc01f80290d7e)))) (q (q (q (w 0x5436d86c9001e 0x1963b287710b16 0x30606880d701a5 0x158443783e90e05) (w 0x1c1428185050a4e 0xd243c3857b0af2 0xea40db86af06f6 0x22d43f187eb107e)) (q (w 0x18a4231845f0d62 0x1fec14a82e50df2 0x1b5c03282eb0182 0x162c00a86db0006) (w 0x1a043138647001e 0x1d943b8843d0fb6 0x1dc43b2858b00d2 0xb7c05186be80d3))) (q (q (w 0x3dc07d82610b6a 0xb943fd829500d2 0x1b6c3b2877100ca 0x1b240078003002a) (w 0x1a0426540158b16 0x1f7421e85290fb6 0x7943fd85470e1a 0xc36b85490e0a)) (q (w 0x542a586e901fe 0x1c1a007c00f0b16 0x3e00780158b16 0x6d435f80450139) (w 0x225443882e50dd2 0x1bf4381809f08aa 0x12e436b84cd0992 0x1162ba846d001e))))) (q (q (q (q (w 0x10242098139050d 0x73c0448225077e 0xf409d810b021e 0xafc02086bf0a9a) (w 0x1ac4187857508da 0x19643884ff0906 0x1ba40428113052d 0x1c0c24180af00ca)) (q (w 0x49c37e808d098e 0x12e4022878f061e 0x1bf2022c575001e 0x130c26086d70f1e) (w 0x1a5c00780450e0a 0x1e40b140458b16 0x1c0c38281cd0906 0x133426384c10dae))) (q (q (w 0x56c18484550dfa 0x1dc2032c6c90972 0x1a5c03286db008a 0x602022c58b001e) (w 0x7fc08b40658822 0xa1412280b880d3 0x142420984270072 0x15bc017886d092a)) (q (w 0x194285402f8906 0xbc48f86a900d2 0x1ba407b80f9026a 0x1afc344819710e2) (w 0x1bf438180bf0242 0x13342648029009e 0x3c25c86d700ce 0x15d436486f908da)))) (q (q (q (w 0x1ac406d85450542 0x122421a402f846e 0x189c2d2877b0e9a 0x151407f843d0c5e) (w 0x18c344403981b6 0x18a40c2819108ba 0x21417d80f7025a 0x131c37e80390dd2)) (q (w 0x15142ba800f0972 0xe606d80290d7e 0x1a243bd80f30131 0x6441948627007a) (w 0x22e413b843d030a 0x47c23686e901fe 0x1afc2a282a10aea 0x1c0c43880db0052))) (q (q (w 0x8dc358802f0072 0x213412f8338807b 0xbec18b88cf00c7 0x1c0c2418871007a) (w 0x12e401486bf0072 0x1ac406d8575001e 0x5c201cc02f046e 0xd4018817302ee)) (q (w 0xf608a83a9114e 0x1a2402e80ad0445 0x2004095816d02e2 0x4640c480c3018e) (w 0x3dc08f803d0d7e 0xa243f08846807b 0xaac194803c80cb 0x12e42438489047a)))))) (q (q (q (q (q (w 0x18c438403d8542 0x19401e87030906 0x1dec3198681086a 0x1f6c22e85b70b4a) (w 0x18a431786270e9e 0x21422b80f7087a 0xba441b855b0b4e 0xbc104803905ca)) (q (w 0x12e438282370d62 0x47c2c5846d001e 0x36c2a282a10aea 0x16b4050402f808a) (w 0x411c84030b32 0x189c315845f0e9a 0x11bc18881e7093e 0x10f4314825d0322))) (q (q (w 0x9dc09e87dd058e 0x151414580ff1172 0x882000c0db0052 0x6dc00e890d094e) (w 0x194c34082a9086a 0x118429485270ef6 0x189c31587db00ba 0x33c314825d00c2)) (q (w 0x36c2a286f9087a 0x15ea00ec7030a02 0xe141a484350cee 0x13e429e849905ba) (w 0x3dc15a80af0392 0x437482fb003a 0x1be425c80290d7e 0x11406d85450d92)))) (q (q (q (w 0x130c36b85010982 0x3c01784bb0e06 0x73c1d4401d8b16 0xad41358115044a) (w 0x1b2427884f90a36 0x15cc03884988073 0x1afc04786fb0072 0x6440c4846f0d12)) (q (w 0x1e1c1c2837f0692 0x19843198681086a 0x15742db85a50ef6 0x1174230845f0a52) (w 0x189c315874f0fb6 0x10f431480610c5e 0x36c2a286f90972 0x1bf426186d70a02))) (q (q (w 0x3c25d87030982 0x117448f82b48073 0x3ec12381350d7e 0xe407b812501f2) (w 0x1c0c00e82e5106e 0x1ac426184bb0dae 0x151406d802f046e 0x162c364800f0542)) (q (w 0x14a43ee401d808a 0x33c381820f00c2 0x3c36b803f0992 0x23c255402f81fe) (w 0x211420a8689043e 0x11c40f880d1030a 0x15040fd86290f26 0x1d3c31986c9090e))))) (q (q (q (q (w 0x7ca01cc307087a 0xf6381888b0792 0xc1c2ad84570072 0x3fc0da86bf005e) (w 0x47c236800f0972 0x11400e86db0e0a 0x212c3ec402f8b16 0x8c41ef85b50aca)) (q (w 0x21c40e8850b0d52 0x1dac1a0883f0906 0xe201fc2f5052a 0x132436b892301ee) (w 0x1afc22b803f0e06 0x30417a80290ab6 0x3c25c802f0dd2 0x11408f86c908da))) (q (q (w 0x1c1400e86db0aea 0x8cc35f40298b16 0xbe243803903f6 0x1ba43fd80ff007a) (w 0xb94382800f0972 0xe608f846d08ae 0x1b5c49180f7005d 0xbe382800f0992)) (q (w 0x3ec119860d0355 0x189435f834110de 0x1c0c438803f0f92 0x115c01c8295005e) (w 0x1c1401482e50ab6 0x1b24236800f0972 0x1b6c2ba8045023e 0x1ec2014c58b003a)))) (q (q (q (w 0xf2424b84990ae2 0xc1c0e681f30ab6 0x12ec36b86fd0e06 0x1b6c01484c30982) (w 0x162c00784b9003a 0x1bf200ec7650ee2 0x42c10340298982 0x1b6c28080410d7e)) (q (w 0xa410c83050eca 0x1c0c2a984c30dae 0x3c25c86970976 0x1c142a3870d0d92) (w 0x152c2c586e90a92 0x154c00e402f803a 0x1c14261800e8073 0xf600e858b0a92))) (q (q (w 0x152438284bb001d 0x1f7201fc58b003a 0xa2c1748001093a 0x5c095400181fe) (w 0x174047807d01a2 0x1b6c0e681f30572 0x10f431785b70002 0xed42c483050e02)) (q (w 0x1b5c01f87030052 0xbc07f8039007a 0x221c2c587050dd2 0x7429985490a96) (w 0x600a800f0972 0x1f72007c10701c1 0x3a00ac10903c6 0x1094239400f8516)))))))) (q (q (q (q (q (q (q (w 0x75424b40178ef6 0x1e0c111401d872a 0x194c02440298f46 0xbe0df85eb0b9e) (w 0xe61b788631241 0xf6326875d0b55 0x185201fc54f1049 0xa6c20540458d52)) (q (w 0x10b2030c6a90462 0xc9c031c0cd08b6 0xe0a032c29b0fb2 0x19e05580a904d2) (w 0x952034c30f0645 0x221c037407186ee 0x2161bc83b880df 0xc7a044c5410381))) (q (q (w 0xbfc196409985fe 0x28617d82f2813b 0x22e2051c8270389 0x136419c40a9888e) (w 0xbe173802e8157 0x4b2033c26300cd 0x130416b40ad888e 0x2e62258232815f)) (q (w 0x212024c1bf0091 0xe2410d40438086 0x2e607d80b8810b 0x144a024c2e70091) (w 0x173c02440bf90f2 0xaa42ee85e10c9a 0x422187648093 0x17bc32982c48003)))) (q (q (q (w 0x4b2060c62f0c56 0x6c416f40c781f2 0x1162a780450366 0x29c0c184070175) (w 0xbec05082f0814f 0x150c3d740a183f2 0xcc01680b4819b 0xd3c0ef87d48067)) (q (w 0x12dc209805a816b 0x248430a405b875e 0x5f422c8182819f 0x2162053c0a5014e) (w 0x80445840d385ce 0x227447b883081b3 0x64c3fe85be81c3 0x3e608187be81e7))) (q (q (w 0x15e2080c283102d 0x196a082c5610696 0x1354256410785f2 0x43e281857a8217) (w 0x125a089c4c111e9 0x99c01f4115899e 0xfe11481ff0c2a 0x13a2057c449015d)) (q (w 0x57c0514117805a 0x436940a385fe 0x99428541198d96 0x1dd208dc4b3095a) (w 0xa3c146826f00be 0x6fc06687e50426 0x1b603688f080bf 0x121204cc099087d))))) (q (q (q (q (w 0xf641ee800d0002 0x1f0a006c11907c6 0xbb4036411989b6 0x140c2b0857680db) (w 0x166c002860b0bb6 0x13541d583ca8243 0x1d603a87a68247 0xd5c052832f0201)) (q (w 0xac01881c70166 0x120c08a40318506 0xf5c2048122814b 0x1eaa059c10b0236) (w 0x163c285803b00a2 0x15242ac857d0236 0x130c058403b8822 0xa0c04040b183ca))) (q (q (w 0x125c1f981168103 0x20a2080c1cf092a 0x960c88025084a 0x2002031c0630195) (w 0xcbc40e40cb8322 0x142a085c27b0cda 0x93c36c411584ce 0x11dc3a788d4822f)) (q (w 0x10cc1f380708247 0xeb44834071886a 0x92c41f41258a9e 0x120c093c1d1092a) (w 0x454257412b89a2 0x19415b82cf06c2 0x1672096c2950a9e 0x4c614a82b705a2)))) (q (q (q (w 0x120c0e8812b05a9 0x103418c812c8257 0x120c2a7861705c6 0x14dc1158013052a) (w 0xada096c0c9018a 0x4d614a8319059e 0x4de24b81610929 0x1943e98333055e)) (q (w 0x32429b822b0906 0x4d409684ae80cb 0x120c2a780c500ca 0x159c499861680cb) (w 0x120c14a80650a7e 0x8ac11680130a9e 0x1f4c15881368193 0xc8406481310186))) (q (q (w 0x14fc0948565063a 0x120c2a7822b00ca 0x49c1184065852a 0x194009848303fe) (w 0x14fc2c081148193 0xa5406180c505c6 0x3242578617081a 0xaea061c54f0906)) (q (w 0x3160e884950496 0x31411882f50f91 0x19406484af0186 0xa54241854f0026) (w 0x7403c83648027 0x248406c406583aa 0x4c38b812b090a 0x120c14a82ef00ca)))))) (q (q (q (q (q (w 0x39c077800c8027 0x1e617b88c080cb 0x41a05ec10b0179 0xb9c05a40c38a96) (w 0x1b6227806c816b 0x2ca062c9130f3d 0x36c37240b38a92 0x3c416440c98d4a)) (q (w 0x73412140d98516 0x125a077c4831232 0x1cca083c4d1072a 0x30c360410b90da) (w 0x49e2228610822b 0x1ffa094c30b0e15 0x79426283a10182 0x3ec08a40c1888a))) (q (q (w 0xa0c10e411581ee 0x1e1c197868d0692 0x18cc34086b90196 0x18a43a787db08c6) (w 0x1b4c03c8115087a 0x1cb4221854b05f6 0x1f4014412b88a6 0xa6c080848503ee)) (q (w 0x1514095853d053a 0x1a9406487270dca 0x1c7c39988950132 0xbec36984c10976) (w 0x12e42c3873f0a96 0x1034055805080fb 0x233c30c87830052 0xbec29e829b0b86)))) (q (q (q (w 0x644025405183f2 0x24434686a50886 0x131c38f8727011e 0xd5407b87330052) (w 0x1e4494889b109a 0x1f439b81f900a2 0x1cb425c86d30b0e 0xa62a582fb08a6)) (q (w 0x48a025c3670d71 0x1462d985b70c7e 0x1e6317863f06e9 0x21a42b480cd0dc9) (w 0xd2421a801f00e2 0x1e942bd85290a42 0x186c3d487db0d02 0xfec1fe841d082e))) (q (q (w 0x169438984770246 0x1ebc36c407d80f2 0x10c2b480a10dca 0xd242948521086a) (w 0xffc39b88910aee 0x1d743d4874307f6 0x18d4319877b0e9e 0x10e03c85a500fa)) (q (w 0x36203cc5870e15 0x1b6203ec0ff03ca 0x10c09940998986 0x3dc22180c700a2) (w 0x114c39680ad01fa 0x14644a88568087 0x4e25c801310ad 0xcc050c3310185))))) (q (q (q (q (w 0xf5c20986c10f86 0x142c41981850312 0x1cb408a87c9015a 0xce17c854b08a6) (w 0x8c41f78269016d 0x74c43687c3008e 0x19b41ca81070106 0xcc14e829b090a)) (q (w 0x1a344388483024a 0x1b4c264804f0e66 0x1cb43b784b90886 0x1b9417680c908a6) (w 0x1a9404c87370026 0x1c2c266871f00a2 0x2ea009c6d90dea 0xf141e3825f04d2))) (q (q (w 0x1f740ee858d0c4a 0x1a040cf85770a52 0x10f401287db0d1a 0x115435280ff05d6) (w 0x10436083030eaa 0x1cfc221887109fe 0x163a019c4530e5a 0x83c097404788a6)) (q (w 0x3fc45d87dd0b66 0x1cb422186a50192 0x146372828b08a6 0x14418684550ea9) (w 0x11c01986e501a6 0x130c38f87330e6e 0x1dbc00984cd0992 0xc343aa40138db2)))) (q (q (q (w 0x1eda028c455008e 0x19c13383b100ae 0x16202bc625081a 0x46c10183d7000e) (w 0x16e404d40078906 0x144003839d00ae 0xafc26788710906 0x3c36085750a92)) (q (w 0x114c396844301a6 0x5ac00d860a80a3 0x204c21087a10d8e 0x110c389873b0e3e) (w 0x6e39984530e5a 0x197c23b83870a39 0x13cc19b40598c66 0x48413782c30a4e))) (q (q (w 0x10f4082810f0aee 0x1d4c3a7875d016a 0x3543fe85bf00b2 0x54007854501be) (w 0x118c0df828b0886 0x182c281845f0ce6 0x147407c826e80b3 0x198421e810500cf)) (q (w 0x17841c7874f0eba 0x16406687a10bba 0x110c339860b0a06 0x16622f81bf0516) (w 0xe3c3a780e10879 0x1b1c06687a10bba 0x20e0df828b002a 0x198423e808900cd))))))) (q (q (q (q (q (q (w 0x18e405985030c8e 0xe741c888bf0c6a 0x1ea421e811d020a 0x15d4221874f0eba) (w 0x3ca033c4d5076a 0x11d406f80d5084a 0x18cc06687ed08e2 0x16403385dd0c36)) (q (w 0x6c22a80830c0a 0x47c0288733037e 0x1cdc00987130e76 0x1cb42218015001e) (w 0x34c14586d908a6 0x32407f807a801f 0x1cb4221800f0d4a 0xa2c06986d908a6))) (q (q (w 0x8fa007c23f0dca 0x151439d80df0046 0x192c16480ff0092 0x7942a28013005e) (w 0xa2c069813d0db2 0x56229872d0886 0x192c109801f00e1 0x178c3a985cf0c42)) (q (w 0x1e8415485dd0bc2 0xa2c09e81e50a8a 0x3dc442870a8037 0x9d4037401f88aa) (w 0xb22011c2130422 0x8c2e58753003e 0x37406f80d50d72 0x6c06880c901b6)))) (q (q (q (w 0x794009871f002a 0x34c007813d0db2 0x1cb422186e50516 0x2bc3b8401588a6) (w 0x114c396800f002a 0x1cb4057823e802b 0x186c038401b88a6 0x5243b880d1007a)) (q (w 0x1f2c385830d033a 0xafc00980f70206 0x34c09e81e50a8a 0x114c39684430516) (w 0x6c38f8455037e 0x7943ee86d9037a 0x1cb4221828b01a6 0x1a9200dc6d908a6))) (q (q (w 0x3c00a801b00fa 0x3e37280d30db2 0x5622e84630601 0x21ca00dc42102d5) (w 0xd2406b8711045e 0x1d7c314868d0d82 0x3fc17580250172 0x13542ad84550d4a)) (q (w 0x110c369801b0e3e 0x150439b85490db2 0x3c38583030e66 0x7e229872d0ee2) (w 0x1a341a488730d81 0xbac012875f036a 0x1c44352822f01fe 0xc0c00f8463002a))))) (q (q (q (q (w 0x110c369870b0ee2 0x3c36c84530e5a 0x1b040ce8056803f 0x1dc43b78041000e) (w 0x110c184809f0e16 0x133c2a4800f057e 0x7c43884ff0906 0x1e229872d0e6e)) (q (w 0x1b6403c8033008d 0x9639b801f001e 0x9422b88490ea9 0x114c39b801f000e) (w 0x2c439f4007801e 0x1cb4221870b0b0e 0x1b6407f800708a6 0x176c0dd8022803f))) (q (q (w 0x194c00282cb04b2 0x18ac14982910bde 0x168421e87dd0c5e 0x7c0f287130e76) (w 0x114c39684430b96 0x4c36c86450112 0x1c92002c00708fe 0xd2c3b840238376)) (q (w 0x1cec12980230bae 0x21422a871e8047 0x174385801506ba 0x114c3968023042a) (w 0xc2436c81e50026 0x1504007801f0d4a 0x172c003873308fe 0x3ac42740158c8a)))) (q (q (q (w 0x21c480402381a2 0x960ec814b0532 0x54060871f08aa 0x1c4c07b87cb01f2) (w 0x19140448309057e 0x1c23f80130db2 0x1ccc2a0861b0046 0x110c007801f0d4a)) (q (w 0x1ccc00284530e5a 0xe9c0848640800b 0x1a340c78246802b 0x39435c848510be) (w 0xc2406880eb01da 0x1d6422a87330a82 0x1c7c22a802501d6 0x216c42e80f70f96))) (q (q (w 0x1a9418482bf000a 0x11fc00a800f003e 0x1c36c81e50e66 0x114c39684430026) (w 0x15b4160843c800b 0x1c2c2c3873f009a 0x1cb42218733000a 0x1c0f2801308a6)) (q (w 0x240c0a440058db2 0x74385819d06ba 0x115426d815b0a62 0x3c00f86a50612) (w 0xafc3e580f7000a 0x51402e881a800b 0x148c011870b033a 0x186c3158653094a)))))) (q (q (q (q (q (w 0xe8442e87410c0e 0x3dc3e580050e3e 0x4c229872d0886 0x1b6400381e5057e) (w 0x3c00f86a50612 0x4c2d58770800b 0x18ac32986d903ca 0x1421e87db0d02)) (q (w 0x114c3968443000e 0x118c00b87ec800b 0x68c0d386b90d1a 0x114c3968443030a) (w 0x3ec0cb86c0800f 0x91c056804f08c6 0x110c2a282ed01b6 0x3e0c284530e5a))) (q (q (w 0x18cc0d280cb0d19 0x10f4231874f0d72 0x183c14a81150f26 0x1b642218185001e) (w 0x1cb438580050dea 0x1dc01c400f88a6 0x1c7c387806506f6 0x105421086b90e22)) (q (w 0x1b4c3c9847708c6 0x110c21e874f0c66 0x28200ac4530e5a 0x62438886c10c1a) (w 0x32c3468015031a 0x45421e874f0c66 0x1cb4221860f052a 0x120c08c401588a6)))) (q (q (q (w 0x2f439b87330852 0x77404a804d00be 0x1cec06182db0662 0xbe42a586d30e26) (w 0x16942e8835b05da 0xca443940178c5e 0x5c144829b054e 0x10d438f805d070a)) (q (w 0x16943bd806d025e 0x18bc313845d0b6e 0x4c369843d0c52 0x13c346854505f2) (w 0x54176844301b6 0xd6c0c686b90db2 0x114c39681890d82 0x1cda00bc0050dea))) (q (q (w 0xa9c02285dd007a 0x7744398329067a 0x45416c82890536 0x1b041ad801701ee) (w 0x1b4c0c681890d72 0x1a342a282f90026 0x1cb422180db009e 0x1bd400a82ed08a6)) (q (w 0x121200bc6d9000a 0xb64197801903fa 0x182c1ad88730cb2 0x10c360829d0536) (w 0x3dc07d81150d72 0x91c056846308c2 0x36c027868d002e 0x3c00a854505da))))) (q (q (q (q (w 0x110c36987130e76 0x1bd438582f90db2 0x1cb43b7873f000a 0x1fc242400f88a6) (w 0x1c7a00ac1fd014e 0x1dec04f86350cf2 0x14c23187ed040a 0x18419782490d72)) (q (w 0xd6c16c8873002a 0xbe4229872d0886 0x1bd414d866d053a 0x13ba00ac6d3000a) (w 0xfc100805b0a16 0x155438f80af0e6e 0x1214039814d08aa 0x1b0445986b910d6))) (q (q (w 0x110c29e829d002a 0x1437a82f90a96 0x56229872d0e7e 0x1c7c00d83f10215) (w 0x57422e846907ea 0x22140b4817308aa 0x14c242820501c6 0x1ae44358097067a)) (q (w 0x1b041ac82811166 0x30c16e890905be 0xbe42a58443002a 0x114c39680050dea) (w 0x51422a8092802b 0x2600480e3110a 0xcf4399817502e5 0x2bc39b80cf014a)))) (q (q (q (w 0xb401580270e3e 0x3a43a4814508aa 0x1cb417c84430da6 0x24242401788a6) (w 0x204c0c580108013 0xd241ad80bf0d82 0x1ac39b820105b2 0x1b64221871f015e)) (q (w 0x1437a82f90026 0x46229872d084a 0xbe400884551131 0x22008c0050dea) (w 0x1437a82f9002e 0x114c396868d084a 0x240e186b88013 0x1a343fb84250022))) (q (q (w 0x1cb439f86d9002a 0xf6c215400988a6 0x5cc18d837107be 0x115438f867908ba) (w 0x1a3403f8095029e 0x18cc35c839701d2 0x10f4360874f1166 0x3dc088810d1146)) (q (w 0x1bd417c84430012 0x26229872d000a 0x8a008c35b0815 0x1dec3ae834910ca) (w 0x18d43198569018a 0x61c43d847501ee 0x1ae423180110d82 0x110c30782950d66))))))))) (q (q (q (q (q (w 0x1cb439f82f90a96 0x1c004401188a6 0x1dbc00786a50022 0x1638580050dea) (w 0x1439d84430005 0x10d2004c4530e5a 0x1c7c20083b70686 0x10f407b810900d2)) (q (w 0x18cc3bd874f0872 0x1bd43b884770c6a 0x1c4c39d8029000e 0x14229872d0886) (w 0x1a94004870b0a8a 0x3e47682bc800f 0x110c0d0819b05a5 0x902008c4530e5a))) (q (q (w 0x50c03488ed006e 0x11541e883d30022 0x1084346871f0116 0x12e40038415084a) (w 0x1a94229872d0012 0x1e0028209022e 0x62c38582830d19 0x8402a86c10446)) (q (w 0x2440c286ad001e 0x1c2c040868c801f 0x1ae407a818f006a 0x50c03488ed001e) (w 0x61404884e108aa 0x204c2108112801f 0x110c26b84dd0e6e 0x1c7c00284530e5a)))) (q (q (q (w 0x1c7c221808c8023 0x82408b8007001e 0x1cb400282a10d4a 0x1d439b401388a6) (w 0xc400184850982 0x110c369873b097e 0x1414184530e5a 0x1ccc43c8040802b)) (q (w 0x130426386f50e6e 0x1cec00187710052 0x14229872d0886 0xa0c11280150d82) (w 0x104c0bf4015800a 0x15c08d80630042 0x120c3aa81010076 0x1cdc399854910e2))) (q (q (w 0x1dbc01484c1098e 0x1cb4221873b0006 0x5e38f800508a6 0x62c346808b0029) (w 0x1c7c0c280170d82 0x114c3968005001e 0x1a9410481170e16 0x1ae400382a1000a)) (q (w 0x12e400440078026 0x1dec0934007800e 0x44399871f0c12 0x3e00284dd09c2) (w 0x1cdc39981290ea9 0x115c00484c1098e 0x47c0028453076a 0x23c4664009800e))))) (q (q (q (w 0x77405481910d1a 0x3fc17480f10592 0xc2c01486f50516 0x14229872d0e16) (w 0x1c7c00380db001e 0x110c39d80030012 0xe00284530e5a 0x1ccc241810101dd)) (q (w 0x1c7c26084c70e6e 0x12ec39940078972 0x24404f809d0e6e 0x12a004c3070da6) (w 0x3405180e701a2 0x12ec39b874b03ea 0x89439981cb0a82 0x23c141809d0446))) (q (q (w 0x1d3c31980cb0d1a 0x2435280ff11c6 0x1b4c01486f5000e 0xc1c229872d0886) (w 0xc00584b90c1e 0x1c9c385873b000a 0x42c586fe8007 0x6)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h41 h42 h47 h56 h59 h62 h107 h122 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1545710 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z982,(R u37 Z1971 37),Z3635⟩,⟨Z179,Z1222,Z2511,Z3885⟩,⟨Z525,Z1432,(R u56 Z2811 56),(R Z4070 u32 32)⟩,⟨Z773,(R u101 (R u65 Z1703 65) 101),Z3252,Z773⟩⟩,⟨⟨(R u1 Z43 1),Z1039,(R u56 Z2028 56),Z3713⟩,⟨(R Z321 u5 5),Z1288,(R Z2615 u59 59),Z3932⟩,⟨Z566,(R u85 Z1488 85),(R u57 Z2915 57),Z4113⟩,⟨Z814,Z1773,Z3335,Z814⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1106 85),Z2223,Z3769⟩,⟨(R Z429 u41 41),Z1347,(R u56 Z2653 56),(R Z3979 u62 62)⟩,⟨Z606,Z1544,(R u57 (R u42 Z2954 42) 57),Z606⟩,⟨Z899,Z1844,Z3475,Z899⟩⟩,⟨⟨Z151,(R u85 Z1166 85),(R u42 Z2340 42),Z3829⟩,⟨Z480,Z1392,(R u124 Z2693 124),Z4042⟩,⟨Z671,Z1592,(R u57 Z3118 57),Z671⟩,⟨Z943,(R u101 Z1896 101),Z3568,Z943⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z989,(R u101 Z1987 101),Z3653⟩,⟨Z183,Z1235,Z2557,(R Z3903 u32 32)⟩,⟨Z532,(R u124 Z1436 124),Z2851,(R Z4074 u32 32)⟩,⟨Z784,(R u42 Z1726 42),(R u128 (R u124 Z3302 124) 128),Z784⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1060 85),Z2050,Z3719⟩,⟨Z343,Z1312,Z2630,Z3940⟩,⟨Z577,Z1500,(R u57 Z2925 57),Z4133⟩,⟨(R u21 (R u1 Z836 1) 21),Z1788,Z3351,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1110 85),Z2228,Z3780⟩,⟨(R u65 Z447 65),(R Z1365 u59 59),(R u56 Z2660 56),(R Z3988 u32 32)⟩,⟨Z614,Z1553,(R u124 (R u121 Z3027 121) 124),Z614⟩,⟨Z922,Z1859,Z3506,Z922⟩⟩,⟨⟨Z158,(R u85 Z1171 85),(R Z2376 u106 106),Z3835⟩,⟨Z496,Z1397,(R u101 (R u85 Z2736 85) 101),(R Z4050 u32 32)⟩,⟨Z718,Z1601,Z3155,Z718⟩,⟨Z956,(R u37 Z1911 37),Z3574,Z956⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1011,(R u101 Z1998 101),Z3665⟩,⟨Z187,(R u57 Z1248 57),Z2565,Z3922⟩,⟨Z544,(R u21 Z1449 21),(R u56 Z2865 56),Z4086⟩,⟨Z795,Z1735,Z3317,Z795⟩⟩,⟨⟨(R u65 Z67 65),(R u85 (R Z1075 u69 69) 85),(R u42 (R Z2138 u41 41) 42),Z3756⟩,⟨Z399,Z1328,Z2643,(R Z3946 u32 32)⟩,⟨Z590,Z1532,(R u121 Z2936 121),Z4141⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u107 107),Z3412,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1130 21),(R u124 Z2266 124),Z3787⟩,⟨Z459,Z1375,Z2676,(R Z4013 u62 62)⟩,⟨(R Z642 u5 5),Z1572,(R u128 (R u124 Z3084 124) 128),(R Z642 u5 5)⟩,⟨Z927,Z1869,Z3515,Z927⟩⟩,⟨⟨Z164,Z1194,(R (R Z2456 u47 47) u64 64),Z3866⟩,⟨(R Z507 u106 106),Z1422,Z2753,Z4057⟩,⟨Z722,(R u128 Z1647 128),(R u128 Z3199 128),Z722⟩,⟨Z967,(R u101 Z1936 101),Z3598,Z967⟩⟩⟩,⟨⟨⟨Z35,Z1016,(R u56 Z2017 56),Z3684⟩,⟨Z288,(R u121 Z1271 121),(R Z2593 u122 122),Z3927⟩,⟨(R Z560 u107 107),(R u85 Z1475 85),(R (R u56 Z2881 56) u64 64),Z4105⟩,⟨Z806,(R Z1760 u106 106),Z3325,Z806⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1081 21),(R (R (R Z2191 u41 41) u47 47) u59 59),Z3761⟩,⟨Z403,(R Z1338 u122 122),Z2647,(R Z3959 u62 62)⟩,⟨Z598,Z1538,(R u121 Z2941 121),Z4153⟩,⟨Z894,Z1822,Z3441,Z894⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1144 21),(R u101 Z2317 101),Z3810⟩,⟨(R u42 Z474 42),Z1388,Z2683,(R Z4032 u62 62)⟩,⟨Z648,Z1584,(R u128 (R u124 Z3097 124) 128),Z648⟩,⟨Z932,(R u101 Z1890 101),Z3522,Z932⟩⟩,⟨⟨Z175,Z1214,(R Z2461 u64 64),Z3881⟩,⟨Z516,(R u124 Z1427 124),Z2797,(R Z4065 u32 32)⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),(R (R (R Z3234 u47 47) u59 59) u64 64),Z761⟩,⟨Z971,Z1958,Z3612,Z971⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z983,(R Z1983 u47 47),Z3645⟩,⟨Z180,Z1225,(R u121 Z2516 121),Z3886⟩,⟨Z528,(R u124 Z1433 124),(R u56 Z2814 56),(R Z4071 u32 32)⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),(R u128 (R u124 Z3291 124) 128),Z775⟩⟩,⟨⟨(R u1 Z44 1),Z1040,Z2029,Z3715⟩,⟨Z331,Z1309,(R Z2616 u59 59),Z3933⟩,⟨Z570,(R u85 Z1490 85),(R u57 Z2916 57),(R Z4125 u107 107)⟩,⟨Z815,Z1774,Z3337,Z815⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1107 85),(R u42 Z2224 42),Z3774⟩,⟨(R u65 Z434 65),Z1358,(R u56 Z2654 56),Z3984⟩,⟨Z609,Z1545,(R u57 Z2955 57),Z609⟩,⟨Z906,Z1846,Z3488,Z906⟩⟩,⟨⟨Z154,(R u85 Z1167 85),(R u42 Z2342 42),Z3830⟩,⟨Z486,Z1393,(R u37 (R u21 Z2710 21) 37),Z4043⟩,⟨Z684,Z1596,(R u121 Z3137 121),Z684⟩,⟨Z944,(R u101 Z1898 101),Z3569,Z944⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z992,(R u101 Z1995 101),Z3654⟩,⟨Z184,(R u57 Z1239 57),Z2560,Z3905⟩,⟨Z539,(R u124 Z1438 124),(R Z2856 u120 120),(R (R Z4077 u32 32) u62 62)⟩,⟨Z786,(R u42 Z1727 42),(R u128 (R u124 Z3303 124) 128),Z786⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1062 85),(R Z2058 u120 120),Z3721⟩,⟨Z346,Z1313,Z2636,Z3942⟩,⟨Z587,(R (R Z1524 u32 32) u62 62),(R u57 Z2927 57),Z4134⟩,⟨(R u21 (R u1 Z842 1) 21),Z1797,Z3353,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1111 85),Z2230,Z3783⟩,⟨(R u65 Z449 65),(R Z1366 u59 59),Z2663,(R Z3998 u107 107)⟩,⟨Z615,Z1566,(R u124 (R u121 Z3029 121) 124),Z615⟩,⟨Z923,Z1865,Z3508,Z923⟩⟩,⟨⟨Z160,Z1182,(R Z2429 u107 107),Z3840⟩,⟨Z497,Z1402,(R u101 (R u85 Z2742 85) 101),Z4052⟩,⟨Z719,Z1603,(R u128 Z3186 128),Z719⟩,⟨Z957,(R u37 Z1913 37),Z3577,Z957⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1013,(R u101 Z2000 101),Z3668⟩,⟨Z190,(R u57 Z1251 57),(R Z2588 u122 122),Z3923⟩,⟨Z546,(R u21 Z1452 21),(R u56 Z2869 56),(R Z4099 u62 62)⟩,⟨(R Z798 u32 32),Z1750,Z3318,(R Z798 u32 32)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1077 21),(R u42 (R Z2140 u41 41) 42),Z3758⟩,⟨Z400,Z1331,Z2644,Z3949⟩,⟨Z591,Z1533,(R u121 Z2938 121),(R Z4146 u62 62)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1817 u107 107),Z3432,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1131 21),(R u124 Z2268 124),Z3789⟩,⟨(R u42 Z463 42),Z1378,Z2677,(R Z4014 u62 62)⟩,⟨(R Z643 u5 5),(R Z1574 u32 32),(R u128 (R u124 Z3085 124) 128),(R Z643 u5 5)⟩,⟨Z928,Z1870,Z3517,Z928⟩⟩,⟨⟨Z172,(R u56 Z1195 56),(R Z2457 u47 47),Z3868⟩,⟨(R Z509 u106 106),Z1423,(R u56 Z2766 56),Z4058⟩,⟨Z723,(R u128 Z1652 128),(R Z3209 u122 122),Z723⟩,⟨Z968,(R u101 Z1937 101),Z3601,Z968⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1022,(R u56 Z2019 56),Z3707⟩,⟨Z290,(R u121 Z1274 121),Z2594,Z3928⟩,⟨(R Z562 u107 107),(R u85 Z1481 85),(R (R u56 Z2883 56) u64 64),Z4106⟩,⟨Z808,(R Z1763 u106 106),Z3327,Z808⟩⟩,⟨⟨Z87,(R u21 Z1085 21),(R (R Z2192 u41 41) u47 47),Z3762⟩,⟨Z404,(R Z1339 u122 122),(R u56 Z2648 56),Z3960⟩,⟨Z600,Z1539,(R u121 Z2942 121),(R Z4158 u62 62)⟩,⟨Z896,Z1839,Z3449,Z896⟩⟩,⟨⟨Z139,(R u85 Z1156 85),(R u101 Z2320 101),Z3816⟩,⟨(R u42 Z475 42),Z1389,(R u124 Z2687 124),(R Z4035 u32 32)⟩,⟨Z650,Z1585,(R u124 (R Z3102 u122 122) 124),Z650⟩,⟨Z934,(R u101 Z1891 101),Z3524,Z934⟩⟩,⟨⟨Z176,Z1216,(R u128 Z2481 128),Z3882⟩,⟨Z519,(R u124 Z1429 124),(R Z2802 u120 120),(R Z4066 u32 32)⟩,⟨Z762,(R u37 (R u1 Z1678 1) 37),(R (R (R Z3236 u47 47) u59 59) u64 64),Z762⟩,⟨Z972,(R u37 Z1959 37),Z3613,Z972⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z985,(R u101 Z1985 101),Z3651⟩,⟨Z181,(R Z1230 u120 120),Z2537,Z3896⟩,⟨Z530,Z1434,(R u56 Z2815 56),(R Z4072 u32 32)⟩,⟨Z777,Z1712,(R u128 (R u124 Z3296 124) 128),Z777⟩⟩,⟨⟨(R u1 Z45 1),Z1041,(R u56 Z2031 56),Z3716⟩,⟨Z334,Z1310,(R Z2618 u59 59),(R Z3938 u62 62)⟩,⟨Z571,(R u85 Z1493 85),(R u57 Z2918 57),(R Z4128 u107 107)⟩,⟨Z817,Z1782,Z3339,Z817⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1108 85),(R u42 Z2225 42),Z3775⟩,⟨(R u65 Z441 65),(R Z1363 u59 59),Z2657,Z3986⟩,⟨Z612,Z1546,(R u57 (R u42 Z2956 42) 57),Z612⟩,⟨Z920,Z1849,Z3501,Z920⟩⟩,⟨⟨Z155,(R u85 Z1168 85),Z2365,Z3832⟩,⟨Z488,Z1394,(R u37 (R u21 Z2716 21) 37),(R Z4048 u62 62)⟩,⟨Z703,Z1597,(R u121 Z3138 121),Z703⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),Z3570,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z995,(R u101 Z1996 101),Z3656⟩,⟨Z185,(R u57 Z1242 57),Z2562,(R Z3916 u62 62)⟩,⟨Z541,(R u124 Z1439 124),(R u56 Z2862 56),(R Z4078 u32 32)⟩,⟨Z790,(R u42 Z1729 42),(R u128 (R u124 Z3309 124) 128),Z790⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1066 85),(R (R Z2112 u106 106) u107 107),Z3722⟩,⟨Z393,Z1314,Z2641,Z3943⟩,⟨Z588,Z1527,(R (R u57 (R Z2929 u41 41) 57) u59 59),(R Z4139 u62 62)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1801,Z3384,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1112 85),(R u42 Z2236 42),Z3784⟩,⟨(R u65 Z450 65),(R Z1367 u59 59),(R u56 Z2666 56),Z4000⟩,⟨Z616,Z1569,(R u121 Z3038 121),Z616⟩,⟨Z924,Z1867,Z3509,Z924⟩⟩,⟨⟨Z161,Z1188,Z2435,Z3854⟩,⟨Z499,Z1408,(R u101 (R u85 Z2745 85) 101),Z4053⟩,⟨Z720,(R u128 Z1636 128),(R u128 Z3187 128),Z720⟩,⟨Z959,(R u101 Z1932 101),Z3578,Z959⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1014,Z2011,Z3670⟩,⟨Z284,(R u121 Z1265 121),(R Z2589 u122 122),Z3924⟩,⟨Z550,(R u21 Z1455 21),(R u56 Z2875 56),(R Z4100 u62 62)⟩,⟨Z804,Z1754,Z3321,Z804⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1078 21),(R u42 (R Z2141 u41 41) 42),Z3759⟩,⟨Z401,(R Z1336 u122 122),Z2645,Z3953⟩,⟨Z594,Z1536,(R u121 Z2939 121),Z4147⟩,⟨(R u85 (R u65 Z875 65) 85),Z1818,Z3434,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1133 21),(R u124 Z2269 124),Z3791⟩,⟨(R u42 Z469 42),Z1381,(R u124 Z2681 124),Z4016⟩,⟨Z645,Z1580,(R u128 (R u124 Z3095 124) 128),Z645⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),Z3519,Z929⟩⟩,⟨⟨Z173,(R u56 Z1201 56),(R (R Z2458 u47 47) u64 64),Z3875⟩,⟨(R Z510 u106 106),(R u124 Z1424 124),(R Z2778 u62 62),(R Z4063 u62 62)⟩,⟨(R Z750 u47 47),Z1653,Z3211,(R Z750 u47 47)⟩,⟨Z969,(R u101 Z1939 101),Z3602,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1036,Z2020,Z3708⟩,⟨Z291,(R u121 Z1277 121),Z2601,(R Z3930 u107 107)⟩,⟨(R Z564 u107 107),(R u85 Z1482 85),(R (R u56 Z2884 56) u64 64),Z4107⟩,⟨Z809,Z1765,Z3328,Z809⟩⟩,⟨⟨Z88,(R u85 Z1103 85),(R (R (R Z2193 u41 41) u47 47) u59 59),Z3763⟩,⟨Z405,(R Z1340 u122 122),Z2650,Z3964⟩,⟨Z604,Z1540,(R u121 Z2943 121),(R Z4159 u62 62)⟩,⟨Z897,Z1842,Z3467,Z897⟩⟩,⟨⟨Z141,(R u85 Z1157 85),Z2329,Z3823⟩,⟨(R u42 Z478 42),Z1390,(R u124 Z2688 124),Z4038⟩,⟨Z651,Z1587,Z3105,Z651⟩,⟨Z936,(R u101 Z1894 101),Z3563,Z936⟩⟩,⟨⟨Z177,Z1219,Z2488,Z3883⟩,⟨Z521,(R u124 Z1430 124),(R Z2803 u120 120),(R Z4067 u32 32)⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),(R u128 Z3245 128),Z771⟩,⟨Z979,(R u37 Z1961 37),Z3620,Z979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z988,(R u101 Z1986 101),Z3652⟩,⟨Z182,(R Z1232 u120 120),Z2541,Z3899⟩,⟨Z531,(R u124 Z1435 124),Z2850,(R Z4073 u32 32)⟩,⟨Z781,(R u42 Z1723 42),(R u128 (R u124 Z3297 124) 128),Z781⟩⟩,⟨⟨(R u65 Z62 65),(R u21 (R Z1059 u5 5) 21),Z2044,Z3718⟩,⟨Z335,Z1311,(R Z2620 u59 59),Z3939⟩,⟨Z576,Z1496,(R u57 Z2923 57),(R (R Z4131 u62 62) u107 107)⟩,⟨Z820,Z1785,Z3341,Z820⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1109 85),(R u42 Z2227 42),Z3776⟩,⟨(R u65 Z443 65),(R Z1364 u59 59),(R u56 Z2659 56),(R Z3987 u32 32)⟩,⟨Z613,Z1550,(R u124 (R u121 Z3026 121) 124),Z613⟩,⟨Z921,Z1853,Z3505,Z921⟩⟩,⟨⟨Z157,(R u85 Z1170 85),Z2375,Z3833⟩,⟨Z491,Z1396,(R u37 (R u21 Z2719 21) 37),Z4049⟩,⟨Z705,Z1598,(R u121 Z3144 121),Z705⟩,⟨Z954,(R u37 Z1910 37),Z3572,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z999,(R u101 Z1997 101),Z3663⟩,⟨Z186,(R u57 Z1245 57),Z2563,Z3921⟩,⟨Z543,(R u124 Z1440 124),(R u56 Z2863 56),(R Z4084 u107 107)⟩,⟨Z792,(R u42 Z1732 42),(R u128 (R Z3314 u120 120) 128),Z792⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1069 85),(R u42 Z2135 42),Z3724⟩,⟨Z395,Z1325,Z2642,Z3945⟩,⟨Z589,Z1529,(R u121 Z2935 121),Z4140⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,Z3410,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1129,(R u42 Z2238 42),Z3786⟩,⟨Z455,Z1372,(R u124 Z2675 124),Z4004⟩,⟨Z617,Z1571,(R u121 Z3040 121),Z617⟩,⟨Z925,Z1868,Z3512,Z925⟩⟩,⟨⟨Z163,(R u56 Z1189 56),Z2450,Z3861⟩,⟨Z502,Z1421,(R u101 (R u85 Z2746 85) 101),Z4056⟩,⟨Z721,(R u128 Z1641 128),(R u128 Z3198 128),Z721⟩,⟨Z962,(R u101 Z1934 101),Z3579,Z962⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1015,Z2016,Z3680⟩,⟨Z287,(R u121 Z1268 121),(R Z2591 u122 122),(R Z3925 u32 32)⟩,⟨Z555,(R u21 Z1456 21),(R (R u56 Z2880 56) u64 64),Z4102⟩,⟨Z805,(R Z1759 u106 106),Z3322,Z805⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1080 21),(R u42 Z2143 42),Z3760⟩,⟨Z402,(R Z1337 u122 122),Z2646,Z3954⟩,⟨Z595,Z1537,(R u121 Z2940 121),(R Z4152 u62 62)⟩,⟨Z883,Z1821,Z3439,Z883⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1140 21),(R (R Z2271 u106 106) u107 107),Z3792⟩,⟨(R u42 Z472 42),Z1384,(R u124 Z2682 124),(R Z4019 u32 32)⟩,⟨Z647,Z1582,(R u128 (R u124 Z3096 124) 128),Z647⟩,⟨Z930,(R u101 Z1889 101),Z3521,Z930⟩⟩,⟨⟨Z174,Z1213,(R (R Z2460 u47 47) u64 64),Z3880⟩,⟨Z512,Z1425,Z2796,Z4064⟩,⟨Z751,(R u37 (R u1 Z1666 1) 37),(R (R (R Z3232 u47 47) u59 59) u64 64),Z751⟩,⟨Z970,(R u101 Z1941 101),Z3608,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1037,(R u56 Z2025 56),Z3712⟩,⟨(R Z296 u69 69),Z1282,Z2604,Z3931⟩,⟨Z565,(R u85 Z1487 85),(R (R u56 Z2885 56) u64 64),(R Z4112 u62 62)⟩,⟨Z811,Z1770,Z3333,Z811⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1104 85),(R (R Z2194 u41 41) u59 59),Z3764⟩,⟨(R u1 Z408 1),Z1341,Z2651,(R Z3966 u32 32)⟩,⟨Z605,Z1543,(R (R u121 Z2945 121) u122 122),(R Z4167 u62 62)⟩,⟨Z898,Z1843,Z3471,Z898⟩⟩,⟨⟨Z149,(R u85 Z1159 85),(R u42 Z2330 42),Z3826⟩,⟨(R u42 Z479 42),Z1391,Z2689,Z4041⟩,⟨(R Z670 u69 69),Z1591,(R u57 Z3117 57),(R Z670 u69 69)⟩,⟨Z941,(R u101 Z1895 101),Z3564,Z941⟩⟩,⟨⟨Z178,Z1220,(R u57 Z2490 57),Z3884⟩,⟨Z522,Z1431,Z2806,(R (R Z4069 u32 32) u107 107)⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),(R u128 Z3246 128),Z772⟩,⟨Z980,(R u37 Z1970 37),Z3632,Z980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
