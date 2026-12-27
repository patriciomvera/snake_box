import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2695793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 1417261) (lf 125907571875973) (lf 60480052543526)) (node (node (lf 112161729912964) (lf 138552827412566) (lf 112161729912964) (lf 112161729912964)) (lf 97318390276241) (lf 15906480269) (lf 62129856897071)) (node (lf 118209782145159) (lf 105015642742935) (lf 51132995624981) (lf 1024123)) (node (lf 95119098552453) (lf 1564735) (lf 6241820749) (lf 3277079))) (node (node (node (lf 2508919334607006007301) (lf 1736788) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15906218149) (lf 12027736546106405347334) (lf 128108608659657)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 62127843434569) (lf 62129722499121)) (node (lf 2214764557) (lf 136902151184553) (lf 5839151127) (lf 563017030879117372)) (node (lf 30239321546759) (lf 106115691405495) (lf 6510272591) (lf 3195179))) (node (node (node (lf 2617434119) (lf 138549740404776) (lf 2617434119) (lf 2617434119)) (lf 11879702671) (lf 43985364631620) (lf 8855486620552901755048)) (node (lf 10403111059) (lf 32988906012692) (lf 123709085573321) (lf 9445818464107209818288)) (node (lf 720663361889681550) (lf 16845889723) (lf 16711950549) (lf 1007727)) (node (lf 127005875298439) (lf 35738154827808) (lf 17248821469) (lf 3342661))) (node (node (node (lf 40134925950983) (lf 117660629778496) (lf 40134925950983) (lf 40134925950983)) (lf 62125695672361) (lf 1679437) (lf 13429788191944442740780)) (node (lf 116560313360530) (lf 846776247694688404) (lf 8855378520966094717072) (lf 2056371)) (node (lf 123705863954577) (lf 8389140541) (lf 14832853147) (lf 3162371)) (node (lf 128105521160357) (lf 9445602263833815416992) (lf 59380406698020) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 1179664) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 954875284611965060) (lf 131407277777063)) (node (node (lf 113810124972175) (lf 136354475212896) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833297) (lf 663631) (lf 7449927727)) (node (lf 10404369013426501148690) (lf 9076626847213796245654) (lf 46734747664404) (lf 1007675)) (node (lf 125905424130181) (lf 35738356211743) (lf 123709890978005) (lf 3178789))) (node (node (node (lf 13221568645) (lf 1884262) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 127007083520135) (lf 132506789404841)) (node (lf 7674638256168252833928) (lf 11289668611578937106450) (lf 53331750395977) (lf 62129789599792)) (node (lf 6241624097) (lf 1116998273120764072) (lf 14430134471) (lf 139105067180253)) (node (lf 56628540137479) (lf 106115691307167) (lf 745559) (lf 3178801))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 114912455614661) (lf 1941613)) (node (lf 7748434236364146507923) (lf 103916265447603) (lf 123709085573265) (lf 1007699)) (node (lf 855771350710796430) (lf 1548349) (lf 123159665344712) (lf 141304224751857)) (node (lf 1384489) (lf 106115691323553) (lf 17248821409) (lf 3293511))) (node (node (node (lf 92918464454791) (lf 138551351017536) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446953) (lf 6241755205) (lf 139104396091597)) (node (lf 47832446984211) (lf 30239992635415) (lf 5704933395) (lf 1126035161941164210)) (node (lf 1351717) (lf 8389107757) (lf 1810525) (lf 3252619)) (node (lf 8560118009301034123428) (lf 42336097181701) (lf 128108474179749) (lf 3162467)))) (node (node (node (node (lf 1089541) (lf 116557896908816) (lf 1089541) (lf 1089541)) (lf 7315234829) (lf 47834058006599) (lf 9076870068535266394310)) (node (node (lf 927828394321764486) (lf 136354743648356) (lf 927828394321764486) (lf 927828394321764486)) (lf 132504104607889) (lf 14027448519) (lf 132507191861423)) (node (lf 120409073868947) (lf 101717107974313) (lf 117112149942421) (lf 138555311210682)) (node (lf 125906229436549) (lf 34638576148511) (lf 139103322218709) (lf 3309861))) (node (node (node (lf 11074183301) (lf 92369580261406) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 127008023044231) (lf 136905372803301)) (node (lf 1812127763) (lf 12550856883) (lf 53331750395921) (lf 141303419363505)) (node (lf 414364152811913228) (lf 4228341811) (lf 1108003719927611542) (lf 141304224653501)) (node (lf 100617059377319) (lf 864796144299262110) (lf 712735) (lf 3309875))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 14027399305) (lf 68727060930637)) (node (lf 46732801122323) (lf 103915996995733) (lf 123709085556881) (lf 679987)) (node (lf 35736342749201) (lf 4094124085) (lf 761947) (lf 141304224686273)) (node (lf 26391030841380) (lf 106115557105825) (lf 194620404039779) (lf 3244363))) (node (node (node (lf 110510650499205) (lf 138551887888456) (lf 110510650499205) (lf 110510650499205)) (lf 91882494582086001678942224) (lf 3984911095072614285324) (lf 139104127590573)) (node (lf 10256632915856606773254) (lf 30239925518358) (lf 14430150867) (lf 16577781975)) (node (lf 55528894308389) (lf 106115557138605) (lf 6241869909) (lf 3350935)) (node (lf 8560118009301034107016) (lf 55531042086981) (lf 1044961022799544484) (lf 3342691)))) (node (node (node (node (lf 4630618117) (lf 1474612) (lf 4630618117) (lf 4630618117)) (lf 11879686285) (lf 56629748359175) (lf 9076870068535266164902)) (node (lf 44532435656713) (lf 8855301943827497287824) (lf 13893165199) (lf 131407076245678)) (node (lf 119859250946194) (lf 136901614297257) (lf 121510330671253) (lf 68727664902236)) (node (lf 1368103) (lf 4228309039) (lf 1135030266232520916) (lf 3260711))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 44535120453701) (lf 128108474212521)) (node (lf 10134659219) (lf 1482805) (lf 62128917192721) (lf 132507057660081)) (node (lf 88521357582479) (lf 12819341499) (lf 15101255881) (lf 1153060609606910140)) (node (lf 127005875314855) (lf 35738221944865) (lf 6510321745) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 131953610063926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 1695949) (lf 68726792429613)) (node (lf 46732801122309) (lf 103915996881045) (lf 132505178546321) (lf 2023635)) (node (lf 6510092321) (lf 4362575925) (lf 745499) (lf 141303956119745)) (node (lf 101716168335525) (lf 9445602264933595545776) (lf 59930162520133) (lf 3178833))) (node (node (node (lf 900812293645844612) (lf 131955623329876) (lf 900812293645844612) (lf 900812293645844612)) (lf 106114751783057) (lf 14832738501) (lf 1135037413527748780)) (node (lf 118209782145171) (lf 105015777091751) (lf 14430134419) (lf 2039929)) (node (lf 10773132750418941878276) (lf 864795044787683500) (lf 68725987057741) (lf 3211535)) (node (lf 1433773) (lf 11953940561512800755716) (lf 61029808365607) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 3288703013) (lf 125908377247941) (lf 56631426072614)) (node (node (lf 9961593105864873598982) (lf 125359358771296) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132503030833321) (lf 8707854109071898083468) (lf 7584211023)) (node (lf 819742003734659206) (lf 7010591510958326464662) (lf 51132995510293) (lf 8389615707)) (node (lf 125905692598437) (lf 35738356244535) (lf 8389369941) (lf 3326231))) (node (node (node (lf 9463472261) (lf 1753174) (lf 9463472261) (lf 9463472261)) (lf 12684992653) (lf 12027736550504854511622) (lf 128108608659625)) (node (lf 7674638247921714299016) (lf 3557187603) (lf 44535523123217) (lf 62129789829200)) (node (lf 4093911061) (lf 864792845495992488) (lf 47834326425623) (lf 68726725247036)) (node (lf 56628540153895) (lf 106115691405471) (lf 794711) (lf 3244331))) (node (node (node (lf 4764917767) (lf 125356405981236) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 40136872591368) (lf 9150634525732254580904)) (node (lf 14161207443) (lf 29140413874196) (lf 132505178595529) (lf 9445818464106941382832)) (node (lf 855771900802187414) (lf 12550824091) (lf 16711852233) (lf 1007679)) (node (lf 819750800968704134) (lf 106115691421881) (lf 15101304993) (lf 3162439))) (node (node (node (lf 40134925950981) (lf 123158187999296) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605713) (lf 5436448837) (lf 139104396091621)) (node (lf 116560313360516) (lf 846777897163456660) (lf 1728595) (lf 1859795)) (node (lf 123708011454623) (lf 4094074925) (lf 14698569883) (lf 3187075)) (node (lf 128105521225897) (lf 1613893) (lf 55531914428452) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (lf 3020201997) (lf 1026932878649892996) (lf 128108608413863)) (node (node (lf 113811198713999) (lf 138553498501216) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 7449747535) (lf 13503521126143398363182)) (node (lf 102815008776339) (lf 9076653869361651826838) (lf 50583239688212) (lf 16980599003)) (node (lf 99517413499013) (lf 4362592311) (lf 139103322218715) (lf 3195173))) (node (node (node (lf 10000375941) (lf 1966192) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 127008023109831) (lf 136904835915977)) (node (lf 1204243) (lf 12282405043) (lf 62127843418185) (lf 62129655382064)) (node (lf 6241624085) (lf 1531963) (lf 14430134423) (lf 139105067180221)) (node (lf 10846928735012546469894) (lf 105015911309471) (lf 745503) (lf 3309873))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 13490512069) (lf 68727060930661)) (node (lf 1220629) (lf 101716973740197) (lf 132505178595473) (lf 1007667)) (node (lf 1318945) (lf 35738222026805) (lf 136353804878024) (lf 141304224751841)) (node (lf 26940786663461) (lf 141300197744817) (lf 1153045214430625952) (lf 3342663))) (node (node (node (lf 110510650499207) (lf 116561655005256) (lf 110510650499207) (lf 110510650499207)) (lf 62125695639569) (lf 7315497029) (lf 139104396091565)) (node (lf 30238650327047) (lf 34638307581975) (lf 6107619411) (lf 16712130791)) (node (lf 29140078370853) (lf 106115557187765) (lf 53332555817045) (lf 3260675)) (node (lf 8560081976655523119240) (lf 55531042054213) (lf 130307497435301) (lf 3195235)))) (node (node (node (node (lf 1409359877) (lf 131951059927056) (lf 1409359877) (lf 1409359877)) (lf 3984766962290204639244) (lf 56630151028807) (lf 9076870068535266394278)) (node (node (lf 927837190414786694) (lf 138554572243056) (lf 927837190414786694) (lf 927837190414786694)) (lf 8855301943827497320616) (lf 16040730831) (lf 131407143362735)) (node (lf 102265185853586) (lf 136901614297269) (lf 14832804037) (lf 2072701)) (node (lf 810742502202318980) (lf 4228341815) (lf 139103322218701) (lf 3326245))) (node (node (node (lf 13221666949) (lf 100066161770526) (lf 13221666949) (lf 13221666949)) (lf 3154436111) (lf 963883583378350214) (lf 132506789388489)) (node (lf 3422740499) (lf 12282388627) (lf 62128917192777) (lf 132507057856721)) (node (lf 1302559) (lf 8254906427) (lf 15101255893) (lf 141304224522429)) (node (lf 96218610196615) (lf 860289795624386718) (lf 647199) (lf 3326259))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 8560226109437932765320) (lf 68727060930605)) (node (lf 3556941829) (lf 103916265447589) (lf 132505178579089) (lf 67076786634802)) (node (lf 53330676293663) (lf 68723570860085) (lf 8255152219) (lf 141304224555201)) (node (lf 22542538801160) (lf 141300197728417) (lf 15504023779) (lf 3260747))) (node (node (node (lf 110512261111941) (lf 117661971955796) (lf 110512261111941) (lf 110512261111941)) (lf 91882494649641645491191824) (lf 14027432133) (lf 130307497500845)) (node (lf 10256777031044682629126) (lf 34088551759894) (lf 14698586323) (lf 16577781943)) (node (lf 55528088969221) (lf 139101174472885) (lf 8389369947) (lf 3178761)) (node (lf 385069) (lf 46734412128261) (lf 1062975421309026468) (lf 3178861)))) (node (node (node (node (lf 2483200005) (lf 1490998) (lf 2483200005) (lf 2483200005)) (lf 15906250925) (lf 56630687948871) (lf 9076870067985174806694)) (node (lf 2951695233922430500872) (lf 8855301943827363070096) (lf 16040714383) (lf 1974385)) (node (lf 2214813717) (lf 106115288703145) (lf 990909030104334484) (lf 68727664902204)) (node (lf 30239724216359) (lf 4228309023) (lf 1135028616763703500) (lf 3309863))) (node (node (node (lf 1543577607) (lf 116559507521576) (lf 1543577607) (lf 1543577607)) (lf 4058562945784431820814) (lf 40136939708425) (lf 136905372803241)) (node (lf 10403094675) (lf 29140480991253) (lf 101553310987325458780586000) (lf 9445818464107210014928)) (node (lf 105014166282391) (lf 12685107355) (lf 16711950551) (lf 1153060609606779068)) (node (lf 127004935774343) (lf 35738289143856) (lf 6510321697) (lf 3178821))) (node (node (node (lf 1122313) (lf 136351656640566) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 1794253) (lf 68726792233005)) (node (lf 117110136283283) (lf 846777897163571364) (lf 132506252353681) (lf 2023603)) (node (lf 53330676293649) (lf 68723839311925) (lf 8255135771) (lf 141303419248833)) (node (lf 128105521160359) (lf 9445602264933595545760) (lf 59930162520101) (lf 3211601))) (node (node (node (lf 9887797121270329483268) (lf 136353669906516) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607919) (lf 15906480325) (lf 1957999)) (node (lf 100615985488007) (lf 105015777091735) (lf 14698569875) (lf 17249018041)) (node (lf 10773348923201055662084) (lf 1135012671898730676) (lf 6510321741) (lf 3162391)) (node (lf 1532077) (lf 11953940565911115702276) (lf 56631493189671) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (lf 4094042157) (lf 125907840311429) (lf 60480052314150)) (node (node (lf 87420906365063) (lf 126458870415456) (lf 87420906365063) (lf 87420906365063)) (lf 106114751766673) (lf 1695823) (lf 7584210991)) (node (lf 963857191810515078) (lf 9076653869361651925158) (lf 50583239802948) (lf 8389615675)) (node (lf 99517145063557) (lf 4362592315) (lf 8389369933) (lf 3277083))) (node (node (node (lf 10000343173) (lf 1835104) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 127007486189767) (lf 136905372803303)) (node (lf 7674638256168252850316) (lf 3959873587) (lf 62128917192783) (lf 62129789829168)) (node (lf 6241394709) (lf 1116994424628740264) (lf 5839052823) (lf 141304224768237)) (node (lf 56627600613383) (lf 106115691372719) (lf 794703) (lf 3309867))) (node (node (node (lf 4765048839) (lf 126455917625396) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 43985364631560) (lf 9150666052579047833768)) (node (lf 12013756563) (lf 270245118056103956) (lf 114912858284177) (lf 9445818463007429755056)) (node (lf 855771900802187406) (lf 16845856923) (lf 16711950537) (lf 909375)) (node (lf 1035923583082487942) (lf 106115691421857) (lf 17248821457) (lf 3211591))) (node (node (node (lf 40134926016521) (lf 125357211287616) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446957) (lf 6241787981) (lf 132507057823949)) (node (lf 1237015) (lf 1499191) (lf 5839167571) (lf 1859763)) (node (lf 123708011454609) (lf 68723570810925) (lf 16846119067) (lf 3195139)) (node (lf 128105521160329) (lf 46734412161093) (lf 59380406452260) (lf 3293535)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 1026937276964839556) (lf 127008828350631)) (node (node (lf 96217938911367) (lf 126459138850916) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607913) (lf 647239) (lf 132507192058063)) (node (lf 120407194820755) (lf 9076653868811560468630) (lf 14832804051) (lf 16980598971)) (node (lf 125906229502117) (lf 4362592303) (lf 139103053766869) (lf 3227941))) (node (node (node (lf 11074117765) (lf 2031736) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 118211393151111) (lf 136904835915945)) (node (lf 1543675923) (lf 12550840499) (lf 44535388905489) (lf 132507192107241)) (node (lf 270233571573268492) (lf 4228358203) (lf 14430036119) (lf 139105067049149)) (node (lf 10847144907794660253702) (lf 105015642808479) (lf 712783) (lf 3326257))) (node (node (node (lf 10134610055) (lf 105565330604086) (lf 10134610055) (lf 10134610055)) (lf 16040452239) (lf 13490512009) (lf 62129722662989)) (node (lf 3556941843) (lf 101716973740181) (lf 132505178579145) (lf 811091)) (node (lf 4362346527) (lf 4362575931) (lf 136354475983048) (lf 141304224751809)) (node (lf 22542605918217) (lf 141300197744801) (lf 1859683) (lf 3162443))) (node (node (node (lf 110512261111943) (lf 125357748158536) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446929) (lf 5167947789) (lf 132507057627309)) (node (lf 47832447049751) (lf 34088551858214) (lf 5839151123) (lf 16712130775)) (node (lf 55528357437477) (lf 139101174472891) (lf 68725987057755) (lf 3293443)) (node (lf 8560118005452542083208) (lf 46734143692805) (lf 1062977070778040516) (lf 3228003)))) (node (node (node (node (lf 2483101701) (lf 1294366) (lf 2483101701) (lf 2483101701)) (lf 11879686309) (lf 56630687899719) (lf 8781695141208057757862)) (node (lf 927837191354310790) (lf 8855234388183685070992) (lf 14027448463) (lf 131957436235982)) (node (lf 119857371898002) (lf 106115288719529) (lf 14832803989) (lf 68727732019293)) (node (lf 1026915284316102788) (lf 4228341791) (lf 139103053717709) (lf 3211559))) (node (node (node (lf 13221798021) (lf 109961766567966) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 1035941177416278150) (lf 132506789388457)) (node (lf 5570224147) (lf 12550824083) (lf 53331750363153) (lf 132507057856689)) (node (lf 2214846487) (lf 8254873627) (lf 14430150857) (lf 139104127525053)) (node (lf 127005338443943) (lf 1581121) (lf 12913153246644708950046) (lf 3211583))) (node (node (node (lf 13355901063) (lf 125356540198966) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 647245) (lf 62129722466349)) (node (lf 5704425477) (lf 103916265447573) (lf 132506252353737) (lf 2056439)) (node (lf 4362346513) (lf 8389107771) (lf 745555) (lf 141303956250849)) (node (lf 26391030841352) (lf 141300197695665) (lf 15436906723) (lf 3293515))) (node (node (node (lf 110512261177481) (lf 123159530176596) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783081) (lf 14832771277) (lf 1080994217999302828)) (node (lf 100615985488019) (lf 101717107957927) (lf 14295916691) (lf 16577650871)) (node (lf 55528894341157) (lf 139101174472877) (lf 68725987057749) (lf 3326217)) (node (lf 483373) (lf 55531042021381) (lf 1062977070777794724) (lf 3244397)))) (node (node (node (node (lf 4630683653) (lf 1572928) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 56630687883271) (lf 132506789404901)) (node (lf 2951695242168969052172) (lf 1466419) (lf 1071971074416623758) (lf 62129856946257)) (node (lf 6241394715) (lf 136902151184565) (lf 1761367) (lf 68727664771132)) (node (lf 25841275035655) (lf 4228243487) (lf 1135030266232471756) (lf 3326247))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 11879702695) (lf 44535120453641) (lf 132506789159081)) (node (lf 12013707411) (lf 33538661720085) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (lf 105014032031895) (lf 16845873339) (lf 16711868617) (lf 1139548160517701820)) (node (lf 127005875364007) (lf 35738289143840) (lf 53332488618016) (lf 3227973))) (node (node (node (lf 22541129293831) (lf 109964048269376) (lf 22541129293831) (lf 22541129293831)) (lf 35737416605737) (lf 1794255) (lf 13429734148748914294828)) (node (lf 117110136283269) (lf 846777897163571348) (lf 8855446076609906966728) (lf 2056419)) (node (lf 10625756967207516225552) (lf 4362575917) (lf 14832853203) (lf 1157563659344281792)) (node (lf 101716705222821) (lf 9445602264933595480224) (lf 59930162274341) (lf 3227987))) (node (node (node (lf 95117487743109) (lf 138552693194836) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849681) (lf 13758931085) (lf 7584211047)) (node (lf 118208171532423) (lf 101717107859607) (lf 981902380739747986) (lf 1153058410315186360)) (node (lf 10773348927599370608644) (lf 1135012671898730668) (lf 8389402717) (lf 3211543)) (node (lf 1532079) (lf 125907840344261) (lf 61029808136231) (lf 3285391))))) (node (node (node (node (node (lf 141838207991812) (lf 3219847) (lf 141838207991812) (lf 141838207991812)) (lf 7315267629) (lf 125908377182341) (lf 131407277777095)) (node (node (lf 96217938927759) (lf 131956428636256) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607917) (lf 5436465223) (lf 7449927759)) (node (lf 963870385950048390) (lf 9076653869361651925142) (lf 50583239802900) (lf 1007707)) (node (lf 125906229469349) (lf 35738356211759) (lf 105181121531399715726983244) (lf 3211553))) (node (node (node (lf 11074084997) (lf 1867876) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 127008023060679) (lf 132506789404873)) (node (lf 7674638256168252850312) (lf 3691405331) (lf 53331750412305) (lf 508967238280806448)) (node (lf 4093911053) (lf 1116998273120780456) (lf 47834259308566) (lf 141304224768189)) (node (lf 56628540203047) (lf 106115691372703) (lf 794655) (lf 3326251))) (node (node (node (lf 10134560903) (lf 131953475846196) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 43985364615176) (lf 9150666052578913616040)) (node (lf 14161240211) (lf 32988905898004) (lf 132506252353743) (lf 1007715)) (node (lf 855771900802154638) (lf 9224227824150620029082) (lf 1117015867253227720) (lf 8188182590)) (node (lf 1035927981531652230) (lf 106115691389105) (lf 15101206689) (lf 3227975))) (node (node (node (lf 9740205138888510980100) (lf 131954281152576) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 35737416572945) (lf 7315529805) (lf 132507057823917)) (node (lf 30238650327059) (lf 34638307680295) (lf 6107603027) (lf 1728691)) (node (lf 123158188531870) (lf 8389107765) (lf 1126020867820241050) (lf 3227907)) (node (lf 6789194545579406164104) (lf 55530505183301) (lf 130307766132901) (lf 3318163)))) (node (node (node (node (lf 9798992004) (lf 109960827043856) (lf 9798992004) (lf 9798992004)) (lf 7315365933) (lf 1630279) (lf 131407143297191)) (node (node (lf 113811198828687) (lf 131956697071716) (lf 113811198828687) (lf 113811198828687)) (lf 132503030800529) (lf 909391) (lf 132507192058031)) (node (lf 120409073901723) (lf 106115288719541) (lf 14295916741) (lf 16846119099)) (node (lf 125905692565637) (lf 4362592287) (lf 123709890928845) (lf 3260709))) (node (node (node (lf 13221601413) (lf 2064508) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 127007486173319) (lf 128108608430249)) (node (lf 3422724115) (lf 12148170899) (lf 62128917192781) (lf 132507192107217)) (node (lf 414364153214615564) (lf 4094124083) (lf 118211661586583) (lf 141304224653533)) (node (lf 10847144912193109417990) (lf 864796144299327662) (lf 5839118367) (lf 3277107))) (node (node (node (lf 11208351879) (lf 116560447045686) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 14027399365) (lf 62129722662957)) (node (lf 5704425491) (lf 103915996995749) (lf 132506252353741) (lf 811059)) (node (lf 6509830175) (lf 68723839311931) (lf 136354475966664) (lf 141304224686305)) (node (lf 26940786663433) (lf 106115557171377) (lf 6913040483) (lf 3195211))) (node (node (node (lf 92918464454789) (lf 131954818023496) (lf 92918464454789) (lf 92918464454789)) (lf 91880723694654925561987088) (lf 7315628109) (lf 139104127590605)) (node (lf 47832446984199) (lf 34088551858198) (lf 12470404365078758055954) (lf 16712130743)) (node (lf 29139809902597) (lf 139100906021045) (lf 68725718605909) (lf 3326211)) (node (lf 8560118009301034123400) (lf 55530236715013) (lf 1062977070778040484) (lf 3309923)))) (node (node (node (node (lf 4630585349) (lf 1376296) (lf 4630585349) (lf 4630585349)) (lf 12685025453) (lf 47833655336967) (lf 9076843046387410583718)) (node (lf 1187857) (lf 8855301943827497320592) (lf 16040714439) (lf 131957436039342)) (node (lf 119859250970779) (lf 136902151184567) (lf 14295802005) (lf 68726792364093)) (node (lf 1026919682631049348) (lf 34638307647519) (lf 1008927827197329612) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 117658348077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243471) (lf 1646665) (lf 136904835899561)) (node (lf 3025491222364862709779) (lf 837769598330101906) (lf 62127843385361) (lf 141303419347121)) (node (lf 4228128799) (lf 4501284810151336230938) (lf 16711868629) (lf 1153060609606910172)) (node (lf 100616656707719) (lf 35738356162593) (lf 1843297) (lf 3309887))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 181425459019852) (lf 68726792429645)) (node (lf 5704687637) (lf 101716973625493) (lf 123709085524113) (lf 2023651)) (node (lf 6509830161) (lf 35738221977645) (lf 1007707) (lf 141303956250817)) (node (lf 26391030824968) (lf 7121298999747529801888) (lf 1876069) (lf 3342667))) (node (node (node (lf 900799099506311300) (lf 126458065109076) (lf 900799099506311300) (lf 900799099506311300)) (lf 132503030849705) (lf 15906513101) (lf 1135039063399170220)) (node (lf 118208171532435) (lf 101717107957911) (lf 14698602707) (lf 1117028512710705334)) (node (lf 55528894275589) (lf 139100905971885) (lf 6510321749) (lf 3178765)) (node (lf 163831125229612) (lf 11953868503918762827780) (lf 1892455) (lf 3309933)))) (node (node (node (node (lf 4630814725) (lf 1638472) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 12027664488512367419398) (lf 136904835916005)) (node (lf 6493974569610265067656) (lf 3691421747) (lf 1712209) (lf 62129856946225)) (node (lf 6241624091) (lf 136901614280873) (lf 5839151175) (lf 563017030879117372)) (node (lf 56628003282983) (lf 96111964126363120197550110) (lf 794715) (lf 3162411))) (node (node (node (lf 4764803079) (lf 131952670539816) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 44535120437257) (lf 136904835670185)) (node (lf 14161191059) (lf 32988906012708) (lf 101553901350691461298487312) (lf 8892402629997261095088)) (node (lf 105014031999119) (lf 12819325083) (lf 15101239497) (lf 1153060608667254972)) (node (lf 127005338427527) (lf 35738289045536) (lf 15101305041) (lf 3293509))) (node (node (node (lf 40133315338247) (lf 116561118134336) (lf 40133315338247) (lf 40133315338247)) (lf 26941055115281) (lf 14631420108) (lf 13429788193594314162220)) (node (lf 116558232961156) (lf 828761849185206420) (lf 8265082710607389065360) (lf 2056403)) (node (lf 106113677910161) (lf 68723839311917) (lf 16846135515) (lf 1157563658807279808)) (node (lf 101716168319113) (lf 9445602264933327044768) (lf 59380406698052) (lf 3293523))) (node (node (node (lf 94567664820356) (lf 123159664394326) (lf 94567664820356) (lf 94567664820356)) (lf 106114751766697) (lf 15906611405) (lf 62129856897103)) (node (lf 118209782210711) (lf 100617327796375) (lf 1744981) (lf 2056315)) (node (lf 99517413531813) (lf 1135012671898681516) (lf 68725718556749) (lf 3227927)) (node (lf 12483674284) (lf 125908377215173) (lf 60480052543558) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22560a683890779 0xc0e18186db0615 0x1412185c2ab060d 0x226638c88978d92) (w 0xbc244dc62f08a5 0xbb244ec6030d9e 0x5ec0fb83990336 0x1d8c3b487890f46)) (q (w 0x227e00387610ece 0x184a450c24d0125 0x1d1a451c6db0dca 0x1b2c17748a58cfa) (w 0x22a614f82ee914f 0x139428348ab81da 0x22be380871c915b 0x22c617081df05b9))) (q (q (w 0x22ce27280ed0a4d 0x210a3ccc7fd0f31 0x212e423884b0cc6 0x22d63a6874b10c5) (w 0x22d4445875910d1 0x22d636a87369117 0x22de1d183a903fd 0x209245cc5cf0bfd)) (q (w 0x20b445dc81f0a8a 0x22fe40387ce917b 0x404184570ef2 0x230e36685e29183) (w 0x206c40b83151039 0x231e2138616918b 0xcd62ad83350211 0x20b22adc6f5060d)))) (q (q (q (w 0x232640b881d0642 0x232e40b831b1039 0x1d1a466c4e50a11 0x1c341a348cf8e02) (w 0x234e0bf81fe91a3 0xb0a46ac27f03fd 0x5400988d7853e 0x8dc11982ec91b3)) (q (w 0x8de14683e08467 0x1ce246dc6630e7d 0x19f435448dd8dc2 0x1e943f387d491bf) (w 0xc22470c1f708ae 0xabc16e48e3836e 0x36c00748e581b6 0x23a614683d891cf))) (q (q (w 0x1cea475c5a31045 0x1dc43d348ed86e6 0x1b3c2f147a783ee 0x23c638681fe91df) (w 0x1e0a3bfc8030efd 0x8540ff47838ee2 0x23d6334873e91e7 0x23de0dc86f30c31)) (q (w 0x209a47cc1b10605 0xc7c37e48fb8c96 0x23fe324873e91fb 0x240636c86e70611) (w 0xc22481c70b0acd 0x1b442844905853a 0x1e963d281f6920f 0x242631781bb03dd))))) (q (q (q (q (w 0xc22485c75b0d85 0xa340f7490d8dea 0x374473490f8c7a 0x244e1c583bc9223) (w 0x1c6a48ac29f0581 0xc4c40d49178e02 0xe2c17649199032 0x192c2f788269237)) (q (w 0x11ec33b491d8c92 0x24861ff85f0923f 0xb02491c70f0dd1 0x52440a49258da2) (w 0x54e0a98814924f 0x24a622b88bf0ff5 0xd641e0492b8d16 0x24be1c783be925b))) (q (q (w 0x2022498c0ed1029 0x200c3b3493380ca 0x24de00387a3126b 0x17b42f882210ced) (w 0x86c11081f09273 0x14dc475493b8cee 0x24fe1bb81fe927b 0x64a4a0c17103a1)) (q (w 0xdbc49f49438062 0x1c49a87d0927f 0x101c49c493588ae 0x251e14f82be928b) (w 0xb7a4a4c8030fa1 0x14742a4494b8556 0x253621b893d0b6e 0x17b24a7c14b014d)))) (q (q (q (w 0xfac41389518cde 0x19bc2f7495387c6 0x255e36782ec92ab 0x16f24acc29f05d9) (w 0x20744adc57702b2 0x24f4410882b0966 0x178a4aec7490e9a 0x1dc43b7495f82e2)) (q (w 0x1dc615780c88edf 0x17c410d86b7123d 0xc7c0c385ef03e2 0x1ba437f87188d6f) (w 0x7fc0078529056a 0x17b40c181890c92 0xf8c1f588270be2 0x1104417857500ae))) (q (q (w 0x177a48fc821081e 0x258e28289618d9a 0x1c624b2c3eb0881 0x1afc4b3c7010c92) (w 0x12d44158809051e 0x6d448f849f0966 0x1834307860b0dd6 0x208441785751046)) (q (w 0x8740ff428f927a 0xb7c16e83ab123f 0x1ba24b4c2ab0616 0xd8438e496b8562) (w 0x20844b7c57512db 0x1c043ab881d127a 0xeea4b8c95d105e 0x14b40a3497386c2)))))) (q (q (q (q (q (w 0x25d40a585bc92eb 0x91c12285a7102a 0x208441785751046 0x25c441584b3127a) (w 0x209a4bac94d12ba 0x1c6448e864b031e 0xacc158800f03fe 0x24762d38814831f)) (q (w 0x14b40c78307074e 0x16dc3af8701062e 0x70c415882f0aea 0x15c375897112ea) (w 0x2084411860d0c16 0x25344ae828f127a 0xa3e15881fe831f 0x63c40f842711d5))) (q (q (w 0x25363808718831f 0x14224aec38b12b1 0x1c2c37449718d9a 0x25de06b850692eb) (w 0x9a44b949798aee 0x1c6432486bd1056 0xe2c41085750e02 0x169c2b0892692e7)) (q (w 0x1c2c37482c90e76 0x246c36885048593 0xb26164845f12a6 0xb22493c6cb05d9) (w 0x8f44b9882f0aee 0x205c0e18247048a 0xc74189831f103a 0x15c0cc88191232)))) (q (q (q (w 0x24f4410860d0c1e 0x14a4213881f0856 0x1bf42d188230a5a 0xb260c7860b0dd6) (w 0x254e14f81991235 0x51c4b9c14f1029 0xd9c160497b8296 0x25fe25a85bc92fb)) (q (w 0x51c0af88090aee 0x5c42f24981903e 0x20541cd82ec9307 0x91c122897b1302) (w 0x254c40e83210386 0x15c0cc82e5053e 0x168c411852d084e 0x63c30586eb0dfa))) (q (q (w 0x254e49e88210592 0x1c624bdc2690781 0x117c385882f0aea 0x1b0c35e84770c92) (w 0x9441e049818dfe 0x183c4bd882b1302 0x6e440b893d1042 0xb2418b881d06b2)) (q (w 0x1bf417a86e90856 0x182c375818f0a52 0x56430685a31046 0x254c40d8317103a) (w 0x63c30586eb0dfa 0xb260dc8816831f 0x18361f580d70a15 0x1c6a4a9c35b0781))))) (q (q (q (q (w 0x9a40ea49818ca6 0x261e34f871a930b 0x1a4c4c3eb0a09 0xf623b3c7690ece) (w 0x141a3b4c245047a 0xf724c5c2c30da2 0x19e24c6c245047a 0x19e635e86c308ee)) (q (w 0x20da4c7c3eb0885 0x248a41bc5a30b4e 0x1e9c400492389ee 0x264623587189003) (w 0xa3e0de828f060d 0xb6a4c9c0cb0a15 0xd0437449958556 0x6f40ff828f0562))) (q (q (w 0x26660da81fe932f 0x11124cdc3810e8d 0x24dc0fb499d8966 0x267e189894a926f) (w 0x7da4d0c4b30881 0x1b1c2ef47a38f46 0x1f463e884569347 0x1c724d2c36b03fd)) (q (w 0x26a628289a78d92 0x142a4d5c4b30b79 0x9a44a049ad8aee 0x26c601882dc935f) (w 0xb724d9c02700f1 0x12e440749b5843a 0xc4c4ca480f8966 0x26e6189830a936f)))) (q (q (q (w 0x1a4ddc6710bdd 0x22b23b0c7630ec2 0x15dc28347638aee 0x26fe1a483d6937b) (w 0x10ca4e0c2b1068d 0x8941bc49c38a86 0x271e14f82f0938b 0x74a4e4c4070be1)) (q (w 0xa0405449cb82e2 0x2736365871c8503 0x1ba24e7c29d060d 0x270a4e8c4f50566) (w 0x1c0438f49c38a6e 0x1d8a4e9c6490e3f 0x192c38c476381ae 0x2006400868a93ab))) (q (q (w 0xd0e1a283430dd1 0xd1632983650e35 0x1f8e22b88bf0fc5 0x149a049c2470125) (w 0x99c1e048bf81ca 0x27661a1811893af 0xdf24d2c3711349 0x7f41be49db843a)) (q (w 0x7ec1bf49dd83f2 0xc4c37e437b86f6 0xd9c2c1871c86ff 0xb0c36785e093bf) (w 0x278e2c188ac93c3 0x1b342ff49e581ae 0x85416d49e78a4e 0x27a610d87390dc2))))))) (q (q (q (q (q (q (w 0x1bf24f5c5830a0d 0x1bac31289ed8eaa 0x7e40fd83b093df 0x187c2e9861693e3) (w 0x2408249f38dd6 0x92c1d949f58016 0xaac4d889b693ef 0xfac46185089363)) (q (w 0x27e607c800e936f 0xb6a4fdc5cf0c01 0x27f60fd82ad032a 0x27fe02a80570611) (w 0x2382500c4970d2d 0x180a501c6870d12 0x174c3094a058d9a 0x28260d18604940f))) (q (q (w 0x17fa505c67d13f5 0x19f43524a0d8cfa 0x284636385fe941f 0x22da509c67d1055) (w 0x28561ed83e1050e 0xd9c50bc583115d 0x286e325871a9433 0x179250ec40f0c35)) (q (w 0x28861f58a1f8c96 0xb7c16e833913b5 0x288e25b844693b7 0xa1445b4a2580ca) (w 0x93a513c3db07c2 0xa1c0ff4a29810e 0xf6c1f083a1074a 0x28b62c185049457)))) (q (q (q (w 0x6f41824a2f87d6 0x281650285269463 0x37a519c40f0c05 0x28d63a9873b0b22) (w 0xb8a51bc3a103fd 0x70a51cc025004e 0xc06122830100a6 0x149a51dc6630e71)) (q (w 0x8fc4794a3d882a 0x28fe025861691e7 0xb7417182ad11e5 0x1b9416d48f387c2) (w 0x290e37282de9483 0x111a3b7c76f000d 0x9ec4d24a4580ca 0x29260e08308948f))) (q (q (w 0xf7c525c3a51349 0x10543024a4d87c2 0x294619c83b0949f 0xc12529c19105bd) (w 0x9141844a558492 0x7fc122c2ab0616 0xc2a52bc6d50e1a 0x9145284a598de6)) (q (w 0x26d416f4a518616 0x9a41338812936b 0x296e2e786029027 0x8541494a5d882a) (w 0x9144b48a5094bf 0x1cfa4b4c2ab05ba 0xd2450b4a518442 0x2024135882a94c3))))) (q (q (q (q (w 0x299633e8a4e94c7 0x299e0b188b707bd 0x29a6006800901bd 0x17b2535c4b71011) (w 0x7fa536c66507fa 0x1842537c37506da 0x9ac4334a718ba6 0x25243de480d901a)) (q (w 0x28aa4a4c3f908ae 0xf82515ca4d148e 0x17ca526c371050e 0x29d639b8a738dba) (w 0x23ce1b988f307b5 0x29de016821f0329 0x24a450c49b1141 0x1bbc4dc4093809e))) (q (q (w 0xdfe377837e9373 0x26c2484c06d1211 0xddc4f449b18626 0xa3e379828e93d3) (w 0x265a513c15f144d 0x1db400349978de6 0x1d963b280068edb 0x7da003c76b000d)) (q (w 0x1e840fb476b8f3e 0x1e7e3d782a883ef 0xaa23d0c7b10551 0x1f3422b42a98f66) (w 0x1ec63e784568f5f 0x115a3d9c7d308ad 0x1f5c22b47cd8faa 0x1f3e3ef84ee88af)))) (q (q (q (w 0x1742277c7dd09dd 0x1fc42e847d38fda 0x1f5e3f585d08fab 0x17423eec7ef0ba1) (w 0x20143bd45d18fd2 0x1f0e40287c28ef7 0x1eba3b5c8050ed5 0x20142e847af900a)) (q (w 0x1e2e403878a8ba3 0x7da3b2c8070ec9 0x201c3d841f7900e 0x1f5e40387d68f63) (w 0x1e5a3c6c8030f19 0x200c3de47979006 0x1f1e40187c68f7b 0x1f4a277c80309dd))) (q (q (w 0x1ff43c747d39006 0x1e3fe80068f1f 0x1efa3d9c7fd0f65 0x1f9c3e447bf8fce) (w 0x1f7e3f387e48f93 0x1f323b6c7e70ed9 0x1f9c3e747cd8fce 0x1e4e3dc87928f9f)) (q (w 0x1dd23cec7b90f39 0x1ee43d647758f72 0xaa63dc82a88f5b 0x1ada147c28f0605) (w 0x5c44f046b78c6e 0x1c8c32485f28f73 0x5c447782be8fcb 0xa8c15089368fcf)))))) (q (q (q (q (q (w 0xb1c160816f0fd3 0x1fb637986168fd7 0x89439d47ef8372 0xe6c45547f18cea) (w 0x200e1c783bc8ffb 0x11ac470480586b2 0x201e2f085e3040e 0xaac455c18505bd)) (q (w 0x1fc63f8873693c3 0x1aaa53cc3e30bbd 0x5c415f4a7b896e 0x9e41428a3694fb) (w 0xf7a51bc3e107b6 0x29bc13c8a7f874a 0xf8c28d4a81946e 0x286c3658a7c9507))) (q (q (w 0x2a1e33d8746950b 0x2a2636e86ff0c36 0xab4545c03105b5 0x8fc0ff89fd93fa) (w 0x23cc1f083db13d2 0x13a42738934951b 0x2a462598446951f 0x1b3417181690bc5)) (q (w 0x2a4e28585050196 0xb0254ac2210ce9 0x86c4784a97920e 0x24da478c73f0e76) (w 0x1a9254cc19f034a 0xdcc5464a9b8cf6 0xc41108194951b 0x1cec37082db05ba)))) (q (q (q (w 0x6640e84a9d8e7e 0xab44fe82dc953f 0xa1413c81fe93fb 0x19f40d18600850b) (w 0x1a5c30d4aa18b9e 0x129425784569547 0x2a96370873c894b 0x322553c1a313f5)) (q (w 0x1982554c4f901ee 0xbba555c7cd0fee 0xe9c1834aad854e 0xaac18780ff155f) (w 0x15ac2824ab18dea 0x2ace2b488fe8ad7 0xbba55ac30f1329 0x17643694ab78da2))) (q (q (w 0x2aee1218a5e9573 0x20255ec70d0e75 0x68c3014abf88fa 0x2b0e2e78a0c9583) (w 0x1a8a562c1a105e1 0xc3c1834ac78c92 0x15dc25785bc9593 0x2b3633e86a29597)) (q (w 0x1c72567c7011435 0x2b4e1aa8ad18e0a 0x253256ac6531299 0x4044fc4ad78c96) (w 0x8b4117874693f3 0xb84155832695b3 0x1fcc32f4adb85c6 0x81c2338add8f5e))))) (q (q (q (q (w 0x2b860b481d295bf 0x8b4115892715b1 0x1ea63b587a8924f 0x1ebc3ec427384e6) (w 0xbb225ec4bd15c7 0x81c32f4ae58726 0x2b961528ae495cf 0x741fb876f0f81)) (q (w 0xaac18782dc95d3 0x2bb61d68a2895d7 0x180a577c249127d 0x8ac1794af18d9e) (w 0x8b41764af3845a 0x195c1f8896295eb 0x2be61a78ad095ef 0xb8257dc0430c05))) (q (q (w 0x173c2f04afd86e6 0x2c0624785fe95ff 0x2bea581c37315d5 0x173c2ef4afb8082) (w 0xc3c1b98994960b 0x11a423785e4960f 0x2c2e33588b69613 0xb84586c6e10e75)) (q (w 0x1fe2588c373161f 0x2b9e5738b138f4e 0x184258ac6cf0bbd 0x173c57d4b17884e) (w 0x2c6e278851a9633 0x1cda58ec4d908a5 0xe141de4b1f8c92 0x1c542ed86d29643)))) (q (q (q (w 0x1c564d1871a8bb7 0x3a564c2ab1591 0x1c5c2f24b23806a 0x2c9e0de830c964b) (w 0x2c6a594c01b03a5 0x1bd45644b2b87c6 0x2cbe07f830c965b 0x1792598c3610781)) (q (w 0xd244574b3382d2 0x118c2338962966b 0x2ce63848746966f 0x12724cdc67b1335) (w 0x224265868d0856 0x118c23388989677 0x1f343fb865c967b 0xf7458586c48fef))) (q (q (w 0x2c861a78b209617 0x2cfe129825d0f49 0x2d0634781bd0c25 0xf725a1c4e70a09) (w 0xbba5a2c29102be 0x57c5854b478726 0xa463a8829109b2 0x185c308824903fd)) (q (w 0x1cec33586dd0e1a 0x1c3439c4b0b8e7e 0x2d2e33587389693 0x25b25a6c1ff127e) (w 0x28cc2984b4f8afa 0x16942cf87cc9467 0x16942cf87d096a3 0x15ae273856a96a7)))))))) (q (q (q (q (q (q (q (w 0x2d56143827b03fd 0x2d5e29886e30c2d 0x2d6654983491351 0x2d6e2ba864b12c5) (w 0x70a5aec4630bbd 0x2d7e30b86110492 0x742545ca8b05b9 0x1c044524b618346)) (q (w 0x2d962af871096c7 0x17844fd81cb0d49 0x28c61d68a3096cf 0x2a4050808714bd) (w 0x146628c82e096d3 0x2d9e2e7867d16cd 0x2c025b5c4930d2d 0x11ec2054b018826))) (q (q (w 0x2dbe022841e96db 0xe1c5b8c1a705d9 0x2dd60d482f096e7 0x121e24584870bfd) (w 0x122e05380230149 0x1c6a5bbc20d02f1 0xd043884b7986b6 0x167422d859896f7)) (q (w 0x1c3c080f08b33 0x2df607781ac8b3b 0x29405380230101 0x2e06072830296ff) (w 0x1cda5c1c64b0d49 0x192453d4b858e9e 0x198c39b4b8784da 0x2d661f58b589713)))) (q (q (q (w 0x20c2524c6f31491 0x12451f4b8b8b62 0x2e3632485de947f 0x2e3e2be8367115d) (w 0x15c124860f0389 0x2e4e25c85bc9723 0x2e5633f84130bfd 0xfe25cbc3eb0a15)) (q (w 0x1cf25ccc7610f76 0x6342f74b9b8ce2 0x1bac37e4b9d8cce 0x1bac31286fc973f) (w 0x18440c786129743 0x2e962e985ee9747 0x17b25d3c6310df9 0x29525d4c61f0ba6))) (q (q (w 0x3ec0074a558496 0x27ca5d6c0f51757 0x1d245d34baf8382 0x2ece02981c49763) (w 0x2e8a5dac1990605 0x2ede375861f0ba6 0x2ee6375861f0df9 0x22d633188b51761)) (q (w 0x173c5ddc3eb0bc5 0x57c14283d6977b 0x2f062c8873e977f 0x1ce2540c1651501) (w 0x15542834bc3927e 0xc6c11b45558aa2 0x2f162e986e8846f 0x2a125e3c38b05dd))))) (q (q (q (q (w 0xabc5914bc986b6 0x146c5e5c2e305ba 0x261e4c38746979b 0x51a5e7c74d11d9) (w 0x35c4664bd1849a 0x244e0ac891297a7 0x2f563a784db0b95 0x18425ebc361115d)) (q (w 0x1bc458b4bd9884a 0x2f7606b82c097b7 0x2f7e0c3831b05c5 0xefa5f0c5eb0a35) (w 0x3f42984be384ce 0x2f9e33185ee97cb 0xb025f4c2d30bdd 0x10b42984beb86b2))) (q (q (w 0x1c342b28118885b 0xb740f082e097db 0x2fbe1ac891483c3 0x2d224bec29f12f9) (w 0x174c2f84b498cc6 0xe240a683be97e3 0x2fce3a988ec8713 0x1cda5fac38b0775)) (q (w 0xd7c4c04bf78dbe 0x2fe614f8bc69303 0x1aa25fdc2250ced 0x1dfc0794bfd84d2) (w 0x300618e86fc97ff 0x24b2601c6910d79 0x7243214c0582b2 0x30260ac83bc980f)))) (q (q (q (w 0x7b2605c1bb03d9 0x1d3c46d4c0d8372 0x304637a830c981f 0x2c7e2ef8569163d) (w 0x26b2609c7490df9 0x6e41844c158196 0x20160a68804982f 0x1cf260cc6251825)) (q (w 0x87c0c94c1b8ad2 0x42e0858346983b 0x252a60fc31105b9 0x17c2610c311030e) (w 0x1cc0f64c238a2e 0x90c34b4c258c5e 0x61c15682da984f 0x235613a88d49853))) (q (q (w 0x30ae0da827703dd 0x115a616c6f30609 0x25aa617c46f0aa2 0xe64470496b8de6) (w 0xd40c94c318726 0x30d62f6821d1867 0x236c39b86dd0bde 0x6aa61bc7490cc6)) (q (w 0x30e62ff8603046a 0x110261dc5d30fdd 0x1944255871908d2 0x34406c876e987b) (w 0x31062ba89a8987f 0x310e27a80db0ee1 0x240e2c584f71205 0xeac49f8b9b03fd)))))) (q (q (q (q (q (w 0xcfc08c4c45875a 0x89419c81fe867f 0xada623c73b0e6e 0x79a05ec0bd059a) (w 0xb02011c02d0046 0x19cc2f942cd8fd2 0x1fa63118c3a8ce7 0xd9415f820d0e45)) (q (w 0xbc402285268e47 0x3744554c3b81de 0x238e08088e29157 0x31261b0814d0779) (w 0x312e0c2802503d9 0x1782503c1bd140d 0xd8438d4c4d8c92 0x164c33a8738989f))) (q (q (w 0x314e0c689ba98a3 0x2c5a62ac49b0d2d 0x11ac2204b178ba6 0x31661218a0098af) (w 0xa462dc47b0811 0xc6c1b58c2898bb 0x184c24b84329853 0x31861ff851a98bf)) (q (w 0xc12631cc5f0fdd 0xd2447f4c658562 0x281e3798a0698cf 0x2aca634c359058d) (w 0x124c34c4ab38692 0x1022635c6bd0d8a 0x133c3624c6d806a 0xc444f04c6f8cd2)))) (q (q (q (w 0x2e8e3758ba293c3 0x2f12518c6f31461 0x1d2445a4c718dd6 0x238e37a88e2916b) (w 0x2b7a615c6291855 0x15fc57b46a18d42 0x28ae1878a2a95bf 0x2a22540c7531501)) (q (w 0x7e414d4a898daa 0x2c07142998532 0x1b5c30c40e181c2 0x119459b40e38c2a) (w 0x18563188c368537 0x235a30cc57f1679 0x5fc5834af782e2 0x257e2e7895e966f))) (q (q (w 0x1cfc58786df17c1 0x24cc40f4b3d8e76 0x262455989829267 0x1f543694ab38fce) (w 0x31ce0bb82c2986f 0x31d637783190df9 0xa2633582890d89 0x1cdc63bc5690a0d)) (q (w 0x31ee31d8c1298f3 0x262263ec5d50dd1 0x11ec39f4c7f89ca 0x320e23c8c6c9903) (w 0x198c45a85ed0bde 0x321e31d8c74990b 0x32262e584d50a95 0x8bc11689570c01))))) (q (q (q (q (w 0x255e20a85fe845b 0xddc39f4c8b8b9e 0x1b342834c8d8cd6 0xf9c32685de991f) (w 0x112c28d4c918d9a 0x15bc2824c939222 0x32563b78b9908ae 0x325e07482a705e1)) (q (w 0x32662bf89910a09 0x25fa64dc20302f9 0x8d4354497f8afa 0x81c5554c9d8456) (w 0x307a64fc6a30d52 0x1040794c1f8556 0x2382650c2ef05da 0x178c2f0846b0c9e))) (q (q (w 0x32960b081409947 0x1082653c8a70e8d 0x16b447047cb8f96 0x132422f4ca98b52) (w 0x19c439b4cab89a2 0x1b8c28d4cad8fe2 0x32be29b88228dc7 0x1d246434cb1905a)) (q (w 0x1db43cd81ac990f 0x2c5e3108b169967 0x32d625e826311c1 0x32de37c8cb11041) (w 0x184a65cc8a30611 0x32ee2e981b90c46 0x1e423b9c7610ee5 0x6aa65ec17b0eda)))) (q (q (q (w 0x1aa265fc7a30f2e 0xe0c59f4cc18966 0x3a661c3bd0782 0x28e616d8a39055e) (w 0x331617886cf0c01 0x331e0d3839912b1 0x165a640c4791901 0x332639c873f0e16)) (q (w 0x7a2665c1710585 0x1cda666c1ef004e 0x29ac40f4ccf8dc2 0x26640714a6b9056) (w 0x31c2b1811899a3 0xb0400d8cbc99a7 0x86c1ee4cbd857e 0x12243514cd5844a))) (q (q (w 0xaf42f24cd78d06 0xde266cc3eb0a12 0xafa66dc1f903fa 0xc444ca4cdd82ea) (w 0x3386218861699bf 0x1a2a671c6f10376 0xd645ee4ce5845e 0x339e1f2893497bb)) (q (w 0x22aa60bc6f3182d 0x66450e48ab8622 0x33a60b8898a943b 0x10ca675c6f31975) (w 0x27fc30d404b8096 0x33be06589e299db 0x33c63e887c70841 0xbb25f2c43117c9))))))) (q (q (q (q (q (q (w 0x68c4ac45f98bf2 0x33d633e8cc099e7 0x3a467bc0ef1269 0x33ee33e8b8299f3) (w 0x75267ec65311c1 0x2ecc1834cff8346 0x15444704bb3860a 0x14e02981469a03)) (q (w 0x340e0a280c10231 0x2b3a3e5c76f0f95 0xcc2044d058692 0x17bc61985ec9a0f) (w 0x342e3a186d29a13 0x24ba686c5970e79 0x2ec0074d0f829a 0x16043e84d118066))) (q (q (w 0xefa689c7670ae2 0xeea68ac38b02b2 0x15142194d1786b2 0x7741704d198a76) (w 0x149417941dd85ba 0x5e600d81789a37 0x3476104820f0bc1 0x2bc60d18af11235)) (q (w 0x347e1a7835f11c1 0x75a690c3eb12bd 0x1dcc0334d2382de 0x10740778a048ee7) (w 0x34963c687a2940b 0x349e381856f0e31 0x240607f89010a61 0x345a694c6db05b5)))) (q (q (q (w 0xe045c04d178702 0xe2c68d8af09703 0xe2c5b14d1b8346 0x34b63b6879a9a57) (w 0x2b0a697c169058d 0x19344704d31882a 0x14421a4d338c9e 0x34de1f585089a6b)) (q (w 0x177a69cc57516b1 0xafa69dc5e316ee 0x15bc5a14d3d8542 0x1db459f4d3f87d6) (w 0x2b8e57184be9a83 0x350e0b983f50bc5 0x35160d2841d14b5 0xc126a3c3851671))) (q (q (w 0xcb44674d498332 0x160c38c4d4b91c2 0x122434186a89a9b 0x35461aa88e09a9f) (w 0x1d9a6a9c23103a9 0x355e3d18d558342 0x1c626acc2690775 0x1c6a6adc7030aa2)) (q (w 0x1e8a6aec70506a6 0x8144704d5f8d0a 0x358e13283ba9ac3 0x359635482070d45) (w 0xcda6b3c31507bd 0x1e526b4c7090542 0x11943514d6b83ee 0x6b26b6c6510e32))))) (q (q (q (q (w 0xe143d24d6b9ad6 0xe9c6b34d6f871a 0x284650888a49acf 0x2fd26b8c4e51931) (w 0x5ac3f54d7386b2 0x4941de4d75858e 0x35e626d86c09aef 0x1d9a6bdc6c70c01)) (q (w 0x6a45024d7d81de 0x8c411c86009aff 0x25640e582be9b03 0x1c3c04d838776) (w 0xe2c6794d859942 0x36261f6850a9b0f 0x2a4a6c5c20f0d55 0xfac4614d8d87d6))) (q (q (w 0x363e0ad8be29187 0x36465ee86d112f1 0xeea6c9c0d90ecd 0x7526cac3bf0252) (w 0x365e210803f008a 0x36661e0835d1add 0x1a9414d864f1951 0xe141c687450d52)) (q (w 0xefc09183ba9b37 0x367e24685269b3b 0xefa6d0c2691b39 0x339459c4d999b32) (w 0x1e8c6d1cd6f0b5a 0x15bc381871c9b4b 0x2cfc1348da29b4f 0x36a632c871a9b47)))) (q (q (q (w 0x1e826d5c3f10a09 0x8ac0d743318662 0x37a6d6c1d303ae 0x36be5818b070062) (w 0x25326d8c04503a5 0x1d4c54e4db38bba 0x7d43d04db586e6 0x1c1438d4db782fa)) (q (w 0x36ee235894c9b73 0x5f40ea81f3035d 0x36b26decdad1936 0x17f43a34dbf8f3a) (w 0x1d1a6e0c1d30e12 0x1e446de4dc38716 0x37163b2876d0f2a 0x68422b83e50f95))) (q (q (w 0x16a41c58d1b05e6 0x371e2728527091a 0x37260e98c9b03a9 0x368a634c17118d1) (w 0x35c422b4da384ba 0x372e2d485ad0e02 0x37361ab8175058d 0x1b54478898d0619)) (q (w 0x373e3a9873b07ba 0x27ea6d4c35f1b51 0xa943d24dd18396 0x1e243ce8dbc9ba7) (w 0x1b4a6eac5d10faa 0x36fc3ea4dd785d2 0x36e26dfc1d30bf6 0x104449a4db9869e)))))) (q (q (q (q (q (w 0x1d4c1f04dd987da 0x67c4704ddb86e6 0x70430b441b8836 0xe841d281fe9bbb) (w 0x2cca6f0c3071bbf 0x2c3e39f8b0f0c92 0x2ca2599c0d51a25 0x6c0eb4b298026)) (q (w 0xf9422b4d138026 0x3796581881a9bc7 0xb1a6f3c2550f45 0x75a6f4c16b06ae) (w 0xfac6e24deb840e 0x83c32f4dc5803a 0x37b60b887b9058e 0x36b2586cb0d1b9d))) (q (q (w 0x1dca6e7c43b082a 0x2aca04ec1d7013a 0x5ac44f4ab387d6 0x19c42f94def853e) (w 0x37be0b88dee9be3 0x1f726f9c08500b1 0x1f743694df58f9a 0x98412b87a29bef)) (q (w 0x37ee23786609bf3 0x17d26f3c25f1bcd 0x74a6fec6630c66 0x1e8c6f3822b0ee6) (w 0xd4c69e4dff8ece 0x105421d8dc49a7b 0x1c141aa87209b8b 0x3640b788d69c03)))) (q (q (q (w 0x378e6f185049c07 0xcce17683330da5 0x219a702c15d025d 0x2cfa42ec85d1bfa) (w 0x13c0e24e078542 0xd246978a749c13 0x3762697c66311b6 0x29126ecc3e5082e)) (q (w 0xfc6d84e0b893e 0x10401d81d29b63 0xeea6d8cdb10a4e 0x35bc1ac8bdd1c0e) (w 0x381e6f484690f9a 0x139406b85070a12 0x36aa706c5ad0b52 0x209a6d5c4571612))) (q (q (w 0x1d444314e0f9a5e 0x20ac70788638e9e 0x14242b483e3105e 0x13942d180d70a0e) (w 0x37b43b387f49c1f 0xb0c58483f50546 0x1fd60b885070a12 0x30fc2d485ad1b55)) (q (w 0x383c0b88db10fea 0x381a3fac4e51c1a 0x353c28385090aaa 0x11ac3554c3f84d2) (w 0x37b64a484631b57 0x115a60ec02d1839 0x30fa252c4a51b56 0x30fe3fa84e501ae))))) (q (q (q (q (w 0x26a6d5c0610889 0x1a1400b80191182 0x327c4a4880914c6 0x152c24f843709ae) (w 0x209440a81630b96 0x168c34d851d09fe 0x20742d685a90b62 0x20743a9882489af)) (q (w 0x14242b4846909ae 0x30fc27286f90a0e 0x20bc06b87f50b46 0x30bc151876e89af) (w 0x14243dc82c307ea 0x149a3fac1710a0e 0xa8c24685af0b3a 0x142416187f507ea))) (q (q (w 0x36c406b817109ca 0x135e27284d702e2 0x47c6f780e9016d 0xb0461d8e0306a2) (w 0x235c2728507053e 0xbc40d187ca816f 0x33cc3a28604823f 0x1d0c61b47f58346)) (q (w 0x230617882ef0346 0x2de26b80d7016d 0x219208fc525023d 0x279405b44d790ba) (w 0x21760788526816f 0x30de20b80610885 0x149c51e843b1b79 0xfe43b780b3187f)))) (q (q (q (w 0x1e6c6e08dac9c07 0x1df42d8885d0f9a 0x5c3d083310f62 0x1eec7018003003e) (w 0x1ebc22b87910f36 0x142423485550f9a 0x36b2198c4e50a0e 0x1e0400f80170f32)) (q (w 0x17fc05980f10b3a 0x123424785af0a4e 0x139428486cf0662 0x16be3c88db68663) (w 0xfe424684891b55 0x36c42d787bf0f9a 0x11a419880050002 0x139428385090aaa))) (q (q (w 0x1c3448f4331816e 0x1cfc39b8a7519b6 0x29d22d7c8431096 0x20ac607866305a6) (w 0x295c6e788be8f33 0x32345c48a7502d2 0x1e6441583e30cc6 0x209440d83e30ad2)) (q (w 0xf8c2b485af104e 0x5546cc45af876a 0x21763a7882a8f33 0x25223ccc2670f31) (w 0x11a43e6879b0b5e 0x17f46b78b388b5f 0x74c293825d167e 0x5c0788dad03ae))))))))) (q (q (q (q (q (q (q (q (w 0x22fe3cd8003003e 0x1be42d7885d0a8d 0x10dc05b851d09fe 0x1ec43be88bf1292) (w 0x16b427285b10f9a 0x19f46fb454788d2 0x8340eb45af8e82 0x2ff4352843f1556)) (q (w 0x247e3e682690b5e 0x252448f8547105d 0x1f343d8877d117e 0x155419885b10b5a) (w 0x1394283850908d2 0xfe43df87908a8f 0xec02084451b92 0x424684890a4e))) (q (q (w 0x372402085268f7f 0x25243c8841700c2 0x22fe00087bf0f9a 0x303a48fcdaf1039) (w 0x214c42c884d06e6 0x1d4c4334d9990aa 0x36626d5c863110e 0x4b248fc819123e)) (q (w 0xe7c0fa832d00f6 0x67c05886c70e8e 0x372429385ff02ba 0x10fc21c84b71b7a) (w 0x2ac48f85af193e 0x1e4427f876f1292 0x1e1c3e687b70f36 0x1ec42d887af0eee)))) (q (q (q (w 0x15a423488bf08ae 0x139428485550a0e 0x1bfc5f9882480f7 0x36fc40e88190da6) (w 0x7c00b80f10a4e 0x16c43be807b0006 0x15a423488bf0f62 0x139428485550a0e)) (q (w 0x11a445f8547105e 0xcc428485550a0e 0x168c2d684e5016e 0x1ee09283c08007) (w 0x1e6c61f43318256 0x149a21cc0ad0f22 0x74272859d1b8a 0x22fc3e684390a8f))) (q (q (w 0x10e6272801d07ca 0x14123bbcd131bda 0xcc613487770662 0x1dde00e84391291) (w 0x18cc3c8c6dd0bd9 0x20ac40f86631712 0x2f0a3dbc3e3104e 0x1aec2f686910dba)) (q (w 0x117c331863309aa 0x162c413882b103e 0x118421c83e30f6e 0x16c42d485ad0eee) (w 0x21744124439904a 0x2cca21cc4390f6f 0x99c404485d819e 0x52c0b083490782))))) (q (q (q (q (w 0x209c4158c89181e 0x147427f86f9102a 0x209427285050ad2 0x2f0e61b885c923f) (w 0x16c421c87b7123d 0x16c427283311032 0x2072198c5ad0b52 0x32c19888191bca)) (q (w 0x168c00180b7105e 0xcc630e85ec8007 0x2ab221cc4cf0b95 0x368c0eb47b781d2) (w 0x1ffc3b7801f002e 0x16b445f87cd08ae 0xa9c68587b6923f 0x21943318866955b))) (q (q (w 0x149a432c8ed0e6e 0x5c0e9842105d2 0x1b4c3b7801f07da 0x16b427287dd155a) (w 0x7c00b81d290cf 0x219261fcc970ede 0x57409648659b56 0x640eb820504be)) (q (w 0x1dbc654801f002e 0x2ab43848335123e 0x66c0d187dd10ce 0x1e1c3e28785187e) (w 0x1f343d887b308ae 0x11a42d888bf0b5a 0x139428385090aaa 0x746ec87ca8033)))) (q (q (q (w 0x247e01f8dc890cf 0x247c2934c898342 0x1e2c3b280ef0342 0x247e33881928f17) (w 0x1dba64fc3e50841 0x1edc6e382f30342 0x9746d24d998716 0x1d9c3b68d9d04a6)) (q (w 0x1fec6cc80ef1b42 0x1edc272801d0f16 0x35da3fdcd1b0716 0x1fec2828d778256) (w 0xc00c84e50716 0x174c19847fb816e 0x211442588470663 0x80c13948439086))) (q (q (w 0xa943c68af31bce 0x30ec6d88c891b2e 0x1e2c3e288671bb2 0x1f32422c01d09ca) (w 0x2ab43ee87c9193e 0x16a42728845000a 0x37e23eec5250b5a 0x365c15288458f1a)) (q (w 0x212e3e28c3b1912 0x13943c588671bb2 0x16b42d480cf003a 0x2cca3eec0190fba) (w 0x6429380ef015a 0xc28285ad016e 0x1b4a433c4e50e26 0x1f5c3848b33854a)))))) (q (q (q (q (q (w 0x9843e287c90f4a 0x4689842115e6 0x1e2c42587ca993f 0xb9c653484b993e) (w 0x1ffc37f868b0da6 0x1f143e488650fae 0x344c21081d315e6 0x1a2e00080130036)) (q (w 0x1e3457982030f45 0x36c46448d97054a 0x1e2c3e587c51876 0x16b45e1884b0d16) (w 0x149427285050ad2 0xc00c87fb10ce 0x6406780b70e26 0x20643898003016e))) (q (q (w 0xa946fc468b816e 0x16be35186ab0b5e 0x1dcc0e78ae51bcd 0x81470247738ece) (w 0x1c2419a8dff1bce 0x1dcc6e482e90da6 0x1c3c287671936 0x84a3e5c7610f12)) (q (w 0x20c3d2809d0246 0x1d0c176819b039a 0x2763b686d30e12 0x7440b48afd09ad) (w 0x5720e6c29d05d2 0x824041812f0136 0x75c0ea889f0336 0x1b4c04e8709066a)))) (q (q (q (w 0x11b42d787cb039a 0x115c23183e508d6 0x1dbc28183e30196 0x1c3c2876d0ece) (w 0x16ba041c01d015a 0x210c22b846308d6 0x1de43c387d50106 0x1e2c3b787670eda)) (q (w 0x1f7429380ad01de 0x139434583e3003a 0x2dc00185b10032 0x16b42d487130ff6) (w 0xbb43a28a088107 0xdcc170829d023e 0x16bc0e8816909ae 0x118c1f2846b0ee6))) (q (q (w 0x32c3fd84e508ae 0x30fc1f185ad0b52 0x1e246e4876d0ece 0x68c64b8a050ec2) (w 0x2dc00c801d0106 0x2dc40c87130006 0x27642e85048137 0x20c0d18a050136)) (q (w 0x2dc27280190b5a 0xcca041c7130006 0x168c041409b854a 0x47e106817c8107) (w 0x1744369832f0f3d 0x369c08f87890f1e 0xc3bb85571ab6 0x1efc6d88005003a))))) (q (q (q (q (w 0x3752097c4e5016e 0x2bc29386d30876 0x2dc2728547015a 0x174436941cd803a) (w 0x32541fc80af0f76 0x13943bb8557039a 0x4bc00e8003016e 0x367c056859c839b)) (q (w 0x139400e812f039a 0x10401d8dc8825f 0x36c464d8d970a4e 0xc6dd812e839b) (w 0xc3c40d412f8a06 0x28b42d8812e8427 0x372a097c4e50006 0x1f4c55643338ede))) (q (q (w 0x22fc22b87d10ede 0x2dc27285a90b5a 0x20ba097c01d025e 0x20c097846b129a) (w 0x2f0c0e6412f8a06 0x1e4c3e380d510ba 0x154405b84570fa2 0x14142c084e50a0a)) (q (w 0x4be2d684e5025e 0x20520e6c7051665 0x1dda19ac82502c6 0x16a42d687011ae2) (w 0x13942c185050b62 0x1d6c515446d816e 0x2814594833289af 0x4bc23681a3192e)))) (q (q (q (w 0x278c041c083105e 0xcce12883d6825f 0xa236c0fb0605 0x20c2d1812f0032) (w 0x9a43554003816e 0x20e1c387a48033 0x372c4a682a91571 0x13942828ad30e02)) (q (w 0x22b40678003016e 0x8d411888ce825f 0x4be2c1812e8553 0x7422a3c5a919e1) (w 0x155e6ff87a30336 0x1d9c2ec8659039a 0x155e3b385568b5f 0x155c36383690e41))) (q (q (w 0x36c42d78e010bc2 0x141406780d51b66 0x13942c189eb1312 0x20ba097c003025e) (w 0x155e40e88191bca 0x141c065812f016e 0x12342a345af89ca 0x3a464b85270346)) (q (w 0x32a22a3c4e5000a 0xa94179816d0732 0x3bc61d81a11b62 0x16a42d687d10ece) (w 0x14141fa83f10a8e 0xc27285af1312 0x16be42e85088a8f 0x20922e8c12f105d))))))) (q (q (q (q (q (q (w 0x130422f468b8b46 0x1cfc38584770a96 0x1a2c3a98bf30b96 0x147427f85d106e6) (w 0xcd42a385690df2 0x2dc40c85a30b62 0x1a3c57644c1903a 0x24fc41581bd04fa)) (q (w 0x17744148adb0032 0x20246d88d4502d2 0x33c3cc87670976 0x1be440c881b102a) (w 0x1f442d883f5076a 0x16b43d787d90f9a 0x20bc2d4850507e2 0x13044c485070196))) (q (q (w 0x4bc2d1800309ca 0x365205bc1c9016e 0x2f5441582691b36 0x1f343cc880902c2) (w 0xc41288150b02 0x2dc2a885690b46 0x174426085ad0b62 0xfc467b8d98816f)) (q (w 0x16b42d4800307ea 0x2dc260838b0f6e 0x14146bb85088007 0x2dc1c58003025f) (w 0x205c001c4e50982 0x130614f8c3a816f 0x1d6c1468a4d14cd 0x60c33385ee8a8f)))) (q (q (q (w 0xf8c3f245d18c6a 0x1c861b688d48e0b 0x31423b9c46b0d45 0x23544788c290e1a) (w 0x376c11b827513d2 0xe8446a423786e6 0x29fa3bbc3e107b6 0x1ddc1b68a6f11aa)) (q (w 0x1e2e36582be8ef3 0x2fc23c7c311016d 0x17ec0d647998c46 0xd2c1ab87a48f3f) (w 0x1f2e20b85268f7f 0x20623ebc5cf0bc5 0x109444d47d981ae 0x3bc3e54425898a))) (q (q (w 0x1f760c38798898b 0x1f9613b828303fd 0x20ca3fdc63d03d6 0x1e7c36947ff82c6) (w 0x20ce0c38cde8f3f 0x210e1d683ab03fd 0x359a425c5cf1871 0x11a428447218e42)) (q (w 0x219e10e873e90cb 0x111a44dc1690bc1 0x18f436148bf893e 0x37642d74a0589aa) (w 0x16be2b884e50822 0xefa515c2ab182d 0x1fba53fc38704b6 0x2ab63178c170dca))))) (q (q (q (q (w 0x1dba55cc2310359 0x6e46164af381aa 0x27542818a1e95fb 0x2f7c171882702d2) (w 0x151c4158a610196 0x1c044128815066a 0x20742d885a3016e 0x1b941824a1f93c6)) (q (w 0x287e50f88189667 0x2f0e40c80031195 0x1ffc4294a1f943e 0x8de3a982368fff) (w 0x287c19a8825105e 0x287e05b85a30b62 0x20725efc1b708d9 0x1c843bb4a1f943e))) (q (q (w 0x1dde50f88188e43 0xbc43a183990f3d 0x2f0c3bb479f85de 0x287e2d883348eef) (w 0x2f0e49f884311f1 0x1f940f74c2986ee 0x1d4c0b1872098a3 0x21743b78de28e43)) (q (w 0x22da644c0d5019e 0x23545334c9584fe 0x65a64dc37506da 0x327e0f381ef0c6a) (w 0x141266fc93f1329 0x1f241f984210b5e 0x1e543cd87b10eca 0x17f411a8045035a)))) (q (q (q (w 0x13942938ca705e6 0x1424009844287e7 0xfb4673401387da 0x26d45d68bc28b5f) (w 0x1e825e1c9e1183e 0x25342ec86d3015e 0x74281894915f2 0x28b4057c7cd0e02)) (q (w 0x278c2d685a909ca 0x1e8638087771ae2 0x1e8420b8c8913c5 0x139429385ad0b52) (w 0x177c00d8b768f43 0x209c41485cf0bc6 0x2be607a800e945b 0x20541558bc3105d))) (q (q (w 0x1e8440d878f16ef 0x28b23d0c5b1016e 0x372c0578a2d8f26 0x16b42d4800309ca) (w 0x308438087771ae2 0x1e3c3d080e51456 0x28b2057c0b71036 0xc4138dcb07d6)) (q (w 0x3945158c21015e 0x2dc40d878f0f42 0x20a458c884a815f 0x2bc4f147a1904e) (w 0x2dc40d878f16ee 0xc1f940af8b62 0xe2c3db85ad0b52 0x1edc5798dca87e7)))))) (q (q (q (q (q (w 0x2bc1f980ef0716 0x20a2425c9e30eee 0x174c516c82b159a 0x61c31c85f11bfa) (w 0xfc4231846b104e 0x16bc3b7881f08ae 0x139404e83e3003a 0x1edc2d685a9016e)) (q (w 0x212c41780ef0716 0x276057877707e6 0x174c4158a0d1051 0x18e42f88dfd0b9a) (w 0x1dbc1fa8827030e 0x11a42d78457103e 0x274456850907c6 0x1494077884b105e))) (q (q (w 0x2bc1c587b707e6 0x16a405b877709ca 0x284c4fd409d8b5a 0x8a40d881ab0ff6) (w 0x94545836f127e 0x1dbc05580df030a 0x207c40d82ab0842 0x2e462580de815f)) (q (w 0x1fee55681b90c5e 0x1e6c22b80af1291 0x2be3d887c50f9a 0x2e4425cc291065) (w 0x441fa80df104e 0x10744144a0d89fe 0x16a440f80af0ff6 0x2be207881b0b5a)))) (q (q (q (w 0xfac41487e9104d 0x149c20780af147a 0x206c50684e509fe 0x1e82057c5b1102a) (w 0x3942928c171096 0x20bc155878f015e 0x16c400188151036 0x16b42d487cd0f36)) (q (w 0x1424456846919de 0x375a057c4e50196 0x20a42ff86030e82 0x61c2f885cd0ba6) (w 0xfd440f88270c72 0x1494077876f0b5e 0x2bc1c583f30f6e 0x14241f1846908ae))) (q (q (w 0x139404e80cb115a 0x16b42d480b70eee 0x2be3428746813b 0x105c293803b0885) (w 0x255c36388a487e7 0x1dde0c38bf0883b 0x1bcc3f48a011975 0x27604e88188f1f)) (q (w 0xac462847a197a6 0x6e45568c17089a 0x83415f47fb8c7a 0x1d1c67283ba9097) (w 0x20bc390881c941b 0x1d3c26385ca9427 0x111435284be955b 0xeec01d81550e8a))))) (q (q (q (q (w 0x80c1058527025a 0x16bc6ec8109041a 0xb1c15182a102f6 0xc272835917ba) (w 0x140c2d885a3013a 0x1ecc3c287b10fb6 0x16a423484570f26 0x4261f583ed0b5a)) (q (w 0x32a4096cad90775 0x272105cdcd1ade 0x1a14352478593ca 0x7c10583f88f27) (w 0x2f7416386cb0542 0x140c04e810906b2 0x11a43d787bb0f9a 0x284a084c5a90b5a))) (q (q (w 0x4244128815118a 0x1e842d885a30006 0xeb45e841098f0a 0x82e3f786131402) (w 0xae408487d91159 0x2de05b881b013a 0x1e42084c2b90fb1 0xfe65c486350cc6)) (q (w 0x140e666819703d1 0x33723c2c4c30d31 0x30bc36987d519b2 0x8c43a1839303ee) (w 0xbc417787950f3a 0x139429284150f3e 0x11023c8c5ad053e 0x16bc22b846588ca)))) (q (q (q (w 0x149c00980e90ede 0x139426080030f22 0x16b42d4809d016e 0x1b4c2fd84208027) (w 0xbbc3cd87430f92 0x16b4292879f05e2 0x11a400f89348843 0x3a406b85090586)) (q (w 0x16b400984210a4e 0x130414f80030b52 0x25dc05b809d09ca 0xf72001c09d09ca) (w 0x317c30b401396aa 0x2804309409d8c5a 0x1086001882c816f 0xaac4da8de112d1))) (q (q (w 0x17ee2d888148983 0x1d0e16e893f13b5 0xa0c3fd804b03dd 0x92c500849703fe) (w 0xc0c31688a30fde 0x1bbc18482b10dca 0x46008876c8f23 0x26ea3cfc62d173d)) (q (w 0xd8450b47a18306 0x276e34786128ff7 0x1b02579c4770b95 0x119c2204b198d22) (w 0x2f463a78b889787 0x2f4e33186350bdd 0x2a925f8c62f1815 0x2752605c2db0c92)))))))) (q (q (q (q (q (q (q (w 0x1a3c5d149a39346 0x17c462d85ee9853 0x1d1c33d86129897 0x317e2728d3698a3) (w 0xb8c1a48a17105d 0x317c4f588709913 0x209c2728c890196 0x27b631d89ec90e3)) (q (w 0x1e4a644cbbd1051 0x28844154cbb95b2 0x207c4388169105e 0x288621089ed104e) (w 0x207c37581691911 0x209c2108a2110e2 0x21c627f851d0a92 0x28863a5879f1051))) (q (q (w 0x1b6c63d8d311055 0x142451080cb05be 0xfac2728bbd02d2 0x13fc2a484211442) (w 0x209c40f88710a3a 0x1adc62e85ee90e3 0x18dc2e987770f3e 0x27b433b46b7830e)) (q (w 0x17bc36d822508f6 0x290c16f82e30be2 0x316a3bbc1870c6e 0x28862f885ef0066) (w 0x20a4415867d12ad 0x1b5c2e689ed103e 0x61c31b87771442 0xb7a35bc4ff0d6e)))) (q (q (q (w 0x1dde36b86db1442 0x23f42a4874b0d6d 0x21c431b81870eee 0x1514210851d09fe) (w 0x2fc235bc68b0842 0xab4469487180da 0x1bf2469c2dd05c6 0x27b63a68bcf0daa)) (q (w 0x1a0634081a70c01 0x20625dec65119f9 0x2c7c28246b78d6e 0x2f3e11a8746963f) (w 0x20b25f8cc9d1965 0x1ade00186b7063e 0x78e0f281e3014d 0x20620f2c4091271))) (q (q (w 0x19c445b46b78d6e 0x58c64d873907b6 0x142415d85e298b7 0x279435b45e38da6) (w 0x4b61c6812c98bb 0x32a43c9c25b0f25 0x184a644c2c10542 0x6e43c84cd99536)) (q (w 0x317662e882e8f23 0x27266ec4171269 0x1b5c2f8409d8372 0x339e4ff800e99cb) (w 0x33c62bf856f11c1 0x3192589cb130cb9 0x10221e5c8d50796 0x125c0254c65899e))))) (q (q (q (q (w 0x33f61d6830c99ef 0x2726b3c4cd0d89 0x18dc63a409d8dde 0x365631b86fc9ae3) (w 0x6e43f7844d03dd 0x366606b86b69b2f 0x1aa2444c5a31111 0x34940bd4d9b8972)) (q (w 0x368e2d785089b3f 0x20a6d2c4330c35 0x1b745e940838706 0x9d4478438397a2) (w 0xac44ed81fe97a7 0x1bcc421830d0dca 0x19ac6ef83d89b57 0x20926d6c315051a))) (q (q (w 0x31762108c5d0e96 0x31723c8c3190f21 0x1e644134c5d8b46 0x3a46d14db187d6) (w 0x16b42d48bf901de 0x368e6cc86b709ca 0x209a6d9c0031179 0x206c6b88db79a6e)) (q (w 0xee43554dbb89ca 0x31746dd84208773 0x368c2d18db31b32 0x2c7a6ccc5a31b66) (w 0x36da2f1c5e30dfe 0x22f440d8d710212 0x178a58fc00309ca 0x15222f1c5cf07d6)))) (q (q (q (w 0x16dc40d8c750c7e 0x1adc28e84ff163e 0x1d8c35b463f98ba 0x178e27285e2963f) (w 0x1b5462d88b31029 0x1adc2f188271b2a 0x31743cf8829082a 0x724464881d104a)) (q (w 0x18fc58f88bb0df2 0x18fe64a83da8bc7 0xf82459c349144d 0x18fe0b18c9b0c7e) (w 0x22f258fc16f1bdd 0x325637c8c5b8b46 0xf841ed823f11e1 0x10543fa88169937))) (q (q (w 0x36ce2f18c951b47 0x220e4428bb91105 0x34dc4138bb91051 0x22166d980d709ca) (w 0x207c414862b173d 0x22143b188ba9b67 0x22ee242845e910b 0x36ee308840f0a4d)) (q (w 0x7fc6dec69308bd 0x1c34338866f1b7f 0x15a439d873f0e16 0x187c2e98dbb115a) (w 0x20a43758d37104e 0xd241604dbb89ca 0x172a6ddc29f1b76 0x2d7c68c8dc18922)))))) (q (q (q (q (q (w 0x17c433881930012 0x14242b483e30bda 0x36ec07683350a0e 0x209c412861f0ba6) (w 0x32540848d370ec6 0x178c27288290dd6 0x1fd2076c2e50572 0x23240768c95082a)) (q (w 0x3b640e86f9110a 0x2a044998a6b088d 0x18ac413854907d6 0x20a46d9861f0c4a) (w 0x1bbc18b86fd09fe 0x2ec453584448c57 0x10544998d21104e 0x209445e85451502))) (q (q (w 0x1bbc18b862b0b46 0x1be428e88171036 0x1d8e25a8a448c57 0x207407685e30c55) (w 0x173c0b885e081db 0x2a342e18a9c8bc7 0x27a445b462b86e6 0x205419a8ddb07b6)) (q (w 0x15242d885b706e6 0x206418e84370a3a 0x207407684ff192a 0x3b43a6881c81db) (w 0xf7c1b6828481db 0x1fd61d3815f146e 0x221618287691765 0x28de1638c670f71)))) (q (q (q (w 0x34da546c68d0d85 0xdd46404c9581ae 0x17bc01a8c330812 0x174c331861d0bda) (w 0x3b607684209867 0x247e2f6891f0be1 0x36ce20081910be1 0x1b126ddca6f07b9)) (q (w 0x2d541fe845f0986 0x7ba6e2c5ed0e16 0x1b746e24dc791aa 0x37163318a3b1692) (w 0x1e6620081890f31 0x185a6e5c70d1381 0x19d439e4dcf816e 0x37163198dc49bab))) (q (q (w 0x4a390c3150e41 0x11c03b4dd7916e 0x2f4e5e983dc9bb3 0x140e18a81b10a05) (w 0x29ba6edc5691a5d 0x2d526f1c6bd0d1e 0xff44a84de59692 0x130e2618a8c92a3)) (q (w 0x7fa6f6c6690d89 0x19ac0ff4def8d1e 0x1c345a0873f1bef 0x1af26fec73b0dba) (w 0x32e26ffc66b042e 0x1a345ec4cb98de6 0x380611e86bc97b3 0x3802701c6910d75))))) (q (q (q (q (w 0x210c5da4e018492 0x8543624bb583a2 0x34242f7844f1c0b 0x17ba227c6310bda) (w 0x1522702cd091c0a 0x110a703c51d09fe 0x2d040ff4e0d9266 0x3252707c6dd0e1a)) (q (w 0x209c62d8c9589ca 0x32046364e119032 0x28ec36e85ed0bde 0x384e31886630e92) (w 0x198c27287d918f1 0x13fc709872d0e92 0x2462396c4370c2a 0x1cb47084c7985ca))) (q (q (w 0x2226444872d98b6 0x139446d856912ed 0x25de3a78c951122 0x31da5d2c61d1749) (w 0xf8c54b4c7789ca 0x1c341bc821d14ea 0x3b41da8c771712 0x1d3c64a88910cc6)) (q (w 0x212406b89770692 0x1cb662d872d1112 0x2a405082410525 0x2226421828e9093) (w 0x20f24bbc19b135d 0x2edc414483d8b46 0x342264ac67b0cfa 0x1faa708c7370dba)))) (q (q (q (w 0x34b40d747eb871a 0x1cdc23b87f09a5b 0x33f60de8cfc9c2b 0x2470bc409123d) (w 0x18440e084329c33 0x385a70dc6970c26 0x386c22e84fd0016 0x19bc66d837912d6)) (q (w 0x174c39b873b0ce2 0x19c443389ba9c37 0x19bc6de8a0690cf 0x1c344338e1103fe) (w 0xc8c63b8e1b0e16 0x209c30f85d3173e 0xed428e84ff0dd6 0x13940768d37086e))) (q (q (w 0x31de32486a4973f 0x8742f94e1b8e6e 0x1c340ff86710e7e 0x1cfa70dce1b0dba) (w 0xf8c70d8cdb18ee 0x19f445685690a12 0xed441582691052 0x2e7c41384e501da)) (q (w 0x205c06b84e51a6e 0x2e7e030899c915b 0x22b43a585a3110d 0x209c64a8cc0910f) (w 0x139469b80ed04d2 0x110263bc74b104a 0x35c63b4c958956 0x1efa443c8ad110e))))))) (q (q (q (q (q (q (w 0x221c41e4c7784b6 0x316c40c88ad0e96 0x5ac15f472d8e5a 0x221e3798cfc907b) (w 0x31e063856309f9 0x158e158896b068e 0x3692456c06103a9 0x236047808d049a)) (q (w 0x22aa047c02f157d 0x1bc458b48ab8556 0x28ae1888a2a92d7 0x109255fc74f18dd) (w 0xc744f6442580ea 0x2c5e3798b4093db 0x2b9a5a0c62717b1 0x1bc45ab4ae7840e))) (q (q (w 0x240637a890096af 0x1de211bc31b046d 0xc445bb4779862a 0x151e18d854696ef) (w 0x365a1e5c3d50795 0x1d446d64bd98c5e 0x32163188c8498df 0x8b2046c2470119)) (q (w 0x1d4c315422d834e 0x151e0b185468c57 0x306231fc7530c7d 0x2e41834c198dd6) (w 0xb740c680df1086 0x1bbc18989951362 0x1b5c6424cdb8556 0x2fa451d46d79762)))) (q (q (q (w 0xb4c5d24c858cc6 0x209a67ec6631c26 0x13fc36b8d9798be 0x187c6db4da5886e) (w 0x1a2c3a5837f09ca 0xc140cc8a649b5b 0x205466d83771086 0x36b432088290b62)) (q (w 0xaac1bf8da51056 0x246421b84ff0dde 0x206c345874b0572 0x12ac03189348c83) (w 0x6421f81d6926b 0x17b42f8864902d2 0x142a66dc26907c6 0x36961dd83bf0252))) (q (q (w 0x209a6d6c1a314c9 0x13fc60c8c5f19fa 0x17343014cfd886e 0x20a42f781a3082a) (w 0x18c43318e1305a6 0x13fc67e8d970dae 0x369267ec641086e 0x174c415826919b6)) (q (w 0x3b4320838b0c3e 0x20a266dcd9719fa 0x33f466d882b1b5a 0x1cb462d88170c82) (w 0x1cfc3868df68c83 0x36640764cdb8e76 0x1b5c42c46418c82 0x6e4379820a90b3))))) (q (q (q (q (w 0x1b54370830c8417 0x1086320842099fb 0x24fa320c20f0d49 0x133c64086bb0d1e) (w 0x2e942f681910812 0x198c3a7861d0ba6 0x110449a84429b2f 0x316e21b8c5a926b)) (q (w 0x369621481bf13e5 0x27f262dcc5b1c0d 0x151440f4db786de 0x28c44148a3d1bef) (w 0x65407281ff13ea 0x267c2608db7136a 0x147437783130556 0x316c21080cb09ca))) (q (q (w 0x117a4cfc81b0e5a 0x16b442e4a318cd2 0x13944138c7f098a 0x20aa42ec545103e) (w 0x21744cf4da19b42 0x279a42ecc5b0842 0x20a441584150cfa 0x13045d8861f01ca)) (q (w 0x1bbc189837f1bee 0x267e3a580cb1036 0x117a5d8c4c90b95 0x162c2c985bf1c06) (w 0xb4c2f786dd1712 0x384c31886d7127e 0x10dc6d0874b0cc6 0x267c40b838b1bee)))) (q (q (q (w 0x3b462d842109fe 0x3b6416885d0e5a 0x3b435b80d70841 0x108649f88d281db) (w 0x112622484730811 0x276a076c00301d9 0x30d45d246d78daa 0x43c2b3472d8ba6)) (q (w 0x267e0728c1690bb 0x2af649f8abd03fd 0x1a3c615804b19a1 0x1b7439d4c2b83fa) (w 0x316e125878e986b 0xb3251bc171146d 0x36866e682c702ee 0x209201ec03d035d))) (q (q (w 0x198c22741af8a82 0x303a227c5d30e92 0x36de30e86630e5a 0x37de2c6859508bd) (w 0x1fd4703c1571011 0x150434547f592e6 0x1b0a4b9c0ed1042 0x9e44784e1b8d1e)) (q (w 0x25cc416427987ba 0x211c3dc888e91e3 0x223e1c089ce908f 0xd641de89cf8582) (w 0x6f414e830c9c3b 0xdd453782c11bbe 0x7fa70fc6f30692 0x31dc1df4e21837a)))))) (q (q (q (q (q (w 0x211a63bcd6f077a 0x19ac338849f0032 0x1b8418489970b96 0x30d439d86490dbe) (w 0x662c886f31782 0x26bc16181991209 0x2240a3484782e2 0x162c2c9845e920b)) (q (w 0x174c3108920932f 0x19bc20185f2935f 0x207400c88169c47 0xfca00cc6f90652) (w 0x4cc53a859d07c6 0xde41d8881f0ce2 0x209c19c81bd0a7e 0x5bc0b883070612))) (q (q (w 0xa7436882a302d2 0x641a482c1058e 0x206c3798819102e 0x20842d188250b22) (w 0x23c437c832901da 0x345c183401981ca 0x2224338873d0dc2 0xeea1d8c2690de6)) (q (w 0xec41a482c1111e 0x211c41385b1102a 0x643a7882b04d2 0x206c3798819102e) (w 0x20842d188250b22 0x1be4194881d01da 0x387200cc0e511e2 0x206407280190296)))) (q (q (q (w 0xca440e881b0de6 0x1faa00cc8f10df2 0x9a429383bb082e 0x14fc6db881f1056) (w 0xb1c3688171104e 0x3b441085910582 0x20642d188251bd2 0xd6400c881d102e)) (q (w 0x172a00cc819103a 0x186c24885b1066a 0x7fc22f81bd0d26 0x1ee441386710cde) (w 0x1cec324870d0e16 0x205c40c8bc1186a 0x20942c887530de6 0x207a2cec0ed1042))) (q (q (w 0x1b446ba853f0f96 0x29bc16080e50452 0x642ce83491c3e 0x205c40d8821104a) (w 0x6607685a31032 0x1fba2cec62d18e9 0x276316809d00aa 0x7a46668221032d)) (q (w 0x1f2e61381ea8f73 0x318a3f5c23f03fd 0x1a8a423c1b90de6 0x1d343cf488f8956) (w 0x9946b7479f8642 0x174c0c489c891e3 0x5a424b87ca98c7 0x1b9445182c30fde))))) (q (q (q (q (w 0x311a3e5c1b9053a 0x1cc0074d178dba 0xacc3e58a3f108e 0x30323e5c6f30dca) (w 0x3c17d88430302 0x33aa6bac0fb01ea 0x266c6ff4c5b98b6 0x266e3798dab061a)) (q (w 0x311c68b80b71511 0xa8c16040b78702 0xd341ae87a4988f 0xef447883c09a2f) (w 0xf9c255847091e3 0x19344474de98c9a 0x1e92447c5a908ae 0x23ba6ffc35106c6))) (q (q (w 0x5de0bb8c7307de 0x1dbc1668685111d 0xb0416382a302ea 0x23c40f987be859b) (w 0x3ec44348ef98ee 0x1e3c42387cb11e3 0x2faa3c7c5d30c46 0x1f2e20b85270da2)) (q (w 0x5dc2d683590599 0x20543c788270f96 0x10dc40d851d0b62 0x14fc41047cb9056) (w 0x1f2e3e5881f01da 0x31de5ea81551011 0x20842c8814b0f96 0x1f2c40c4e1d81da)))) (q (q (q (w 0x368441347cb8032 0x5a42938383082e 0xb04163838d0da2 0x3b44108591077a) (w 0x368629f881e8707 0x18a46fe83490706 0x206c37987cb0e9e 0x387407688210b22)) (q (w 0xe0e40e80191032 0xfcc1f385dd1911 0xb0416382cd0da2 0xd646e681770b5a) (w 0x10dc28e878f104e 0x36842fd881b1056 0x3b441088190032 0x16c44cd8814859b))) (q (q (w 0xd24160829d0d96 0xb343a786291bfa 0x6440d81b90de6 0x3b441085911032) (w 0xac418642cd81ca 0x207416683828f1f 0xe0e15082c0859b 0x17ea166c2cd0d15)) (q (w 0x206c166868b0e42 0x80c1e040198032 0x2072166c357058e 0x1f2e40c801917de) (w 0x8d44138c731965 0x1edc3a386710082 0xe0445b895905de 0xc9437f81c917a6)))))))))) (q (q (q (q (w 0xd2464d873b0e7e 0x1ff448a8815066a 0x164440c829f05ca 0x20842fb85b70ea6) (w 0x1a2c3e5801901da 0x1f2e2a088208033 0x1ff65fc8b7d12b9 0x384200cc9730031)) (q (w 0x32ac270499b90ce 0x2a2428d84730922 0x2f4e2c886df0e16 0x1b5436e86ff18a1) (w 0x7ac02580e298a3 0x172c55686b90d5e 0x1541054c898c52 0x188c2e987e9108e))) (q (q (w 0x184c24b845e8417 0x146c4cc84030c2e 0x1b5436f870d0e16 0x1aa2655c6230ba6) (w 0x5845ea4e1d8956 0x333c35988a29c3f 0x389e201845e9c4b 0xf8c20786e30fdd)) (q (w 0x3372714c447088a 0x3376223844507ce 0x30b2715c0550605 0xcec1bc4e2d8332) (w 0x13cc2b3873b195a 0x1344264845f0e16 0x282717c5910b96 0xec2718c02f0052)))) (q (q (q (w 0x82c40b8329175a 0x1c9c28d8e310816 0x10dc2c888190dbe 0x132422c83b51056) (w 0x102a1d8c089104a 0x78c4cf4e339c62 0x1b9c27188470a4e 0x105c719851b0dc6)) (q (w 0x37a422b876f0072 0x20ac28e820b104e 0xcec39e41e3886e 0x1a9407a81190c92) (w 0xe043a28905028a 0x78c40b82690776 0x117426480890762 0x484091851d08b2))) (q (q (w 0x33409285a91c5e 0x20ac40c85ad01a6 0x202400c80cb0b22 0x20940a583b502aa) (w 0x7fa1d8c0ed1042 0x21c01780290502 0x147410581e30816 0x38743e841e3886e)) (q (w 0x30dc1dd87670e8a 0xf8c0f1881704d2 0x159c28d810f0b8a 0x20ac22f870b09e6) (w 0x78e07688210b22 0xedc3a28d330d49 0x140c38d070a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(3,220453289377796),(8,222660030251014),(9,77380144655278989490208928),(12,1139537711398051860),(17,6789194545579405975685),(30,10847144912193109417993),(37,963883583378350217),(41,7010514937119002181767),(61,418870503500283925),(65,1819489987813892140),(70,609136323133382041685091147919),(71,13221855373),(73,113260906021007),(77,441397847418920998),(78,616563963369094323335022846103),(87,67077793103919),(91,42540427923886075243452760258650685606),(94,837771247731761301),(99,117661972979867),(112,14228553877),(113,1071984270166769830),(118,16979255381),(132,5704687637),(133,75564874335441879278280851),(143,10773389486384832880644),(150,67074571862063),(151,382851052867166270),(169,86867928686625),(187,454903698095767557),(188,10773132750418941878293),(199,1121523314164293729),(215,16711852128),(230,563003834994483255),(238,6936791021115759992980),(240,8597029514596345782420),(241,3900983665833124108114211554545625624530218876892794501414063941092272267596528713732),(242,5111761501465225093730987721425028),(251,216057927548972),(261,4868350302393450027655953774805151),(265,106115288703030),(278,56628540219439),(281,30239925592079),(283,9335065917328211648672),(290,9076626847213997645974),(313,33852284393686771224117264),(316,633901772789642017670159401105),(320,34155881051783015294296097),(322,106115355779217),(324,77380587593332631719485585),(327,8523251547150365327510),(328,626470506219228780348556173457),(332,1080969475564830864),(333,55531042119757),(340,8388993063),(356,127005875298344),(358,292763115857379348),(384,105014636109975),(385,855785096552431766),(389,9076653869361651949718),(408,1085497268072390852),(409,7121298999747529670705),(410,106113677393950),(415,119859586490514),(417,1108009767241474203),(418,563017031214342189),(445,138551351550132),(447,1153058409375260853),(449,32989308690452),(452,35737819283487),(472,23112760259408978092756459634864360813343730573345),(476,4169450593402942365729),(485,77682560577619534850367654),(505,391858252457476103),(508,77380587593330983257538729),(525,2089311044680134223620899460161575),(526,4169459613248057319486),(528,9334881263145949929620),(530,8523328117690751852689),(534,9076766473647597731975),(540,9445818456959310471328),(548,954878033323925636),(551,626472924403044530714580517032),(555,224306412503116),(562,418877101442646084),(566,7010591510957521100935),(579,56631426162767),(581,7674638256168252850309),(594,123314603001751481291939888),(606,33853243727977340482420752),(608,9076626847213997441172),(609,77380144830941916221218992),(610,391858252457369607),(619,8892344059559316725920),(631,14647120165776485146642),(641,4706083587042524787242653369860265),(652,66801010733996155004666020),(675,8892344059559182409887),(682,6107602964),(683,666600918867165236),(685,7932955736791659724950),(689,5071174397523272421231499501068471),(693,53332421550148),(716,138553499295956),(718,1153058409308151977),(727,27203967239142594794635270),(744,1085493419445690537),(749,37782953708079925550268453),(753,486445391383273513),(764,4095641109555126394930),(765,1294423),(774,454914145604149301),(778,76473745654667421699965096),(780,68725181653069),(789,76472970819338938235658408),(799,9335065917328412975263),(800,508967235126427693),(825,8449626711987856973988),(828,633901471333153050184327233708),(832,508963389318815791),(837,1835095),(848,4575283472122811891761),(859,92914571714612),(875,75868987556423631027691686),(881,1022438075987951764),(898,69219341839917901509337148),(906,563009333827764284),(911,68726725247036),(912,9335065917328345866399),(913,563000534513369133),(918,596758434119240263244606505128),(929,58035486826500206619902100),(944,213856219611140),(945,436889300593090577),(946,216055242866692),(947,218254266122244),(948,9445602263833815408807),(949,213858904293420),(950,222652312633348),(951,224851335888900),(952,7748447747163028619411),(953,508967236401733701),(954,3350793),(955,611612505554079163135789801636),(956,9445872482560169549984),(957,3186967),(959,3252503),(961,3350807),(962,8892407130296810021038),(965,67623992074276),(966,3252517),(967,9076653871010919268502),(968,9187518997881305768086),(969,62129655259183),(971,3252519),(972,1040457421494231173),(974,3350823),(975,1139547610426122409),(976,9335097462319832473769),(977,217707194990636),(978,222105241501740),(979,224854020571180),(980,167679415926828),(982,3350833),(983,213861052039244),(984,216060075294796),(985,220458121805900),(987,47832917008403),(988,586853704731351957705168593062),(990,3252549),(991,1819489987679658030),(993,3187015),(995,3252551),(996,3318087),(997,16711950420),(998,222657145061452),(999,14942268070955837972498),(1000,217709342736460),(1001,218259904036963),(1002,224307217989731),(1003,56631627382820),(1004,12080291861),(1006,1040457421158785193),(1007,3318111),(1009,192970331111500),(1010,132503634845865),(1011,454900949786730537),(1012,1040457421293019305),(1013,105015844151468),(1014,8560329705973257527462),(1015,8560329705973257527465),(1016,77380587633869427754893516),(1018,77380587377133459648290849),(1019,33853944789827131569438764),(1021,8389304385),(1022,727939573918230007726008025128),(1023,7121262956101197283358),(1024,33854018585804027250196524),(1025,35738154696735),(1026,4362510367),(1027,250093509938992619872183500836),(1030,8855301925678172479529),(1031,900799097895395409),(1033,1080943079768596521),(1049,1031427681043259561),(1051,14362591329),(1054,270245118056177705),(1057,105015642783903),(1058,1319616817119240233),(1060,4868293345967529398097962876371080),(1061,490925348289396781),(1068,5132066193082262229881420199624758),(1070,9224362949183414952095),(1073,1157564208629153856),(1074,418881500093194260),(1075,77380587552798587014054061),(1080,8523301086745326813319),(1089,77380439942792452984569952),(1090,42540285907390561996526975170991505576),(1091,8523220018653901873302),(1092,8523224525002106986646),(1093,1157562001754161216),(1095,123314603060304324365762633),(1098,35738154885151),(1099,67626139820100),(1100,563009333223923780),(1101,90716957876322),(1102,463909248217432086),(1103,2028384578034299038793861311807492),(1104,131401304367238),(1105,1071984270166614182),(1106,67077793439806),(1107,67624126308374),(1108,34088551882774),(1109,959367338091946117),(1110,328789163828887559),(1111,8389361724),(1112,6936791021115222950025),(1113,9445602261633114185789),(1114,9335174030110769250488),(1115,106115691282591),(1116,60480052568134),(1117,14631403599),(1118,8053850184),(1119,114903864606728),(1120,123314123318832327100276758),(1121,454910297179234340),(1122,101709120978984),(1123,74357498236005668642955430),(1124,101712879157288),(1125,101716972797992),(1126,47834460618772),(1127,8389509182),(1128,9334908288592877338778),(1129,6936804533563708219540),(1130,106115355779241),(1131,30240126828564),(1132,30240126607365),(1133,9445872508951536042172),(1134,1153060608666992819),(1135,62129319837744),(1136,3320765255823988736044),(1137,7932928714643804070023),(1138,959370087072440467),(1139,959366236432547972),(1140,77380144655278989490192553),(1141,1753185),(1142,9445872513898734166197),(1143,1819516376227160096),(1144,8523220018653901873287),(1145,77380587377133459514589332),(1146,9445872508950931939516),(1147,8781695141206178586793),(1148,7010591510958125162646),(1149,125352715100269),(1150,9445854497302006636713),(1151,1153060607593250925),(1152,7932991765588678590623),(1153,1139534415481462938),(1154,7637807818416556523665),(1155,46733808001044),(1156,8523301086745796616327),(1157,72846562326919316090921136),(1158,7932928714643804045462),(1159,72845197092194933510815880),(1160,117110136283270),(1161,53330676514871),(1162,32989040254996),(1163,8389492796),(1164,136901613240372),(1165,35737819299878),(1166,1294433),(1167,626467786025566774630070681732),(1168,8560320698775009566884),(1169,9076816018191838306482),(1170,45633759518740),(1171,3691388975),(1172,201766424133708),(1173,33854018585810625662386222),(1174,35737685065760),(1175,35737349390367),(1176,86867257516055),(1177,109960826789897),(1178,2292135137996457148764911801876486),(1179,2140029502323630850052),(1180,76171182117838041390874820),(1181,623994324093810174514053849224),(1182,16711852129),(1183,139100905971886),(1184,454892702644117542),(1185,810742502202318997),(1186,623994323909329235074650570885),(1187,32989040255012),(1188,30226466255621554296102916),(1189,828762948898160788),(1190,8389492828),(1191,7674638247921714266145),(1192,9335097462319832735945),(1193,562985691106377760),(1194,9335097462319832735908),(1195,495452590436966473),(1196,34088551882790),(1197,53332018856001),(1198,35737819324454),(1199,463926291520200745),(1200,59380406575172),(1201,486444291267928132),(1202,454910296977907782),(1203,15905824860),(1204,74356022284786947610296468),(1205,1071983720276877513),(1206,68727664771137),(1207,563017030140862529),(1208,54431530385428),(1209,16980582487),(1210,9335160511064878760114),(1211,34155880939180379420876841),(1212,53332018872373),(1213,508942496047636512),(1214,68723168157716),(1215,563003284634468369),(1216,563017031214440493),(1217,486444289657053225),(1218,508942494772543496),(1219,4612235519708495314993),(1220,454914145604223049),(1221,414377898519330836),(1222,9445602263833211363488),(1223,454910296508121096),(1224,563017029805252677),(1225,81919790981188),(1226,846777897297813668),(1227,139103322218702),(1228,1040433780048076967),(1229,5192923327529889708911492072898728),(1230,508960089106333704),(1232,508960089106333764),(1233,4612194984565687418948),(1234,106115557138606),(1235,68725651431484),(1236,563000536661000252),(1237,508960090381426720),(1238,53332018757652),(1239,1040457422299799716),(1240,1121499673590669445),(1241,900812295524917382),(1242,828761849185280148),(1243,454910296507842580),(1244,1121500773102297238),(1245,9335097462319832473764),(1246,53332018872340),(1247,7121298997547969544253),(1248,9224227824150620070042),(1249,1121513419029667974),(1250,1067458677488173236),(1251,30240126844950),(1252,8560320698775009263749),(1253,454892702174330888),(1254,68725651243059),(1255,609122116668293273752850309140),(1256,9224480046622218576019),(1257,130300517253180),(1258,563017031214735452),(1259,292766963879641105),(1260,9076816017641746686098),(1261,74357830281905344559308966),(1262,138551351550127),(1263,68727664713781),(1264,824258248953725061),(1265,68725315903508),(1266,68725315903541),(1267,495452589698629654),(1268,9445872477612233072813),(1269,68725181661204),(1270,9335174025162362724533),(1271,1121528813870391480),(1272,105565935476894),(1273,1121523316177813670),(1274,117658348609669),(1275,1076465326785740958),(1276,118209782145156),(1277,60480052568102),(1278,8412562077158187901096),(1279,9076694401758298259591),(1280,131957435981998),(1281,4095641104608263618604),(1282,77380144857960215047700649),(1283,8781695141208258961583),(1284,495452588557656105),(1285,62129320009766),(1286,906208985126926689974234890300),(1287,62129655570480),(1288,508967237945180222),(1289,68008866579393667404890176),(1290,77380144655277889709932703),(1291,8389304380),(1292,8389304373),(1293,563017031214735420),(1294,9076870067985173766183),(1295,106113677394007),(1296,70126147164364328548991125),(1297,508946894630821896),(1298,508946894631018513),(1299,9445602263833815277713),(1300,71938096822548198350643345),(1301,1040432131384615062),(1302,131956831256656),(1303,563005484463439945),(1304,1139543212782469326),(1305,74356870952089781384527910),(1306,626473226044032464683850154116),(1307,77380587498685011130130452),(1308,6936804533563036868742),(1309,9445872513900143747260),(1310,463918595878494230),(1311,9076843046387410083975),(1312,1022420481855627428),(1313,1022418282630906004),(1314,360328106927792145),(1315,1085473625753428145),(1316,8523224525002509566087),(1317,869299744128032949),(1318,77380144655275690485457056),(1319,495452589698654246),(1320,9445872497403912102053),(1321,8449437547608159715461),(1322,9076874545743393079471),(1323,76473819184913246393303190),(1324,8523251547150365401238),(1325,56631627399206),(1326,463926292795432998),(1327,8855301943827497287845),(1328,12684599381),(1329,131951059410985),(1330,508963388580765734),(1331,77379554359465331444252831),(1332,14228299911),(1333,131954818285649),(1334,8892375604550803497161),(1335,139101174472878),(1336,9076870068535266418886),(1337,1130533264211607716),(1338,77380587570812985120686244),(1339,125355601207437),(1340,108309143920738),(1341,508966136420106257),(1342,454896551270432809),(1343,508942495712141344),(1344,9335065917328413089937),(1345,990909030103941189),(1346,4612194980714644938793),(1347,16040017982),(1348,1130530513351917630),(1349,846777897163571333),(1350,77380144830941916288377008),(1351,3136320334185749331972),(1352,508960089106317320),(1353,56826302738913760392159300),(1354,1080994217999302821),(1355,382843355748802580),(1356,31131979875570177766735876),(1357,131399223705648),(1358,633901773084911518939671339176),(1359,91812442480676),(1360,508963389520142377),(1361,609139043400997661833436709030),(1362,1139540462862303411),(1363,495452590638030889),(1364,7932901679850289528979),(1365,37480722248671019093557292),(1366,9335137992517053178016),(1367,74356059178275094828146838),(1368,968380035039142047),(1369,633901768398830479986183807017),(1370,869298094457921700),(1371,45633893752854),(1372,10847144917140509089798),(1373,8855513621256522236069),(1374,9445872497403442348204),(1375,9335137996365679403184),(1376,463924642386993193),(1377,62129320009798),(1378,247725470047715335),(1379,130299712094288),(1380,9076667383459068944534),(1381,508960089911697440),(1382,62129655570512),(1383,68727060865084),(1384,68725651243067),(1385,8389361723),(1386,68727060791341),(1387,68727060865116),(1388,8187682863),(1389,74960485212607560323203220),(1390,37480832969667857997201452),(1391,68726255427661),(1392,90712461066248),(1393,33853465129440271045066768),(1394,3959873574),(1395,37480832969660160073408558),(1396,25390246441303524251942918),(1397,869298094457921684),(1398,71937838568131166416920721),(1399,1139542110049312935),(1400,463909248888660009),(1401,9445800442560800989344),(1402,247725470584791078),(1403,454893802491289620),(1404,824246153117745284),(1405,56631425687559),(1406,8523251547150365376681),(1407,59380540940324),(1408,56631426146377),(1409,1139516820879220884),(1410,59380540940356),(1411,1139516820879220900),(1412,55531578957860),(1413,5192923330552536312854939442921660),(1414,42540427871886547525338012640223690902),(1415,633901772789619494721535385668),(1416,77380587498735597255950484),(1417,33853944789819433645621292),(1418,59380406452275),(1419,8892375605650314944687),(1420,77380144848943670346776751),(1421,990910129817288852),(1422,72846340826363998915141768),(1423,17531453764973553806098438),(1424,68723839295520),(1425,108312969494662),(1426,4612140933121606918180),(1427,74357461157846294518423702),(1428,22542538678277),(1429,990910129816895557),(1430,7932969250889076744342),(1431,74356870862035935812698271),(1432,68723839205408),(1433,9076820505846466666662),(1434,12684599388),(1435,9334921796642577686697),(1436,7382483003),(1437,8892371093253319286929),(1438,633901773121805020831254225044),(1439,1819489987478298665),(1440,9076883578784056991945),(1441,50583642480708),(1442,77380144655278989489987729),(1443,32439284416534),(1444,9445872508951535780027),(1445,9445872513900143411373),(1446,77380587633869974691815598),(1447,68727664812097),(1448,27179884620),(1449,26575904844),(1450,132504104681649),(1451,8560329699925943435414),(1452,55617265986633109827395657),(1453,4612194980717128228932),(1454,486444291670548557),(1455,609136625549358428175966994566),(1456,463901001410486308),(1457,68727060881470),(1458,138555311235258),(1459,508966138433806377),(1460,39881059090164791792718440508716843144),(1461,131957436063918),(1462,1067478469435760772),(1463,12027664488512367419431),(1464,463904850171019311),(1465,463906499438460975),(1466,463901001544548359),(1467,6752323575428915626014),(1468,563017030878896181),(1469,138555311210687),(1470,727939573918184966781059522583),(1471,62871669684270893737582734),(1472,828762947890700311),(1473,563012083211083824),(1474,9335178533710866424028),(1475,1067415238993256465),(1476,9445872513900143747292),(1477,92369580646440),(1478,130298906689604),(1479,8389402677),(1480,131404995559591),(1481,508960090381090833),(1482,508963389319012425),(1483,454914145604149268),(1484,30225949719762040749342724),(1485,9335178527112722612397),(1486,8892375604550803300525),(1487,4169401049959085973511),(1488,1153058409979633848),(1489,9187550532977523703905),(1490,1085497268072390820),(1491,9445854497302611009720),(1492,1121526065091354820),(1493,824246153117843588),(1494,100615985488004),(1495,9187519006128649724039),(1496,9445746396615620690065),(1497,609136019573626447386241253544),(1498,455617249159663426611051831332),(1499,1121527164602982497),(1500,1153058409308528824),(1501,454917444139032612),(1502,37783101318059662709833774),(1503,58337681405932864185557137),(1504,9445872506202488479932),(1505,490934695480574020),(1506,9224480049372071608498),(1507,35737819299862),(1508,4612194980714980483113),(1509,7268863942938726662278),(1510,544758000333941088814342766726),(1511,67074370428967),(1512,9335178533710396661980),(1513,344407464720707777944934814762385200545854),(1514,9335137992517052792977),(1515,8389361729),(1516,69823804916390844010201257),(1517,8781695141208057897161),(1518,46733606690866),(1519,7010591510957722427527),(1520,71637304411861567680061588),(1521,292768063391268881),(1522,9076838533990616129671),(1523,9335137996365948010660),(1524,71335183677961894706487477),(1525,35737685082132),(1526,139105066508434),(1527,35737819324436),(1528,279805279438555332391464910852),(1529,9335178524913699397813),(1530,35738154885168),(1531,1153060608667254995),(1532,35737819324438),(1533,1135039063399170237),(1534,508967236401635369),(1535,14647102120587555913734),(1536,9445854497302006735029),(1537,77380144848956864486310063),(1538,53330676457520),(1539,9150634525732254580777),(1540,53330676531260),(1541,76472675504795624666333293),(1542,70126220762173494038659208),(1543,9335137994716412084412),(1544,7932955736241568268438),(1545,9335174032860353724600),(1546,81920126525508),(1547,8523224525002509721750),(1548,1139547611097522360),(1549,1139548160517439581),(1550,98967322140813),(1551,846777347407683732),(1552,1031424932129874068),(1553,8560320698775009263765),(1554,69822882502617717389164677),(1555,131957436039345),(1556,75264524646616316440338529),(1557,40047699464041621140919992578110488745),(1558,8523251547150365376678),(1559,224307687694414),(1560,3320765255824324354092),(1561,42540427911503954656738780763856994472),(1562,1153060608063275196),(1563,391853304319385607),(1564,88859848212345678522023942),(1565,391858251249369095),(1566,4612235519709502054470),(1567,123615875099843272185790470),(1568,563003285440069692),(1569,959366236768223379),(1570,626473226191728016115015000223),(1571,32988905766931),(1572,68723839320095),(1573,70126147164364328548991108),(1574,130298906689572),(1575,68727664902209),(1576,1130531065322324030),(1577,9335097462319832539309),(1578,131957435777167),(1579,490936345016475718),(1580,131957435982001),(1581,8855477612801408032937),(1582,141298586280021),(1583,454911396825079828),(1584,8449599694789079015572),(1585,8560329707623531487365),(1586,72846082621492610465308804),(1587,1153060607592603709),(1588,454899300049428500),(1589,77380144848956866029813934),(1590,954875284611965093),(1591,76473450488728050480898217),(1592,9224493560170953719986),(1593,454892702778163205),(1594,1153058409375260841),(1595,76473450434699696479412257),(1596,136901614297140),(1597,9335174032860353331369),(1598,9224480048822248685746),(1599,454914145738465353),(1600,1153060606586691772),(1601,995412079304810661),(1602,5192923331761462132468469508546741),(1603,1139547611097129129),(1604,23386847569633645592039926463280390317128086225056),(1605,495452590638293065),(1606,9445872508950931742893),(1607,54432000286740),(1608,508962288800735305),(1609,66498779337646440900370566),(1610,508949093990056004),(1611,47832447107091),(1612,563017029335531597),(1613,77380587498735597725876384),(1614,62127776063527),(1615,4888516330822665503396764843049092),(1616,84023517582450822507380754),(1617,279804977871408416812245041188),(1618,8301750990182512992398),(1619,60477300727830),(1620,391854952915779628),(1621,5132071145447509560596275303620756),(1622,77380587633869427217891501),(1623,16711852118),(1624,14295171158),(1625,30829305680793252013326340),(1626,18611017558423014092934938014148599854),(1627,16710811732),(1628,71939646596753318401589398),(1629,67077793480751),(1630,247606143699950350403966746630),(1631,17531416839961858464342022),(1632,508967237542551600),(1633,14905261978522136944672),(1634,495452587550883862),(1635,56628540252207),(1636,77380587570810235804811452),(1637,454892702778335252),(1638,8560118009301034123397),(1639,1153060608667254963),(1640,71939646596761015184359593),(1641,14161494171),(1642,9445800424966601416864),(1643,7584186447),(1644,609136625549358410579149946928),(1645,9445872508950931800238),(1646,2048746225472978488259036617703428),(1647,9334881264245931360420),(1648,74357498236005668642668679),(1649,8560329705974398263431),(1650,1112516666678870180),(1651,74356280539203979342659716),(1652,3726656680787848798228),(1653,1071983720276615337),(1654,4990062091780815605130976052953223),(1655,81922005590101),(1656,37782363340203724858834988),(1657,463904850171043881),(1658,508963389251854384),(1659,1076477972109123721),(1660,27204041026120537960800260),(1661,563012082741321776),(1662,1130507972356915350),(1663,463901001410486280),(1664,3431445720266246045740),(1665,65893467769502801943781518),(1666,103912238358629),(1667,954875284611965077),(1668,71335183677961894102401192),(1669,53881573204018),(1670,626473226450000462390811525308),(1671,4362469407),(1672,108312298430598),(1673,26391030702085),(1674,53330676473904),(1675,222105711386670),(1676,1121520016099434630),(1677,463918594737496105),(1678,55531914371117),(1679,37782252628212986168188974),(1680,3800484189480675614761),(1681,238717171281231877),(1682,161082346160172),(1683,68726725238869),(1684,1112492474403037348),(1685,563012082741026871),(1686,30829600855720029130375172),(1687,633901773564567414845756317716),(1688,508963389520404553),(1689,34156176249234388490338350),(1690,1035941177416278159),(1691,454910297112125460),(1692,55617265986633110162939977),(1693,88255311515560969450618884),(1694,68723436593188),(1695,563005484866117705),(1696,19647184611749197334495236),(1697,454917444138770437),(1698,463926292795170823),(1699,7382507579),(1700,9076653869361651925031),(1701,309518258602149726851275538476),(1702,68727664902229),(1703,7583948848),(1704,37782252628212985899630636),(1705,283753167957860360),(1706,14646962515047495122948),(1707,143617668984422448746939432964),(1708,508942496182009897),(1709,8389492827),(1710,68726724976693),(1711,1783487582295244844),(1712,27203708975711765798461486),(1713,508942496182009901),(1714,62129789599789),(1715,77380144848956864352297136),(1716,279256166205661210),(1717,30829748429675369062522886),(1718,563017031214809165),(1719,222105711403052),(1720,1153058409173934249),(1721,35737819324464),(1722,574474000741979680196294533256),(1723,51131653275669),(1724,77380144857966263972266129),(1725,67627347927078),(1726,14647106637931078631428),(1727,56630687752199),(1728,56631426015279),(1729,19647332235249081842548777),(1730,212944427136656478618158940164),(1731,463906499438485545),(1732,414377899861377029),(1733,508950742452011053),(1734,56826302738913760392159305),(1735,436884902143926289),(1736,53332018733109),(1737,14647097629632178044934),(1738,9445854497301805334697),(1739,626470506182461410584500437173),(1740,92914571714625),(1741,508967237542346769),(1742,35738289045525),(1743,30225285519868054475153412),(1744,15101239368),(1745,6198569927361683710005),(1746,9187519006128850985095),(1747,68725584339004),(1748,563017030409134125),(1749,596757225156310956348273844374),(1750,4169428079253633032233),(1751,9335007370533190148242),(1752,69822697967620231667458117),(1753,8560320698774204096645),(1754,626466576952146184164456439976),(1755,626470506182461410585037144232),(1756,68726725025851),(1757,77380587377136757714043040),(1758,1076487319165960367),(1759,8818584118607547416748),(1760,9445746396615621009568),(1761,67077591801911),(1762,77380587593330981982445756),(1763,70124818818631641123307656),(1764,88255274414892394825711620),(1765,9334908288592877379738),(1766,454899300049461268),(1767,74357793388417197140197542),(1768,4058747622506346389541),(1769,1819484489450373164),(1770,626473226597592430477972045996),(1771,633898145016036473604085645471),(1772,900802948266795140),(1773,633901773564567401644704571412),(1774,74357498236005667501957255),(1775,106115691372716),(1776,74356059178275094828253334),(1777,5192923329041194570895914067009712),(1778,77380587593330981445533873),(1779,1783457341564592145),(1780,4169419074803425943564),(1781,490917101146767368),(1782,77380587593332631719747760),(1783,1085498917339480236),(1784,9335083949869669654692),(1785,59847953106111429574983815),(1786,3763586205431351590988),(1787,139103053717710),(1788,1783487578738401321),(1789,13429788191944442880044),(1790,5192923330552536312854939442839735),(1791,222105442885678),(1792,9445818463007429484711),(1793,77380144848956864553672879),(1794,5192893616968946859784893688610984),(1795,9664471073),(1796,1035923583082487951),(1797,941292458858586129),(1798,7379346187967034589225),(1799,626473529050466816413817823404),(1800,5192923327529889708908190853595304),(1801,76473745654667421163258044),(1802,77380587633869427754893521),(1803,42041541452770861791971978035911262340),(1804,42041541452770861791971978035911262343),(1805,77380144830941916288123055),(1807,9335137992517052784785),(1808,1040433780786299047),(1809,9335083949870810767524),(1810,5192923329041268353362563037552806),(1811,1031444175731146949),(1812,38552297659139003187809657206296092680),(1813,7342659926432953974919),(1814,8523251547150365376551),(1815,5192923328738557202032800893763729),(1816,7674732831760427630725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695793,get4 s2695793 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695793 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99412d8d690f49 0x105e08d81231b3a 0xfec15f86d107e5 0x35bc14086a5041a) (w 0x1ef420b83b70e8a 0x115c3e687d10ede 0x48c1d881e308c2 0x4942d48e2f0242)) (q (w 0x20642d680d3019a 0x202400c80cb1056 0x20940a583b502aa 0x2aaa0f1c0ed1042) (w 0x33740eb846b041a 0x298c4998a2514f6 0xec641584371012 0x1ec433d8773186d))) (q (q (w 0x6f4043824f0eca 0x57453783cf0f0e 0xec404b8a8104f2 0x1c842e58817093e) (w 0x78c40e83a70ea6 0x16a40a581330e26 0x20642d680d3019a 0x208441285911056)) (q (w 0x32ca0f1c01901da 0x2574077826904b6 0x18421dbcbf917ea 0x1b5436e861b03b6) (w 0xdb43118cd083b7 0x76c39d87f1195a 0x12441d888170c7e 0x164438984c90926)))) (q (q (q (w 0x127c3a980ed1042 0x1e1c23887b083b7 0x146c0ae864907c6 0x1c2c27980970e6e) (w 0x4cc0ed845f09c2 0x1d4c2e5849f086e 0x20942c8814b103a 0x146a04bc0ed1042)) (q (w 0x576239847717ee 0x20743a985cb012e 0x17dc0f1881b076e 0x16a409081230296) (w 0x16b406980cd024a 0x20942c8882b1032 0x6406580ed1042 0x223c1058826812f))) (q (q (w 0x20243d381610e8a 0x99412d8385102e 0x24b41de826904da 0x16b421b851d06b2) (w 0x209440c80971056 0x1e8c3cb87fc8243 0xd2c1ab826904b6 0x206c1c583bd077e)) (q (w 0x20ac40c85f70242 0x2b1c39b4097812e 0x6f4576870b0cf6 0x13441e78a6f08be) (w 0xec454082790992 0x164438985cb093e 0x20ac2d680ed1042 0x205c1d3875302c6))))) (q (q (q (q (w 0x34c06685a90e42 0x1c2c0ed845e8243 0x16445e0873b08ee 0x78e3a980ed1042) (w 0x41c023808f013d 0x159c0a3851b021a 0x117c043870b09e6 0x10dc28e81db09c2)) (q (w 0xf3c1e18a6f06ea 0x1d4c0b185cb03c6 0x82e07688210b22 0x82c270828507bd) (w 0xdb40ae88b703b6 0x16442e581e306ea 0x58c21b80ed1042 0x34c2d685a90ea6))) (q (q (w 0x25c40e8121019a 0x209440c80190196 0x3b441088251b42 0x4860a58c76812f) (w 0x1db402fc05f1c51 0x98c40b87a50c52 0x172c404849f04ce 0x5763a7859117aa)) (q (w 0x18a43b684ad00bd 0x98c40b87a511c2 0x5740b0880904ce 0xef41e0838d070a) (w 0x3b441085910242 0x3341ac85a90b5a 0x206400c80cb01a6 0x249c0e581ac80bf)))) (q (q (q (w 0x1e541ac8d9d057e 0x25741c5829f0eca 0x2fe407780e901a6 0x642fb805f1036) (w 0x127c66e405f9032 0x16445ea85cb1266 0x10dc3a780ed1042 0x33441385a90b5a)) (q (w 0x1c8440b8db701a6 0x20842c888190032 0x32220aec16301da 0xf7c01a83251332) (w 0xdd435c8b6d116e 0x1cdc5e8851b021e 0x1c2c27985670e76 0x1d3c2e584cf08be))) (q (q (w 0x5742c88163155a 0x147421b805f103a 0x3b441080190196 0x208441280971b42) (w 0x19546af401981da 0x37e425586ab0d52 0x642fd405f8fa2 0x9a460240198b46)) (q (w 0x664b98018812f 0x25620aec06103a5 0x202a0edc3990336 0x1db20f1c26904da) (w 0xac44e2420b80c2 0x33f4186873b0e6e 0x16624d805884c7 0x2a24323842f1c4d)))))) (q (q (q (q (q (w 0x186a13cc70b18a2 0x2b1202cc42f00b2 0x221c0ff43b181de 0x1f9c0658a82876f) (w 0x19ac6eb43cf946e 0xfce39d873f0e1a 0x37fc06680d30ed9 0x1b8438683b6882f)) (q (w 0xede39f873b0ce2 0x31ca238c29f14f9 0xa8c57444d181a6 0x187439646b9858e) (w 0x14642f9472d8cc6 0x7e40fd83b28a33 0x146c0058b6c8767 0x365205ec0bd056e))) (q (q (w 0x1b7451d47738642 0x1ff628985ec8f0f 0x2e241fc870b1c4d 0x389c3858b8887f3) (w 0x2edc5d4868d0a26 0x245b6480b8cc6 0x25ce6468842908f 0x192428d83e31305)) (q (w 0x31345c249838dbe 0xf3c53e86df0d9e 0x1cea1e7c1710b22 0xf3c1a48bc11306) (w 0xf3e2c88a370196 0x260e28d80cb1a5d 0x267e2f989430a35 0x131c360869114dd)))) (q (q (q (w 0x2c624e2c36d16aa 0x2b161b68a6f16aa 0x2ab2574c1a314b9 0x117c576c5b1066a) (w 0x2f0433488ed0e16 0x201a58cc59106e6 0x29bc66d4b6d8396 0x1f9460181fe97ef)) (q (w 0x198c36e870d0f42 0x6d40714c038c6a 0x10cc37486f70c52 0x2c00485cd056e) (w 0x146c1f1840b0bbe 0x19241a482c10196 0x1c2c2798b850e76 0x102e0fe859108b6))) (q (q (w 0x117c33484cf0d81 0x102e1468a050816 0x1ab43dc853f0179 0x1c2c2798b850dd2) (w 0x322c40f40bd8b22 0x2afc31e86ad9052 0x175437b80bd08be 0x102c33d868f0492)) (q (w 0x7f4146851d053e 0x209c172859117ee 0x376464f40bd9032 0x6c447c863d13ea) (w 0x1c845408ddf0a06 0x102e0fc828d062a 0x2fdc20580bd1035 0xde205ec51d0b22))))) (q (q (q (q (w 0x2e1439d833b0cd6 0x164438584f30ace 0xfe660183f886f3 0x186a205cd03028d) (w 0x6fe34981bf085e 0x23b40c386e105b5 0x184a2b3c3730636 0x36d22eac3dd184e)) (q (w 0x1b745f446f7861e 0x2e2445a88db0c2a 0x1b0230ac6310cc6 0x24cc0eb46998d32) (w 0x323455e47219026 0x22d66cb8c328f73 0x1e92502c27b14dd 0x20a25f4c76d0726))) (q (q (w 0x301615c8c038032 0x30ce0fc827d16fd 0x16f2626cd171985 0x12a6254857b8af6) (w 0xe1c63bc253077d 0xdcc54e4387989a 0x1d146e88806989b 0x173c1e083bd070a)) (q (w 0x130e31384c2900f 0x146a63bc38d18ed 0x2072644ca7505b2 0x85c1494c9f86e6) (w 0x330e0e08c2c9967 0x3c668c1bf08bd 0x33160d18cc499b7 0x331266ec3811511)))) (q (q (q (w 0x9940414d038cfa 0x15ea041c3c1077a 0x1ae43f344af895e 0x2a422bdc17114fa) (w 0x74235cc06307de 0x21c6194d5f82e6 0xd7412e83c09867 0x365633d86be9ad3)) (q (w 0x17cc2fa85d30c89 0x75c1f1864902d2 0x9ac0328a450d56 0x29fc68b4a45886e) (w 0x1e9a041c7cd0106 0x3a46be4d9784ca 0x110400b83fa81d3 0x33448a4d7d888a))) (q (q (w 0x37461ac83bc9b6b 0x23e40db88e70841 0x239e45583110606 0x16c440a8bdf15f1) (w 0x239e455831111ce 0x2f7a6ebc40f0c09 0x38044874bdf9086 0x11dc23985ec9bb3)) (q (w 0x9dc70d447389ba 0xf3c40c4df98f72 0x386e4318817104e 0x1a2c70d8b191039) (w 0x209a58cc5a310c6 0xf3e3a78817079e 0x206c4148ae9104d 0x1a2a70ec81f102e))))))) (q (q (q (q (q (q (w 0x387670e8e298a7e 0x20a21e7c3cf1031 0x14fc40c881f1b46 0x389c4cf4da38d16) (w 0x21341ba899f938a 0x1b743a78bc11b46 0x198c5c286df0e16 0x327c34585911c3a)) (q (w 0x3874331874f1782 0x133c22f49c58d16 0x52c267caad0b96 0x2f041a4838b077a) (w 0x198c5c2870b0e9e 0x1a2c70e881b0b22 0x99c69149c5938a 0x1f6c3de84bf07f6))) (q (q (w 0x111423187b10fa2 0x12fe2d685a90886 0x267a691c76d1a2d 0xdd436e86df0e16) (w 0x20743318c0f17a2 0x1d3c2c885a31c36 0x327c607499f8d16 0x1a2c2c8899f1632)) (q (w 0xf3e1e7868a933f 0x2ab46d1c1611265 0x260c20a84bf1c4e 0x206440f8829102a) (w 0x1d3c34d85a301da 0x16c438586df0bae 0xf3c40b859117a2 0x201a1e7c99f0d16)))) (q (q (q (w 0x2db225fc5a90242 0x12fc09083bf069a 0x8a434385a90e8a 0x1ee42e786ad14ba) (w 0x164440f8829104e 0x1a2c1e7874f133e 0x8f436044bf902e 0x1ee44218cfd0d22)) (q (w 0x201e6468831175a 0x10545568da30885 0x201c40f8829102a 0xf8c2038e27098e) (w 0x1b7c3858c890b62 0x12fc3318c0f17a2 0x1d3c2c889c5079e 0xf3e345853f0d16))) (q (q (w 0x173424f8ac71335 0x34c441344bf8b96 0x300c40f88079056 0xcd425f4983879e) (w 0x20ac33e85b112ae 0x207440f85910b46 0xf3c32289831806 0x207225fc68b0df2)) (q (w 0x1a2c25f89838ea6 0xe040b283dc897f 0x283c3a3825114c6 0x1bfc41588170cfa) (w 0x2fcc1b98bc10c92 0xf3c34584bf0b22 0x5842e544bf9052 0x260c25f881c933f))))) (q (q (q (q (w 0xf3c40344bf8d16 0x16a46a3841a900f 0x193c3268ac30c02 0x21b42e7867d16ce) (w 0xf3c403883910de 0x119c3d8441b897e 0x9943ca8a0f0d52 0xe341c58cbf0356)) (q (w 0x1b1c02088a5070a 0x255c4f386050b52 0x105441f85ad0cfa 0x2b40588130900f) (w 0x83c10880f10b0e 0x1ecc55587830fc2 0x2ff423381a508ae 0x283c4f386050b52))) (q (q (w 0x20ac13485ad0cfa 0x105440385b11a36 0x175c2d180ed0e26 0xf0404c81d681e3) (w 0x1f6c107820d0976 0x119c24487b11556 0x9a42d48a0f17fa 0x3c441c886f0cfa)) (q (w 0x168c389841b0bae 0x1f9a04cc4bf079e 0x26441440f186b2 0x4c61f18a748133) (w 0xc3204cce290131 0x2bb405e421181f6 0x2f62c885a30df2 0x218c05e85470bf5)))) (q (q (q (w 0x1a2c04c881d0b46 0x19f429f86ac817b 0x2f41e7c8271056 0x1d1464540bd8d16) (w 0x1d0429086d28837 0x374225dc5cf1916 0x2adc51e44bf8296 0x151c17484ba8a8f)) (q (w 0x14942ff42e994ba 0xba46d044bb8d8e 0x2f434588270716 0xde63a7837885d3) (w 0xde425f874f099d 0xde62c883b50572 0xde225fc97311cd 0x206429f881f0836))) (q (q (w 0x16442d88815097e 0x264413881b0e9e 0xf3c174868b017a 0xfe45e840bd8d16) (w 0xbac30242e98b22 0x218c17442eb93ce 0xbac20a881e86f3 0xde4415867d0a7e)) (q (w 0x168c04c80bd0d16 0x207431f85fa879f 0x1a2c0e483cf118a 0x255c6d043cf8132) (w 0x20ac33e87470d8e 0x168c3458379079e 0xba21bcc0bd0132 0x12ec45242e98e9e)))))) (q (q (q (q (q (w 0xf3e33e838b17f2 0x9943d88655141d 0x1040d58cbf0f2a 0x10542d689e70c0a) (w 0xe341c2867d0b52 0x207c4ab86c7114a 0x20ac33e83cf0a7e 0x7241bc868b05d2)) (q (w 0x10720d5c0bd0132 0x159a1bcc67d0716 0xde441543cf8ea6 0x16c45ef881486f3) (w 0xc4406d8377001e 0x206c61088ab1066 0x207429f881f06f2 0x16441748819079e))) (q (q (w 0x2f404c81ab0d16 0x126c0a240999052 0x4640cc83810c36 0xabc15682f105de) (w 0x2f636d829d0dca 0x2620d5c3a11381 0xd341de43798032 0x2df417743cf870a)) (q (w 0x2a5417043f99236 0x4841de441b8e7a 0xc9c54e83490716 0x1d3c2c886f905ca) (w 0x2c641da83790d16 0x1b8c3248a788243 0x383c58b8b850b9a 0x172a20ec6f30b22)))) (q (q (q (w 0xc3412788150272 0x202225dc381071e 0x5340aa88151866 0x1ad425d83bd0296) (w 0x12ee3a786690d66 0xf8c40a8e1f1c19 0x186c28d85b1081e 0x1bcc2c886dd0dbe)) (q (w 0x12fe40f81bd0d1e 0x2e1439d83490975 0x205c413841d097e 0x1a3c15586f3191a) (w 0x1d3c3dc8099037a 0x206c1bc868b0b22 0x27fa20ecb190242 0x1bcc6fe80e305aa))) (q (q (w 0x1ee434781c10556 0x27fc66e8b84897f 0xd2416a84bb1986 0x1a3c0e082ab0de6) (w 0x12ee3a784bf0f72 0x30d4385866919a1 0x1ee425d873b0e7e 0x206c379874f001e)) (q (w 0x36c06e8b190242 0xde42c88099083a 0x320428d41218d16 0x1cfc11086df0cea) (w 0x1d4c1b98b1117e6 0x1a2c1bc881d0b22 0xea42ea441d8242 0x5020dfc98d037e))))) (q (q (q (q (w 0x335405b8301009e 0x205419a81bf157a 0xdcc61a873f001e 0x16c45f986d50ea6) (w 0x2642d18bf317da 0x1be4323868b0b22 0x20741bc80dd01b6 0x2af205bc121083a)) (q (w 0x16a414041bf94a2 0x9a41a483bb0782 0x2c3c36f8a828503 0x16b414083018e76) (w 0x75c02d8b68883b 0x2b6c0b48a770e42 0x172468788150502 0x9a42d6841d0b8a))) (q (q (w 0x1be440b88271056 0x48434583790b22 0x6fa20ec0b7076a 0x5cc01041bf927e) (w 0x1d9c0cd8c3f00c6 0x37a402f88e108ae 0xd3409481270b52 0x2fd43db83bf06ba)) (q (w 0x2382010c2690716 0x16a46f486490f26 0xd3409481270e7a 0xeec1df8c510402) (w 0xa0418683811086 0x1bcc15581c101f6 0x343c40a80211036 0x3c13485ad0072)))) (q (q (q (w 0x205c413881f1056 0x36c06e86f90c8e 0x48405b841d0196 0x1a2c1bc85910132) (w 0x842010c68b0a7e 0x287c11b40b78382 0xde434585a3103a 0x7f43dc41218042)) (q (w 0x12c16981ea8423 0x1a3c26380e31856 0x1cec3dc8df90fca 0x323410889990c52) (w 0x2af2140c74f0b22 0xa0436a86dd13b6 0x323410889990c52 0x26428e874f0b22))) (q (q (w 0x84601083790d16 0x385439b84810149 0x23c05242818fe2 0xa0436f8bd30a36) (w 0x9b40a58809010e 0x2fd41de899904a2 0xd241bb836f127e 0x209c41585910602)) (q (w 0x1a440442818716 0x2fd4128826d03ce 0xb661a482d905aa 0x504230814b0105) (w 0x14421785a908be 0x1c2c5448bed00aa 0x3c0dd82d90e76 0x205414080db01ba)))))))) (q (q (q (q (q (q (q (w 0x164404c85b10716 0x20ac2d681210042 0xa0610883790d16 0x2ddc40a80db1755) (w 0x206c51588ab0b62 0xde404c87130502 0x23c28d42818042 0x171400780a509ea)) (q (w 0xb4c0f7406f80de 0x1a4037408f83d6 0x1bc2e280a680df 0x9b40a58809010e) (w 0x24fc5fa83bd04a2 0xe2c2c8834906ee 0x11dc24080a880df 0x228c20d873d1162))) (q (q (w 0xe2c1fc426d98a2 0x1b3c44d82e08603 0x223c34f8301053a 0xf3c0fb87a70f2a) (w 0xef453f83bf040a 0x209c0e480990bee 0x16c440a806f0b5a 0xe2c40f82111056)) (q (w 0xde401081210502 0x2ce46cb43f98d16 0x106e3c9888f0d4a 0x19ec13688a303b9) (w 0x314439e86490836 0x12ac2d488e083bb 0x2fd4355835d069a 0x443cd426d8f26)))) (q (q (q (w 0xbbc180800f01de 0x1edc2fb829d055e 0x19243c988470716 0x264373851b154a) (w 0x7241bc868b0b22 0x2022008c1210042 0x31440ee873d170e 0x164404c801103c2)) (q (w 0x205403785ad104e 0x207c108882b0b62 0x8409082810716 0xfe40a5868b06f2) (w 0xa740ec82e08023 0x6640da891b0842 0x20ac40a806f0022 0x841bc868b0132))) (q (q (w 0x4842d882810422 0xc0434f8b148023 0x1db43ca888f07de 0x81468b81f70f4e) (w 0xef453f83bf079e 0x1be2d6838b0f6e 0x1cf469986ff015d 0x9b41a686490b52)) (q (w 0x253a077c38b17ea 0x21407782510b8a 0x1bc0aa880900d2 0x16b401c81bb05b2) (w 0x207c4158815001e 0x4406d80dd104e 0x164404c85f70b62 0x840e483790d16))))) (q (q (q (q (w 0x4609082810422 0x1c4c40d85b116ed 0x1be008802106f2 0x3c51580fb0bf5) (w 0x1bc06d80dd1036 0x841bc80990022 0x1cf2008c68b0a7e 0x8637086e717c2)) (q (w 0x1be39e85eb05c1 0x75c0cd80631a45 0x2cf2042cbf503a2 0x1a2c1bc8591193e) (w 0x8416e40ef8022 0x260c077402195b6 0x336c0ff40ef8d16 0x1c34385866f0ce2))) (q (q (w 0xdcc5f9873f0daa 0x36c06e881d0ea6 0xde42c885d301de 0x3be04c80110d16) (w 0x17ca090c4070be5 0xe0462282790e4a 0x198c70086d683b3 0x7762e98bd10c3a)) (q (w 0x205c415826917e9 0x1d3c0ee41e181de 0x2641a4893f03c2 0x1a2c1bc85910022) (w 0xb94193802103c3 0xed41bc85910df2 0x86008868b01de 0x101c28d8cd30289)))) (q (q (q (w 0x221c07a80fb001e 0x20540a58381011a 0xaac68783c10776 0x20ac40d82690de6) (w 0xde440b85d30a3a 0x44345859103ba 0xd2401080ef0132 0x2361bc893f06de)) (q (w 0x2052090c1910241 0x343c00781dd91e2 0x9a437982ab13a2 0x442e9882b1036) (w 0x48404c8379102e 0x2343a787310e4e 0x3bc1bc85d3127e 0x8404c80110d16))) (q (q (w 0x3c2d881dc811b 0xf43ca87650156 0xf640d85f70452 0x1cf432485e719b1) (w 0x66401e81ff0e1a 0x75c0e8806300c2 0x206c13486f30556 0x303c04c85d31056)) (q (w 0x64440b81690b22 0xf61bc8011031a 0x1be4010808d15b6 0x1a2c07783b506f2) (w 0x5a4605826c8043 0xe413485ad010a 0x1edc40b800f1056 0xc9c0f08c0f0716)))))) (q (q (q (q (q (w 0x442c886f905ca 0xde401080dd01b6 0x21634580ef076a 0x1bcc0de8a5519d9) (w 0xb5449f881b001e 0x26400885d305a2 0x2361bc80dd01b6 0x3ec1db81d90619)) (q (w 0x7041348d0f102a 0x3c41586f30556 0x1be440b881b007a 0x303c06e80db0ba6) (w 0xde40108085011a 0x442c880ef0132 0x22fa010c81f0d16 0x90c0f5403d80b6))) (q (q (w 0x26640ff8a3f1146 0x23c01e8b7e810b 0xeec4048251010e 0xef440a814b02aa) (w 0xf8c1a4838b0b62 0x1e841b789990fba 0x24fc40d85d30c46 0xab4042800e807b)) (q (w 0x1ba042c6db055e 0x16446108cab007a 0x21434580ef1c46 0x1e841bc81870fba) (w 0x174c010862318c6 0x1ba2037c0990022 0x17bc395803d0de6 0x188c3d08187010a)))) (q (q (q (w 0x1a40f5403d8ba6 0xeec0aa82511012 0x32546544085877a 0x1e540d682f30a4a) (w 0x2141ae834d03ee 0x724415838b0f26 0x188c2fb8039030e 0x206c0dd87dd07c6)) (q (w 0x1444007803d1066 0x318c174806f01b6 0x17bc3248e230fba 0xde431185d3030e) (w 0x264008868b0042 0x46714881f01de 0x44010c5411059 0x2382037c68b007b))) (q (q (w 0xfac5ad4085870a 0x23e0b88bba811b 0x29c204cc0dd14a5 0x138c29840ef8d1a) (w 0x77618b8aae83b3 0x202a0f0c9250a0d 0x540e841eb8e92 0x90e1b089128423)) (q (w 0x2de2136c19b1aad 0x15cc3e842798c92 0x27fc21942818ece 0x185c184868d0a5a) (w 0x69c4fd42d18c26 0x184402b81c285b3 0x291c53342e98c26 0x2082180ca4d142a))))) (q (q (q (q (w 0xde607683278022 0x20821dbc0ed1045 0x92c1d743cf8a66 0x44c19d873a875f) (w 0x7fa20dc70b07f3 0x1cea20ecddf164e 0x14c421a841d06ea 0x340608111018a)) (q (w 0x162c22e81630836 0x13dc38586f51206 0x1cfa217c7530a72 0x107425dc66b06ea) (w 0x4440628531086a 0x138420d800d0182 0x13dc37a845b08ba 0x31420e84348183))) (q (q (w 0x31622e800d0222 0x314089833b1619 0x116c2968cad1bbe 0x3045ea870b0dea) (w 0x1d4c48185390b96 0x3e41fc40c18b16 0x240c38580c10a62 0x1d4c2c584f70dea)) (q (w 0x21c1428dba8183 0x22847128c10818b 0x10d406284e10126 0x3fc0a3853100a2) (w 0x116c22e810f074e 0x240c06084f70dea 0x162c3a985cb0a72 0x20b2028c823085e)))) (q (q (q (w 0x144049c0ed0f96 0x208a028c05106f2 0xf441040c186f2 0x1b5405c8a34807b) (w 0xa543b483050606 0x6346ef83d91bca 0xc415583730ea6 0xc3c5408b03160e)) (q (w 0xf41e788228063 0x3162998822807b 0x2cdc6d780f91bc1 0x44637a83150556) (w 0xc1c06483a1022d 0x1bd415984f901f2 0xf1447c8a6e8227 0xfac511433b862a))) (q (q (w 0x333403b81ee86f3 0x106e1f58b0487f3 0xf2446a83d11b95 0x207c1bc88268793) (w 0x89c02d80730ce2 0x8e0c0802303ce 0xde633e8d7b0e8d 0x8c0cc81b91052)) (q (w 0xc541ec83811bbe 0x170c39d40239056 0x404471833b0dc2 0xcee3a98779062a) (w 0x1cfa1e8c4970d81 0x1d4c3bc8c6f0b86 0xf2454088090046 0x3c3a98779022a))))))) (q (q (q (q (q (q (w 0x44407081130676 0xed4509803d09fe 0x8e02883150e26 0x29ac5118db11459) (w 0x16c0398029103e 0x20ac162816903ce 0x106c41442c59012 0x18d4314881f104e)) (q (w 0xa7432482c50c7a 0x170c1828ccd199e 0xd241e28a6f0362 0x2a043ec86f50046) (w 0x1de408a83c91032 0x44c19d800f0ea6 0xf427f811101c2 0xc5438983b51426))) (q (q (w 0xf4076882300a2 0x3861db803c8047 0x384088c53b1059 0x8c187862a8227) (w 0x205c6748826858b 0xf416288190fb2 0x2062162c5690046 0x1f6440b8827146e)) (q (w 0xb1437b803d0ea6 0xbf464d42c58046 0x1b7c2988a2d0c36 0x1cfc61a873b0c92) (w 0x388430d433b8dea 0x192451643c58ba6 0xdd41e286451c22 0x124c248833b06da)))) (q (q (q (w 0x1d4c55685cb093e 0xb14018853b0dea 0x237a19dc0e10046 0xf264158a6314d6) (w 0xf243318ac5181d 0x171c3a988171052 0x29ac52243c982ca 0x205c40f88091056)) (q (w 0x5941e48db7083b 0xc4070853b0676 0x4c219dc023058a 0xd241638a9702d2) (w 0x1f6422f866f0e7e 0xc402887530676 0x206401e8023058a 0x4c601182c50062))) (q (q (w 0x8c16280311031 0x180445a88288677 0x75412b822f1056 0x1f340308dff033a) (w 0x1b342738a8f0582 0x142c28383e50da2 0x117c242898b02de 0x13fc3a98817103e)) (q (w 0x15a42c987d90676 0x14416280310262 0x38429c803d0046 0xc6248845e8047) (w 0xd24028c0d71229 0xd7c1a78ca88263 0x174c30f8610833b 0xdd445b42c58dd6))))) (q (q (q (q (w 0xf261d3855a8677 0x42e386836d0215 0x10be0fd81fd0529 0x238225fc3651079) (w 0x15b422b44cf8b0a 0x96412d84bc89c3 0xacc07c80c884b3 0x12dc52240c989f2)) (q (w 0x1e9c3fc8660896f 0x144630f85f0897b 0x6f4147824b1971 0xac45aa455b83f2) (w 0x16461ad83ba8b0f 0x171618c862d1819 0x17d22eac0291275 0xb040b486cb04f2))) (q (q (w 0x21d213cc35b058e 0x34da2f5c0ed0022 0x742315c08f0d9a 0x18fe0b68aff040e) (w 0x119232ac6631749 0x1f8c2da446588d2 0x121c20984408cc3 0x1ace33785f28d5b)) (q (w 0x2a5a35ac6870cc1 0x361236bc35901ae 0x1b8e14f80d101b2 0x364a37bc48d11c1) (w 0x10643b3472781a2 0x6a420c86048e83 0x1e4e27485068353 0x2e044f3479581a2)))) (q (q (q (w 0x141a3d0c67d16c6 0x1ea413747b1934e 0x1ece1c98b388f53 0x1f6e1f286511131) (w 0x1f763008b6f0bfd 0x33ca382c7051351 0x261c5fa47e18736 0x10ca3f1c7010716)) (q (w 0x23fc2ef47e59b82 0xd2428586cd0ad2 0xe9c18647f19a6e 0x1f6a403c6f501fe) (w 0x92434b47db8afe 0x1f72405c6170c22 0xaf438a48398f8e 0x1c561f58d370bca))) (q (q (w 0xd541b48cbb11c1 0x20f650d85850ae6 0x117a41fc6c90a4d 0x174c21586e90aca) (w 0x17c430e8bfa908f 0x644090830f15b6 0x30841558a53080e 0x13d41a148638ba6)) (q (w 0x14e440f486d9886 0x1a0c5fe84a110df 0x20742b885810fa2 0x221e41280031046) (w 0x1e9c5de83690e35 0x226e3648988911f 0x1c044a68cd71079 0x226c38c483d8c96)))))) (q (q (q (q (q (w 0x22862c18b589137 0x275a458c9cd14f9 0x5441e0415b82b6 0x230c28248b584ce) (w 0xda42b984ce917f 0x10843af44cf86aa 0x3be21580ee91bf 0x27a471c1a3138d)) (q (w 0x2e9a24ac0a9092a 0x1bbc18b88e78eae 0x23e633285ec91e3 0x1a5a47fc2691981) (w 0x1e74617490383f2 0x81c1e0479d9872 0x174c3f64925841e 0x253e0ab897e9277))) (q (q (w 0x142428383e31bb5 0x14462e9851092af 0xb1a4b9c37317f5 0x2f8a4bfc2050406) (w 0x18642de415182a2 0x19b46b346198aea 0xf841a4871a9307 0x1c043258cfb04a2)) (q (w 0x26361268094930f 0x2d4a4ccc58318fd 0x20e43d149c18f8e 0x271632489629073) (w 0x32e2269c4d31bd9 0x156e296855b1402 0x2bfa09ac1350cc1 0x27363278a0f0406)))) (q (q (q (w 0x17bc2f8847b0ba9 0x31c1a145d58312 0x275e152826c818f 0x34222c3c58707b1) (w 0x284e35181f90c92 0x772511c4b30d45 0x1f720eec6ef01fe 0x98435549c19382)) (q (w 0x184c02b87e49457 0x151430f85d3058a 0x159438840578dd6 0x1e3a162c3430dd2) (w 0x37923c7c6f50742 0x3ba3f2c27b14de 0x199419840ef8de2 0x28d60fe82b6945b))) (q (q (w 0x291e07f86f50a61 0x2632526c5130e79 0x1ef46be498d8936 0x284633e8a1094a3) (w 0x1f9252ecafb16e9 0xbfc29847e58ea2 0x92430b42ff8dce 0x1bc421385d30c42)) (q (w 0x3ba34ac6950d2e 0x108c22140ef8c3a 0x111c01f842294cf 0x188c67144238882) (w 0x16bc2824a718ba6 0xacc07c830894eb 0x36043a34a778dea 0x2a0610283be94f3))))) (q (q (q (q (w 0x2c6a086c10d1551 0x92c34b4a83880e 0xbc23e84089513 0x25864b08d36952b) (w 0x3a54ec3eb0c96 0x2a9605c8025008e 0x1fae19c82170fd5 0x13ae27584ed1269)) (q (w 0x2aa640b84b71055 0x356c115825f1aa1 0x19240e981d7122e 0xf8c2f8833102d2) (w 0x111422184ad0946 0x2302251c61d0ba6 0x1e9c292851f05ce 0x206c33d87b3119e))) (q (q (w 0x209c0cc893b01c6 0x16a46a542e7881e 0x127c25686c30cf6 0x19241f18917088e) (w 0x74c0b48ba50be2 0x97c40e875b05ce 0x174c128826704aa 0x95620888270c3a)) (q (w 0x7fc713885d1029 0x1a3433385130b62 0x17c436a86d90d1e 0x5a430b80e3174a) (w 0x9540ea81d70332 0x174c30e84a3081e 0x20244138aa91266 0x20b4008882f102e)))) (q (q (q (w 0x14fc40f85331046 0x5c1fb42558a82 0x1bcc2148ddc802f 0xb9e5a0845e84bf) (w 0x146c23f86770abe 0x36c4e885ed031a 0x1bcc1ff89af09ea 0x174c12f8db3001e)) (q (w 0x220454d8bda87ef 0x32c4208269119a 0xb84419889310d2 0x19241128667156a) (w 0x6342f885ef07c6 0xfdc43e82ab0ba6 0x2a2430943f78c42 0x1bcc2b182dd05f2))) (q (q (w 0xbf43b844118556 0x312a251c2ab05ba 0xfde2e9818d07ee 0x281c256c24b0619) (w 0x104236cc6f3037a 0xce422f843314da 0x1bcc3f6830d092e 0x1b7c00682ab0ba6)) (q (w 0x30c05f84f909ea 0xbe416e441189f6 0x19da420c2ab0672 0x11ec20482e785ce) (w 0xdbc16985f10bde 0x174c379856314b2 0x13d436f81fb0016 0x13ee27d80c309f2))))))))) (q (q (q (q (q (q (q (q (w 0x13ec42084110c25 0x10462e986f3017e 0x3e422f8a6d0865 0x184c18684971402) (w 0xd04387800d0fda 0x174c15584110dd2 0xb9a27dc1fd0de6 0x28842f885ef08f6)) (q (w 0x36c05c8a5905ae 0x1c3c1a084fb0946 0x1ba41a1870d067a 0x174c37981fb0822) (w 0xd8442f42e78556 0x1bfc38d87190b06 0x36c05f83f70dd2 0x192411282e1156a))) (q (q (w 0x7fc0c68c530bde 0xaac2e986f3037a 0x2a2205fc2e70016 0x7fc16b85ef0cce) (w 0x2e436c830d0612 0x1fb424b82e70556 0x1bcc2e980bf0c26 0x17bc11282e087ef)) (q (w 0x1c2c22f4411831a 0x112c49c44a392a2 0x1ba4251871108b6 0x1b6407c80c30866) (w 0xfdc20881ff13b6 0x2fc3f68613092e 0x174c379800d05ce 0x288452940bf8556)))) (q (q (q (w 0x2082061c1911b66 0x97c00742e78006 0x10442f880331442 0x2fc15585d3031a) (w 0x1046189854a87ef 0x97c0e087ed13fe 0x3c15585d30de6 0x104406144a3817e)) (q (w 0xaac2e984a31b66 0x389c47c845e8187 0xc341a086e909e6 0xaac307843300aa) (w 0x174c58b8b9d03fe 0x104634686f30186 0x704251c191001d 0x152e4e4800e89f7))) (q (q (w 0x185c27dc1c109f6 0x30c2e980bf0822 0x6442a544118de6 0x13ec309454b801e) (w 0x1bcc06180bf0ba6 0x15436c8a0089f7 0x174c2a581c10fda 0x13ec06180bf0556)) (q (w 0x97c6d9800e8187 0x174c27d80c30822 0x2fc2a540c3817e 0x10c46ee44118ba6) (w 0x1a3433b44fb8de6 0xb842f7845f06de 0x3c0198b23080a 0x128c2f8454b8ba6))))) (q (q (q (q (w 0xfdc0ff89230a96 0x1bcc30b8611037a 0x13ec20880bf0556 0x19da2a5c5d30186) (w 0x1ba40de89db0e56 0x117c49184f703fe 0x17bc510840505c2 0xfdc00781910be2)) (q (w 0x104405f82ab0de6 0x10ac21385d309f6 0x1c4205fc0c30a96 0x30e22d83410cde) (w 0xb5c42181170ee1 0x3221fbc5f3031a 0x1874415441185ae 0x13dc4ba454b817e))) (q (q (w 0x117c20286b28ac7 0x221c5a146b38322 0x18c03089350ece 0x110425084b3102e) (w 0xf8c416881f0886 0x19bc1a083f70156 0x117c1878c110dd2 0x3c53b80f909f2)) (q (w 0x174c37985630d66 0x188c30f86210556 0x10c405f860b081e 0x20ba1a0c54b0856) (w 0x20721fbc6490e36 0x1cae41786d986c2 0x101437f85f307ee 0x14bc00786e90322)))) (q (q (q (w 0xc14186830f01f2 0x182c15585d30de6 0xfde1a08431017e 0x1ba2297c8490839) (w 0x174c37980c30a52 0x17ca294c3f70556 0x1ba23b8c191080a 0x1dc400784f916f6)) (q (w 0xaac2e986f30a52 0xfdc1a0845b0862 0xcc5fd85f287ef 0x339c0c88a531516) (w 0xaac2e986f314ee 0x116e05f860b0c3a 0x14a60a583bd1039 0x127c3b8c441103d))) (q (q (w 0x1d741a485290b96 0x14a6187854f0702 0x1dc424f80a30839 0xdf40fc8217012a) (w 0xb842af8529165e 0x2a5401480330dd2 0x17cc49184f707c6 0x174c379819108be)) (q (w 0x187c30e86210556 0x2fc305840f0c46 0x116c187842b0862 0x17ca04ac34107ee) (w 0x102427c88470822 0x174c3798095001e 0x10c405f86210556 0x2561a083f708b6)))))) (q (q (q (q (q (w 0x1ba437f8d4d105d 0x254324845f09ee 0xaac2e986f307ee 0x25641083410856) (w 0x27fc18483a70209 0xaac379830f185a 0xfde00188228683 0x187c4164411905a)) (q (w 0x208404a80bf07ee 0xc3402a8af8812b 0xaac0c8818d1086 0x23945258c2c88b7) (w 0xd06155830f0682 0xeb41dd82691715 0x4dc40a43ad8702 0x153209bc3bb0782))) (q (q (w 0x3d408c814502c2 0x93c1288299026e 0x154219845d0932 0xaac0fe83ad061a) (w 0x181c311861f0c42 0x182c37980950682 0xd242a580bf0c3a 0x78c11180a28533)) (q (w 0x3d419e813703fe 0x218c007807913a2 0x10cc22c84990922 0xc1418682d500aa) (w 0x187c31082ab0ba6 0xd0465983490a96 0x188c30586f3012a 0x2fc30e8299127e)))) (q (q (q (w 0xa661348816826f 0xd2409b83810776 0x4de2a580bf0c46 0x152c05f86230531) (w 0xb5604088488533 0x1534390851b0b86 0x5a42f4818d1366 0x116424882e110c6)) (q (w 0x149c219891109c6 0x187c15580e500aa 0x205c0088341081e 0x18743058095026e) (w 0x4de05f86210c46 0xe041dd8361105d 0xaac0088137061a 0x25437980bf0c16))) (q (q (w 0x2fc30f882d0532 0x182c1a0881d1046 0x117a09bc095017e 0x2a0c090855f08fe) (w 0x17cc22d81168533 0x211c2b284030186 0x3e4621886d1822 0x24443748299001e)) (q (w 0x4dc218842b09e2 0x174c379860b012a 0x14c204ac0bf0556 0x13c404a80c381f2) (w 0x11fc5fd41178de6 0x64409082e10e52 0x40429841379506 0x37409b42998de6))))) (q (q (q (q (w 0x4dc08b800e826f 0x1bcc27886e90532 0x2fc30e82ab0ba6 0xddc1704117812a) (w 0x6f42564137831a 0xaac37981ff078a 0x4dc3884299812a 0x310c43685650532)) (q (w 0x1bcc4e880db0556 0x22d440443418ba6 0xeb640b881d102a 0x269422dca550789) (w 0xc3c57589b506d6 0x11fe04a82ab0de6 0x26d419e845b03fd 0x36c04a82ab11ca))) (q (q (w 0x12b62e986f313a2 0x1c2c27bce2308bd 0x186c0ff869306fa 0x36c23f809505fa) (w 0x1bcc4e8833d0682 0x14a625682d30ba6 0x85c1118b6b0145 0x2c03c852903f2)) (q (w 0x12b417e861b131a 0x3404a85d30de6 0x3d406d847f075a 0x188430e86230682) (w 0x16fc16a4217817e 0x146c2a685c30b1e 0x85c17085e9031a 0x187c30e82ab075a)))) (q (q (q (w 0x1e407a84f5022e 0x188400686230682 0x36c23f800b017e 0x16fc040852e842f) (w 0x146c2a685c30b1e 0xd2417085e9031a 0x187c30e82ab042e 0x188c03c84f5022e)) (q (w 0x2c05f8621001a 0x1a5a06dc0db08fe 0x186c10bc71108ba 0x894090800f0382) (w 0x7e40fd818d05c2 0x187415585d30de6 0x88e06d8095017e 0x146c2f4837d05c1))) (q (q (w 0x174c15586e916ca 0x952112c0bf0de6 0x146c2a685c316fe 0xb8422c849b0bd2) (w 0xcf4149869716d6 0x175c30d822503fa 0x1874311861f0c42 0x1ba408b8095017e)) (q (w 0x89637985d30556 0xf1419e84a305c1 0x88c11286090382 0x1ba406d8095017e) (w 0x88e37985d30556 0x389c22f85950a35 0x4dc1e281ff0d26 0x254111870b0e1a))))))) (q (q (q (q (q (q (w 0x1bcc2e982ab0dd2 0xb4c27b837c8447 0x165439e422589e6 0xe3c467882e84ab) (w 0x95416ac815103a 0x179c00780fb08be 0x1a4c11282e10322 0xa640ff867b14aa)) (q (w 0xaac2e986f3078a 0x1b7c06d8095017e 0x208a112c22309e6 0x205408b82558b62) (w 0x2de37980b68683 0xdf640b89851055 0x6641be891710d1 0x116435986f3061a))) (q (q (w 0xb841a4864909e6 0x644240803700b6 0x2dc00781210c46 0x187411180db0556) (w 0xde05f84030ba6 0x1874111c1fd0d2d 0x174c379861b08b2 0x8921bec0bf012a)) (q (w 0x2fc30e837d1206 0x1bcc30d847f08b2 0x19ca1bec0950ba6 0x70455143ad831a) (w 0x25405f861d0de6 0xeb411281fd08b2 0xf1623f85d30806 0x210c01b82fd06f9)))) (q (q (q (w 0xf140078a530682 0xeb406d82ab08fe 0xb5201bc5d30806 0x295418782d71c46) (w 0x88c14c81ff01f6 0x3c0e0861b0cf6 0xaac379803701ba 0x36c04a80bf0c3a)) (q (w 0x174c20183ad08b2 0x26940c68ab4806f 0x2dc2fd42239bbe 0x4441788cf0702) (w 0x2fc30f882d1046 0x70430d867b022e 0x1bcc2e982ab012a 0x19c41b78224816f))) (q (q (w 0x484431847f05c2 0x2dc00780dd0322 0x187c15585d3006e 0x88a01bc0db017e) (w 0xaac1878cc314aa 0x174c37981c10c36 0x91411140b7812a 0x36e18786f314b2)) (q (w 0xdac4d2837108b5 0x36c05c800f1516 0x1bcc187847f016e 0x292205bc0950556) (w 0xb1406440db8202 0xaac379882309f2 0xfda064c5d30006 0xaac529800f0202))))) (q (q (q (q (w 0x4860808822822f 0x3fc4c68e310839 0xd244bd814b0822 0x3c0c882e10be6) (w 0x1a9424f86490242 0xbf430d867b17fa 0xaac2e986f3022e 0x9a400180950c42)) (q (w 0x188c2a5861d0c3e 0x1c1208bc0c9017e 0xb841a4882f0b06 0xc32090c2ab0ba6) (w 0x164112c61b1512 0x744007805b0332 0x1bcc0b4819103ae 0x2fc30e82ab0ba6))) (q (q (w 0x32408b8121012a 0x188c40b854b04d2 0x16601b8821017e 0x20bc2c183610f61) (w 0x16401b88210196 0x187c41680b7103a 0xbf466f4059817e 0x23440ff40c9837a)) (q (w 0xbec08a85f30ce2 0x24fc17082db0066 0x1acc064861b0d26 0x40407f800f0322) (w 0xaac2e986f30ac6 0x2082019c059012a 0xdc01980c9876e 0x3e4064403380b2)))) (q (q (q (w 0xce02c80370066 0xcc06484f90a61 0x1bcc02c8095006e 0x3c0e08224822f) (w 0xcc06485630d66 0x2fc30e8095006e 0x1bcc2e982ab00b2 0x6346f84121822e)) (q (w 0x1ce42e0873c844b 0x107401580a2858b 0xb8414980df004a 0x24fc16285e70ce2) (w 0xaac349849b0926 0x1bcc29886df022e 0x16401980c90242 0x187430f8037016e))) (q (q (w 0x2fc31180950c42 0x754409880c85ab 0x132405142fb9266 0xbec40b43418112) (w 0x941a381150682 0xbe414c82930056 0x644545867105c2 0x70449f800f058a)) (q (w 0xb5430d8199037a 0x3242b185310dbe 0x25401b80b70066 0x2fc310861d0c46) (w 0x1bcc2e982ab00b2 0xdc2a78121022e 0xae05f86210c3e 0x2ea2019ce270bd9)))))) (q (q (q (q (q (w 0x267201bc48108fa 0x16640f882b1266 0x205c02c8abb0145 0x2561f5896280b3) (w 0x1a7c24785511255 0x11bc1dd8747045e 0xd6c457870116f2 0xa54120840a816f)) (q (w 0x320c32a40bf885e 0x246a08ac6630662 0x11bc49441178d96 0x1c04457871b141a) (w 0x123c380871d0aa2 0x1b442624121919e 0xbbc55c82f08483 0xa661b08120852b))) (q (q (w 0x1db44a683e91785 0x1a2450187a508ca 0xeec103871a858b 0x17e40e642d586be) (w 0x16a41628521054a 0x35fc20a87b70a8e 0x119c62b42c58e8a 0x241217dc465129a)) (q (w 0x3fc1e4434182c2 0x42e1d1810a86d7 0x88a1bec6f5165d 0x1d446e24223874a) (w 0xeb63a88bf68747 0x140a1dbc6d51c1d 0x1d6c18043c583f2 0xf261f588be8603)))) (q (q (q (w 0x32d2168c6f305a1 0x117405e425984b2 0xfa60e484b6817b 0x102e1598799001d) (w 0x10766ef831515f9 0xba21fec3fd1459 0x8f635f8613047a 0x1b4a174c40108a5)) (q (w 0x8344a344019bea 0x223a217c365122e 0x1c7222dc4570e02 0x1d5c600447d8aea) (w 0xc3c6ef830488ff 0x2c00680788903 0x128e57a81d0801b 0xcbe197832d05dd))) (q (q (w 0x1bc42e98621118d 0x198c5398a3a895b 0xd3c67844b78ea2 0x61c224823c898b) (w 0x174c37886110322 0x8f630e8331174a 0x22ba224c15517c5 0x7fa092c123024a)) (q (w 0x13d637282b10ba2 0x8c611882390c09 0x41c6ba831915f9 0x202a083c00b13ea) (w 0x68c44e44f78866 0x6e45ec82d08a07 0x2f642ad804a85a3 0x1fbc46a8dc7092e))))) (q (q (q (q (w 0xc6437282b11146 0x240f2404b8372 0x174c4058b5f08b2 0x14be4bb87be8a53) (w 0x235a2a3c16f0edd 0x250a2a5c947082e 0x16ba2afcc611926 0x142c28384e709d2)) (q (w 0x1706155890c8acb 0x2a3a2e8c57710f9 0xfac2858d3708de 0x30c43c18ca08bcf) (w 0x1b4427384e908ae 0x196468e89168bd3 0x181e3808b4e8bf3 0x349a304c6cf1581))) (q (q (w 0x182e3fc84570cba 0x245a0c0c1811849 0x2a54113461b924a 0x8ac1178604844f) (w 0x313a32ec231077e 0x1d4400946738c92 0x182e3d3860a8027 0x2ef2359c6531455)) (q (w 0x103c0ec46e98b3e 0x252382c9651a6e 0x225c3a347218c92 0x71e02481c68ebb) (w 0x12ac32883b90e35 0x1aa410387a88773 0xd843f147718d46 0x1ea606789368f33)))) (q (q (q (w 0xf6a3d8c4991a69 0x2d523dbc3730e9a 0xa341b987e513fa 0x128e0cd84a28f7f) (w 0x20623f6c9a51031 0x11a44c847f986e6 0x68c08b8746901b 0x18745ce41178716)) (q (w 0x1a3c51448138ba6 0xa941c983369083 0x9041d848478e12 0xec62be85d08483) (w 0x17460dc8c5b1859 0x16f2424c2a713ad 0x199c635485d8aea 0x218e1e388b70752))) (q (q (w 0x1e1636287850d79 0x1b143c284511bb1 0x23ac45e4451851a 0x1e1640f86f90a7a) (w 0x8ea434c39916e1 0x12242de423b924e 0xc3e187881890db 0x245a2c3c5871109)) (q (w 0xa1c4c1488586ce 0xfde1fb8820850f 0x1a62443c53f0a72 0x377c1d28b550cda) (w 0x245a336c4590742 0x221c40f488f8c92 0x224e5a68818910f 0xb1a44bc31511d1)))))))) (q (q (q (q (q (q (w 0x22761b28917041a 0xe561ca839d11c1 0x168c4118ab11029 0x221c41288190b4e) (w 0x260c313866c873b 0x14d4411466d899a 0x2a1c36048b58022 0x19b445a8cc8917f)) (q (w 0x377c33583a116aa 0x20ac40f88870ea2 0x209a1d0c3a514de 0x20921d2c8170bc6) (w 0x19b644385e3923a 0x23122f5c5eb10fd 0x7c2748b9902e2 0x15a44c5850b0a0e))) (q (q (w 0x13343348c810906 0x165c1d6448388c2 0x2401c807f0906 0x6ac3c7810f038a) (w 0x1d4417283b503f6 0x7fa03fc53501fe 0x2d1403f810f9696 0x1d4444b86f50b0e)) (q (w 0x1164266869880ff 0xeb45aa85970e52 0x120e3a8870d0e16 0x30415c87d900fd) (w 0x30429a84831042 0xe841ce88870cda 0x165a03fc82b103e 0x1ce4241c6690ac2)))) (q (q (q (w 0xeb441187510a6a 0x43c15c80190356 0xa1c22f410f8ea2 0x1b7438583b71682) (w 0x1fc31386f3021e 0x207c3a8839d110e 0x1364048407f9056 0x1b0c1868139009a)) (q (w 0x6f426186e5049e 0x189c3798b170d1e 0x2461d28828809b 0x20840b887d91315) (w 0x14d415c8817104e 0x225c1ce85690182 0x207c1d187510742 0x1924048410f9056))) (q (q (w 0x4c026810f0e7e 0xe8c03f81fd04f6 0x1d441ce881f112e 0x208a03fc3a11056) (w 0x38c213810f8032 0xae4313868f037a 0x24653780910273 0x15ec57381a503a1)) (q (w 0xb1c23582a101ae 0x20a40b887e714fa 0x4e40488817104e 0x8a41a48713103e) (w 0xe74415807f14de 0x3041be85e28123 0x198c6848e010dca 0x207c44380910c66))))) (q (q (q (q (w 0xe843a8839d0572 0x20ac03f8a6f06ea 0x13433184508123 0xc5431e8779078a) (w 0x1fc537827b0122 0x1d441ce82b9103e 0xe7a026c3a11056 0x1d7a03fc1f70f6a)) (q (w 0x1d5c34b40918a82 0x17bc20186768183 0x64c30f85d30a22 0x6ae3a68c008273) (w 0x1852127c2b70ac5 0xd4632427b822a 0x7ac227827a850f 0x1ac427a82d083d7))) (q (q (w 0x187c58b83191ae2 0x38ac5d7427b8ba6 0x168c65b42b78382 0xb4640c882f1432) (w 0x274204ec09d0f21 0x7e42e986eb042e 0x4e6015813903f6 0x2e8a10bc6771a11)) (q (w 0xe7630f85d318aa 0x28a1cfc49309b9 0x174c5d1839f073a 0xb421cec5b70c3e) (w 0x14f406442d18056 0x2721d0c2d1073f 0xc640dc87e90ab6 0x156a1d2c61f0ba6)))) (q (q (q (w 0xe041df43b79722 0x78c444828f02a6 0x54e638839d0a56 0x17bc4dd87250526) (w 0xed45918029005e 0x16dc2a484fb1772 0xe940158e170016 0xf162e9861f05a2)) (q (w 0x30740138a5f02a5 0x2ea428886710e4a 0x116470b82ff078a 0xedc30b880b037a) (w 0x16dc3758bb90a92 0xed430f85d31746 0x54e01583a505a2 0xe740f1880f0d4d))) (q (q (w 0x30740138a5f03c7 0x19ec5d485110c92 0xac70b83b51746 0x174c30f82d1074a) (w 0x192414981e2873b 0xa401785ef1376 0x385c27c839d1646 0x6f417e84590a62)) (q (w 0x19ec37586171016 0xe9416883b51746 0x174c27d81530056 0x158413141e38c3e) (w 0x169c41842638292 0x20d2149c6a704d2 0x98c14984b30b4e 0x158c17b83b50df6)))))) (q (q (q (w 0x3424324866f08be 0x280454481f9049a 0x1bac0f1842b1722 0x187c2e98ba30cf6) (w 0x54c01583a505a2 0x20ac16883a10192 0x43c16841539036 0x206c0a985370056)) (q (w 0x1d2464381ea82a7 0x206c01582d102a6 0x321c3968e1282a7 0x23c440e41e38056) (w 0x20720f5c81b02a6 0x4e4007415382a6 0x280422c8baf128a 0x1d3430f85d30182))) (q (q (w 0x10ca09cc3171772 0x1a4c12589f3056e 0x14dc2a18139037a 0x28944354139862e) (w 0x98e41d88791022 0xc5c30f804b0ba1 0x23ac0ee891c8097 0x116400484f68527)) (w 0x144449c82210326 0x187c2e986eb1752 0x56f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(3,220453289377796),(6,109962438271113),(8,139102516093015),(9,76473450290568017609179296),(11,11953868503918762827785),(12,139103724535895),(16,15101239416),(17,139103321989303),(21,127008962437301),(24,119860794851527),(25,71335183677961896652873934),(27,1121523316177870989),(30,16980385876),(37,75264487748623467667710121),(38,9334921796638550655048),(40,46733271162933),(41,7010514937119002181767),(43,5192913424614001442187910292619424),(44,2676414768330436041903656266501253601455513670),(47,119687825511375798970826793),(55,16980287575),(61,418870503500283925),(63,19345137664825822487609374),(65,34155475169369098644021280),(66,27203708975713965157236780),(70,4612194980717128228937),(71,3726683702386955296809),(72,9482761497898112426176),(73,139103321391191),(74,486444291267928137),(75,508960088569323561),(76,8449568153646822473861),(77,441397847418920998),(78,75264155684703896891482281),(87,67077793103919),(91,563006032876912693),(94,4685749185468306613876755190439958),(95,4868318104164036681355680929800336),(96,9482747981599390310574),(97,9076766473646994022547),(98,15101239382),(99,9076816015442857910427),(100,16980295892),(109,8523364137141049639047),(112,16980386006),(113,1071984270166769830),(116,1787976884513071108),(118,16979255381),(119,1085494519158989007),(120,454900950122274857),(131,41376927459826535980666501777648042117),(132,5704687637),(133,9334921798841399500947),(134,8080642276071874658451),(135,139103724814516),(136,15101255800),(137,16980385912),(138,76473450461726246140805320),(139,495452588222111785),(143,10773389486384832880644),(144,4612190477665109000252),(146,8388878357),(150,67074571862063),(151,382851052867166270),(152,103909553528885),(154,29017540472036821920129047),(155,9335083925129450070164),(156,5050914274769964067272389761097896),(168,292768063391260689),(169,9187519006128246366262),(173,436884902009708561),(174,328785315336847367),(187,454903698095767557),(188,10773132750418941878293),(192,69822882502619916613763205),(199,1121523314164293729),(206,4612077873380773568558),(212,495452588758982663),(213,9335174032859749425333),(215,16711852128),(223,9445872497403442348197),(227,1035927981531652233),(230,563003834994483255),(236,1108003719121911891),(237,30240126918697),(238,9187446928742395822239),(240,414377898989232148),(241,626472924403044530715318878391),(242,5111761501465225093730987721425028),(245,9187564043226514726966),(251,216057927548972),(261,14942191485018731257860),(264,216195324652363781),(265,106115288703030),(267,5111761501465225093726588064071848),(273,1031430430359216309),(274,9335083949869669720237),(275,584371778990724007074964283556),(278,56628540219439),(280,56629546967087),(281,30239925592079),(283,9335065917328211648672),(285,4058562949632722518030),(286,4888650045273899197649841059971253),(288,391853303446970375),(289,68725986828343),(290,9076626847213997645974),(295,5132058764535590474860924780314770),(298,1753119),(300,2271852729299684337516471925555249),(303,8560329705973458854023),(305,72543371497177297447452740),(310,17531453724441157293981700),(313,33852284393686771224117264),(316,70126147029208501911461908),(317,75264524678141514033324201),(320,37782363308677425270931460),(322,106115355779217),(323,72846082621492610465308837),(324,77380587593332631719485585),(327,8523251547150365327510),(328,626470506219228780348556173457),(329,1121502422369714273),(330,88859811125191751070040070),(332,563011532918104126),(333,55531042119757),(340,8388993063),(347,41875732781497202035043428094369497256),(354,37783027504060120504393772),(356,127005875298344),(358,292763115857379348),(362,563017027993190445),(364,495452590638030895),(371,14228070487),(372,70126147083293487807922309),(373,4058747614811174461495),(381,68724644716614),(383,9076766467048917590183),(384,72846082535910472374550687),(385,855785096552431766),(389,9076653869361651949718),(391,106115288719412),(403,139096341798996),(407,33539064520726),(408,1085497268072390852),(409,7121298999747529670705),(410,106113677393950),(413,1139516821416157343),(415,119859586490514),(416,8301967182756440096913),(417,1108009767241474203),(418,563017031214342189),(437,7932969247590541836447),(444,62129319690278),(445,138551351550132),(446,7932955736241568268447),(447,1153058409375260853),(449,32989308690452),(451,1819489987276906528),(452,35737819283487),(458,3320765255824324263967),(463,139104932757705),(465,9335137994714801250492),(466,75264487748623468137472169),(470,1139543211641413806),(471,1076465876877131958),(472,138552692973661),(473,105015575683230),(475,4868370110341400215312621676978344),(476,37783433377460240830177313),(484,454914145604149284),(485,77682560577619534850367654),(487,15101255764),(488,77380144848943670346965168),(500,74962256284648831390654481),(505,633901773564526867605167014047),(507,14363033721),(508,574464631308591724591334948998),(510,1085494519158907081),(512,302088200883787143912926838834),(517,69823915596854736243204230),(520,16644751445),(523,274748717414916102),(525,486445391383535689),(526,8523265057399156080809),(528,9334881263145949929620),(529,98531217821736868141146180),(530,8523328117690751852689),(534,9076766473647597731975),(535,68723168157741),(540,9445818456959310471328),(548,35738288988177),(551,626472924403044530714580517032),(555,224306412503116),(557,37783101232484672585809966),(562,51132458672198),(566,7010591510957521100935),(568,454896551404675113),(569,594281345004146902877802709192),(574,563017030140862524),(575,9187586566722411831477),(576,74356059173770395689255078),(577,76473450488745095125958811),(579,56631426162767),(581,7674638256168252850309),(586,7637744768020833730696),(593,247725470450524196),(594,123314603001751481291939888),(596,53331481927712),(598,1040457422434017446),(599,62128917159968),(603,76473450452700903064961188),(605,9445872508950931841197),(606,37480722248663321169739820),(607,562979093835259945),(608,9076626847213997441172),(609,9445818460256972906672),(610,309513120482948917892873568300),(615,563001085946994734),(616,55528894382085),(617,77380587593332631518183569),(619,8892344059559316725920),(624,15053106167432971141196),(629,2292127711867563191954186176897030),(631,14647120165776485146642),(637,8560329705974398378119),(641,463909248217456662),(648,1121523316177797284),(652,4787215711312250152694669966196900),(660,343045504485529136212718360956898748317864),(663,1000289707623526445796582400041),(675,15089675365617135403014),(677,247727119650816006),(682,6107602964),(683,666600918867165236),(687,38053614036881952986953939160868888710),(689,9335160511064878801074),(690,3394583758416736583686),(691,77380587539282838114705577),(693,53332421550148),(712,562985691710398512),(716,138553499295956),(718,1153058409308151977),(727,27203967239142594794635270),(736,7932928714644005372054),(738,9187518980837935972488),(744,72544072604065286315196585),(746,623994323909329235072704127109),(749,37782953708079925550268453),(753,1835166),(755,269901457077455982749745725444),(756,212951379493263056944465543198),(757,1139533865389334624),(764,68726255534125),(765,1294423),(771,8389402689),(772,463909248217538601),(773,2535578529251540516355800075452460),(774,454914145604149301),(778,77380587629366377950445736),(780,563003285440143392),(781,562985691576115232),(789,3726625148993387438100),(799,463926289976598566),(800,508967235126427693),(810,1139543212379906212),(814,463909248888594464),(816,3542180233402932363294),(825,130300517498945),(828,633901471333153050184327233708),(832,508963389318815791),(837,1835095),(842,8855513641600037798089),(848,4575283472122811891761),(854,463924642991120452),(857,563012081197359145),(858,33551491955980191788531742),(859,92914571714612),(860,4169419077551936315397),(875,46733808115765),(876,12885925949),(881,212951378718396210411173224454),(884,37783101318063511000530990),(891,3320756245875954925612),(898,609131484625689513978352967700),(906,37782916814587380084842549),(911,68726725247036),(912,1067408643198722121),(913,563000534513369133),(915,1787975784867209222),(917,16913006653),(928,14647178705423942434820),(929,58035486826500206619902100),(942,495446542250442814),(944,213856219611140),(945,436889300593090577),(946,216055242866692),(947,218254266122244),(948,9445602263833815408807),(949,213858904293420),(950,222652312633348),(951,224851335888900),(952,279807697290302658488111005712),(953,9445854497301805408425),(954,3350793),(955,611612505554079163135789801636),(957,3186967),(959,3252503),(961,3350807),(962,2039880),(963,9445872508951536099516),(965,67623992074276),(966,3252517),(968,9187518997881305768086),(969,50583239294995),(970,50583239565331),(971,3252519),(972,68727060570167),(974,2211037692068238890822261832744966),(975,1139547610426122409),(976,455617248938149355001932865606),(977,217707194990636),(978,222105241501740),(979,224854020571180),(980,25691813696313193794682884),(982,3350833),(983,213861052039244),(984,126457260597391),(985,7382458423),(987,76473745438473196693528736),(988,9445872508950931742894),(990,3252549),(991,9335137974922451001521),(993,3187015),(995,3252551),(996,3318087),(997,16711950420),(998,222657145061452),(999,14942268070955837972498),(1000,217709342736460),(1001,218259904036963),(1002,224307217989731),(1003,56631627382820),(1004,12080291861),(1005,563012081533165641),(1006,98531513046213137300832328),(1007,3318111),(1008,463901001746030623),(1009,563012080190849079),(1010,1139543212245393585),(1011,454900949786730537),(1013,12819341489),(1014,106115557081140),(1015,8560329705973257527465),(1016,633901768398830475038046003220),(1018,77380587377133459648290849),(1019,33853944789827131569438764),(1020,139101174472756),(1021,8389304385),(1022,8707908163813708112085),(1023,7121262956101197283358),(1024,33854018585804027250196524),(1025,35738154696735),(1026,4362510367),(1027,7932969247040450379935),(1029,74357793388417197140459718),(1030,68727664648261),(1033,1085494519158710445),(1049,1031427681043259561),(1051,14362591329),(1052,2231320101671632306830276930420780),(1054,8389533797),(1055,67625804152854),(1056,596756921412191515098672783505),(1057,105015642783903),(1058,1319616817119240233),(1059,32989308706842),(1060,2029371555881054167044),(1061,490925348289396781),(1068,5132066193082262229881420199624758),(1070,563003285440167968),(1073,5192893615759947253175826593030303),(1074,418881500093194260),(1075,77380587552798587014054061),(1076,56628540227631),(1078,53332488609824),(1079,15101255752),(1080,8523301086745326813319),(1089,77380439942792452984569952),(1090,8389492789),(1091,15100485704),(1092,8523224525002106986646),(1093,1157562001754161216),(1095,15905824828),(1097,77380587633869974691758132),(1098,35738154885151),(1100,563009333223923780),(1101,4612172462718655832137),(1102,68723033874452),(1103,2028384578034299038793861311807492),(1104,6789217039383924482121),(1105,1071984270166614182),(1106,67077793439806),(1107,67624126308374),(1108,34088551882774),(1109,959367338091946117),(1110,328789163828887559),(1111,8389361724),(1112,4612140932571314167849),(1113,9445602261633114185789),(1115,106115691282591),(1116,60480052568134),(1117,14631403599),(1118,8053850184),(1119,77380144848943668265959486),(1121,454910297179234340),(1122,101709120978984),(1124,101712879157288),(1125,101716972797992),(1127,8389509182),(1129,6936804533563708219540),(1131,30240126828564),(1132,30240126607365),(1133,9445872508951536042172),(1134,1153060608666992819),(1135,5213173547064266558391782328311956),(1136,3320765255823988736044),(1137,463901001746030614),(1138,959370087072440467),(1139,9187586566722210504888),(1141,1753185),(1142,9445872513898734166197),(1143,1819516376227160096),(1144,1121528813735911607),(1145,77380587377133459514589332),(1146,9445872508950931939516),(1147,8781695141206178586793),(1149,125352715100269),(1150,9445854497302006636713),(1151,4169459609948582846505),(1152,7932991765588678590623),(1155,46733808001044),(1156,8523301086745796616327),(1157,72846562326919316090921136),(1159,72845197092194933510815880),(1160,117110136283270),(1161,53330676514871),(1162,32989040254996),(1163,8389492796),(1164,136901613240372),(1165,35737819299878),(1166,1294433),(1167,626467786025566774630070681732),(1168,8560320698775009566884),(1169,9076816018191838306482),(1170,59927746158624),(1171,3691388975),(1173,33854018585810625662386222),(1174,35737685065760),(1175,35737349390367),(1176,86867257516055),(1177,109960826789897),(1178,2292135137996457148764911801876486),(1182,16711852129),(1183,139100905971886),(1184,454892702644117542),(1187,32989040255012),(1188,30226466255621554296102916),(1189,828762948898160788),(1190,8389492828),(1191,68725986893841),(1192,9335097462319832735945),(1193,562985691106377760),(1194,9335097462319832735908),(1195,633901773564567340621071032340),(1196,34088551882790),(1197,53332018856001),(1198,35737819324454),(1199,463926291520200745),(1200,3984951630217771253780),(1201,486444291267928132),(1203,15905824860),(1204,74356022284786947610296468),(1205,1071983720276877513),(1206,68727664771137),(1207,563017030140862529),(1208,54431530385428),(1209,8855504620655411175605),(1212,53332018872373),(1213,508942496047636512),(1214,68723168157716),(1215,29140346839060),(1216,563017031214440493),(1219,633883637574033570398586331237),(1220,454914145604223049),(1221,414377898519330836),(1223,454910296508121096),(1225,81919790981188),(1226,846777897297813668),(1227,139103322218702),(1228,563005484597682249),(1229,5192923327529889708911492072898728),(1231,9445746396615687790737),(1232,508960089106333764),(1233,4612194984565687418948),(1235,68725651431484),(1236,563000536661000252),(1237,508960090381426720),(1238,53332018757652),(1240,1121499673590669445),(1242,828761849185280148),(1243,454910296507842580),(1244,1121500773102297238),(1246,53332018872340),(1247,7121298997547969544253),(1248,272377942098637472074218176584),(1249,1121513419029667974),(1250,1067408643198722116),(1251,30240126844950),(1252,8560320698775009263749),(1253,454892702174330888),(1254,62129320009773),(1255,609122116668293273752850309140),(1256,9224480046622218576019),(1257,130300517253180),(1258,563017031214735452),(1260,9076816017641746686098),(1261,74357830281905344559308966),(1262,138551351550127),(1263,68727664713781),(1264,824258248953725061),(1265,68725315903508),(1266,68725315903541),(1267,495452589698629654),(1268,9445872477612233072813),(1269,68725181661204),(1270,9335174025162362724533),(1271,1121528813870391480),(1272,105565935476894),(1273,1121523316177813670),(1274,117658348609669),(1275,1076465326785740958),(1276,118209782145156),(1277,60480052568102),(1280,131957435981998),(1281,4095641104608263618604),(1282,1139543209829441713),(1284,495452588557656105),(1285,62129320009766),(1287,62129655570480),(1288,62129319755838),(1289,4706086072896130666837051257503824),(1290,77380144655277889709932703),(1291,8389304380),(1292,8389304373),(1293,563017031214735420),(1294,9076870067985173766183),(1295,106113677394007),(1296,70126147164364328548991125),(1297,508967238280945737),(1299,9445602263833815277713),(1303,563005484463439945),(1304,1139543212782469326),(1305,74356870952089781384527910),(1306,819754100241850514),(1307,77380587498685011130130452),(1308,6936804533563036868742),(1309,9445872513900143747260),(1310,463918595878494230),(1311,9076843046387410083975),(1312,1022420481855627428),(1313,1022418282630906004),(1314,5030631862141673035567899817091089),(1315,968389381894627487),(1316,8523224525002509566087),(1318,9335178530960543621308),(1319,495452589698654246),(1320,119989577323913041765015622),(1322,9076874545743393079471),(1323,76473819184913246393303190),(1325,56631627399206),(1326,463924641380319239),(1328,12684599381),(1329,131951059410985),(1330,508963388580765734),(1331,807167736395659413863899660294),(1332,14228299911),(1333,131954818285649),(1335,139101174472878),(1336,1040457422433755271),(1338,227808171195767130323790479366),(1339,968375087236694163),(1340,549499634591744047),(1341,508966136420106257),(1342,454896551270432809),(1343,508942495712141344),(1344,292768064733552672),(1346,4612194980714644938793),(1347,16040017982),(1348,131957436039359),(1349,846777897163571333),(1350,77380144830941916288377008),(1352,508960089106317320),(1353,56826302738913760392159300),(1354,116561655931021),(1355,382843355748802580),(1356,31131979875570177766735876),(1357,131399223705648),(1358,4612194980716322824212),(1359,91812442480676),(1360,508963389520142377),(1362,10134659209),(1363,495452590638030889),(1366,9335137992517053178016),(1368,968380035039142047),(1369,633901768398830479986183807017),(1375,9335137996365679403184),(1377,62129320009798),(1380,9076667383459068944534),(1381,508960089911697440),(1382,62129655570512),(1383,68727060865084),(1384,68725651243067),(1385,8389361723),(1386,68727060791341),(1387,68727060865116),(1388,8187682863),(1390,37480832969667857997201452),(1391,68726255427661),(1392,90712461066248),(1393,33853465129440271045066768),(1394,3959873574),(1396,3800484190580187258921),(1399,1139542110049312935),(1400,463909248888660009),(1401,9445800442560800989344),(1403,454893802491289620),(1404,824246153117745284),(1406,8523251547150365376681),(1407,59380540940324),(1408,56631426146377),(1410,59380540940356),(1412,55531578957860),(1413,5192923330552536312854939442921660),(1416,77380587498735597255950484),(1417,33853944789819433645621292),(1419,8892375605650314944687),(1421,990910129817288852),(1422,72846340826363998915141768),(1423,17531453764973553806098438),(1424,68723839295520),(1425,108312969494662),(1426,4612140933121606918180),(1428,22542538678277),(1429,990910129816895557),(1430,7932969250889076744342),(1432,68723839205408),(1433,9076820505846466666662),(1434,12684599388),(1436,7382483003),(1437,8892371093253319286929),(1439,1819489987478298665),(1441,50583642480708),(1442,77380144655278989489987729),(1443,32439284416534),(1444,9445872508951535780027),(1448,27179884620),(1449,26575904844),(1450,132504104681649),(1451,8560329699925943435414),(1454,486444291670548557),(1455,609136625549358428175966994566),(1456,463901001410486308),(1457,68727060881470),(1461,131957436063918),(1465,463906499438460975),(1468,563017030878896181),(1471,62871669684270893737582734),(1473,563012083211083824),(1476,9445872513900143747292),(1478,130298906689604),(1479,8389402677),(1481,508960090381090833),(1482,508963389319012425),(1483,454914145604149268),(1484,30225949719762040749342724),(1485,9335178527112722612397),(1487,4169401049959085973511),(1488,1153058409979633848),(1489,9187550532977523703905),(1490,1085497268072390820),(1491,9445854497302611009720),(1492,1121526065091354820),(1494,100615985488004),(1496,9445746396615620690065),(1497,609136019573626447386241253544),(1498,455617249159663426611051831332),(1499,1121527164602982497),(1500,1153058409308528824),(1501,454917444139032612),(1502,37783101318059662709833774),(1503,58337681405932864185557137),(1506,9224480049372071608498),(1507,35737819299862),(1508,4612194980714980483113),(1509,7268863942938726662278),(1510,544758000333941088814342766726),(1511,67074370428967),(1514,9335137992517052792977),(1515,8389361729),(1516,69823804916390844010201257),(1518,46733606690866),(1522,9076838533990616129671),(1523,9335137996365948010660),(1524,19042611007968290875162628),(1525,35737685082132),(1526,139105066508434),(1527,35737819324436),(1528,279805279438555332391464910852),(1530,35738154885168),(1532,35737819324438),(1533,1135039063399170237),(1534,508967236401635369),(1535,14647102120587555913734),(1536,9445854497302006735029),(1538,139095066730549),(1539,9150634525732254580777),(1540,53330676531260),(1543,9335137994716412084412),(1544,7932955736241568268438),(1545,9335174032860353724600),(1546,81920126525508),(1547,8523224525002509721750),(1548,1139547611097522360),(1549,1139548160517439581),(1551,846777347407683732),(1553,8560320698775009263765),(1555,131957436039345),(1556,75264524646616316440338529),(1558,8523251547150365376678),(1559,224307687694414),(1560,3320765255824324354092),(1563,391853304319385607),(1565,391858251249369095),(1566,4612235519709502054470),(1568,563003285440069692),(1571,32988905766931),(1572,68723839320095),(1574,633901773084911521688450408616),(1577,9335097462319832539309),(1580,131957435982001),(1582,141298586280021),(1583,454911396825079828),(1587,1153060607592603709),(1588,454899300049428500),(1590,954875284611965093),(1592,9224493560170953719986),(1593,454892702778163205),(1594,1153058409375260841),(1595,35737282355232),(1596,136901614297140),(1597,9335174032860353331369),(1598,9224480048822248685746),(1600,1153060606586691772),(1602,5192923331761462132468469508546741),(1607,54432000286740),(1608,508962288800735305),(1611,47832447107091),(1612,563017029335531597),(1614,62127776063527),(1616,84023517582450822507380754),(1617,279804977871408416812245041188),(1618,8301750990182512992398),(1619,60477300727830),(1620,391854952915779628),(1623,16711852118),(1624,14295171158),(1627,16710811732),(1628,71939646596753318401589398),(1630,247606143699950350403966746630),(1631,17531416839961858464342022),(1632,508967237542551600),(1634,495452587550908438),(1635,56628540252207),(1636,77380587570810235804811452),(1637,454892702778335252),(1638,8560118009301034123397),(1643,7584186447),(1648,74357498236005668642668679),(1650,1112516666678870180),(1651,74356280539203979342659716),(1653,1071983720276615337),(1655,81922005590101),(1656,37782363340203724858834988),(1657,463904850171043881),(1658,508963389251854384),(1659,1076477972109123721),(1660,27204041026120537960800260),(1661,563012082741321776),(1663,463901001410486280),(1664,3431445720266246045740),(1665,508963386433019926),(1666,103912238358629),(1667,954875284611965077),(1668,71335183677961894102401192),(1669,53881573204018),(1670,626473226450000462390811525308),(1671,4362469407),(1672,108312298430598),(1673,26391030702085),(1674,53330676473904),(1675,222105711386670),(1676,1121520016099434630),(1677,463918594737496105),(1679,37782252628212986168188974),(1680,3800484189480675614761),(1682,161082346160172),(1684,1112492474403037348),(1685,563012082741026871),(1686,30829600855720029130375172),(1687,633901773564567414845756317716),(1691,454910297112125460),(1692,55617265986633110162939977),(1693,88255311515560969450618884),(1694,68723436593188),(1695,563005484866117705),(1696,19647184611749197334495236),(1697,454917444138770437),(1698,463926292795170823),(1699,7382507579),(1700,9076653869361651925031),(1703,7583948848),(1705,283753167957860360),(1706,14646962515047495122948),(1708,508942496182009897),(1709,8389492827),(1710,68726724976693),(1711,454889953395261445),(1712,27203708975711765798461486),(1713,508942496182009901),(1714,62129789599789),(1716,35737148137504),(1717,30829748429675369062522886),(1718,563017031214809165),(1719,222105711403052),(1721,35737819324464),(1722,574474000741979680196294533256),(1723,51131653275669),(1724,77380144857966263972266129),(1725,67627347927078),(1726,97926681115946059326627910),(1728,56631426015279),(1729,19647332235249081842548777),(1730,212944427136656478618158940164),(1731,463906499438485545),(1732,414377899861377029),(1733,508950742452011053),(1734,56826302738913760392159305),(1735,436884902143926289),(1736,53332018733109),(1738,8892393620597372223599),(1740,92914571714625),(1741,508967237542346769),(1742,35738289045525),(1743,30225285519868054475153412),(1744,15101239368),(1746,9187519006128850985095),(1747,68725584339004),(1748,563017030409134125),(1749,596757225156310956348273844374),(1750,4169428079253633032233),(1753,8560320698774204096645),(1754,32989040254995),(1756,68726725025851),(1758,1076487319165960367),(1759,8818584118607547416748),(1761,67077591801911),(1764,88255274414892394825711620),(1766,454899300049461268),(1767,74357793388417197140197542),(1769,1819484489450373164),(1770,626473226597592430477972045996),(1771,109408789782566),(1775,106115691372716),(1776,74356059178275094828253334),(1777,5192923329041194570895914067009712),(1779,1783457341564592145),(1780,4169419074803425943564),(1781,490917101146767368),(1783,1085498917339480236),(1785,59847953106111429574983815),(1787,139103053717710),(1789,13429788191944442880044),(1791,222105442885678),(1792,9445818463007429484711),(1793,77380144848956864553672879),(1794,5192893616968946859784893688610984),(1795,9664471073),(1796,1035923583082487951),(1797,941292458858586129),(1801,76473745654667421163258044),(1803,42041541452770861791971978035911262340),(1804,42041541452770861791971978035911262343),(1807,9335137992517052784785),(1811,1031444175731146949),(1814,8523251547150365376551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695793 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ac1db82ff0c2d 0x54c18b804b0526 0x174c3758ba303d6 0x21d2025c81b0c3e) (w 0xed444581539432 0x2ee43ac802b1032 0x1c444e841eb862e 0x85c007845d03f6)) (q (w 0x100c20381c10866 0x4e415b86130c22 0x174c37581eb0a86 0x1d34478802b0c3e) (w 0x54a09cc3171772 0xed444581390a6e 0x2ee43ac802b1032 0x14ec4124139862e))) (q (q (w 0xa4e202845e83d7 0x98a168c04b03d5 0x17bc10d80a31432 0x85c051c0350052) (w 0x12641f18409152a 0x346415b84590922 0xac40c85410a8a 0x187c30981c10c22)) (q (w 0x1c4210dc5d30dd6 0x143c10b8c7103f6 0x270c15b845908ba 0x54c30f85d30a86) (w 0x86c3af888305ea 0x206409c85d70bee 0x184c0e086110056 0x7ee2e986eb0c3e)))) (q (q (q (w 0x126c10b80a303c9 0x1bac40584590926 0xf8c40c861f0ba6 0x150401582b7152a) (w 0x11ec10b40a38a8a 0x28c50081f91a12 0x187c2e98545056e 0x20bc0fd88250056)) (q (w 0x43c40d804b05a2 0x28e40d802b05a2 0x185422787fd03c5 0x187c2e987490cc6) (w 0x1c045bc41e38056 0x217c4f2886083f7 0x7ec40c42179032 0x1924412853b042e))) (q (q (w 0x20bc09c802b1752 0x38120fdc1af03c6 0x15a10bc5ef050e 0x14ec2df85c70d5e) (w 0x254c40e40578eaa 0xa4c34686c304a2 0xac40c861f0e1e 0x117468c89f28437)) (q (w 0x31c41a384fd05f2 0x172c0a5837b0436 0x2c15889ef03c6 0x15c33284090012) (w 0x85c33381ff018e 0x151458b802b0eaa 0x1bac2e9853b0c3e 0x1c3c2ae8c7080af))))) (q (q (q (q (w 0x7fc15880570b36 0x1d5410b86670cca 0x187c58b802b0a8a 0x7ec0a981e30ba6) (w 0x4e40158819035e 0x206c05181e3105e 0x97c205404b8096 0x33ac13d83a50ba2)) (q (w 0x187c40d804b0632 0x31645ec404b8ba6 0x18b437587ef0c26 0x2be202bc1b90632) (w 0x60410a89f110e2 0x28e3728afd0372 0xa5c4fa840d0849 0x6e41e580a31086))) (q (q (w 0x295457e869708b2 0x237c0cb40a38dca 0x20dc0a940c7883a 0x5fc3cf8819105e) (w 0x3d405c80c713e2 0x33340f48909001e 0x150c0dc8a550146 0x1e4463a85450dd6)) (q (w 0x15c3728afd0a7a 0x31a051c3190c5a 0x7bc05c8215047e 0x1134083800f0b8a) (w 0x2bf405188f70852 0x14f43c880570dca 0xc643168c750a8a 0x14b404e40578372)))) (q (q (q (w 0xc1418186e50fde 0x18b40dc83190dd6 0x1d7c33a8d0c813b 0x33341e587eb13e2) (w 0x14dc29d890113f2 0x116463a81b90dd6 0x305c36e8a8908ba 0x92c50087ef0dca)) (q (w 0x18b40258057013a 0x43c3af40a38632 0x145410a8dd4818f 0x1d7c063842105b6) (w 0x317443041078a92 0x208462e88228273 0xf2c3f581070a82 0x1b9405186eb0372))) (q (q (w 0x116450087ef0dba 0xc6404e824b1512 0x18b4025805718ea 0x41e3ec89ea8147) (w 0x94404e83810b21 0x15c63a874b105e 0x2920a9c8190c5a 0x6064f8821f079a)) (q (w 0x7fc0cb833911a5 0x3c07a80b90302 0x7a40f7804700ee 0x31d40dc80a3199a) (w 0x305c544849b16d6 0x92c50087ef0dca 0x18b40258057013a 0x54c06340778632)))))) (q (q (q (q (q (w 0x6e43168c750796 0x6404840a38dd6 0x28c09c886110be 0x41405c8c1f0123) (w 0x6e43168c750796 0x15c04e87eb0dd6 0x944da80908147 0x3d46ba884319ce)) (q (w 0x31d40dc83cb0146 0x15c04e80550a5a 0x246375862d0632 0x10745bf85c902cd) (w 0xfe400780f50302 0xc640488ccd03d2 0x116404e8c750372 0x14b421984990922))) (q (q (w 0x228c02a80570c5a 0x6e403b88f71972 0x206c316804b0632 0x1de5a888ee80af) (w 0x24669b84e90ed9 0x209a04ec3171039 0x1be445e804b145e 0x14ec41184e50b6e)) (q (w 0x322051c5411042 0x28c41780b98a76 0x6441740a38a82 0x209c04e88231792) (w 0xc4c40c882b0096 0x6602b88171036 0x207a063c5371041 0x20841f581058a7a)))) (q (q (q (w 0x206400c80f10a6e 0x27402588270626 0x6602b881b102e 0x207a078c42b0a61) (w 0x15c40b41398c56 0x14f444d881e80af 0x54e413864b0aea 0x244441083eb1359)) (q (w 0x2ac44b48a490196 0x209c40a881f01fe 0x59e29e82ab0dd6 0x4e20c0c3eb0dad) (w 0x14f465b88190fb2 0x12c2d38167104e 0x15c28e80191036 0x35c4b8808e8033))) (q (q (w 0x64475405787d6 0x20ba00cc0a3104a 0x28e076808f9432 0x13944138a2f1179) (w 0x14ec41188210df2 0x3064417804b0a82 0x1f9a09cc8250032 0x27405c882f06b6)) (q (w 0x209c40c882107d6 0xdfc2a088170096 0x6431288250eaa 0x1be445e81390632) (w 0x167440d41399036 0x65e3ec862a82cf 0x59c40b81b9904e 0x189440d837f1032))))) (q (q (q (q (w 0x14dc410804b0032 0xdfc08741e3903e 0x20bc40d80190c4a 0x324417410f83c6) (w 0x7ee2a1853d03c7 0xd6c458410f821e 0xdfc40c809d0afa 0x12c413810f0c4a)) (q (w 0x2e8409c8167102e 0x38a025c0191036 0x2072071c68d0856 0x43e00c804b0eae) (w 0x1c04087896f0271 0x12c3a4882f196e 0x6609c85a30032 0x3862025c00b049d))) (q (q (w 0x280434b8b5f08b2 0x12cc4ad410f8ba6 0x59e32589a28273 0x20842a0893d1049) (w 0x85e1218018842b 0x317a10dc1691945 0x1dcc47e88270fb2 0x20942a28759103e)) (q (w 0x208c31682150dd6 0x3664411423f91d6 0x8fe11f881d042a 0x2092125c0410dc5) (w 0x85e11f853b042e 0x306441581591355 0x207c18f8217105e 0x8fc29d88250a7a)))) (q (q (q (w 0x85429d88250aee 0x92c1764217847e 0x2d5a125c29f05de 0x2fe44ae80e50332) (w 0xa7c3ec8bea849f 0x6410b8819042a 0x20bc0a98214842f 0x207429d88250f3e)) (q (w 0x54e415823f042e 0x9341fc815f028d 0x2a2440a852d0c1e 0x169c40580c1184e) (w 0x2edc2ea81e508b2 0x54c2e98a710ee6 0x232427f862d0dd6 0x14ec41281c90df2))) (q (q (w 0x85c40e879f042a 0x2172060c23f0a7a 0x20540af8809096a 0x31020a9c14b0b4e) (w 0x54c1f081e58692 0xa34473882707d6 0x14f440f80c10eae 0x1e7c29d882f104a)) (q (w 0x8fc10a86eb103a 0x72437c82171192 0x2a7428087148183 0x20620a9c64b02ce) (w 0x26644114167832e 0x65e0f586f9117a 0x139430f8c01020d 0x1d643758823104e))))))) (q (q (q (q (q (q (w 0x41e0cb882503d6 0x41c0cbc7cb1049 0x65c27f80b8820f 0x1cac083882f104a) (w 0x20942a08821142e 0x21241794107905e 0x150405c419785de 0x360a05cc825020e)) (q (w 0xcda083c35b053e 0x123c400892b0ab2 0x385c025845e842b 0x85e54988188097) (w 0x32da11fc5a30171 0x8fc05c882b011a 0x98e11f8cae84bf 0x59c3a6831d1899))) (q (q (w 0x20bc2eb80c1102e 0x97c1318821103a 0x15e02b881682cf 0x206418e83731b19) (w 0x20840b3856900ae 0x30412f882f04c6 0x1a4c0874057903a 0x187c00c82e50dd6)) (q (w 0x158c51a8dce82cf 0x19bc5af8597031e 0x247c5d4800b0012 0x32dc3ec850b07c6) (w 0x1bac3a685371802 0x3042db801905ca 0x174c11f8823103a 0x2e402b88270c3e)))) (q (q (q (w 0x32c42cc418f8ad2 0x97e05c85b70df2 0x28020c7c23f031e 0x19ec2e985291426) (w 0x7f4025427b9056 0x266c08781670cde 0xb94375827b0e9a 0x208c21b881d0032)) (q (w 0x187c2e980c10966 0x209c0c780b9176e 0x12e11f882b00ae 0x2ea41e98d111795) (w 0x9340a48649028e 0x14b435188151512 0x169c21584311402 0xc7460089ed0a52))) (q (q (w 0x19ec0c78caf0096 0x15c413861f176e 0xb94375882b0966 0x207406080b90032) (w 0x12e11f8823086e 0x20640608615011d 0x14dc41086eb08fe 0x12c312881d0eae)) (q (w 0x205c0dc823f1046 0x304375847f1032 0x189440e85371042 0x15e11f88230096) (w 0x43e02b823f04bd 0x15c08781150371 0x11fc40c85371042 0x8fc411804b0c4a))))) (q (q (q (q (w 0x30440b86eb086e 0x2e2025c785103a 0x15e00c804b0486 0x62083c38b020d) (w 0x207a087c04b0716 0x794549416791fe 0x14342cb418f8aea 0x14b40a441b98aba)) (q (w 0x117c40580c90ac2 0x1444349824d0a26 0xab416583af03fe 0x16dc37581b918e2) (w 0x32142d3881518a6 0xed417283230ba6 0x187c02b882f1772 0x2edc00c80c10096))) (q (q (w 0x112c40f41498172 0x2bbc28889f311fe 0x20ac0a4873b05a6 0x15c4178817190a) (w 0x2edc33d861f0ba6 0xb945dc83230172 0x12c1da80c10032 0x1c2c3868dbe8293)) (q (w 0x314c05c8bb70292 0x641728bb90646 0x20bc02583b50182 0x5262e9861f00ae) (w 0x25545d482d31901 0x2ee419181490cde 0xed4060801905ca 0x174c02b882f0096)))) (q (q (q (w 0x16c02c41498c3e 0x5a4126840f03ae 0xdc34b880b08e6 0x1bac22c895112aa) (w 0x187c2e983b50b6e 0x20ac13480b9176e 0x15c41781490e92 0xde06088170096)) (q (w 0x13cc5e282cf0e79 0x102202cc70b0b1a 0x15c41780c90a7a 0x6e41ff81668373) (w 0x30440b804b006a 0x6e605c8bb70cf6 0x207c29e89210191 0x187c2e981b911fe))) (q (q (w 0x20bc0a487491056 0x304025881700ae 0xdc05c8bb70cf6 0x324279855e8373) (w 0x23fc40f853d1b4a 0x1bac22e86971016 0x1d24415861f0ba6 0x19ec060804b102e)) (q (w 0x1cbc28880b9176e 0x6e45d486710292 0x59a0f2c057105e 0x373c5af804908a6) (w 0x117c34984970926 0x20ac01b81b903ca 0x2edc33d81490e92 0x209c41785d30c3e)))))) (q (q (q (q (q (w 0x2e417286eb102e 0x12c00c80570182 0x364105852e806f 0x18ac53e81d701a2) (w 0x12a068c29f02e2 0x208440f80b90272 0x5261a688e08273 0x15a42e68c290f71)) (q (w 0xfac05c89630bbe 0x206440f80371042 0x4e441587490c4a 0x30220b3c057105e) (w 0x11d426f41b98692 0x38c36e827d0e6e 0x38045d186bb0d7a 0x1d2431285b70d1e))) (q (q (w 0x1bfc5438ba283cb 0x79449f87390dba 0x43c3a481670c92 0x206409c882b0c4a) (w 0x15c41780b90192 0x20ac13480d08173 0x2e415c83231832 0x12c1da82e51042)) (q (w 0x207c02b882f0032 0x6601b80c1102e 0x20bc00c806f195d 0x15c417401980ae) (w 0x6600c8263073e 0x2b5a01bc7070cc1 0x12e3808a1b099e 0x1c6a02bc6831779)))) (q (q (q (w 0x2062037c3651096 0xf8c13c40b9863e 0x1be446440c1952e 0x43e6788ad681a3) (w 0x169456b85791381 0x34209cc67d0b9e 0xc7440c40d1876a 0x32f432b87d082cf)) (q (w 0x3340698c3b0ece 0x245438f86c90e06 0xa7c1b387230e3a 0x7f6545881883cb) (w 0x82e1ef8a0507b5 0x116a11fc8cb1031 0x1ecc6b685ad0732 0x93638085a9119e))) (q (q (w 0x1e6053848b00f1 0xcc212fc61b1add 0x2062131c6631c4e 0xabc40c42799372) (w 0x5143f5809e84f7 0x9f64d88818813f 0xa1e3428ad90d51 0x283a149c7510975)) (q (w 0x80c3c54297841a 0xd5c49283c116f2 0x20342558446855f 0x10040598526856f) (w 0x10fc3b3823109d6 0x17c6b68b83087a 0x1a1456c80af050e 0x18c03085ad0e02))))) (q (q (q (q (w 0x25342c2845a8597 0x16a42d682cb177a 0x62e0c588188597 0x20620bfc17f1031) (w 0xb7c40c42cf85b6 0xb4e185881885a3 0x206216dc2dd1031 0xb8440c42dd86e2)) (q (w 0xb86171881885bf 0x206206ec0dd1031 0xc6c40c42d785ae 0x6160c2881885c7) (w 0x206217ac3111031 0xab440c42ab8556 0xbde1b78818855b 0x20620c3c1871031))) (q (q (w 0x64440c418d831a 0xbe615c83288323 0x64a17ec2b90649 0xddc40c41938572) (w 0xc2e4ca88188573 0x2062188c9e91031 0x24fc40c4313936a 0xc664b48818862f)) (q (w 0x2062122c2451031 0x290c40c431b9482 0xc7e4798818863b 0x2062191cac91031) (w 0x2ac440c4325965a 0xcde58888188653 0x206219ccbcd1031 0x252c40c436f91da)))) (q (q (q (w 0xdce455881886e3 0x20621bbca391031 0x34e440c437b9a52 0xe7652b881886ff) (w 0x20621cfc4c11031 0x1d0c40c42138426 0xe9641988188743 0x206211bc2371031)) (q (w 0x1ddc40c43af89ae 0xf166298818876f 0x20621e5cdb31031 0x146440c43cd8ace) (w 0x2f605e881887a7 0x20620dfc1bf1031 0xc0440c43f98f72 0x10164b988188603))) (q (q (w 0x2062205c8e51031 0x4dc40c42238446 0x10364888818826f 0x206204cc0991031) (w 0xac40c4225844a 0x107624088188057 0x206211ec23d1031 0x278440c44218b82)) (q (w 0x10a64508818884b 0x206221fc47f1031 0x1efc40c444b8f6e 0x11464098818889f) (w 0x20620c7c18f1031 0x6ac40c405980b2 0xfd44838c728357 0x21ec00c887688a7)))))))) (q (q (q (q (q (q (q (w 0x87c13d82de88e7 0xf1c45b833f014a 0x2961a08089194a 0x87e2d985ab0729) (w 0x1d1c1cac48f0cc1 0xe5c3d244758e02 0x1db43c080f30722 0x15543304007800e)) (q (w 0x1a6c37c83e88723 0x75450e8444872f 0xcb456c8d6088ff 0x245c66b86a51ab6) (w 0xcb63808d6d119e 0x7962d0857d03c9 0x120613688ad0ed9 0x192c3298d25023d))) (q (q (w 0x122e457882e823f 0x22bc46785730d69 0x125c2c288ae892f 0x1824176449786c2) (w 0x12ee61888ce8933 0xd940e88207122d 0x341c16f44c182d6 0xe8c25b84790dc2)) (q (w 0x1fe43a888db1476 0x3b6076882e88f3 0x209425bc0231035 0xe341cc881d105e) (w 0x133e34a896a899b 0xbc41768a5d000d 0x126226bc6d109d2 0x3ac17844998346)))) (q (q (q (w 0x5ac6f544dd8342 0xfac59283c889bf 0x142c23585e889cb 0x286465b446b8a0e) (w 0x13d61348cf489d7 0x1d44105833b1429 0x23604681388417 0x302463b8d690109)) (q (w 0x8e44ac408582b2 0xa9c0794139846a 0x246c1798043046b 0x20043bf81a30932) (w 0xc0211cc38b0f46 0x55c2de430182c6 0x14d4475433b8972 0x13de2c6845e8973))) (q (q (w 0x2092279c4f308bd 0x19ca25cc53f0972 0x14fc41244fd8e02 0x143e4e985f48a1b) (w 0x14463998e03062d 0x144e111830f0605 0xef2192c9f90649 0x834352425f84be)) (q (w 0x14661ab8265057e 0xe0a022c045197d 0x83c1dd45278696 0x267a294c2650d4a) (w 0x80c4a3452b89b6 0x150e25086a28a5f 0xed417288c50605 0xa1c64e8d7a8a93))))) (q (q (q (q (w 0x2a041de45598cfa 0x2f7436889568ab7 0x123c6a3455d81ae 0x115a2afc7f71626) (w 0x1f722b3c5ab0b66 0x1d1c0fb86c70f8a 0x8ac6bd41f79672 0x13e4061422b95b2)) (q (w 0x10445440c38dea 0x35bc604457592b2 0x161e4938d168af7 0x114a2c8c99305bd) (w 0x139c56e40d981b2 0x114e54b850906b6 0x139c28089a715b9 0x1b4c2a98adc8a03))) (q (q (w 0xaec28085050bb6 0xaee1068453057a 0x114e24684890881 0x126423c843b15c1) (w 0xcc441481a319e6 0xe6c1f588270cc6 0x13fc1f1881b103e 0x1592244c8170877)) (q (w 0x15a42c9858b1176 0xd440738b1e8a03 0x14446b88a90aea 0x2ec422f45538736) (w 0xdbc39f870b0cde 0x16663fc81650ea6 0x140428386d109b9 0x20242a985990ad2)))) (q (q (q (w 0x207c1f5882707d2 0x14e4244881b1056 0x122637c8023102e 0x1c2c23b80310a61) (w 0x1cfc2e586d50dbe 0x1b44283856906de 0x1d4c17982ed01ca 0xc63fc80231036)) (q (w 0x22b46e483931089 0x206c0d080610062 0x14042cc44778046 0x20ac1f4880908ee) (w 0x4a23bc8270df2 0x11e45a4818d116e 0x1d4c27f87f908ee 0x4e4138539103e))) (q (q (w 0xfa402888b31011 0x4c17e820b1056 0x207c1f583ed104e 0x206c40a83350a72) (w 0x8c3a985b7102e 0x322009c4890df2 0x31223bc5390a7e 0x150441684898022)) (q (w 0xdd414280be8a03 0x82c1ed83df06da 0xe041cd8815066a 0x42400985088417) (w 0x1bc4078401389c6 0x33cc2a9c82907b7 0x82c45480e50026 0x208422e87530b6e)))))) (q (q (q (q (q (w 0xbf440b85010192 0x179a009c2e50df2 0x36420d8a5d0212 0x238206cc29f0b9e) (w 0x42b285710b02 0xd8c3b5878902f6 0x42402888d706a2 0xa7c43480d90417)) (q (w 0x208400981c9090a 0x36623b881f0a02 0x66417684cd0415 0x209c2e986230c2e) (w 0x121414f87130b6e 0x1fc4028420b8392 0x82c20dc3eb0212 0x36441486f10856))) (q (q (w 0x11dc40f87530026 0x44c28080c91042 0x24e04988228027 0x245406cc1091041) (w 0x164c334873f0692 0x106c413420b8ea6 0x162c3858b890837 0x11dc3a9881f08be)) (q (w 0x122410588210026 0x19bc20d41138226 0x207c3a985930e7e 0x11dc28088210262) (w 0x162c385873a8417 0x2084098820b08be 0x4e28080130ea6 0x4c62c98af30e7d)))) (q (q (q (w 0xfa4105c3eb104d 0x20ac4048a6b088e 0x179220dc933103e 0x5a440f882707d6) (w 0xf343708649059e 0xb8c2e1836f0e7e 0x4c3fc8753046e 0x127211bc477007a)) (q (w 0x22c0ff43cd8cf6 0x892045c45916fe 0xa14045818d044e 0x1fe439c86dd0e1a) (w 0x11c08c8ca4844f 0x11e0538079001a 0x154a03cc989104d 0xbbc17680e50346))) (q (q (w 0x29e03c86d109c6 0x15a440b8381103e 0x46623b803d046e 0x1e92244c20b0a15) (w 0x5b41e444818902 0xe641c98481104e 0x29c27484891a26 0xf74128881f00f2)) (q (w 0x4c3fc87530232 0xf411b881708ee 0x127203cc5c30ad2 0x89c29686491536) (w 0x20ac05f8089014a 0xe6c1ee88150fca 0x16fc2c584770702 0x32c18f8079046e))))) (q (q (q (q (w 0x1fe401e84ff0b86 0x329a053c0130ea6 0x294072852d079a 0x2961e380bf0112) (w 0x1b440d085ab14e9 0x17a05fc2ef05e6 0x2fc07587670b56 0x20ac0528815017f)) (q (w 0x16fc2c585690fca 0x80411b8817090a 0x32c18f807903ea 0x1d4c3fc803d0b86) (w 0x27dc36040a58026 0x46641586631692 0xf7445b8815017e 0x205c17280a7014a))) (q (q (w 0x16fc2e18569046e 0x1fe401e8079090a 0x7d410087530026 0x29e0d088ac814b) (w 0x12142b480a50aca 0x29611b8817007a 0x4c2b281a10061 0x205c01e85c30ad2)) (q (w 0x22dc08c4031846e 0xb94128826107ba 0x16fc2e18237102e 0x1d4c00987f900f2) (w 0x33c2b240bf8402 0xa140454005800a 0x9b4113832b0ce2 0x22e0eb81d11266)))) (q (q (q (w 0x5f43c480a70ec1 0x13fc3a980a50116 0x1e42eb85bf0b86 0x121411b8817000a) (w 0xf423b80130ad2 0x16c05489328117 0x5a40c881d30102 0xbb414e82df026e)) (q (w 0x1f540ec86d28103 0x1dbc384842b0de2 0x68413688491052 0x175c06580810346) (w 0xe04018819701ca 0x22c12880bf07ba 0x1e42df85c30b26 0x205c00287530ff2))) (q (q (w 0x4c2b48485046e 0x1592002c03d08ee 0x15a4002800101aa 0x11dc40f803d090a) (w 0x162c9858b08be 0x1cfc1b7870b1461 0x106a018c7f90ea6 0x117c098807982ca)) (q (w 0x1fe423b853b0062 0x4c002836f0e16 0x8dc40b803d0ea6 0x40c07886428063) (w 0x2c00481630d86 0x2ab42638b550d22 0x11643a98675032a 0x11dc03c400b8442))))))) (q (q (q (q (q (q (w 0x8dc40b853b007a 0x172c264841a80f3 0x2c331807980f2 0xb940658337037e) (w 0x1fe439f853b08ee 0xdbc38686df0daa 0xf43a98013000a 0x2e0188237102e)) (q (w 0x1423b853b00f1 0x8dc40b803d0ea6 0x10ec4b040798062 0x2ab40b18815104e) (w 0xc40058079181e 0x8dc40b847705ca 0x1439f8649007a 0x207c00987f90ea6))) (q (q (w 0xf427f80c908ee 0x2e00880c8800b 0x2562009c4151411 0x2912018c399179e) (w 0x32a201ec1c90df2 0x2d8c6b68d47071a 0x1e638089810cfa 0x20a4015883d104d)) (q (w 0x32a2040c81d00f2 0x22bc0908585070a 0x209c6d485f706c2 0x22e40e87010056) (w 0x207404583610259 0x15f4286408b8e02 0x20bc40e83610916 0x11140e78270814b)))) (q (q (q (w 0x30bc5718a5b0f5a 0x105410385ad0abe 0x1f445718a50814f 0xeec6d48d6e8153) (w 0x97c0aa80a70152 0x15442be85ad0f9a 0xd844578917025a 0x29440f841505f6)) (q (w 0x20a4380881d09fe 0x204173882f0116 0x2e28e800b105e 0x2d42040cd170af5) (w 0x14d440f408b8952 0x2092053c823014b 0x205401180bf8b4e 0x14cc41240f1874e))) (q (q (w 0x205429982548207 0xe9c40a80bf074e 0x4c65c788248233 0x2084078808f0445) (w 0x14ec12a41378232 0x221c4ef842882cb 0x5c427287e6837f 0xfac0df830f118a)) (q (w 0x20841da82e5110e 0x209c3808165105a 0x20bc08c8137017e 0x3c61d3881501e2) (w 0x1c04078896d1039 0x9c4634800a8233 0x5340aa8d77092e 0x30bc3fb85bb0f5a))))) (q (q (q (q (w 0xef448b83bb08de 0x1a1c08c85510db2 0xe04467868905aa 0x46638080f1103a) (w 0xe0408c82991039 0x12c413411981e2 0x1a1405b88290056 0x464467848f0cfa)) (q (w 0x12e078881d0702 0x366a08cc3a5102d 0x596415880914c6 0x4ba0dfc38b016d) (w 0x4be1c58dc30d92 0x73e22c845d0b2d 0x766142815f07bd 0x886002802310a1))) (q (q (w 0xb6a0f8c1f1102d 0x88c19242278ff2 0x95664c860a846f 0x17a20c3c187102d) (w 0x9c62d3825f8b4a 0x1ea2142c2ad068d 0x205a18fcad515a6 0x243c40b41ed83da)) (q (w 0xcae251854a864b 0x2ba1d2c48f1001 0x119c25e43cd899a 0x10ee3288acc8837) (w 0xaac0fe89dd1765 0x11760438e0888b3 0x2092233c14d1029 0x1bbc1cf447782b2)))) (q (q (q (w 0x2e0058822890b 0x2c2998a690625 0x210c23b83b50556 0x1504534431388ce) (w 0x11dc189882d090a 0x20b2189c46701f6 0xb4c13c86f50016 0x119c1da80fb0626)) (q (w 0xc4e4db881e84f3 0x5a40c68539104e 0xc5c1d0830b0196 0x2084421804b105e) (w 0x3fc299824505a6 0xed4155800b0dea 0x2082244c47708ce 0x91420681c50d6e))) (q (q (w 0x1bbc15584850612 0x33bc41044858032 0x24c1b98425105e 0x9404f40939046) (w 0xe8409e813f00fa 0x32422c89dd1086 0x3c0fe80930a82 0x14ec411848501ea)) (q (w 0xed415581551012 0x9e423b84670296 0x122441686ef0032 0x304422e8146804b) (w 0x34050407d81fe 0x11c0a08219067e 0x3626480890a72 0x13a4250843d1269)))))) (q (q (q (q (q (w 0x32c69b870509ce 0x7440ea816905be 0x207c13483eb115a 0x208470f85391056) (w 0xac18b8827132e 0xd0403e8199037a 0x205c0a582ab1822 0x14cc07f86f505ea)) (q (w 0x9463c882d0016 0x5544048477076a 0x162c006845e808f 0x353c470400d8b26) (w 0xf9436484e7079a 0x4a41a6850b0a0e 0x207c1348d591b3a 0x3470f85391056))) (q (q (w 0xe0442183ab0402 0x205c0a58713008e 0x202407f815905ea 0x2c299882102aa) (w 0x31e44168477076a 0x1fec417400d804a 0x2c2998821001a 0x31e41da8477105a)) (q (w 0x22fa005c467004a 0x18f440b400d8c92 0x205c1908c7a804b 0x1f615a810a808f) (w 0x112a049c6db05fd 0xaac20e409f82ce 0x42e34482d88143 0x15a09ec22f0455)))) (q (q (q (w 0x1c0409640578d0a 0x4fe39a8510825b 0x205a0aac63b102d 0xa0c40b41bd84fe) (w 0x5fe0bf88168433 0x205a115c275102d 0xa3440b422f8516 0x9e631b881684eb)) (q (w 0x205a13fc635102d 0x18e440b42838c46 0xa3631488168517 0x205a15ac62f102d) (w 0xb8c40b42d9862a 0x9de13b881685c7 0x205a03ac075102d 0x1b440b406980d2))) (q (q (w 0x6160c2881680db 0x205a17ac2f5102d 0x6cc40b41b18362 0x6d60da88168367) (w 0x205a0ddc1bb102d 0x62440b41838306 0x1ce03988168313 0x205a0efc1df102d)) (q (w 0x2e440b41b7836e 0x7a60f488168173 0x205a0f3c1e7102d 0x7240e141ef83de) (w 0x7160e481c48387 0x64a0cac1c90329 0x72432341938392 0xc560e4864485ff))))) (q (q (q (q (w 0xbf217cc1c905f1 0x1a6c1f441c98392 0xf634d803c85fb 0x245a111c2230645) (w 0x17c2190c36509be 0x9d40f74323830e 0xe86164861686e7 0xeae01280751639)) (q (w 0x35021f4c68914f1 0x9fc191441d80c2 0xee01d8006884b 0x17d21d0c6f30741) (w 0xb242a4443d911e 0x9d416c83de8897 0x195c2c2894c87bf 0x77c53b800e88b3))) (q (q (w 0xb641b941df804e 0x117617183d886e7 0x16942dc828711c1 0x20a2143c7010af2) (w 0x9dc0ff44678032 0x10744a044858432 0x100c2fa441d9396 0x15414744898cca)) (q (w 0xe846ef82d90866 0x1d6c13f86c480ab 0x19fc2a1428f84ea 0xc9e193882e8867) (w 0x117a245c18903d1 0xc0a24ec5890b1e 0x358a264c1b70202 0x6244e444cd86ae)))) (q (q (q (w 0x7c226fc2830ba6 0x9745da42198432 0xdc2271c20102d6 0x1f8c0904371830e) (w 0x7ba272c3610716 0x235a0f7c2c9051a 0xe0a280c01f003a 0x151c22b438386a6)) (q (w 0x14365de86511a7a 0x461b87bd07f5 0x192c328850d0fa2 0x14360aa8c1287f7) (w 0x144618287eb03d1 0x14b61c68689119d 0x1d1c45c8d810ded 0x150e38085cf1406))) (q (q (w 0x151e32c81750bc1 0x187407780590065 0x174c46d83a3022a 0x1bc43fc86630caa) (w 0xf4624883d08a93 0x25040e9805d04e5 0xd442a580cd04da 0x5c466584a306c6)) (q (w 0x124614f84d108e2 0xb743f681b10141 0x35c2bb898a8143 0x115420f44a382e2) (w 0x2a645cc87c50c06 0x142c3c987650d9a 0xd444c5816f12f2 0x115606b81e106c6))))))))) (q (q (q (q (q (q (q (q (w 0x378c46d83a30229 0x230c55944d18cc6 0x1874268455382e2 0x145439d44d18fca) (w 0xb8416786e10a2b 0x14c22b8c7f905c6 0x6d44ed458987a2 0x1fe439c458b851a)) (q (w 0x2f9c55f8c6c8b1f 0xcf436e84850bda 0x9fc33188db1712 0x17345c686bc867b) (w 0xa34347858b04ee 0x14011884e84ef 0x1e1c5f3448590be 0x9fc0c3813f0b27))) (q (q (w 0x219c01a8192827f 0x111e00a84468327 0x4e4148013103d 0x165e4178a191041) (w 0x60e33881830bdd 0x10822ccc17f0615 0x166e17a81b70202 0xae617a82b90b31)) (q (w 0x323a2ccc2051b15 0x10ce5ca84330e2e 0x20ba2cec199149d 0x236454844b7896e) (w 0x5fc10c45a18a02 0xf8c37285908433 0x19242c8c5f50bde 0x26a41f1850e8b73)))) (q (q (q (w 0x8bc03a81f08a1f 0x381c5c9880880eb 0x16e61a485b88b83 0x235c1c183651b3d) (w 0x36d43b345c5922a 0x171e47087d106a2 0x2fc2186c0f50619 0x54a2e4c5a10966)) (q (w 0x20ac40f882707d6 0x11ec5fd82e082a7 0x61c2f785f11442 0x20a2e8c5d30506) (w 0x1756565857710da 0x178632483e31131 0xb822f3c42b08bd 0x17c4510847b080a))) (q (q (w 0x174c14181870bde 0x3f46f9460985c6 0x1a621881bb00d2 0x30a218c419173d) (w 0x1c4035800f089a 0x10c42d0800680d7 0x712038c8e319e6 0x9b40ae4247848e)) (q (w 0x2c1348b3082bb 0x10c640d882f103a 0x248a226c31b1441 0xe5c47d460b855a) (w 0x3622135c26b14f6 0x13a436943979a26 0xa7c195460f854e 0x5bc59488d68657))))) (q (q (q (q (w 0x238c0d180e7000e 0x137614f84dd19e6 0x752027c04f048d 0x2b417842118422) (w 0x15fc5894247854e 0x12fa178c71d0e36 0x83c38c4611853e 0xd4c56846158e3a)) (q (w 0x9741af83c08c2f 0x10b607e842c8c37 0x338230fc22d1a2d 0x1fdc6ae46238376) (w 0x389c58d41f583ea 0x18a62bb88208c4b 0x1aa2265c4cb08bd 0x3fc40a43338666))) (q (q (w 0xe043a283328c57 0x142c28087648667 0x15d4650824b0efa 0x35aa125c795053e) (w 0x2c42e4462d899a 0x1c241a58847114a 0x2f1c4ae80410716 0x6c45374041853e)) (q (w 0x18be37c854e8163 0x69430046358b6e 0x6940e946378d9a 0x95c66041a580c2) (w 0x147465846398d0a 0x18f62bb887b0c77 0x31e31e8577018d 0x1bf231ec2830bdd)))) (q (q (q (w 0x31c0f5464384f2 0x137c00740c7905a 0x13c43788be509bf 0x191e3788be48c8b) (w 0x10ac0078c270915 0xe8427d8a770c26 0xa0c37a85d30592 0x16d620985b48917)) (q (w 0x8ea332c5831041 0x8ce1cc8233193a 0x14c211dc6811071 0x2c41ec466781ee) (w 0x3fc1d380b18606 0xb64058466d85b2 0xd4c1b287a28163 0x139c1f287f68cdf))) (q (q (w 0x139e283850b0e32 0x291c373804f1821 0xd446cf404f8f62 0x144161803106c6) (w 0x51a338c29f01ae 0x35c0f0404f809e 0x3340698d848ce7 0xd640f0467f853e)) (q (w 0xf943b140d781ae 0x39c3b3469596a2 0x2e5c40f40e781d6 0x14dc06c8821104e) (w 0x344376874d0c86 0x26ac41540d1903a 0x3ae23b8825103e 0x20b429d80c701a2)))))) (q (q (q (q (q (w 0x3445c7882e81a3 0x346416853b104a 0xd241ee82511981 0x19f467980510702) (w 0x206c04e87f480a3 0x64414814b00a2 0x26ac075881d0e9a 0x23c29b853b1042)) (q (w 0x13a028c5371042 0x14440f404f81fe 0x67c09e81d480a3 0x2094028882a813b) (w 0x20b406380d10a76 0x3461a4867280a3 0x20b2075c0d917dd 0x2072028c0510a7a))) (q (q (w 0x11e41786ed008e 0x144023851d09d5 0x71c0f84047905a 0x3484410413d83d2) (w 0x20820e3c467104e 0x18ec275c8270c1a 0x1443c280c70c62 0x344709453b905a)) (q (w 0x1a5440440d19042 0xd241a987a5168a 0x12fc66388630e3a 0x20bc2d38701102a) (w 0x2e9c414882101a2 0x14dc3c286ed0032 0x1e140e3829f0eae 0x23c440d40d18a6e)))) (q (q (q (w 0x14ec29b80d109d6 0x1443c28047018e 0x207441681eb105a 0x14dc06b8820808f) (w 0x14f4023882d018e 0x16743d04047905a 0x152028c4150cfa 0x373c30981f90d26)) (q (w 0x174c14186f30592 0x31e2e9863c80ab 0xa0c30940d18c92 0xe8206bc5d30592) (w 0xb64164828d1666 0xb246d541c78de6 0x7e60de81fe83d7 0x7c42f781bd0ced))) (q (q (w 0xafc20b82c2837b 0x209402388ea8743 0x16c43ff8986882f 0x19f41758b6289d7) (w 0x14ee07687ca85d7 0x20b42a080a31041 0x11e20b80471046 0x1ce039806d001d)) (q (w 0x28e5c486dd17cd 0x214c0768541109d 0x167625c881e882f 0x32f2060c35b0181) (w 0x191401f82030156 0x192454889a10d56 0x17c42f7881507c6 0x12cc14185d30b4e))))) (q (q (q (q (w 0x20ac4148825104e 0xa7c21b86f90a9a 0x1536023894702d2 0x20a441380d1122d) (w 0x19fc01d89c681a3 0x2a444d0803f0b92 0x2d443d5403b819a 0x15a4342833b04de)) (q (w 0x177428d8a230d56 0x169c01d83e307ce 0x5d425980cb0036 0x2b3c193882309e2) (w 0xb0441588250a9a 0x13fc023829f128e 0x19bc19384228037 0x1f0c51186850d06))) (q (q (w 0x1e243c6864907c6 0x5a40bd85ef0be2 0xa0c02384b30b32 0xee41488270ba6) (w 0xfe09581230b79 0x12cc27f803b11ae 0xee412882b0b42 0x4a40938de916a1)) (q (w 0x4e411941278116 0x49c6ff4233853e 0x12cc01d8233024f 0x18bc00d882b104a) (w 0x35aa00dc437008e 0x15d4316403b8aea 0xe2c020895d0466 0x6c41588250966)))) (q (q (q (w 0x4e41168cc08037 0x4e610286408083 0xa7c161812702f5 0xfc3d1878d0b42) (w 0x1ecc2598d651b6a 0x6a43d987a30ece 0x168433e80411aca 0x6c41588250966)) (q (w 0x15416c848a8037 0x1f242348422807f 0x24a020c0770b4a 0x3fc18181991bae) (w 0x15633e83a706d6 0x208c03bc5a70c55 0x2074078844b0b46 0x24e00d881b104a))) (q (q (w 0x23bc2de85a30081 0x24c0ac80418966 0x24e412882b1052 0x231440e80551239) (w 0x56404540559036 0x1546a387a502f7 0x19f42ac88231aca 0x209425980930b46)) (q (w 0x76200dc01b1056 0x289c1b68375116e 0x2c6c05d8bec80ab 0x29bc0ff83e31736) (w 0x95c6a980ae8127 0x15d425785c68177 0xf4404815f0666 0x245441383490b32))))))) (q (q (q (q (q (q (w 0x16942cf863915ee 0x7242d388150966 0x11c40d85a10df2 0x17c0728b46807b) (w 0x108c20787c70a62 0x32c58d83e31342 0x208c37884f1007a 0x16942cf8829180a)) (q (w 0x16f42b48041103a 0xf640d829f0966 0x311a020c635008d 0x2c6c3b38dff0196) (w 0x1840318b5316a2 0x2684222846507c6 0x205401e8a47081e 0x12cc2de85a70ad2))) (q (q (w 0x10dc02084f10c72 0xf64178c051046 0x108c25281cb12b1 0x1f243d3859f0666) (w 0x37fc1a8881d0b4a 0x20bc6028639012e 0x1be40e4803d0296 0x24542cc834911ae)) (q (w 0x17e02384b31036 0x1f3c3ea8d0b0ae9 0x167c3d287a7163e 0x11c44a3884702d6) (w 0x18e409180cd0236 0x10427f805f053e 0xf44178437180a 0x37dc049405f9036)))) (q (q (q (w 0x10ac04383431342 0x14c40a38143081e 0x52c2e984f10de2 0x5c409382c6810f) (w 0x20740788087104e 0x20ac31c80971c0e 0x20bc07f84370082 0x2caa049c01b104a)) (q (w 0x209c21587e71bee 0x207407880870a62 0x20ac09180971c0e 0x10dc02084f10de2) (w 0x20bc04980cb01fe 0x17c48e801b104a 0x20bc6028823007a 0x20a4415801b104a))) (q (q (w 0x245201ec825171e 0x2054123815f137e 0x1f840d180710702 0x1be440d81c919e6) (w 0x359427a881d0b46 0x19f466082510966 0x57c027405f808e 0x10dc2d188230bee)) (q (w 0x19f40b2805f01e2 0x209401e84f5103a 0x209448e882b0036 0xf611088608037) (w 0xf3425084ab006d 0xa5c16340378ab2 0x121443e405f92fe 0x284438385b480e3))))) (q (q (q (q (w 0x21e33e838b1b86 0x24e2ff80450c01 0x17a01ec03d1101 0x7e202fc67d0272) (w 0xf5c15880978456 0x49e16c83a7060a 0x233a0a1c647001d 0x233a03fc07f074a)) (q (w 0x227450188e10462 0x10542d685a905f6 0x1441741cb8706 0x7e64be81d9896e) (w 0x54c1e742058036 0x8140ec881b007e 0x6c41484371046 0xa54291844282a7))) (q (q (w 0x428080150da6 0x235c14f85c50fa6 0x81648a866f0f2e 0x5dc074874505dd) (w 0x2454018866f040a 0x3a6380829f049a 0xfc0938d05104d 0xfe40d86f30592)) (q (w 0x54c2fd816301d2 0x764414882b086e 0x14cc06c40e98036 0x49e00d882301d2) (w 0xd9c4a3816901a1 0x32a2068c01b03b2 0x2b5c1a982bd1612 0x3a401880d1159e)))) (q (q (q (w 0x6c0ec8701068a 0x58c01f882b024e 0x764414882b0bf6 0xc621b81270036) (w 0x353c38384ab0269 0x249c1e6823314fe 0x245408d83bc807f 0xfc6b5834b108e)) (q (w 0xe2c5e384cd0aea 0x373a01fc29f1236 0x35c2b189551b7a 0xb2437885d30506) (w 0xb04163829d02d2 0xc440e882f06b2 0x60441340d19052 0x2074299882101a2))) (q (q (w 0x14cc06c801b0062 0x6c2db803f1036 0x208c4158031103a 0x208408480c0807f) (w 0x2b3c41382830a66 0x6c411803f06b6 0x20ac018881d1052 0x26043288ca8807f)) (q (w 0x1c0448b812d070a 0x20bc1ad882b016e 0xc440e803f180a 0x1f7c40280868063) (w 0xa7c5b985190f4a 0x76440e8d470b6e 0xc4415867d0036 0x1b3c1e68092807f)))))) (q (q (q (q (q (w 0x17c5f5867d0d96 0x76440e8d470b6e 0x2084084882b0cfa 0x208c00d803f0a66) (w 0x10cc48a403f8062 0x14cc41087270722 0x1ecc0d4839b0f46 0x6c2db829f10d2)) (q (w 0x2d8c38083451ada 0x17e41588230cfa 0x1c4c043c5330b2d 0x208c00d803f0127) (w 0x206c4628050807f 0xc9c20a82eb00f2 0x11c018882b0006 0x9a46b94031807e))) (q (q (w 0xc400d81d9103a 0x273c6ac403f9056 0x1bc4018882b06b2 0xc417c80d90c56) (w 0x207429980470df2 0xfc40d8d0f0036 0x6c0ec881d04d2 0x24c41480311056)) (q (w 0x100201fc01b1046 0x32a203cc4ed0b52 0xd1416582b70176 0x1e414040bb8e02) (w 0x174c2f983e3186e 0x5bc3248651104e 0x357430b8a8502d2 0x2ec1a982a11a7a)))) (q (q (q (w 0xc441585ad0e02 0xfc602882f1052 0x208469084bc807f 0xdc315853309c6) (w 0x1be417c85b7102a 0x361c40d8269141e 0x19f45fe84ab1a8e 0x76440e803f1046)) (q (w 0x20ac02380310036 0xde40cf87a6806f 0xdc1c78567099a 0x19f45fe8d470956) (w 0x207401f80311056 0xc9a01bc01b03b2 0x11c01b80798006 0x20540b0804e806f))) (q (q (w 0xd146b6821f1012 0x1c0433e8b6304d6 0x208c02f881b0096 0xc441584370036) (w 0xdc023803f0bee 0x8c405683fa8037 0x19f45b1832d13ce 0xc2d685a90396)) (q (w 0xdc00d8415008e 0x6e018882b007e 0x22dc2c684cb0511 0x1d440af8b4507e6) (w 0xf0c0da88408063 0x134c018805514de 0xde14682750ea2 0x77c27d86e501b5))))) (q (q (q (q (w 0x9d416c837303d2 0xcf201fc2c9051a 0x245a02fc74f022a 0x1fa056c3650cb2) (w 0x9fc2c9407f9a7a 0x2c66ef80b08177 0x381c0a780371029 0x207400d87a50116)) (q (w 0x38c22f40c1905e 0xbb42ca858d0332 0x3461148399075a 0x20bc06883510181) (w 0x206c48a829f051a 0x25f400d881d007e 0x208c40e803f1036 0x2092060c01b1052))) (q (q (w 0xfc40d80c103f2 0x6c4148823103a 0x2094089808e8183 0x10dc06088210c6a) (w 0x208c40e803f1036 0x23e023801b1052 0x30648a820911ad 0x35e0b48655105d)) (q (w 0xfc40d80c1011d 0x208c414801b103a 0x1b2c56c87a4811f 0x5645f5892d02f6) (w 0x2a5c63385de8183 0x209c69b83eb0d9a 0x265c299882100be 0xb2407184370e9e)))) (q (q (q (w 0x209202fc01b051a 0x17e293805f0182 0x30614e862b1821 0x2dc02582c1071e) (w 0x20ba06dc04706b6 0x206c16480db00be 0x208c047882917de 0x227406b882680bf)) (q (w 0xd5c00d8dcd058e 0x17e414808f00be 0x23e019858d0759 0x3bc2e986630b16) (w 0x22a06bc6f1051a 0xde01b80db9c0e 0x20541cd803b05d9 0x20a400d87a5006e))) (q (q (w 0xdc3cd403b853e 0xbb42ba8815035a 0x34401d83930b4e 0x20bc0ec88250082) (w 0x206c14f828d086e 0x2e3c00d8829007e 0x208c0818823103a 0x134201bc05f01b2)) (q (w 0x251a01dc75101ae 0x209c0ba80d186c6 0x206c217882f0076 0x207401b801b007e) (w 0x15ea01bc8231052 0x209401dc35902f6 0xdc411803f8a66 0x2fd202fc05f01b2)))))))) (q (q (q (q (q (q (w 0x7aa06bc3570a5e 0x201414688150c56 0x17c10080d71036 0xdc41188290036) (w 0x177428f8440806f 0x1b14413849f0bb6 0x245c0b48649018e 0x20a414688af128e)) (q (w 0xdc602882f0036 0x20943ad8367053e 0x9d4602882f03ca 0x228a02fc0370036) (w 0x7bc61681c719ee 0x206c46282c901e2 0x38e40e8275051a 0x1474071805f1039))) (q (q (w 0xdc21b801b1052 0x3ec07a84de80bf 0x80405681eb104e 0x205400188211952) (w 0x4b440d838508de 0x2dc45789170b62 0x6c414828d037e 0x17c602882f06b6)) (q (w 0x50201bc047006e 0xcfc177808901ca 0x16542c6838108be 0x381c05583f307ba) (w 0x37fc045876d0296 0xd2414f801b0ea2 0x173c0bb8a5d123a 0x5a41a480bb104e)))) (q (q (q (w 0x1d4413a88d7122a 0x2094020801b105e 0x76401b8869086e 0x152a02fc29f103a) (w 0x19ec0d487b3113e 0x198c06680d30d7a 0xdc00d882704fe 0x2fa433f40b7853e)) (q (w 0x29742d380cd01a6 0x21a402f80b70b9e 0x20bc3a88275053e 0x76401b88250036) (w 0x19b448e405f903a 0x1d44412805f1036 0x9d4411882f03b2 0x209202fc01b103a))) (q (q (w 0x17c3898b8f010e 0x1574105405f9046 0x1d3c043c01b0dae 0x2de4108635104a) (w 0x6c21b882f007e 0xfe023805f1046 0x15b447085bb1641 0x2c0415d40e38b4a)) (q (w 0x157c2e783eb1776 0x38c08188211b4e 0xd6c4578b7908de 0x17c01f852d0e02) (w 0x208c01b801b0d36 0x29bc34884f6807f 0x2ec24480a30d7a 0x5d4413827f0cc6))))) (q (q (q (q (w 0x6c3a8827502d2 0x2ee068803e80bf 0x2ec40d80770161 0x1d44412804100be) (w 0x208c21b882f03b2 0x207413a803f0402 0xacc6f0405f8036 0x151a03bc6f501f2)) (q (w 0xa421e40b18b9e 0x209c13f818903e2 0x132403b800f0162 0x10bc40d88c501e2) (w 0x207413a805f06ca 0x80441180370036 0x1d043014029807e 0xdf42d281990fa2))) (q (q (w 0x80c15f829d0d9e 0x12a42cf80cd01a6 0xd5c0ac82cd125a 0x169c40a82011086) (w 0x35c40d8533104a 0x208c0148037007e 0xa400d8437016e 0x81c03d405f808e)) (q (w 0x20bc4578917113a 0xfc014835700be 0x16b416284ba8053 0xfe2d4841505f6) (w 0x209419a875b07bd 0x206c07885a30b62 0xc193801b007e 0x207402380370052)))) (q (q (q (w 0x209424f828e807f 0x19243dd85a31afa 0x16a448b87af104e 0x6c2d680ad05f6) (w 0xfc1b2881d082a 0x11c01b8003064e 0x35bc6bb403f8052 0x16a445781cb0f9a)) (q (w 0xd6c20a85ad05f6 0xdc0148003064e 0x72a02fc03f008e 0xfc02f82af024a) (w 0xdc0148003064e 0x19544134029808e 0x6c4a3847102d2 0x2c5c04740378052))) (q (q (w 0x3bc2e9861d0cc6 0x20542158a46807f 0x16542c685a708be 0xb1c1f180cb1636) (w 0xfc41381710fce 0x13c400d80371036 0xfe21b80290082 0xcc446d840309ed)) (q (w 0x124202fc0ef0cc6 0x1de014801b0d36 0x1ee2d38a471029 0x22c6ff408f89e2) (w 0x28dc1d681230452 0x179c04740ad8ea2 0x209c05685950b1a 0x10401f834900be)))))) (q (q (q (q (w 0x6c3a884370052 0x17c41380771036 0x2094020803f0692 0x10dc40e81d90ea2) (w 0x2e6a02fc82f0036 0xcc10e858d0e16 0x19ac2e9861d0caa 0xc240cc841c80ef)) (q (w 0xa7415082a3003a 0x5c453e87e7058e 0x18ac4448077104e 0xdc404881b1676) (w 0xbe4378801b02b6 0x10dc02086f9076a 0x11c01485a7102a 0x1de0778262806f))) (q (q (w 0x64a01bc359006d 0x19543318331132e 0x1d3c07785d30c3a 0x209c2a983ce811f) (w 0xa400d874f011e 0x23c01b8824811f 0x250202fc82f00be 0x2b63808ad90552)) (q (w 0x2de4148b8f00bd 0x2094414809300bd 0x36c3d2405f816e 0x7241c9881500aa) (w 0xb9467981db09ba 0x17c02380290df2 0x24e00d87511046 0x1d4427883d100f5)))) (q (q (q (w 0x2e24385862480f7 0x32c7138d2e816f 0x37dc5c480b70e16 0x1f94049881b00f6) (w 0x10400d87510cc6 0xe8203dc823086e 0x1c1c3b083e90546 0xfbc32f8add0fe6)) (q (w 0x173c0d28aff07ce 0x1ec413817112be 0x1a6c0ec88250b4a 0x208c02f80290036) (w 0x21c410405f905e 0xec412874f0a66 0x20bc02f881d0036 0x40c5c7803b9046))) (q (q (w 0xec38985971046 0x20741b1803e8077 0x208c0478825006e 0x28ca01bc82f0076) (w 0x205431588070332 0x169c40d86f5103a 0xcac1d0829d0d9e 0xec0b581a503e6)) (w 0x10dc014804109e2 0x20740ec88251046 0x1fc0371052 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,139103321989175),(3,212944729368084356829397696516),(5,100609676443681),(6,77380144722825282889556030),(8,139102516093015),(9,8486403054310846292009),(11,11953868503918762827785),(12,2040039),(13,16106725429),(16,15101239416),(17,139103321989303),(18,132506789158952),(20,4899381288),(21,127008962437172),(24,5132046386948364940015487828615313),(25,71335183677961896652873934),(27,1040399689415467061),(29,47283899375660),(30,1013427572224737344),(31,558493637693407285),(34,21460573363691889757585447),(35,983093),(37,105015642398841),(38,9334921796638550655048),(39,569517405213632626800811302953),(40,55617339773616002473582665),(41,7010514937119002181767),(42,9445872482560236576913),(43,4612194986215491715130),(44,5132058767558347808823805551616052),(52,8523364123394603802664),(53,968384433085358217),(54,110510113611816),(55,563017027187785773),(56,1013426472713093184),(57,110510717607976),(58,70125113998062017532010536),(59,76473450461726245939503317),(60,8322490455),(62,1139516821147476115),(63,20771459316574032321027953587843792926),(64,1819507580134080556),(65,34155475169369098644021280),(66,29319771890910581945237545),(69,222657614782496),(70,37783101291044113534861397),(72,122407465861130195111559172),(74,486444291267928137),(75,106115355779112),(76,8449568153646620778548),(77,441397847418920998),(78,56628003282952),(79,9335174003719872446516),(80,9076667382909312073768),(81,77380587593332633129156772),(82,14430150728),(83,14294892616),(84,18611220419660878860834362446597111824),(86,563005482315669545),(87,67077793103919),(88,563006585048571949),(92,136901613223976),(94,4685749185468232741331510697033750),(95,1835039),(96,7932955736240762019870),(97,118210789040275),(98,15101239382),(99,1062976521021718568),(100,16980295892),(108,14227513365),(110,117107988668468),(112,16980386006),(115,1787959290716413956),(117,116552595071029),(118,8322211925),(119,1085494519158989007),(120,12953575607),(129,14430150752),(130,16711868488),(131,562985691240636457),(133,56631627276335),(134,8080642276071874658451),(135,309519165702374333741468598316),(136,15101255800),(139,495452588222111785),(140,1031427681042202664),(143,309519165997400627436425879556),(144,4612190477665109000252),(146,8388878357),(150,68723839303727),(151,495442692818870327),(152,15033409589),(155,125907034955959),(156,62129789444141),(158,574473698252265859756737200168),(159,5192923329040936266926642786893864),(161,8523364151433089925252),(164,27203708975713965023019052),(168,292768063391260689),(170,136905372803112),(174,1480759518735482562907052374548484),(178,1080943082788888617),(179,136902151184436),(188,10773132750418941878293),(189,222657614782529),(191,95118829191208),(193,9335097462319832473640),(194,90718635196456),(195,125905154768936),(197,95118829854772),(198,125905692565556),(199,55615199843208263807565876),(200,125905155432500),(202,1026915284114505769),(203,2287643987311497232388),(206,4612077873380773568558),(210,463910896545333255),(212,495452588758982663),(213,9335174032859749425204),(215,16711852128),(216,100617059360808),(217,96218475716648),(218,127005338427432),(219,100616522227752),(220,103910358917182),(221,127004801294376),(222,343044507402265591544284910129212891922472),(225,819750800901324841),(226,1035923583015108649),(230,563003834994483255),(231,123160135106767),(236,15101075580),(238,9187446928742395822239),(240,414377898989232148),(241,14363033724),(243,6789194543930004275240),(244,8560118009300832780328),(246,8560118003803140194344),(248,8560118009300698333224),(250,309518863434048459936100737077),(251,272377941655830038214613516332),(253,16711753852),(254,846777896961876020),(264,26391030841349),(265,106115287662644),(266,20272998840449095182809489202433343532),(267,56826302378620841930293300),(268,72846340749789057327202344),(269,408554368845263309126966394926),(271,41785670074399),(273,9076829514694921470004),(274,9335083949869669654580),(275,9334921797192131969076),(277,106114751782952),(278,56628540219439),(279,106114751537192),(282,84023517550923424750297094),(283,8449577165794013380660),(284,152464945163502311546685179008287045394462),(285,18777576760563608337073105003390361644),(286,4888650045273899197649841059971124),(287,101709120962600),(288,391853303446970375),(289,68725986828343),(290,9076626847213594787892),(291,30239120072723),(293,27808467073957205939494942),(294,563012083210969143),(295,70126220901793321844138037),(298,20771662165439751099645084773223088172),(300,2271852729299684337516471925555249),(303,240186362662805820942515011614),(310,17531453724441157293981700),(312,29319624348487038689271852),(313,33852284393686771224117264),(314,132504104607784),(315,633899657944392071698568478760),(316,136904835899432),(317,12013690932),(318,1121499673590276148),(319,132506789388328),(321,128108608659496),(322,9224227824150619832372),(323,37783101264018117254135852),(325,128108474212392),(326,132506789404712),(328,626470506219228780348556173457),(329,1139543211641413805),(332,563011532918104126),(333,55531042119757),(341,12282388532),(342,12550823988),(346,128108608430120),(347,4612235519709502054408),(348,1139511322648936488),(354,37783027504060120504393772),(356,127005875298344),(357,37783101218971123716530185),(359,846777896962129972),(360,828760198978109492),(361,9076653869361651695668),(362,563017027993190445),(363,101715899752500),(364,106115288719400),(365,846777896961998900),(366,106115557072948),(367,846774597487591476),(368,846777896022474804),(369,106115287646248),(371,14228070487),(372,70126147083293487807922309),(376,2535603291679657116643798167175212),(378,101717106917416),(379,139100906020916),(380,1116998273119723561),(381,68724644716614),(382,9150616447001911697425),(383,9150666052578913615913),(384,8892344059559383654452),(385,855785096552431766),(389,846777897297674292),(390,74355948493304303359090835),(391,106115288719412),(392,9445872477611964604468),(393,900775456515850260),(394,9150666052579047833641),(395,139100905914420),(396,74356022284786945529905204),(397,1022420481855488052),(398,1022418281489924148),(399,309519165370332922820027269124),(400,562979093499682824),(401,8560320698773867495464),(402,72845197092194933309243432),(403,68177841807444),(404,968380035038961716),(405,247727119315271686),(406,68727060938860),(407,33539064520726),(408,1085497268072390852),(409,58337607600927872421331007),(410,106113677393950),(411,77380587498735596114968628),(412,544758000333941088812128059444),(413,62128917282833),(416,8301967182756440096913),(439,9445872513898734166068),(440,8449437548705657290792),(443,6936804524215376068660),(444,62129319690278),(445,1112492474402897972),(446,7932955736241568268447),(447,55615199843208263807606836),(451,1819489987276906528),(452,35737819283487),(456,29017392893580632616321044),(458,4095609579411543261214),(459,3394583755666279964677),(462,76473819184913245789143092),(463,9076626847211917049908),(465,9335137994714801250492),(469,8892235975917911023656),(471,8892344059559316553780),(472,138552692973661),(473,105015575683230),(475,611612505554079163135789662260),(476,37783433377460240830177313),(482,9335097462319832473652),(484,454914145604149284),(485,8560320698774203703348),(486,558513431587323951),(487,15101255764),(489,4787215711312250152694669764755508),(493,1040449725517127830),(505,633901773564526867605167014047),(507,14363033721),(508,9445872508950931685428),(510,1085494519158907081),(512,302088200883787143912926838834),(514,8855504620655411175476),(517,959370087072161844),(518,117107988676660),(520,16644751445),(523,9187298272015702220854),(525,37480722248666069948809260),(528,7932928714642998607924),(529,98531217821736868141146180),(530,8892362092100639424552),(532,6788964824609578360884),(534,9076766473647597805703),(536,9298023766404100423721),(540,9445818456959310471328),(541,563012082741149773),(543,9187586566722411831348),(547,360328106927759365),(548,35738288988177),(550,4706086068665628226504392199807028),(551,9335137974922450968628),(552,1085494519158644788),(553,5302198340),(554,17115838926879333119116646660031455238),(555,224306412503116),(556,8389435469),(557,37783101232484672585809966),(558,77378373754336014173110312),(563,2039910),(565,2211010453760302005698900166688788),(566,7010591510957521100935),(569,116556286443604),(570,37782474043190564507598878),(571,15032918049),(572,76473450452709699157786676),(574,563017030140862524),(575,4990062091780815136696132941717512),(576,1480759518735630159382039777918980),(577,76473450488745095125958811),(579,56631426162767),(584,4132525571261367492649),(586,7637744768020833730696),(587,37782732324629193467346974),(588,463909248687333417),(590,123709890928846),(593,454916894383054889),(596,53331481927712),(598,1040457422434017446),(604,1745097),(605,37782990552020230328475692),(607,562979093835259945),(608,562979093499682854),(609,9445818460256972906672),(610,309513120482948917892873568300),(615,8855477612803018834121),(619,2089330851418863430236513585381380),(624,15053106167432971141196),(626,68726322372663),(627,20771662165439751357913012605045538836),(629,348481215084853312711237929825930897449014),(631,14647120165776485146642),(633,117112150016204),(634,4169428084751191253033),(638,15905824833),(641,463909248217456662),(646,9335174032860353331240),(647,70126146885093315647807548),(648,4990047223805073543605530114949160),(649,8449478081103512387636),(650,9445872513898264363157),(660,508967235394977837),(661,9445818456959310094481),(662,68726389481519),(669,136904298168407),(673,37782732347149391365619756),(676,633901773564576426994089599028),(682,6107602964),(683,666600918867165236),(684,62129319837743),(685,35738289020960),(690,3394583758416736583686),(691,27381039135),(693,53332421550148),(696,77380587467210398722588712),(707,1819489987679674417),(708,5192905997880644498999327881298070),(709,9076883578784056729640),(711,9445872513899807907892),(712,584377824689692690899568074804),(717,968374534258720808),(718,1744968),(727,27203967239142594794635270),(732,574473395282612384192801513524),(736,79172421296220),(744,5111761501162993575770337231405096),(746,34155733477834273908514848),(752,1067461421971505237),(753,1835166),(756,212951379493263056944465543198),(757,1139533865389334624),(764,68726255534125),(765,1294423),(771,8389402689),(772,594281042772628935630511308840),(773,9076816018191838306356),(775,549493036313665555),(776,562980193548214313),(778,68727664771117),(780,563003285440143392),(781,562985690569449504),(783,14905433118057158860849),(785,74357498236005668642414632),(788,14227873885),(789,118209782145054),(795,495452589429956615),(796,508960089106145321),(799,463926289976598566),(801,9445854497301805334568),(803,1040449725516734599),(810,1139543212379906212),(814,463909248888594464),(816,3542180233402932363294),(818,14228103261),(819,9076766473646993825939),(824,36875927229897140192215044),(828,633901471333153050184327233708),(832,508963389318815791),(837,1835095),(848,4575283472122811891761),(854,463924642991120452),(857,563012081197359145),(860,4169419077551936315397),(884,37783101318063511000530990),(912,1067408643198722121),(942,495446542250442814),(946,216055242866692),(947,218254266122244),(948,9445602263833815408807),(949,213858904293420),(950,222652312633348),(951,224851335888900),(952,279807697290302658488111005712),(954,3350793),(957,3186967),(959,3252503),(961,3350807),(962,2039880),(966,3252517),(969,50583239294995),(972,68727060570167),(974,2211037692068238890822261832744966),(977,217707194990636),(978,222105241501740),(979,224854020571180),(985,7382458423),(995,3252551),(996,3318087),(998,222657145061452),(1000,217709342736460),(1001,218259904036963),(1002,224307217989731),(1003,56631627382820),(1005,563012081533165641),(1010,1139543212245393585),(1014,106115557081140),(1019,33853944789827131569438764),(1020,139101174472756),(1025,35738154696735),(1029,74357793388417197140459718),(1030,68727664648261),(1054,8389533797),(1055,67625804152854),(1057,105015642783903),(1059,32989308706842),(1068,5132066193082262229881420199624758),(1070,563003285440167968),(1074,418881500093194260),(1079,15101255752),(1090,8389492789),(1091,15100485704),(1097,77380587633869974691758132),(1098,35738154885151),(1106,67077793439806),(1107,67624126308374),(1110,328789163828887559),(1111,8389361724),(1115,106115691282591),(1118,8053850184),(1119,77380144848943668265959486),(1127,8389509182),(1133,9445872508951536042172),(1134,1153060608666992819),(1136,3320765255823988736044),(1141,1753185),(1144,1121528813735911607),(1146,9445872508950931939516),(1157,72846562326919316090921136),(1161,53330676514871),(1163,8389492796),(1164,136901613240372),(1165,35737819299878),(1166,1294433),(1171,3691388975),(1173,33854018585810625662386222),(1175,35737349390367),(1176,86867257516055),(1177,109960826789897),(1188,30226466255621554296102916),(1190,8389492828),(1191,68725986893841),(1196,34088551882790),(1201,486444291267928132),(1203,15905824860),(1205,1071983720276877513),(1208,54431530385428),(1212,53332018872373),(1213,508942496047636512),(1219,633883637574033570398586331237),(1221,414377898519330836),(1223,454910296508121096),(1227,139103322218702),(1228,563005484597682249),(1232,508960089106333764),(1235,68725651431484),(1237,508960090381426720),(1246,53332018872340),(1250,1067408643198722116),(1254,62129320009773),(1258,563017031214735452),(1260,9076816017641746686098),(1265,68725315903508),(1267,495452589698629654),(1276,118209782145156),(1277,60480052568102),(1281,4095641104608263618604),(1284,495452588557656105),(1285,62129320009766),(1287,62129655570480),(1288,62129319755838),(1295,106113677394007),(1296,70126147164364328548991125),(1297,508967238280945737),(1309,9445872513900143747260),(1310,463918595878494230),(1311,9076843046387410083975),(1318,9335178530960543621308),(1328,12684599381),(1329,131951059410985),(1330,508963388580765734),(1331,807167736395659413863899660294),(1332,14228299911),(1333,131954818285649),(1339,968375087236694163),(1350,77380144830941916288377008),(1352,508960089106317320),(1359,91812442480676),(1360,508963389520142377),(1362,10134659209),(1363,495452590638030889),(1377,62129320009798),(1382,62129655570512),(1383,68727060865084),(1385,8389361723),(1386,68727060791341),(1388,8187682863),(1390,37480832969667857997201452),(1391,68726255427661),(1394,3959873574),(1396,3800484190580187258921),(1400,463909248888660009),(1403,454893802491289620),(1410,59380540940356),(1413,5192923330552536312854939442921660),(1417,33853944789819433645621292),(1421,990910129817288852),(1424,68723839295520),(1425,108312969494662),(1428,22542538678277),(1434,12684599388),(1437,8892371093253319286929),(1439,1819489987478298665),(1441,50583642480708),(1442,77380144655278989489987729),(1444,9445872508951535780027),(1448,27179884620),(1449,26575904844),(1450,132504104681649),(1454,486444291670548557),(1456,463901001410486308),(1457,68727060881470),(1473,563012083211083824),(1479,8389402677),(1490,1085497268072390820),(1491,9445854497302611009720),(1494,100615985488004),(1501,454917444139032612),(1503,58337681405932864185557137),(1514,9335137992517052792977),(1515,8389361729),(1523,9335137996365948010660),(1530,35738154885168),(1534,508967236401635369),(1535,14647102120587555913734),(1539,9150634525732254580777),(1540,53330676531260),(1543,9335137994716412084412),(1546,81920126525508),(1549,1139548160517439581),(1553,8560320698775009263765),(1560,3320765255824324354092),(1566,4612235519709502054470),(1572,68723839320095),(1595,35737282355232),(1596,136901614297140),(1598,9224480048822248685746),(1608,508962288800735305),(1611,47832447107091),(1612,563017029335531597),(1616,84023517582450822507380754),(1620,391854952915779628),(1623,16711852118),(1624,14295171158),(1627,16710811732),(1634,495452587550908438),(1636,77380587570810235804811452),(1643,7584186447),(1650,1112516666678870180),(1656,37782363340203724858834988),(1660,27204041026120537960800260),(1661,563012082741321776),(1663,463901001410486280),(1664,3431445720266246045740),(1665,508963386433019926),(1671,4362469407),(1674,53330676473904),(1675,222105711386670),(1677,463918594737496105),(1679,37782252628212986168188974),(1685,563012082741026871),(1686,30829600855720029130375172),(1691,454910297112125460),(1693,88255311515560969450618884),(1694,68723436593188),(1695,563005484866117705),(1697,454917444138770437),(1698,463926292795170823),(1699,7382507579),(1700,9076653869361651925031),(1706,14646962515047495122948),(1708,508942496182009897),(1709,8389492827),(1711,454889953395261445),(1714,62129789599789),(1716,35737148137504),(1718,563017031214809165),(1719,222105711403052),(1723,51131653275669),(1724,77380144857966263972266129),(1725,67627347927078),(1731,463906499438485545),(1735,436884902143926289),(1736,53332018733109),(1738,8892393620597372223599),(1742,35738289045525),(1744,15101239368),(1748,563017030409134125),(1750,4169428079253633032233),(1756,68726725025851),(1761,67077591801911),(1769,1819484489450373164),(1779,1783457341564592145),(1783,1085498917339480236),(1787,139103053717710),(1789,13429788191944442880044),(1795,9664471073),(1797,941292458858586129),(1801,76473745654667421163258044),(1807,9335137992517052784785),(1811,1031444175731146949),(1814,8523251547150365376551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695793 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe041c781990181 0x206c1dd81d1057e 0x208c6c3825d06ae 0xfc014803b02d6) (w 0x205201bc0371052 0x1dbc1be865b0ace 0xa8c0cc871b0096 0x184031881b053a)) (q (w 0x12fc260870106ca 0xec01b83210c22 0xde02380291046 0x209c32481691749) (w 0x90424888850656 0xc193801b0d36 0xee0238029006e 0xcc43fb83e308a5))) (q (q (w 0x22bc324846f0ae6 0x209c34d8367110a 0x11c01b8003064e 0x2b403f403f8036) (w 0x20a401d803f02e2 0xdc0238003064e 0x16c400d869b0052 0x18c696403b806e)) (q (w 0x184426082a300c2 0xec03781f30642 0xdc00183270e02 0x32a201dc0470052) (w 0x22bc096838508de 0x38b201fc121122e 0xe0440d84c1053a 0x484083803f00de)))) (q (q (q (w 0xed41ad82f90e02 0x1a6c37c88290076 0xdc00183270036 0x238201dc0470052) (w 0x2a40fa8065013a 0x34f42a1403f85f6 0xbec2d1803f02e2 0x11c00185a90b5a)) (q (w 0x194054403f882a 0xfc05883210b46 0xc2d485ad05f6 0xc9c01d8415008e) (w 0x1a6c01480370006 0x21fa00dc0470036 0x2d743514029807a 0x210c1be40378c9a))) (q (q (w 0x133c24d81468077 0x44038403d92d6 0xa62f580290006 0x167c02b82871299) (w 0x15e4270403f919e 0x203432b8b048083 0x17e13a890a80af 0x11a037c01b10dd)) (q (w 0x1c6098801b110e 0x78203dc01b0149 0x1fe41080d90aee 0x208c037882500f6) (w 0x23e00d80a6810f 0x129c25885e912f1 0x23c41085770b7a 0x4cc14888091c0e))))) (q (q (q (q (w 0xd8c0378825004a 0x206c1a4881f1056 0x21c1ac881d009a 0x6c4118071105e) (w 0x1bc412891d008e 0xb641eb40939046 0x1d1401b409d81e2 0x206c12586710bd2)) (q (w 0x1694117815f013a 0x1b24366801f1012 0x262c4de850b0676 0x23c41080d90aee) (w 0xd8c40e81d9104a 0x21c1a4836706b2 0x208a00fc1330126 0x7c40a80bf00de))) (q (q (w 0x12c159830c803f 0xfda01bc6f30592 0x6c40f851d0a7e 0x1be4128047003e) (w 0x11c00d88871049 0x13fc5c78326810f 0x2084037801f008e 0x7e023801f0006)) (q (w 0x209c03d84a31041 0x208c037c087003e 0x1346c8881c80f7 0x6c40f84b91042) (w 0x1c44178047010e 0x207c25c80ea809b 0xd2403f40938036 0x206c049881d0746)))) (q (q (q (w 0x12e4038882f009a 0x21c00d881f00f6 0x1674173404d9056 0x11e023801b009a) (w 0x30c03582e9001d 0x19ec24981c102ca 0x18844b584ad099e 0x21c00d881f084e)) (q (w 0x13600f80470d36 0x15dc4bc863708a9 0x19f429a88210bae 0x7c023804d1052) (w 0x6c40f882300de 0x23c06c404d810e 0x13440d801f15ee 0x3f41c0803c80d7))) (q (q (w 0x5940e1895902be 0x19ec3498199103a 0x12b4267824f102a 0x209c31085a712d6) (w 0x6c40f842700d6 0x11c411869b010e 0xf6026881b003e 0x1b3429a89791041)) (q (w 0x20a40d1867d0c02 0x208c026881b007a 0x11c043801b103e 0x168c043401b803e) (w 0x1b241e6401b8036 0x1dc40ab808a803f 0xf63d98d650f4a 0x1d92023cd170109)))))) (q (q (q (q (q (w 0x8e43be825d0422 0x106415280b301e6 0x2bc4344891b05e6 0xe2c08b86870346) (w 0x1ae1348d14809b 0x1be0ff801b0c15 0x3bc2c584251c4e 0x6c37885d308a2)) (q (w 0x244c30f83be80e3 0x1ee1c5847702f6 0x207403fc7510ae1 0x1c4412882900f6) (w 0x14d440f81870a66 0x1ee00d80111046 0x167c23b84a90105 0x207441588250b4a))) (q (q (w 0x20e00888230a66 0x12cc33e85590079 0x20a41418622807b 0xc6c1bd840d007a) (w 0x1fe4171882505c2 0x20ac04183b503b2 0x14d440f818700f6 0x6c41780111046)) (q (w 0x166c206837080f7 0x1ec40d808785ea 0x6c41780111046 0x21e00d808680f7) (w 0xffc1458ce50a21 0x46417a82ab030e 0x16432a408b8036 0x6c33186f100ee)))) (q (q (q (w 0x13c4203814280b3 0x23e06e823680ef 0x24ca049c5a70099 0x6340e988b7168a) (w 0x169c1e9881502d2 0x236c51d88dd0dba 0x24c40e87510ff2 0x198c02c88290346)) (q (w 0x6c21b80110d36 0x17b436a8a4c80b3 0x103c32485cd0a62 0x2824511860101ca) (w 0xc540d1867d1a06 0x10dc27886f91052 0x16404187f91056 0x199c03b40938036))) (q (q (w 0x268420785a7102a 0x27637884f107c6 0x2240a280f713b1 0x20540a58531116e) (w 0x37dc2d385bd0856 0x12cc27885690b1a 0x191c40a40898de2 0x22458d840d0b4e)) (q (w 0x24c2e9809d044a 0x20ac04182fd1012 0x6c27886f900b2 0x1fe410983d880b3) (w 0x206c07887510fca 0x35a404040838036 0x2c63b808182f6 0x16440d8083103a))))) (q (q (q (q (w 0x23c2ab40838036 0x20c41584f5103a 0x16440d802b1052 0x6c03d80a5105e) (w 0x20bc00888230206 0x16600d807e8023 0x1ee28e80111961 0x1b6c36a851505bd)) (q (w 0x44416407f8036 0x1d3c13f80a28023 0x2092041c01b030e 0x1ec008854111d6) (w 0x6c17b8b488023 0x6c05c864280f7 0x24e3038010811f 0x1c44148c49092d))) (q (q (w 0x20aa038c8230022 0xe2c04980710f32 0x17ca038c011103a 0xd24170831b0a2e) (w 0x15f44a688af0c92 0xb8c081801b0022 0x6c0c3882300e2 0x20a427e80c680e3)) (q (w 0x167446782d5058a 0xe2c00881870e02 0x24e038881d0036 0x27600d83010bf5) (w 0x6f41bd8a3f06ed 0x31c191847b080a 0x19f441485d30506 0x209404e882b049a)))) (q (q (q (w 0x1c404982e30b46 0x6c0088713030e 0x24e33e8dc280e3 0x208c00882430205) (w 0x1a6c68d82988147 0x296051838b0022 0xefc0ce83b9103d 0x233c342853f1ab2)) (q (w 0x2094052882b04d2 0x20741c580a30b46 0x28e03880110e02 0x10640598bff0f45) (w 0x126417982ed0d12 0x5f2052c1a3119e 0x33fc0e8878d00c6 0x2941cc82730f46))) (q (q (w 0x432053c01b0346 0xcc03b851704f6 0x174c077861d0662 0x2b4c32480a71052) (w 0x15f44a7894d0c2a 0x1c0441285a7102a 0x167434d8823076a 0x14cc00d80110bae)) (q (w 0x15f456940339046 0x1ba44a6403f807e 0xfc1c987a70082 0x12cc31c85a50d66) (w 0x14d4081881f0022 0xce41180331056 0x4c20a87450931 0x382c40440139052))))))) (q (q (q (q (q (q (w 0x146c29585cb07c6 0x259a01fc4f3093a 0x1062e586bb0ad2 0xfe24e8439007d) (w 0xfc263868d0081 0xfc16b8c22807f 0x209419a875b013a 0x4c2e9861d0b46)) (q (w 0x12e42ce85b1102a 0x4e00d80330022 0x100201fc67d0499 0x116c15282ef0a42) (w 0xb2a020c5a90e02 0xadc48b8525065e 0x1c040208651187a 0x93434285ad007e))) (q (q (w 0xadc2d4845a807f 0x1a1401f83930596 0x14fc40f85ad049a 0x4c41585a3104a) (w 0x175c03880a30066 0x374a009c0110e02 0xce17982ef0336 0x22a01fc0871035)) (q (w 0xdc440f840d036e 0x10600d881b05ea 0x12c18181b70819 0x4440d82f506e2) (w 0x1e7438d40718036 0x20fc36689a7091e 0x105451e803913ce 0x3944148349081a)))) (q (q (q (w 0xac17a811906e2 0x104008881b00e2 0xfe00d803f1046 0x2094020c6071039) (w 0x1c600d80110426 0x26402589f905a5 0x206c15586f500e2 0x14cc00d88230022)) (q (w 0x206a038c0131046 0x1a2c03840778026 0xbec59088e0810f 0x105432e85ad0b52) (w 0x22e00d800b0c36 0x1444158a1f075d 0x16dc045881d0426 0x368400d802b1052))) (q (q (w 0xfc0088077010e 0x4641680710026 0x10542814013995e 0x460d78010807f) (w 0x4600885a30025 0x6e400d8c1b0b21 0x4e3318be70dba 0x14628785b91299)) (q (w 0xe2c009882f0762 0x61c008881b1042 0x1752009c01b04fe 0x20ac038c59f02b2) (w 0x14203bc81b1042 0x4c03b40518036 0x31dc02340138022 0x5640bd84a90b3e))))) (q (q (q (q (w 0x118c3ae40478b4a 0x16f42d28b510472 0x15dc1c38d69069a 0xe2c0ac83bd18ee) (w 0x1a6c40d88210b4e 0x20aa03bc0130022 0x206c03b801300d6 0x24c0d18d7a8027)) (q (w 0x11e440e406b8cfa 0xd24024837680ef 0x9d445781f103d2 0x61c41783b1103a) (w 0x6c008823f04fe 0x6c0c3801100ee 0x49430c8b128093 0x16945b0846b045a))) (q (q (w 0xd544a6820f0b4e 0x1ba03bc70108fa 0x25ac1fe845f0d1e 0x1be2e986f101de) (w 0x63403780771051 0xd24324859102d2 0x20841d8847d129a 0x442eb882f0e02)) (q (w 0x1be00d86330d36 0x1bc40e87f90745 0x49430c406f8036 0x18542cf84e70fee) (w 0xec440f85a5129a 0x175c41787011042 0x1d1417940778022 0x1d943be80f3198a)))) (q (q (q (w 0x74c2b28063048e 0x169c2d281a3034a 0x5a446d88290ad2 0x1fe423c87510a92) (w 0x1dc410881f103a 0x12434d801100de 0x1702024c01b1036 0xa2c03a80110762)) (q (w 0x1be00d882b030e 0x3c0ff81b303d9 0xab40c183cb00e6 0x1fe4167831b04f6) (w 0x6c0c3828b00de 0x182401e882880df 0x206c11f806f103e 0x207441180491056))) (q (q (w 0x1be00d80110026 0x141400e859f1291 0x1854328846b04e2 0x1c042d3894d0b4a) (w 0x20842eb882f0762 0x44314401d8022 0x2ca4123876480e7 0x1b3420f85070f8a)) (q (w 0x282430085a50086 0x10e33e81a31a06 0x5940e1815f00a5 0x1a4c24d8815116e) (w 0x25ac2d383c50cf6 0x174c31084ad099e 0x7403980431052 0x124415881d086e)))))) (q (q (q (q (q (w 0x44410881b1046 0x44037854f0036 0xb9a009c0130b6e 0x20b4009801d8022) (w 0x17c42f085ee8027 0x12600888208087 0x6ac1a489131039 0x1bb400886311c26)) (q (w 0x7ec417882b0036 0x4c02480ed1046 0x14c48c885880a7 0x4c008882f03f6) (w 0x90c40e40538036 0x168c41186ed087e 0x14c009881b0c62 0xb82029c82b0036))) (q (q (w 0x1be00d8011089a 0x17d418e83e31829 0x23c03787310bde 0x20bc0c380b904f2) (w 0x6c07688230dda 0x20a427a881e80df 0x1bc13483be80e7 0x208c029838b0a7a)) (q (w 0x1be009804901da 0x23a03bc53d11d5 0x168c41186ed00e6 0x642db875f00ee) (w 0x1bc38983b50d36 0x1be0ac801300a6 0x205402a8a630d51 0x1d3433e85a7011e)))) (q (q (q (w 0x12cc0b3869b105e 0x119c40e8077103e 0x12cc42e801b0dda 0x205202ac077103e) (w 0xf8418885a7116e 0x20bc3a687f9013e 0x1ce00d881d02ce 0x16942cf86530975)) (q (w 0x1cc33e843b159a 0x207c25980550296 0x1bc475846700ee 0x206c02980130092) (w 0x14e07688228027 0x20c4cb84c7027d 0x6c00988250e9e 0x1be00d818a80ab))) (q (q (w 0xb42039c01b059d 0x6c16d40778036 0x21e00d81668107 0xb72045c01b061d) (w 0x6c16f40938036 0x27600d82e08133 0xaaa04fc01b01b9 0x6c15640a38036)) (q (w 0x2b600d81908153 0x8fa058c01b0ff1 0x6c18540b38036 0x2ee00d827c816f) (w 0xc5a060c01b0fd9 0x6c12240c38036 0x33600d8216818f 0xcda068c01b1125))))) (q (q (q (q (w 0x6c0fe40d38036 0x36600d833881af 0xdda06dc01b06dd 0x6c1bf40dd8036) (w 0x3a600d839c81c7 0x84a075c01b073d 0x6c1db40ef8036 0x2f600d80bc81e3)) (q (w 0x102a079c01b07f1 0x6c18c40f58036 0x3f600d8d3a81f7 0xaa081c01b0819) (w 0x6c11e402b8036 0x42600d8420820f 0x10fa086c01b0851 0x6c22741138036))) (q (q (w 0x46e00d8450822b 0xca2091c01b031d 0x6c63c41258036 0x4c600d8300824f) (w 0x47a099c01b0a25 0x6c191411f8036 0x2e600d80b8826b 0xb8a09fc01b030d)) (q (w 0x6c11141418036 0x51600d82268287 0x6120a3c01b0509 0x6c005414f8036) (w 0x54e00d82f48017 0x4620abc01b02fd 0x6c1b841198036 0x58e00d845c82b7)))) (q (q (q (w 0x8620b2c01b0571 0x6c0bc41678036 0x5be00d858e82d7 0x2820b8c01b0b35) (w 0x6c2c840a18036 0x5de00d85d082eb 0xefa00dc01b0861 0x4a61c58bf50252)) (q (w 0x15641780551055 0x343c40482511af1 0x19ec40f804d0892 0x20741c581170a72) (w 0x209406481d90e9e 0x20bc00980110cc6 0x20ac02a804901da 0x33c43fb8db880ab))) (q (q (w 0xb54028857f0ade 0x175c46786890d0e 0x9fc09f838b0e02 0x1da2028c04900aa) (w 0x4f433280c9966a 0x2cc3ad827503d2 0x17dc0088051103a 0x154412827f027e)) (q (w 0xa9412a40518026 0x14b424682d50da2 0x68c578838b1236 0x2ca428441178e02) (w 0x16ac2b385af0ede 0x2942b7861482f3 0xa9c64c817908ea 0x123420c86d1054a)))))))) (q (q (q (q (q (q (q (w 0x1c040d1849905da 0x19412881d4814b 0x18541a480a707ba 0xe6c19a8665115e) (w 0x207c05283810726 0x45c40e875b0a72 0x442eb851d0e02 0x20940d1804900aa)) (q (w 0x2bc202ac0510026 0x21c0984065882a 0xfc4988065103a 0x208c001882d117a) (w 0x4c028882500aa 0x209201fc82b0092 0x37bc08340518026 0x1ec41480110236))) (q (q (w 0x3b4331874f1046 0xe645894055905e 0x102433d8461119e 0x19240568331020e) (w 0x2b4c4a680430c2a 0x208c38085390cca 0x174c30e882d0006 0x175c02a88290032)) (q (w 0x14401f80490022 0x10e0738196807f 0x141a01fc03f1055 0x504098405590ca) (w 0x15fc2b7866080cb 0xfe01f881a814b 0x123436680550cc1 0x19f450486010aaa)))) (q (q (q (w 0x29e29c805080ab 0x1fcc3518dfb0a09 0x23843b584ab07ca 0x1b243838413034e) (w 0x14a44528a1106f2 0x207433e87b30716 0x14400285d7103e 0x12401f882f014e)) (q (w 0xa7404c40ad9052 0x6640da891b0186 0x2074097867b0c26 0xa0c09a8a2107c6) (w 0x2b42e986f10a72 0x20bc002813f0022 0x29aa056c04900a2 0xd241eb8333045e))) (q (q (w 0xe6c19a8665115e 0x20740598b630702 0x4c00888291a56 0x29c01f80ad0d36) (w 0x80434284c4814f 0xcb44a6891719ae 0x2cc324847b0cee 0x4d40bb85ef1042)) (q (w 0x29c2e985390506 0x1a6c00880ad0e26 0x29e028813f007e 0x1e4c283801f0901) (w 0x21bc028401f872e 0xd341ae801e815b 0x20846ac8d9d0252 0xe2c0098011015a))))) (q (q (q (q (w 0x7e053803f04d2 0x41e250868317f9 0x229c179860f1aa9 0x207208bc7d301ce) (w 0x1444178005800a 0x95c3d2401f803e 0x2d8c414411b84c2 0x4a600f803f0736)) (q (w 0x4be46786830721 0x2ca41238653000d 0x340c02a832d0352 0x20a40d1867d16c6) (w 0x4c09480ad0092 0x29c00f803f0a3a 0x1a7434f847e800f 0x233c23a867b1ab6))) (q (q (w 0x299a02ac701056e 0x45c000806307da 0x16cc2d587d10f8e 0x18c18f40018736) (w 0x11d402a855100c2 0x1f6c38080af025e 0xfb406a850a80ab 0x47c0ae876c80c7)) (q (w 0x1e943ea860f00c6 0x160c38c8ad50f4e 0x1c0402a83930732 0x14742fb87db0002) (w 0x174c05680490de2 0x29c00985d7000e 0xfda000c03f003e 0x22f2003c0010022)))) (q (q (q (w 0x20b2009c0070026 0x34ac40e4007800e 0x1d2c3ac882f1052 0x9e405c80f1011e) (w 0x4409f80070032 0x4c21b8051007e 0x7600e882c803f 0x1c4118dad08cd)) (q (w 0xfc0008013003e 0x2cd408c40019036 0x1e02485830002 0x2072009c9e31045) (w 0x46437a801f8142 0x31c061403f8002 0x54c401882f0c56 0x1bd400581190692))) (q (q (w 0x14c003c0070002 0x32c00940518092 0x144024800702b6 0xfc003c00102a6) (w 0x79c55281328027 0x217c060822b0362 0x56c08c813f0022 0xfe003800102a6)) (q (w 0x4e01f80130821 0x1c00986ef003d 0x106a003c0010232 0x351c3548a0f0272) (w 0x2c2eb897b18ee 0x19f4003800104d2 0x19ec2d281f68027 0x94440484d90d7e)))))) (q (q (q (q (q (w 0x14741df855b1b1e 0x1c000800b18ee 0x7e3198663086e 0x18140e28039083d) (w 0x1afc33d82490b4a 0x2cfc40487c909b2 0xac28e825104ce 0x198c21b80070002)) (q (w 0x5d201cc1990c66 0x7441a481690aee 0xdf40cc80390782 0x205400f8381070a) (w 0x28c3318633104a 0x1c417800b0092 0x7e05f882b0002 0x7c4128047103d))) (q (q (w 0x40158829000e 0xe637f88be803f 0xd244048a3b09b6 0x24bc401815104a2) (w 0x198c3a7800b071e 0x34201fc0070002 0x265c34885890dbe 0x202426d8e1f0d82)) (q (w 0x11e3a7825104ce 0xe0460785c3009d 0x11c1e083bf0692 0x2c01f862b102a) (w 0x401580070dea 0x14e43a7807b0cc6 0x7e00f882b105e 0x401580131051)))) (q (q (q (w 0xd841784013803e 0x2c8430d87010bae 0x4005804918ee 0xed4172801b000e) (w 0x4c00380010e26 0x31c53481c48027 0x4e00988228037 0x1d54345401f803a)) (q (w 0x7c09386ef174e 0xfe41580130002 0x10541c08d490c09 0x207c414867d16c6) (w 0xac05188250a8a 0x7c09385a30dde 0x4c01f804901da 0x3240e240138002))) (q (q (w 0x1d6c18281010cca 0x4dc04581d90286 0x442f1881d1056 0x4c003802b0146) (w 0x87a003c0010dea 0x1c041968d6d0ca6 0x20540ec867d16c6 0x1c2f1881d1052)) (q (w 0x4c000802b1046 0x1c092881c800f 0x4c000801d1046 0x217c0928872803b) (w 0x4600980010022 0x2ea009c0131039 0x445d6805314c2 0x4c0a1800703ba))))) (q (q (q (q (w 0x4051801d0dde 0x207a008c68b000f 0x1514414882b14ca 0xc140cc88f10022) (w 0xac05186ef024e 0x400e8013026e 0x161c1df4001800e 0xe2c0ac817b1812)) (q (w 0x206c29a881f000f 0x209440e88231042 0x3d406b800e8023 0x5c408180fa8027) (w 0x207a00ec6f502a6 0x2c63b85350102 0x247441080ff003a 0x27c0a78076803b))) (q (q (w 0x208c00e8010803f 0x962008c81d104a 0x16f41df85a50536 0x5644898007069a) (w 0x209c1c5859f0aee 0x1e40d80010022 0x7614d81490109 0x34dc36483951b85)) (q (w 0xe2c2c085511aee 0x32843bd87888057 0x1b44274820d02d6 0x141428589630792) (w 0x2b7c23a403f87d6 0x126015803e808f 0x2092023cd3f008d 0x206c0088071000e)))) (q (q (q (w 0x5ec1c34007904a 0x1e003881c809f 0x20bc18381651085 0x169c303862b102a) (w 0x1460a986f50146 0x15dc6b4801d0b79 0x167c63b85a5104e 0x4402880010016)) (q (w 0x2a7c01d4007800e 0x28c100825d02da 0x207400388248023 0x50419240079046) (w 0x9d43a88162803b 0x55c45b403b8162 0x14e02c803b00a3 0x40c007814f0139))) (q (q (w 0x191c414405581ea 0x207c415803d00b3 0x206c48e853500a6 0x20bc058805502e2) (w 0xf61da84f10282 0x20a432b859f0a85 0x202402a80690e32 0x253c1a4836906aa)) (q (w 0x205429a881f115e 0xf4380857d0b4e 0x40a08821104e 0x22dc0ab813c807b) (w 0xf400340538752 0x1fc216403d904a 0x36c3358df7032a 0x2405884f102de))))))) (q (q (q (q (q (q (w 0x117a004c0010ea2 0x1c2c2168df711ea 0x13c43a880090daa 0x2a8402c40098162) (w 0x205427880091056 0x2600088270b4e 0x16f45a284b51011 0x36c3358569116e)) (q (w 0x1563a880b102de 0xa4c28d80350329 0x1a3460340358002 0x16f424f86c50d82) (w 0xd42b48df70e52 0x1b84386809916aa 0x1d4440f80b100aa 0x301c01840358002))) (q (q (w 0xfcc6fb85951676 0x1d4401a814b1c0e 0x429a80b109e2 0x146c1f184228063) (w 0x16945a985690f8e 0xd625984a90b7a 0x1b941ea84951015 0x2c8c017809901a6)) (q (w 0x1f143b280ab001e 0x16c030840f0846 0xf8c54889a10b4a 0x1ae408180b10a36) (w 0x20a441584b3104e 0x1b740b7402f8002 0x125433a808907aa 0x264013802d00de)))) (q (q (q (w 0x39407b80bd001e 0x37dc2ca83db0856 0xd40a58e07005e 0xbfc55088290de2) (w 0x2408180311056 0x14d440f80b109e2 0x441385a7102a 0x170445b8bbe804f)) (q (w 0x15a4054882b00de 0x4c0078031013a 0x3d4004810301b2 0x205427880b1004e) (w 0x22b411a40098b4e 0xcc0cd8ad905da 0x167c5a888e11862 0x207c2d28b530efe))) (q (q (w 0x2b4c32c86570a6a 0x20bc380857d0e32 0x1c41385a70012 0x49448e40098002) (w 0x208400480139036 0x26412803d000e 0x30c424f8d95119d 0xeac70385a50b7a)) (q (w 0x167c2a18829084e 0xf8c13a80250c92 0x2b7c091882b0e32 0x22bc41e836906aa) (w 0x438088270282 0x1b40dd801c804f 0x20bc1d88026803b 0x94029402789fe))))) (q (q (q (q (w 0xb60a082750076 0x1ecc11d84870ee1 0x19f434089cd0676 0x173c2bb802d1056) (w 0xed441382e51052 0x421b85a7102a 0x55c06e8166805b 0x50401d801d116e)) (q (w 0xf5a00ec2b50162 0x57c117807500a2 0x7441585770b82 0x20540a0802d056a) (w 0x2401380b10b4e 0x15dc066401d800e 0xfac071882f0162 0x24413801d103e))) (q (q (w 0x4c00080070282 0x35c06f401d800e 0x2c4054807d028a 0x7600e8824804f) (w 0x9cc6f3805d0ecd 0x9b40e881d3124e 0x17742ec860f039a 0x1854138850507ea)) (q (w 0x1c0456f894d13aa 0x209c27f882f0762 0x3322016c001076a 0x13fc23083f1138a) (w 0x135c04d8a02805f 0x68c553863f0b9e 0x7fc2b081468063 0x19ac394845f116e)))) (q (q (q (w 0x1b0c362868f0cd2 0xa4470385bd093e 0x189c21384c31616 0xce3a880b10de2) (w 0x173c6a1859f0061 0xd1c241816e8063 0x2d541e380a90e1a 0x109c5858033022a)) (q (w 0x1bc43a880b10c4e 0x15ac0b68adc8067 0xfac04a83c90b4a 0xc44148033103e) (w 0x13fc4158751005e 0x205401680b10e26 0x441385770b4e 0xfc43268962805f))) (q (q (w 0x258c327825e8063 0xce2bb80310a0a 0xa9404c80af0435 0x328414e86cb0d9e) (w 0x328201ac0cb019e 0xd44de87930da2 0x68403340358aee 0x46c0b681d103ae)) (q (w 0x1e0c01a83931862 0xcec22b87cd0eea 0x169c01983f50062 0x16942cf83eb0aee) (w 0x2c42d3802f0066 0x4c0008827005a 0x1c004801d104a 0x10441740079046)))))) (q (q (q (q (q (w 0x20a4046882a8013 0x400c8cb7104e 0x244124013905e 0x7665780068013) (w 0xb600381051045 0x56441085771355 0x1bb4286882b005a 0x24411801d0172)) (q (w 0x26412881d000e 0x1a00ec1550225 0x74009402d8a6e 0x209400380090dda) (w 0x14c40e784348027 0x1b843738a6901b6 0x4ec0ab8073013a 0x25c1ec83e1116e))) (q (q (w 0x14f43768019004e 0x2e429b874d0162 0x2400380130bc6 0x41400340099046) (w 0x20740ac804e8027 0x2400381271036 0x6c075401d8026 0x206c2d3862b0212)) (q (w 0x7440e8159009e 0x1bb400480190026 0x209a004c02d000e 0x332009c00101c6) (w 0xfac009882f0162 0x20840008577104e 0xb40048785010e 0x119a003c825000e)))) (q (q (q (w 0x208a004c8271542 0x1e44164007800e 0x1e2d180068027 0x6e0a981b708d9) (w 0x209a00ec51d03c5 0x1c41240278002 0x1a016c0c5000f 0x1a84223402f8a66)) (q (w 0x2c1435687d701fa 0x16fc54640338b9e 0xa3413b80f3132e 0xfac01988290de2) (w 0x1e8c3c68539103e 0x944493835d069a 0x1d3c2d58389112a 0x1c013882f1056))) (q (q (w 0x14e4024881e8067 0x1c2db88210066 0xce1c5802d004e 0xd3412980430f45) (w 0xe2c44a8d0f06ba 0x1794363800c806b 0x9441fa8d4302e6 0x202426d8d0f006a)) (q (w 0x1c3a7838b02a2 0x2cec4cb8bd4801b 0x20a4224880902c2 0x205429c881f009a) (w 0xcc4158821001a 0x20bc01680270716 0xc4a006c0071046 0x20c0b480cb0a72))))) (q (q (q (q (w 0xce0518821016e 0x30c401862b018d 0x1c01980358692 0x206c0a986f50016) (w 0xe439c4033804e 0x25c201cc0070e9e 0xfac04a85df1aee 0xe43248539103e)) (q (w 0x2024128834909b6 0xe3c0a8892f1006 0xee0058821000e 0x387c01c85690e41) (w 0xd24128880909b6 0x1c1de83bf0892 0x387c1a089968073 0x24cc13381d4807b))) (q (q (w 0xdf40cc803d1012 0x14e440f80390702 0x2c01d88150c56 0x20ac40d88210146) (w 0x20bc411800d0066 0x360168027000e 0x34016866517ad 0x1354012805e801b)) (q (w 0x263c00a8bba804b 0x2d42fe80e709de 0xa940e682ed05de 0x15c2fc85430fa2) (w 0x16cc46787010b9e 0x58a00ac39b0b56 0x20a2016c0930766 0x19e440f828d002a)))) (q (q (q (w 0x1c4c467867b004a 0xb440a839b03b2 0xb9413a81410262 0x9600080070eb6) (w 0x10a016c539000d 0x7cc0cd8ad91abe 0xe6c013892b0fa2 0xb400a881e8067)) (q (w 0x233c2d985ab0066 0x9422c87010736 0x1c40e81d91056 0x56013800d1046) (w 0x114c61880a50c29 0x207c1f580471a7e 0x5429985391042 0x9c41185b708b2))) (q (q (w 0x3440e81d90e02 0x4341e74015800e 0x76400a80ef110e 0x208c0138007103a) (w 0x1c4118111001a 0x3a41648c7c801b 0x3c27c80f914ee 0x54c0b8816501ae)) (q (w 0x5600080a30dea 0x150c012c11d108d 0xd842c283bd0242 0x9c2d482d517ae) (w 0x2cc0a9881b0716 0xb600680790e02 0xe2c1de80251951 0x961b0812d0b0a))))))))) (q (q (q (q (q (w 0x3c2a180371051 0x12c00f8b210036 0x9440d80a30016 0x20545eb85850ae6) (w 0x208438085b11b52 0x9c016800300f2 0x1942fd400f801a 0x34003800f103a)) (q (w 0xa4417400f905a 0x3200dc51d0b6e 0x1614654401f80f2 0x2c63b8b2117ae) (w 0x206c68d84e4804b 0x1c046d48025001a 0x34013800f003e 0x3400d8006803f))) (q (q (w 0x5c3eb401b803e 0x1f043b6817303a6 0x325c57287a70f4a 0x42c02b81a30bf2) (w 0xc2e78ae91a8a 0xe380800d004e 0x85200bcca90019 0xe4c15287b306aa)) (q (w 0x9c22c8701002e 0x16a40b98cf8802f 0x2b6417981d10b5a 0x1c0400b83990336) (w 0x9c00684590006 0x19641b489168007 0x9c007881b0006 0x16c400640038036)))) (q (q (q (w 0x20740778130801f 0xc172800f102a 0xe416801f000e 0x207a007c0070a82) (w 0x208407685451332 0x340138007001e 0x1ac001c82b0006 0x1c29c8822801b)) (q (w 0x14140958508801f 0x5c6488566802f 0x1e9c017882107d6 0x343c1ae834d04b6) (w 0x384413881f1006 0x40a68003000e 0x198200bc82f001e 0xc401f8b43020e))) (q (q (w 0x14cc41083eb0056 0x3c0708827103e 0xc00385b70716 0x206c0008017105e) (w 0xd3c1af8d00802f 0x245c22c86850d06 0x209c325894d065a 0x5e0008003002e)) (q (w 0x2c0a980350029 0x22b404840158dea 0x26440f88210196 0x5a40b9800f0a66) (w 0x440cc8d6f03a2 0xd241c0881506fa 0x9a44bd83bf125e 0x1c4118827002a))))) (q (q (q (q (w 0x5c00580a30006 0x1a0c68f400b8002 0x245c410856f0d0a 0x1164017894d065a) (w 0x20bc41188270c96 0x2e00080030016 0x442a800d1119 0x2154695888c801f)) (q (w 0x11ca008c0010006 0x1a006c84f001a 0x2072002c82f000a 0x20bc002881b0046) (w 0x2e0058005800e 0x2c013883d0005 0x20f437c80130017 0x3a009c0270006))) (q (q (w 0x400988910032 0x1c0098020801f 0x5e6958002802b 0x20b200dc01d0015) (w 0x5c414401d8026 0x11200bc0190036 0x282c1c6838504ca 0x215c5618b6319f6)) (q (w 0x7400c8011002e 0x4600a80030036 0xd7c3428683021d 0x9a46dc8acf1706) (w 0x5400680ed0c96 0x3c001800b0026 0x287c4c3400d8022 0x209c233881d0eb2)))) (q (q (q (w 0x2c00180070b6e 0x7400080b9000a 0x740018009001a 0x13ac20b40058002) (w 0x64043875910ae 0x1442d884d10aa 0xc00385b7001a 0x1600080130016)) (q (w 0x74005853b000d 0xc141c08b62800f 0x28c33e89fb0332 0x1400e86ef024e) (w 0x20a441380070006 0x801d0032 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h28 h44 h47 h52 h58 h59 h63 h64 h76 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,Z1754,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4131,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1220,(R u101 Z1941 101),Z2813⟩,⟨Z558,Z1384,Z2124,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z921,Z1553,(R u14 Z2347 14),Z3427⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z3929 u12 12) u76 76),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1109 85),(R Z1788 u33 33),Z2676⟩,⟨Z401,(R u57 Z1242 57),Z2017,Z2875⟩,⟨(R u14 Z682 14),Z1438,(R u47 Z2183 47),(R (R Z3183 u58 58) u190 190)⟩,⟨Z944,Z1580,(R u47 Z2387 47),Z3519⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1158 85),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2696⟩,⟨(R u65 Z443 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2042,Z2909⟩,⟨(R Z772 u111 111),(R u85 Z1488 85),(R u108 Z2261 108),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z982,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u108 Z2473 108),Z3641⟩⟩,⟨⟨⟨Z151,Z4069,Z151,Z151⟩,Z1195,Z1905,(R Z2778 u53 53)⟩,⟨(R (R Z508 u76 76) u78 78),(R Z1339 u122 122),Z2060,(R u121 Z2941 121)⟩,⟨Z812,(R u14 Z1516 14),(R u101 Z2311 101),Z3317⟩,⟨Z1030,Z1658,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3895 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R Z1760 u97 97),Z2627⟩,⟨⟨Z335,Z4138,Z335,Z335⟩,Z1224,(R u47 (R u37 Z1960 37) 47),(R u63 Z2824 63)⟩,⟨(R Z644 u5 5),Z1391,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z925,Z1559,Z2356,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3933 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,Z1801,Z2680⟩,⟨Z405,(R Z1256 u17 17),Z2022,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u14 Z687 14),(R Z1446 u76 76),(R u108 Z2198 108),Z3192⟩,⟨Z956,Z1587,(R u63 (R u47 Z2394 47) 63),Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z1845,Z2753⟩,⟨Z455,Z1315,Z2046,(R u57 Z2924 57)⟩,⟨(R Z776 u111 111),Z1500,(R u108 (R Z2271 u76 76) 108),Z3301⟩,⟨Z989,Z1640,(R u108 Z2480 108),Z3649⟩⟩,⟨⟨⟨Z173,Z4077,Z173,Z173⟩,Z1200,(R u37 Z1910 37),Z2793⟩,⟨Z528,Z1355,(R u57 Z2074 57),(R (R u121 Z2945 121) u122 122)⟩,⟨Z883,(R u14 Z1520 14),Z2329,Z3322⟩,⟨Z1037,Z1725,Z2583,Z3765⟩⟩⟩,⟨⟨⟨⟨Z35,Z3907,Z35,Z35⟩,(R u21 Z1086 21),Z1770,Z2641⟩,⟨⟨(R Z348 u69 69),Z4145,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1228,(R u101 Z1985 101),Z2842⟩,⟨Z663,Z1422,Z2152,(R (R Z3155 u117 117) u127 127)⟩,⟨Z929,Z1565,Z2367,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3963,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),Z1811,Z2684⟩,⟨(R u1 Z417 1),(R u121 Z1274 121),Z2026,Z2894⟩,⟨(R (R u14 Z696 14) u142 142),(R u21 Z1458 21),(R Z2222 u111 111),Z3199⟩,⟨Z967,(R Z1603 u127 127),(R u63 (R u47 Z2401 47) 63),Z3560⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R u108 Z1862 108),Z2767⟩,⟨Z469,Z1320,Z2052,(R u57 Z2928 57)⟩,⟨Z785,(R u14 Z1506 14),(R u47 (R u37 Z2278 37) 47),Z3305⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1646,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3665⟩⟩,⟨⟨⟨Z180,Z4112,Z180,Z180⟩,Z1205,(R Z1931 u166 166),Z2797⟩,⟨(R Z533 u12 12),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2093 121),(R u121 Z3039 121)⟩,⟨Z898,Z1537,(R u14 Z2336 14),Z3328⟩,⟨Z1041,Z1729,(R Z2591 u122 122),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z3923 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1105 85),Z1775,Z2645⟩,⟨Z371,Z1233,(R u101 Z1997 101),(R (R Z2858 u117 117) u127 127)⟩,⟨(R (R Z669 u69 69) u78 78),Z1429,Z2161,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z936,(R u63 Z1571 63),(R Z2378 u78 78),Z3503⟩⟩,⟨⟨⟨Z88,Z4022,Z88,Z88⟩,(R u21 Z1144 21),Z1819,Z2689⟩,⟨(R u65 Z434 65),Z1288,Z2031,Z2901⟩,⟨Z755,(R u85 Z1475 85),(R u108 Z2254 108),(R Z3206 u122 122)⟩,⟨Z971,Z1620,(R u47 Z2437 47),Z3613⟩⟩,⟨⟨⟨Z139,Z4061,Z139,Z139⟩,Z1190,(R u101 Z1889 101),Z2771⟩,⟨Z479,Z1331,Z2056,(R u121 Z2937 121)⟩,⟨(R u14 Z793 14),(R u14 Z1512 14),(R u47 (R u37 Z2291 37) 47),Z3309⟩,⟨Z1017,Z1654,Z2547,Z3689⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4120,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1216,(R u101 Z1936 101),(R Z2804 u117 117)⟩,⟨Z554,Z1372,(R u121 Z2106 121),Z3052⟩,⟨(R Z904 u17 17),(R Z1547 u78 78),Z2343,Z3384⟩,⟨(R u85 Z1060 85),(R Z1735 u33 33),Z2607,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),Z1755,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z326 u5 5),Z4133,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1221,Z1957,(R u63 Z2814 63)⟩,⟨(R Z559 u76 76),Z1388,Z2135,(R u57 Z3111 57)⟩,⟨Z922,Z1554,(R u14 Z2348 14),Z3430⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3930 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1110 85),(R Z1791 u33 33),Z2677⟩,⟨Z402,(R u57 Z1245 57),Z2018,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u14 Z683 14),(R Z1441 u76 76),Z2185,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z945,Z1582,(R u63 (R u47 Z2388 47) 63),Z3521⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2697⟩,⟨(R u65 Z447 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2043,Z2910⟩,⟨(R Z773 u111 111),(R u85 Z1490 85),(R u108 Z2263 108),(R u63 (R u47 Z3227 47) 63)⟩,⟨(R Z983 u81 81),Z1633,(R u108 Z2474 108),Z3642⟩⟩,⟨⟨⟨Z157,Z4070,Z157,Z157⟩,Z1196,(R u37 Z1906 37),Z2790⟩,⟨(R (R Z511 u76 76) u78 78),(R Z1340 u122 122),Z2064,(R u121 Z2942 121)⟩,⟨Z813,(R u14 Z1517 14),(R u101 Z2320 101),Z3318⟩,⟨Z1033,Z1712,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1082 21),(R Z1761 u97 97),Z2630⟩,⟨⟨Z336,Z4139,Z336,Z336⟩,Z1225,(R u37 Z1961 37),(R Z2829 u53 53)⟩,⟨Z656,Z1392,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨Z926,(R u63 Z1560 63),Z2358,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3936 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1130 21),Z1808,Z2681⟩,⟨Z406,(R u121 Z1265 121),Z2023,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u14 Z690 14),Z1447,(R u108 Z2200 108),Z3193⟩,⟨(R Z957 u17 17),Z1591,(R u63 (R u47 Z2398 47) 63),Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),(R u108 Z1846 108),Z2764⟩,⟨Z459,Z1316,Z2047,(R u57 Z2925 57)⟩,⟨Z777,Z1501,(R u108 (R Z2273 u76 76) 108),Z3302⟩,⟨Z990,Z1641,(R Z2485 u111 111),Z3651⟩⟩,⟨⟨⟨Z174,Z4103,Z174,Z174⟩,Z1201,(R u37 Z1911 37),Z2794⟩,⟨Z529,Z1358,(R u57 Z2076 57),(R u121 Z3027 121)⟩,⟨Z894,Z1527,Z2330,Z3323⟩,⟨Z1038,Z1726,Z2586,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3914,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1102 u150 150),Z1771,Z2642⟩,⟨⟨(R Z349 u69 69),Z4163,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1230,(R u101 Z1987 101),Z2851⟩,⟨(R (R Z665 u69 69) u78 78),Z1424,(R u108 Z2154 108),Z3158⟩,⟨(R Z930 u81 81),(R u63 Z1566 63),Z2369,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3965,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1141 21),(R Z1813 u97 97),Z2685⟩,⟨(R u1 Z420 1),(R u121 Z1277 121),Z2028,Z2897⟩,⟨Z724,(R u21 Z1462 21),(R u108 Z2250 108),Z3200⟩,⟨Z968,(R Z1605 u127 127),(R u63 (R u47 Z2402 47) 63),Z3561⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,Z1867,Z2768⟩,⟨(R u14 Z476 14),Z1325,Z2053,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z787,Z1507,(R u37 Z2284 37),Z3306⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1648,(R u121 Z2516 121),Z3666⟩⟩,⟨⟨⟨Z183,Z4114,Z183,Z183⟩,Z1206,(R u101 Z1932 101),Z2798⟩,⟨(R Z534 u12 12),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2096 121),(R u121 Z3040 121)⟩,⟨Z899,Z1539,(R u14 Z2339 14),Z3351⟩,⟨(R u21 Z1044 21),Z1730,(R Z2592 u122 122),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3924 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1106 85),Z1782,Z2646⟩,⟨(R Z376 u136 136),Z1234,(R u101 Z2000 101),Z2859⟩,⟨(R u14 Z672 14),Z1431,(R Z2168 u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z941,(R u63 Z1572 63),(R Z2380 u78 78),Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4023,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1154 u151 151),Z1822,Z2691⟩,⟨(R u65 Z437 65),Z1296,Z2033,Z2906⟩,⟨Z756,(R u85 Z1481 85),(R u108 Z2255 108),(R Z3207 u122 122)⟩,⟨Z972,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u47 Z2439 47),Z3632⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,Z1191,(R u101 Z1891 101),Z2773⟩,⟨Z495,(R Z1336 u122 122),Z2057,(R u121 Z2938 121)⟩,⟨Z797,Z1513,(R u37 Z2296 37),Z3310⟩,⟨Z1024,Z1655,Z2548,Z3690⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4121,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1217,(R u101 Z1937 101),Z2806⟩,⟨Z555,Z1373,(R u121 Z2109 121),(R u108 Z3097 108)⟩,⟨(R Z906 u17 17),(R Z1549 u78 78),(R u14 Z2344 14),Z3422⟩,⟨(R u85 Z1062 85),(R Z1737 u33 33),Z2610,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),Z1757,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z331,Z4134,Z331,Z331⟩,Z1222,Z1958,(R u63 Z2815 63)⟩,⟨(R Z560 u76 76),Z1389,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨Z923,(R u63 Z1557 63),(R u14 Z2349 14),Z3446⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3931 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),Z1797,Z2678⟩,⟨Z403,(R u57 Z1248 57),Z2019,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u14 Z684 14),(R Z1444 u76 76),(R u47 Z2188 47),Z3186⟩,⟨Z946,Z1584,(R u63 (R u47 Z2390 47) 63),Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2698⟩,⟨(R u65 Z449 65),(R (R Z1313 u58 58) u154 154),Z2044,Z2911⟩,⟨(R Z774 u111 111),(R u85 Z1493 85),(R u108 Z2266 108),(R u63 (R u47 Z3231 47) 63)⟩,⟨(R Z985 u81 81),Z1635,(R u108 Z2478 108),Z3644⟩⟩,⟨⟨⟨Z160,Z4071,Z160,Z160⟩,Z1197,(R u37 Z1907 37),Z2791⟩,⟨Z512,Z1341,(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨Z823,Z1518,(R u101 Z2322 101),Z3319⟩,⟨Z1035,Z1723,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R Z1763 u97 97),Z2636⟩,⟨⟨Z343,Z4141,Z343,Z343⟩,Z1226,(R u47 (R u37 Z1969 37) 47),Z2838⟩,⟨Z657,Z1393,(R u108 Z2144 108),(R u121 Z3138 121)⟩,⟨Z927,(R u63 Z1562 63),Z2361,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3937 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),Z1809,Z2682⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),Z2024,Z2886⟩,⟨(R (R u14 Z692 14) u142 142),(R u21 Z1449 21),(R u108 Z2205 108),Z3194⟩,⟨(R Z959 u17 17),Z1596,(R u63 (R u47 Z2399 47) 63),Z3551⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4050,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1171 85),(R u108 Z1853 108),Z2765⟩,⟨(R u14 Z465 14),Z1317,Z2049,(R u57 Z2926 57)⟩,⟨(R u14 Z780 14),(R u14 Z1503 14),(R u108 (R Z2274 u76 76) 108),Z3303⟩,⟨Z992,Z1642,Z2488,Z3661⟩⟩,⟨⟨⟨Z177,Z4106,Z177,Z177⟩,Z1202,(R u37 Z1912 37),Z2795⟩,⟨Z531,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2080 57),(R u121 Z3028 121)⟩,⟨Z896,Z1530,Z2332,Z3325⟩,⟨Z1039,Z1727,(R Z2588 u122 122),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3919 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1103 85),Z1773,Z2643⟩,⟨(R Z352 u69 69),Z1231,(R u101 Z1988 101),(R (R Z2853 u117 117) u127 127)⟩,⟨(R (R Z666 u69 69) u78 78),Z1425,(R u108 Z2156 108),Z3166⟩,⟨(R Z932 u81 81),(R u63 Z1569 63),Z2372,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3969,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R Z1814 u97 97),Z2686⟩,⟨(R u1 Z421 1),(R u121 Z1280 121),Z2029,Z2898⟩,⟨(R u47 Z731 47),(R u21 Z1467 21),(R u108 Z2251 108),Z3204⟩,⟨Z969,Z1606,(R u47 Z2404 47),Z3608⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4057,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,(R u37 Z1873 37),Z2769⟩,⟨(R u14 Z477 14),Z1326,Z2054,(R u121 Z2935 121)⟩,⟨(R u14 Z791 14),(R u14 Z1510 14),(R u47 (R u37 Z2287 37) 47),Z3307⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1650,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3668⟩⟩,⟨⟨⟨Z186,Z4115,Z186,Z186⟩,Z1213,(R u101 Z1933 101),(R Z2802 u117 117)⟩,⟨Z550,Z1369,(R u121 Z2100 121),(R u121 Z3041 121)⟩,⟨Z901,Z1541,Z2341,Z3359⟩,⟨(R u21 Z1046 21),Z1732,(R Z2593 u122 122),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3925 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),Z1785,Z2674⟩,⟨(R Z377 u136 136),Z1235,(R Z2009 u111 111),Z2862⟩,⟨(R u14 Z675 14),Z1433,Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z942,(R u63 Z1573 63),(R Z2381 u78 78),Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1156 85),Z1825,Z2692⟩,⟨(R u65 Z440 65),Z1305,Z2034,Z2907⟩,⟨Z762,(R u85 Z1482 85),(R u108 Z2257 108),(R Z3209 u122 122)⟩,⟨Z980,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨Z147,Z4067,Z147,Z147⟩,Z1193,(R u101 Z1895 101),(R Z2776 u53 53)⟩,⟨Z505,(R Z1337 u122 122),Z2058,(R u121 Z2939 121)⟩,⟨(R Z802 u12 12),(R u14 Z1514 14),(R u101 Z2307 101),(R Z3312 u127 127)⟩,⟨Z1026,Z1656,Z2560,Z3701⟩⟩,⟨⟨⟨Z285,Z4122,Z285,Z285⟩,Z1218,(R u101 Z1938 101),(R u63 Z2811 63)⟩,⟨Z556,Z1375,(R Z2112 u97 97),(R Z3100 u122 122)⟩,⟨(R Z908 u17 17),(R Z1550 u78 78),(R u14 Z2345 14),Z3424⟩,⟨(R u85 Z1066 85),Z1750,Z2613,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3868,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1080 21),Z1758,Z2626⟩,⟨⟨Z334,Z4137,Z334,Z334⟩,Z1223,(R u37 Z1959 37),(R u63 Z2823 63)⟩,⟨(R Z562 u76 76),Z1390,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z924,Z1558,Z2350,Z3470⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3932 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,Z1799,Z2679⟩,⟨Z404,(R u57 Z1251 57),Z2020,(R (R Z2883 u64 64) u184 184)⟩,⟨(R u14 Z685 14),(R Z1445 u76 76),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3188⟩,⟨Z954,Z1585,(R u63 (R u47 Z2392 47) 63),Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2699⟩,⟨(R u65 Z450 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2045,(R u57 Z2923 57)⟩,⟨(R Z775 u111 111),Z1496,(R u108 Z2270 108),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z988 u81 81),Z1637,(R u108 Z2479 108),Z3645⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4075,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1199,(R u37 Z1908 37),Z2792⟩,⟨Z524,Z1352,(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨(R (R Z826 u76 76) u78 78),(R u14 Z1519 14),(R Z2325 u111 111),Z3321⟩,⟨Z1036,Z1724,Z2580,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3906,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1085 21),Z1765,Z2639⟩,⟨⟨Z346,Z4144,Z346,Z346⟩,Z1227,(R u47 (R u37 Z1972 37) 47),Z2839⟩,⟨Z660,Z1421,(R u108 Z2145 108),(R u121 Z3150 121)⟩,⟨Z928,(R u63 Z1563 63),Z2366,Z3493⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3938 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),Z1810,Z2683⟩,⟨(R u1 Z414 1),(R u121 Z1271 121),Z2025,Z2888⟩,⟨(R (R u14 Z695 14) u142 142),(R u21 Z1452 21),Z2211,Z3198⟩,⟨(R Z962 u17 17),(R Z1601 u127 127),(R u47 Z2400 47),Z3559⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,(R u108 Z1855 108),Z2766⟩,⟨(R u14 Z466 14),Z1319,Z2051,(R u57 Z2927 57)⟩,⟨(R u14 Z781 14),Z1504,(R u108 (R Z2275 u76 76) 108),Z3304⟩,⟨Z995,Z1643,(R u57 Z2490 57),Z3663⟩⟩,⟨⟨⟨Z179,Z4110,Z179,Z179⟩,Z1203,(R u37 Z1913 37),Z2796⟩,⟨Z532,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2086 u33 33),(R u121 Z3029 121)⟩,⟨Z897,Z1533,Z2335,Z3327⟩,⟨Z1040,Z1728,(R Z2589 u122 122),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3922 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1104 85),Z1774,Z2644⟩,⟨Z353,Z1232,(R u101 Z1996 101),(R (R Z2856 u117 117) u127 127)⟩,⟨(R (R Z668 u69 69) u78 78),Z1427,(R u108 Z2158 108),Z3178⟩,⟨(R Z934 u81 81),Z1570,(R Z2377 u78 78),Z3501⟩⟩,⟨⟨⟨Z87,Z3971,Z87,Z87⟩,(R u21 Z1143 21),Z1818,Z2688⟩,⟨(R Z429 u137 137),(R Z1282 u81 81),Z2030,Z2900⟩,⟨(R u47 Z734 47),(R Z1470 u157 157),(R u108 Z2252 108),(R Z3205 u122 122)⟩,⟨Z970,Z1614,Z2435,Z3611⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2770⟩,⟨(R u14 Z478 14),Z1328,Z2055,(R u121 Z2936 121)⟩,⟨(R u14 Z792 14),Z1511,(R u47 (R u37 Z2290 37) 47),Z3308⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1653,Z2541,Z3670⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4117,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1215,(R u101 Z1934 101),(R Z2803 u117 117)⟩,⟨Z551,Z1370,(R u121 Z2102 121),(R Z3050 u127 127)⟩,⟨Z903,Z1544,(R u14 Z2342 14),Z3372⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1734 u33 33),Z2594,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3928 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R Z1787 u33 33),Z2675⟩,⟨Z400,(R u57 Z1239 57),Z2011,Z2863⟩,⟨(R u14 Z681 14),Z1435,(R u47 Z2181 47),(R (R Z3182 u64 64) u190 190)⟩,⟨Z943,Z1574,(R u63 (R u47 Z2385 47) 63),Z3517⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4030,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),Z1831,Z2693⟩,⟨(R u65 Z441 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2035,Z2908⟩,⟨Z767,(R u85 Z1487 85),(R u108 Z2260 108),(R Z3210 u122 122)⟩,⟨Z981,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u108 Z2472 108),Z3639⟩⟩,⟨⟨⟨Z148,Z4068,Z148,Z148⟩,Z1194,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2777 u53 53)⟩,⟨(R (R Z507 u76 76) u78 78),(R Z1338 u122 122),Z2059,(R u121 Z2940 121)⟩,⟨Z811,Z1515,(R u101 Z2310 101),(R Z3314 u127 127)⟩,⟨Z1029,Z1657,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3704⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z4124,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1219,(R u101 Z1939 101),Z2812⟩,⟨Z557,Z1381,Z2117,Z3105⟩,⟨Z920,(R Z1552 u78 78),Z2346,Z3425⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1752,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
