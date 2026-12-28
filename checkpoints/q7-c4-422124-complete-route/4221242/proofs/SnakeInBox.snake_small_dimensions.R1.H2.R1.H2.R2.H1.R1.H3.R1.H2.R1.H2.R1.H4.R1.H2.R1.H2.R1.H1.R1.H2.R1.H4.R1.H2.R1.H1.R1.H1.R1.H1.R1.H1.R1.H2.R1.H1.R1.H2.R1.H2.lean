import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2732010 : Store4 := (node (node (node (node (node (lf 57349) (lf 1333122666856742920) (lf 68725987057741) (lf 3449251)) (node (lf 96217938927759) (lf 34638307581975) (lf 1013430876934635680) (lf 117658348077086)) (node (lf 118209782210711) (lf 12953575607) (lf 206716776947816) (lf 117660629778496)) (node (lf 8191075032088930599054) (lf 7315497029) (lf 3424553) (lf 16912449643))) (node (node (lf 11074117765) (lf 3288703013) (lf 121510330736797) (lf 9664225296)) (node (lf 1234000593027235859) (lf 1116998273120780440) (lf 8121032805) (lf 1736739)) (node (lf 7969714099905612644488) (lf 11806492703664571285536) (lf 70926889590849) (lf 15435874371)) (node (lf 35736342732817) (lf 14966972615) (lf 3522869) (lf 35736342732817))) (node (node (lf 13355901063) (lf 12819243183) (lf 123710025162911) (lf 13087473688)) (node (lf 99516339626131) (lf 68723839311901) (lf 139104396091565) (lf 16912449571)) (node (lf 120407194820755) (lf 117111747289221) (lf 3547567) (lf 1925332)) (node (lf 106113677893777) (lf 990910679573102740) (lf 3457353) (lf 106113677893777))) (node (node (lf 83572078723204) (lf 132504104607919) (lf 53332555735073) (lf 14228357148)) (node (lf 30238650343447) (lf 9298023808194401697964) (lf 1085498367919390896) (lf 105565330604086)) (node (lf 8117414157133615939732) (lf 1477237857751433224) (lf 3277079) (lf 16107962464)) (node (lf 55528894275589) (lf 136904298930329) (lf 3514795) (lf 55528894275589)))) (node (node (node (lf 1335429) (lf 876589) (lf 123709890978005) (lf 3187075)) (node (lf 44533509398541) (lf 101717107859607) (lf 1603338648727093284) (lf 10604077086)) (node (lf 1253401) (lf 12819325111) (lf 1711438235534458972) (lf 12885778496)) (node (lf 1318945) (lf 15906513101) (lf 3162411) (lf 138555109113976))) (node (node (lf 1543626759) (lf 11879686309) (lf 1826911) (lf 15771762704)) (node (lf 1220629) (lf 12685107355) (lf 136905372803303) (lf 15033172003)) (node (lf 7969822190145161560200) (lf 869299194305052832) (lf 3187075) (lf 1925315)) (node (lf 53328528744465) (lf 1712209) (lf 3277119) (lf 53328528744465))) (node (node (lf 1677795335) (lf 11745419407) (lf 122610245099679) (lf 10201366552)) (node (lf 117108525703317) (lf 106115557187741) (lf 132507192058031) (lf 12080144436)) (node (lf 981886983818403986) (lf 6912925767) (lf 3162383) (lf 123159664394326)) (node (lf 123705863905425) (lf 122060287959238) (lf 3244363) (lf 123705863905425))) (node (node (lf 9887797121271134789636) (lf 132503030833297) (lf 12987084341976450695200) (lf 126454307012636)) (node (lf 84023517546408279781031942) (lf 35738356244535) (lf 2040021) (lf 117659958689846)) (node (lf 52228882882575) (lf 1695949) (lf 3424537) (lf 1925220)) (node (lf 1368103) (lf 1117015867454554264) (lf 3359079) (lf 1368103)))) (node (node (node (lf 1597575) (lf 1532077) (lf 121510733455517) (lf 3539325)) (node (lf 114910844559501) (lf 855785096552431766) (lf 128108608413863) (lf 138549069316126)) (node (lf 1261025489527685128) (lf 12819292319) (lf 139104060407996) (lf 138551351017536)) (node (lf 18144022437905) (lf 14832738445) (lf 3326251) (lf 18144022437905))) (node (node (lf 4765048839) (lf 15906349229) (lf 53332690001951) (lf 85772107743256)) (node (lf 15944596496389) (lf 35738222026805) (lf 1941739) (lf 15435874339)) (node (lf 32437673615379) (lf 565315) (lf 3260675) (lf 16644595832)) (node (lf 88521357631633) (lf 132506252353743) (lf 3506497) (lf 88521357631633))) (node (node (lf 1677795333) (lf 1450033) (lf 14966972575) (lf 136349643374616)) (node (lf 99516339626117) (lf 106115557138605) (lf 16040911023) (lf 123157382692916)) (node (lf 85837127663781805736230924) (lf 127008023109831) (lf 3490065) (lf 15772336214)) (node (lf 303139) (lf 123709622509781) (lf 3539291) (lf 303139))) (node (node (lf 112711552868493) (lf 1482805) (lf 123710025212121) (lf 138548935098396)) (node (lf 118208171548823) (lf 35738356146207) (lf 1745077) (lf 12214689846)) (node (lf 86441664369572614550765582) (lf 1925327) (lf 3490077) (lf 15435915366)) (node (lf 88859811120685952352403462) (lf 1558297154291458074) (lf 3309933) (lf 88859811120685952352403462)))) (node (node (node (lf 4630683653) (lf 1925295) (lf 123709890928797) (lf 86871082516496)) (node (lf 7674638256168252850312) (lf 106115288719513) (lf 130857387475110) (lf 12215148598)) (node (lf 101715094446217) (lf 11806208975238779502624) (lf 1818814) (lf 15033172035)) (node (lf 53328528793617) (lf 6375989319) (lf 3260721) (lf 53328528793617))) (node (node (lf 11208302727) (lf 4228259887) (lf 15101321435) (lf 98966247473176)) (node (lf 10182836931262867980292) (lf 35738221977629) (lf 68726792429613) (lf 1966115)) (node (lf 120407194837147) (lf 1613893) (lf 3326211) (lf 15034122336)) (node (lf 123708011454623) (lf 123709085556881) (lf 3162439) (lf 123708011454623))) (node (node (lf 204809) (lf 3288702993) (lf 70925010329693) (lf 98966515908636)) (node (lf 17044108140563) (lf 139101174472877) (lf 132507057856721) (lf 15772057652)) (node (lf 121506572230797) (lf 1035945575395639430) (lf 3195157) (lf 15033204832)) (node (lf 1351717) (lf 123709622509721) (lf 3318163) (lf 1351717))) (node (node (lf 17043571204103) (lf 169328347742228) (lf 8302034753247350751392) (lf 105563719991326)) (node (lf 100615985488019) (lf 106115691405495) (lf 843863) (lf 138550679928886)) (node (lf 122606218076311) (lf 5436448837) (lf 3211559) (lf 1966187)) (node (lf 1035923583015338118) (lf 122060556427418) (lf 3252619) (lf 1035923583015338118))))) (node (node (node (node (lf 9518817198302440767492) (lf 1333122667527847944) (lf 53332555702301) (lf 3473785)) (node (lf 113810124972175) (lf 1396149973036613654) (lf 59930162274341) (lf 123155906297886)) (node (lf 118209782145159) (lf 12953575599) (lf 136904768684216) (lf 123158187999296)) (node (lf 8191210140627843104918) (lf 7315628109) (lf 3457321) (lf 16913358972))) (node (node (lf 13221601413) (lf 4094042157) (lf 139103053652125) (lf 14228258832)) (node (lf 10134659219) (lf 1116998273120764056) (lf 8121032805) (lf 1736867)) (node (lf 7969822190145161576596) (lf 7121298999747529801888) (lf 70926889394241) (lf 15436636262)) (node (lf 53328528777233) (lf 16040714439) (lf 3359031) (lf 53328528777233))) (node (node (lf 13356032135) (lf 11879702671) (lf 15101321423) (lf 14228324376)) (node (lf 117108525670547) (lf 68723570810925) (lf 132507057627309) (lf 16912769148)) (node (lf 837756402579759250) (lf 112163408068740) (lf 3358983) (lf 1966292)) (node (lf 123705863938193) (lf 1761367) (lf 3490121) (lf 123705863938193))) (node (node (lf 1155085) (lf 132503030849681) (lf 70925010313249) (lf 117658213859356)) (node (lf 47830836387863) (lf 9298023808194401697948) (lf 1085498367650955440) (lf 12214362166)) (node (lf 8117414157133615890572) (lf 647245) (lf 3293463) (lf 136354475212896)) (node (lf 99517413499013) (lf 1117015867454570708) (lf 3539297) (lf 99517413499013)))) (node (node (node (lf 1597573) (lf 876591) (lf 139103322218715) (lf 3219847)) (node (lf 82209907356971112272592904) (lf 104465954168998) (lf 13134568226422339960868) (lf 15771877406)) (node (lf 10330320810210796666888) (lf 12819325087) (lf 1711438235534458940) (lf 15772155968)) (node (lf 18144022470681) (lf 15906480325) (lf 3244331) (lf 18144022470681))) (node (node (lf 4764852231) (lf 12685025453) (lf 53332690034775) (lf 16107307024)) (node (lf 15944596496403) (lf 12819325083) (lf 16644907238) (lf 15033720928)) (node (lf 17044376608787) (lf 869299194036617376) (lf 3195139) (lf 1966147)) (node (lf 53330676293657) (lf 6510223439) (lf 3408193) (lf 53330676293657))) (node (node (lf 1677795335) (lf 16040452263) (lf 14967070879) (lf 126454038577176)) (node (lf 99516071190661) (lf 139101174472891) (lf 16175194319) (lf 13087703092)) (node (lf 981886983952621714) (lf 5839052807) (lf 3244303) (lf 14362116182)) (node (lf 123708011454617) (lf 122060287959190) (lf 3293515) (lf 123708011454617))) (node (node (lf 86321394720901) (lf 132504104607889) (lf 106390194929471084095471648) (lf 15771861020)) (node (lf 100615582834835) (lf 35738356244511) (lf 2039989) (lf 123157516910646)) (node (lf 52231030431767) (lf 1794253) (lf 3473689) (lf 1966180)) (node (lf 3691372583) (lf 6376104027) (lf 3178861) (lf 3691372583)))) (node (node (node (lf 1335443) (lf 1925293) (lf 139103053766813) (lf 3383707)) (node (lf 6493974569610265067656) (lf 104465886920854) (lf 131407143297191) (lf 12080021539)) (node (lf 1261025489527668744) (lf 12819226783) (lf 16040845503) (lf 1736771)) (node (lf 35736342749209) (lf 5436465223) (lf 3178801) (lf 35736342749209))) (node (node (lf 79187223900077411688054791) (lf 8707709976289488437388) (lf 53332689936415) (lf 86871619387416)) (node (lf 29139004497941) (lf 68723839311931) (lf 1958123) (lf 15436374118)) (node (lf 50031738740763) (lf 581699) (lf 3285391) (lf 16912449603)) (node (lf 123705863954589) (lf 123709085573265) (lf 3522881) (lf 123705863954589))) (node (node (lf 1677860873) (lf 4362477615) (lf 8265145767599913156766) (lf 138548666662936)) (node (lf 117108525670533) (lf 106115557138589) (lf 16040714415) (lf 12080414772)) (node (lf 103914654638235) (lf 127008023044231) (lf 3522833) (lf 16107880534)) (node (lf 319523) (lf 136903762043093) (lf 3293533) (lf 319523))) (node (node (lf 95118293049477) (lf 33538661720085) (lf 123710025212065) (lf 10940039198)) (node (lf 100615582834823) (lf 34638307647519) (lf 991335) (lf 15772074038)) (node (lf 88521357615255) (lf 1925339) (lf 3359007) (lf 15772467302)) (node (lf 127005875364007) (lf 14967087323) (lf 3342701) (lf 127005875364007)))) (node (node (node (lf 10000343173) (lf 1532067) (lf 139103322218701) (lf 98965710602256)) (node (lf 7674638256168252833928) (lf 136902151184567) (lf 1908841) (lf 12885426211)) (node (lf 119307280490633) (lf 11806492703664705601584) (lf 15973728446) (lf 15033983072)) (node (lf 53330676293663) (lf 5302181903) (lf 3391797) (lf 53330676293663))) (node (node (lf 13355786375) (lf 3288719375) (lf 123710025195679) (lf 100065759117336)) (node (lf 86321931657363) (lf 68723839311925) (lf 13429720636300764741676) (lf 1966243)) (node (lf 120407060603027) (lf 6778626117) (lf 3350935) (lf 1736804)) (node (lf 88521223381137) (lf 132505178579089) (lf 3342663) (lf 88521223381137))) (node (node (lf 84122371432583) (lf 4362477585) (lf 53332690051105) (lf 100066027552796)) (node (lf 30238247673875) (lf 139101174472861) (lf 132507057660081) (lf 16107601972)) (node (lf 103914386137229) (lf 5436399625) (lf 3277077) (lf 126458870415456)) (node (lf 3557138469) (lf 136903762043033) (lf 3408225) (lf 3557138469))) (node (node (lf 25840603766799) (lf 1387141674136010772) (lf 1013431976714764448) (lf 10603749406)) (node (lf 118208171532435) (lf 12953575611) (lf 843831) (lf 12885450816)) (node (lf 122606218076303) (lf 6241787981) (lf 3227943) (lf 1966315)) (node (lf 3288653861) (lf 1810525) (lf 3375481) (lf 3288653861))))) (node (node (node (node (lf 1106053) (lf 1333122667527831560) (lf 68725987057693) (lf 3506553)) (node (lf 113811198828687) (lf 105015777091751) (lf 1603340847951945796) (lf 10604019742)) (node (lf 6715326495144419672198) (lf 12953575583) (lf 70926889492573) (lf 12885721152)) (node (lf 8191210140627843104910) (lf 14027432133) (lf 3506473) (lf 16644964472))) (node (node (lf 13221666949) (lf 7315267629) (lf 9298167940976811344076) (lf 123154966773776)) (node (lf 10403111059) (lf 4228341787) (lf 860261) (lf 14362001443)) (node (lf 7969822186296669536392) (lf 869299194305118384) (lf 70926620958785) (lf 1925187)) (node (lf 53330676293661) (lf 16040714383) (lf 3162431) (lf 53330676293661))) (node (node (lf 7305658333200028598407) (lf 16040468655) (lf 15101321375) (lf 117657945423896)) (node (lf 86321931657349) (lf 68723570810909) (lf 1080994218401956012) (lf 100067638165556)) (node (lf 981871590655615122) (lf 1630279) (lf 3383707) (lf 16644735096)) (node (lf 123708011454621) (lf 1540282755446259734) (lf 3162443) (lf 123708011454621))) (node (node (lf 15944059559941) (lf 106114751766673) (lf 12987084341976450695248) (lf 123155772080156)) (node (lf 30238247673863) (lf 9298023808193998979228) (lf 1085497268139327664) (lf 13087719478)) (node (lf 1302559) (lf 745551) (lf 3375385) (lf 138553498501216)) (node (lf 94569074278532) (lf 1008925627905638552) (lf 3391845) (lf 94569074278532)))) (node (node (node (lf 1204359) (lf 10994736881380318609442) (lf 123709890977949) (lf 3391869)) (node (lf 82209907429036952849072136) (lf 104465954168982) (lf 1892455) (lf 16107421726)) (node (lf 1261025489527685140) (lf 105015642808479) (lf 1711438235534327868) (lf 16107700288)) (node (lf 35736342749213) (lf 13758931085) (lf 3260715) (lf 35736342749213))) (node (node (lf 2617434119) (lf 12684992677) (lf 53332690034719) (lf 136349106503696)) (node (lf 29138736029715) (lf 104466222637210) (lf 1925227) (lf 819235)) (node (lf 32437673631771) (lf 869298094524989600) (lf 3227907) (lf 1966275)) (node (lf 53330676293649) (lf 6510223437) (lf 3440961) (lf 53330676293649))) (node (node (lf 73735) (lf 16040583343) (lf 14967038159) (lf 15771828248)) (node (lf 117108257235077) (lf 103916399665309) (lf 16175194287) (lf 14228553780)) (node (lf 1286173) (lf 6912794631) (lf 3260687) (lf 126458199326806)) (node (lf 123708011454609) (lf 118761685827734) (lf 3342667) (lf 123708011454609))) (node (node (lf 95118293082253) (lf 864788446912544912) (lf 12987084341976450596896) (lf 16107405340)) (node (lf 118207768879251) (lf 35738356211759) (lf 2072789) (lf 12214632502)) (node (lf 86441664234464075638292494) (lf 1925325) (lf 3490073) (lf 16643981412)) (node (lf 3691307015) (lf 6241869851) (lf 3195245) (lf 3691307015)))) (node (node (node (lf 1597587) (lf 1433763) (lf 123709890928845) (lf 83572547584016)) (node (lf 7674566190327676371080) (lf 106115288719541) (lf 130857454854342) (lf 12080930868)) (node (lf 84122774184073) (lf 7084410014100092207262) (lf 1949918) (lf 1736899)) (node (lf 53328528793625) (lf 6376005711) (lf 3211569) (lf 53328528793625))) (node (node (lf 9597689991) (lf 1433647) (lf 12913148743045081579550) (lf 10200834072)) (node (lf 29138736029701) (lf 68723570860085) (lf 1941613) (lf 1335403)) (node (lf 87421711769747) (lf 1614019) (lf 3293443) (lf 16913031292)) (node (lf 88521357598865) (lf 132505178595473) (lf 3547567) (lf 88521357598865))) (node (node (lf 1677860873) (lf 3288719377) (lf 1843297) (lf 86871887822876)) (node (lf 117110136348821) (lf 139101174472885) (lf 8855513644349823500462) (lf 126455917625396)) (node (lf 86322065875085) (lf 963883583311200390) (lf 3391763) (lf 136353804124246)) (node (lf 1351843) (lf 119311441764505) (lf 3162463) (lf 1351843))) (node (node (lf 112711552966797) (lf 169328817643556) (lf 123710025113761) (lf 98966650126366)) (node (lf 118207768879239) (lf 11732417495893935570990) (lf 991319) (lf 16107618358)) (node (lf 122606352326807) (lf 1053962173398220994) (lf 3522847) (lf 136354877866086)) (node (lf 127005875298439) (lf 14832853147) (lf 3285391) (lf 127005875298439)))) (node (node (node (lf 11074084997) (lf 1053944579064430754) (lf 123709890863261) (lf 100065222246416)) (node (lf 1543675923) (lf 136901614297241) (lf 7047274597) (lf 12886237248)) (node (lf 119309428007061) (lf 11806492703664705601568) (lf 15973728446) (lf 819267)) (node (lf 35736342732825) (lf 14027448519) (lf 3473717) (lf 35736342732825))) (node (node (lf 11208351879) (lf 7449485359) (lf 123710025162959) (lf 105563317338136)) (node (lf 99516071190675) (lf 35738221912093) (lf 13429788191944845393964) (lf 16643981347)) (node (lf 120409073885339) (lf 6778560517) (lf 3416479) (lf 15436775526)) (node (lf 106113677893785) (lf 132506252353681) (lf 3408201) (lf 106113677893785))) (node (node (lf 84122371432581) (lf 11215908654132681342992) (lf 53332689952801) (lf 105563585773596)) (node (lf 47830433718291) (lf 103915996946589) (lf 1085498367919587536) (lf 136351522422836)) (node (lf 6936696433977169445004) (lf 1477237857080344584) (lf 3293461) (lf 15033262176)) (node (lf 6778429477) (lf 123709622493337) (lf 3440993) (lf 6778429477))) (node (node (lf 9961593105863934074886) (lf 846777897163456660) (lf 1013431976714698912) (lf 13087522846)) (node (lf 118209782145171) (lf 106115691372719) (lf 712759) (lf 13087801408)) (node (lf 122606218043535) (lf 7315529805) (lf 3309863) (lf 16643981419)) (node (lf 3288637449) (lf 68725987057755) (lf 3408249) (lf 3288637449))))) (node (node (node (node (lf 1204357) (lf 483373) (lf 12839492372788972978204) (lf 3539321)) (node (lf 927837191354310790) (lf 105015777091735) (lf 1603340847951945764) (lf 126454441230366)) (node (lf 7895918115861830975622) (lf 105015911309471) (lf 70926889361469) (lf 126456722931776)) (node (lf 8191210140627843072142) (lf 14832771277) (lf 3522857) (lf 16913399932))) (node (node (lf 1105927) (lf 7315234853) (lf 9298167940976811278492) (lf 9664495632)) (node (lf 84672462880915) (lf 12819341499) (lf 991337) (lf 14362632278)) (node (lf 7969822190145161576584) (lf 869299194305118368) (lf 3162371) (lf 1597547)) (node (lf 35736342700049) (lf 8781650092566125265038) (lf 3244351) (lf 35736342700049))) (node (node (lf 1122313) (lf 12819226791) (lf 14967070935) (lf 123155503644696)) (node (lf 99516339658901) (lf 106115557187765) (lf 16175194343) (lf 105565196386356)) (node (lf 981886983952629915) (lf 6912860231) (lf 3260685) (lf 16913170556)) (node (lf 106113677861009) (lf 122610110881991) (lf 3195211) (lf 106113677861009))) (node (node (lf 24740957921293) (lf 132504104607917) (lf 12986944728738600452128) (lf 10469802012)) (node (lf 47830433718279) (lf 1564735) (lf 2072825) (lf 14228570166)) (node (lf 17044242358287) (lf 12175328519692063703106) (lf 3408153) (lf 876644)) (node (lf 98967120789636) (lf 1117015867454570648) (lf 3539301) (lf 98967120789636)))) (node (node (node (lf 1335431) (lf 1433773) (lf 139103053766869) (lf 3416479)) (node (lf 114908697043081) (lf 101167352037526) (lf 13208364209916567142438) (lf 136350046027806)) (node (lf 1261021641035644936) (lf 12819292335) (lf 14020102025498287898684) (lf 136352327729216)) (node (lf 53328528793629) (lf 15906611405) (lf 3309867) (lf 53328528793629))) (node (node (lf 4764917767) (lf 11611185293) (lf 53332690001999) (lf 138548129792016)) (node (lf 29139004465171) (lf 1548349) (lf 893035) (lf 1335396)) (node (lf 50029859676187) (lf 1597507) (lf 3252619) (lf 16643981379)) (node (lf 88521357631641) (lf 6510223377) (lf 3473729) (lf 88521357631641))) (node (node (lf 1677795333) (lf 8781505959783715618958) (lf 14967038111) (lf 16107372568)) (node (lf 117110136316053) (lf 139100906021021) (lf 16040911055) (lf 117659824472116)) (node (lf 85837127663781805736280084) (lf 98531217821735768159698950) (lf 3457297) (lf 14362173526)) (node (lf 7084274890716363292816) (lf 122060220711062) (lf 3359063) (lf 7084274890716363292816))) (node (node (lf 112710479126669) (lf 1080969475564880044) (lf 12987084341976316379168) (lf 136349911810076)) (node (lf 100615985504407) (lf 35738356211743) (lf 2072757) (lf 126456051843126)) (node (lf 86441664369572614550798358) (lf 1794255) (lf 3522841) (lf 16912449636)) (node (lf 6912663591) (lf 6376087579) (lf 3244397) (lf 6912663591)))) (node (node (node (lf 873787397950718084) (lf 1532079) (lf 139103322218709) (lf 85771570872336)) (node (lf 7674638256168252850316) (lf 101717107974297) (lf 130857454854310) (lf 12214255651)) (node (lf 88520954929289) (lf 1581121) (lf 1949886) (lf 14362894422)) (node (lf 35736342749201) (lf 5436465167) (lf 3244337) (lf 35736342749201))) (node (node (lf 10134560903) (lf 3288719399) (lf 123710025195735) (lf 10939990040)) (node (lf 29139004465157) (lf 68723570860061) (lf 68726792429645) (lf 1925283)) (node (lf 102815008792731) (lf 1630403) (lf 3318163) (lf 14363033686)) (node (lf 106113677910161) (lf 132506252353741) (lf 3227973) (lf 106113677910161))) (node (node (lf 139273) (lf 4362477613) (lf 53332690051153) (lf 10940022812)) (node (lf 1237015) (lf 106115557073053) (lf 132507192107217) (lf 12080472116)) (node (lf 103914386186381) (lf 1035941177349128326) (lf 3178773) (lf 138552827412566)) (node (lf 1368227) (lf 136904298930391) (lf 3211615) (lf 1368227))) (node (node (lf 1171471) (lf 169328817643540) (lf 1013431976714764496) (lf 100066161770526)) (node (lf 118209782161559) (lf 11732412989545260630046) (lf 991287) (lf 136351656640566)) (node (lf 105014032031895) (lf 1679437) (lf 3162407) (lf 138553901154406)) (node (lf 819750800901554310) (lf 14967070875) (lf 3482023) (lf 819750800901554310)))) (node (node (node (lf 13221568645) (lf 1417261) (lf 139103053717709) (lf 105562780467216)) (node (lf 1812111379) (lf 1116994424628740248) (lf 860263) (lf 1335363)) (node (lf 6789122479188201341064) (lf 11806492703664705503264) (lf 70926889590881) (lf 1597540)) (node (lf 53328528777241) (lf 14966989007) (lf 3506485) (lf 53328528777241))) (node (node (lf 11208417415) (lf 11879702695) (lf 15101321431) (lf 10201096216)) (node (lf 117108257235091) (lf 68723839311917) (lf 139104396091597) (lf 16644333688)) (node (lf 102815008776339) (lf 11953940561512599404548) (lf 3514795) (lf 1736811)) (node (lf 123705863938201) (lf 1080978823360118928) (lf 3424585) (lf 123705863938201))) (node (node (lf 79174032212100) (lf 106114751783057) (lf 70925010313297) (lf 13087506460)) (node (lf 17044108140551) (lf 139100905906333) (lf 1085498367919587504) (lf 138550545711156)) (node (lf 8117288054694580748428) (lf 1477237857751449608) (lf 3162391) (lf 15772418144)) (node (lf 6778298373) (lf 136903762026649) (lf 3490145) (lf 6778298373))) (node (node (lf 87420906365063) (lf 1499191) (lf 1013431976446263456) (lf 14228373534)) (node (lf 100615985488007) (lf 106115691372703) (lf 2039929) (lf 14228652096)) (node (lf 7010483411371519295630) (lf 6241755205) (lf 3408169) (lf 16644923512)) (node (lf 1333122667527847972) (lf 53332555816989) (lf 3424633) (lf 1333122667527847972))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2e0c682ef0639 0x1e362b486010bb9 0xb7413e478f88d2 0x5720f1c0d103c6) (w 0x872116c22d045e 0x179217dc2fb0606 0x173c1e245e58c1e 0x151608885650a8a)) (q (w 0x173a3c8c44d0791 0x184c2d145cf8c26 0x183c30645a38aca 0x52a3cac5db0f27) (w 0x1e5e0af81630552 0x5723ccc0f10795 0x16aa3cdc1350182 0x182c2e3479d8c1e))) (q (q (w 0x19d422783ca8f3f 0x131c28b47a18d9e 0x1a343d2c3010f47 0xa323d3c6770d0e) (w 0x17842ef47a98622 0x166a3d6c5b10f57 0x14cc2a647af8f3a 0xfbc1f684668a67)) (q (w 0x1964067866087db 0xfbe29b8562819f 0x1d1229bc53f0ae1 0x1536273853f89da) (w 0x158e27784ed0d99 0xd9c2c785d90b95 0x14ec2c84571841a 0xb9c18f4591841a)))) (q (q (q (w 0x1e6622787988f63 0x1ece06380c90d99 0x8a410e40cf819e 0x1ed6307859a8453) (w 0x1cc635f8731002d 0x108e21184bf0a21 0xc823dbc3090439 0x18042ff47b98f5e)) (q (w 0x184c2f445ff8b5a 0x163e2c7820c8bd3 0x5a09dc13b07f1 0x54233ec6730cfa) (w 0xa3c34c47bb880a 0x1e7430647bd83ae 0x183c2bf460d863a 0x96c311479d8b36))) (q (q (w 0x160430085ac8f7f 0x1f060cd86328b03 0x17742dfc6010b7d 0x7da3e1c46d06be) (w 0x1f1e14287c5848e 0xc2e485f90a59 0x1e5428647c986ce 0xb3c16f821c8f2b)) (q (w 0x14e629d8538859f 0xc9a29dc1dd03fd 0x183428647cb85f2 0x1f363d7831c8c1b) (w 0x14523cac79508d1 0x1f123e7c503078e 0xd523e2c04303ae 0x1f143e8c51b0742))))) (q (q (q (q (w 0x1f161e18043066e 0xf923e8c3370fa1 0x1f44142850309d2 0x10c22a83c30f8a) (w 0x1cda1f2c4930922 0x1f463e787c589d2 0x10c0eb87c70a2d 0xd541d085148f8f)) (q (w 0xf943e387d08fa7 0x170a1f2c4930922 0x15042b745c38bc2 0x1f1e06b81108adf) (w 0x14b6297852d0005 0x14be123823f0649 0xd723c7c78f0225 0x4dc0c147d1894a))) (q (q (w 0x1f4602c87d08fab 0x16822c3c5410b0d 0x12d428445418a82 0x162e2c5820c8b43) (w 0x8722e4c5c906cd 0xb3410e47d7858e 0x4e41fc42cd85ba 0x159a3edc44b0fb3)) (q (w 0x16f23eec59b0c1e 0x17dc2e047df8bca 0x11ba3f0c56b0b83 0x19723f1c1130f1a) (w 0xa3f2c1ab033e 0x160a293c5290a4e 0x160e2b585298bee 0x15a23f3c3010a2d)))) (q (q (q (w 0xcdc1aa45698c02 0x180602c811086ab 0x44a3f4c3110a39 0x129410047eb816a) (w 0x4d40b047ed83ba 0x1fc603680968fdf 0x14f629e859b04ed 0x25a2cdc7e10221)) (q (w 0x1643f647e184d2 0x1fd602c81128fe7 0x1fde0618135014d 0x5823fcc59f04ed) (w 0x13a43a347fb8272 0x1f363e682748ffb 0x17841d785df08dd 0x177e12d83210b62))) (q (q (w 0x10d41b3879f0bad 0x24e12480928baf 0xc823cfc2a905c1 0xb443eb47ff84b6) (w 0xb8c10882e485a3 0x7de0eb81f685c7 0xf6c3e942e58086 0x10c19b829d0a06)) (q (w 0xf961f284930922 0xb9617282470a2d 0x1f4a1f2c49307ca 0x124c17245038f9e) (w 0xb94142851685cb 0x10c19b85030926 0x137a142c4930922 0x21a172c4e30712)))))) (q (q (q (q (q (w 0x13ac36643898492 0x2140c2449389d2 0x4b40978570810b 0x140e2788744825f) (w 0xf223e7c06d02c5 0x10dc1e447d3887a 0x200607e83cc8faf 0xc04401c43f0a31)) (q (w 0xb543c182d0900b 0x202627486cc900f 0x202e16482d70439 0xa3a406c4450a31) (w 0x7e2407c0410086 0xe40934811848e 0xa344078810824f 0x203e07b83cd051e))) (q (q (w 0xcac19682fd1015 0x87440587ca9023 0x1f2e408826704c2 0x1ef2409c44108fd) (w 0x203e407881581ee 0x205e1d8843d08fd 0x75c11f80f303f1 0xa3a40cc28b051a)) (q (w 0x124607b83cd0922 0xbe417e82670439 0xa2a40dc327065a 0xbe410e481d83e6) (w 0x208609b82ac903f 0xf2a411c3010515 0x13c4321482587a2 0x90411448278c72)))) (q (q (q (w 0x20a61ee87448453 0xb4229cc5390005 0x7d4147482b84c2 0xcac17e82d0905b) (w 0x2040c3482f865a 0x1ede18787b69063 0x20ce1468247051d 0x16ca41ac43f0795)) (q (w 0x1edc14645b38b6a 0x20e6180828c906f 0x87240ac27f1029 0x15d2165c2d90596) (w 0x17fc18f45758b6a 0x20f617385189077 0x1ea241fc5210f0d 0x20ac40d484181de))) (q (q (w 0x8bc0f2481b905e 0xf41c441e58042 0x7960ea81e4845f 0xd5a1c4c4b309a9) (w 0xcd41a14357866e 0x7e60eb81f88687 0x13121acc33706b1 0x7540f344c58962)) (q (w 0x135614a883883cf 0x8a2415c2971081 0x12bc25e41d583aa 0x12ee25784ba8453) (w 0xcfa0f8c1d303e1 0xccc1a7433f8662 0x12f613f880e869f 0xa29ac5350005))))) (q (q (q (q (w 0x14c4001452b8a56 0xce2a180328007 0x832050c5550141 0x163410645318b12) (w 0x150e2e28366841b 0xd9a2aac5c706cd 0x17341b345898b96 0xfc62e883f086cf)) (q (w 0xca2b9c6130ae5 0x183c05040338c26 0x153e2fb854e8143 0x15b22a8c5e10aa1) (w 0x16d42a9456d8bc2 0x163630485a48aa7 0x157a2a4c6090a91 0x18242bb455f8c12))) (q (q (w 0x169630485b88aef 0x14c22dac6090ba9 0x18242a145318c12 0x156630585588a87) (w 0x14aa2dcc60b0bd9 0x182c2aa452b8c16 0x15ee2fc857a8aab 0x151a2dbc5f90b6d)) (q (w 0x17d42cc45478bea 0xe2fa80028b33 0x1572106c5f50419 0x17642e9455d8bb2) (w 0x14d62ec85348b8b 0x5a2c4c5d90b11 0xcd400b45c78e52 0x172e3938016866b)))) (q (q (q (w 0x5a197c32f002d 0x1c7c00b4337866e 0x174638a80168b9b 0x5a2e9c6fd002d) (w 0x1cb400b45d58e6a 0x178638b80168bb3 0x5a2f6c6e5002d 0x190400b45f58e46)) (q (w 0x17e638d80168bef 0x5a304c6cb002d 0x541ba40178cbe 0x2e0058374802b) (w 0x171a008c01106e9 0x1ad42e543758d6e 0xcbe34f832e8b8f 0x17422e5c6af0b99))) (q (q (w 0x1a742e945cd8d46 0x174e36185d48ba3 0x17822eac6bb0bb1 0x1a642f645d98d4e) (w 0x17b635985f48bc3 0x17e22fac6370bed 0x1a5430445f78d56 0x5e32b80168bf3)) (q (w 0x9d2304c1dd04f1 0x183e3da860b83ba 0x2c00880150e61 0x179424346138efe) (w 0x3cc07583348c83 0x10e42218010866b 0x197e2ff831c8caf 0x1ad615d82c10cb1))))))) (q (q (q (q (q (q (w 0x110c365c3b108ed 0x128625086d28dcb 0x207a37ec7b904e9 0xcb4193825f04ca) (w 0x9f40f2816284cb 0x1c562168468864f 0xa0608882810405 0x1c5e0e981d103fd)) (q (w 0x1c6e09a80fb014d 0xa062c3856f0501 0x158607480030ac1 0xa5408082ff0519) (w 0x180e294860285ff 0x113c28c471f8a02 0xc0418286768e47 0x1ca622386128e4f))) (q (q (w 0x113c396c3050a31 0x1ee6001855a8e6b 0x2c00880150ba1 0x207e06b83ca901f) (w 0xca20bdc17b012d 0xbfc32d482f860a 0x4423f2c19f0fca 0x1952420c04901be)) (q (w 0x1f960cf81950fca 0x8e1c680230685 0x97215bc2b70a19 0x1f22104c2090416) (w 0x2a4089420b81be 0x44401682008687 0xe362c3856f0092 0x16523e4c3110a31)))) (q (q (q (w 0x210e12e82290b72 0x8a2422c22506fa 0x802423c5430bd6 0x12bc4234849809e) (w 0x212e27886fe908f 0x164a423c225108d 0x122a426c25d0a62 0xb4c417484f8032)) (q (w 0x13bc33887110d22 0x8a6112822890a3 0x1bbc429c4c70a29 0x6408948558dea) (w 0xccc19887d090af 0x216e180851890b3 0x1d1a105c20b0bad 0x19da2ebc4ef09e2))) (q (q (w 0xb4c1918295105e 0x4041e743238e4e 0xd7c33c86e1068a 0x6243f2832300b2) (w 0x142242ec1950356 0x13dc42e485f895e 0x18142e1825108ba 0x80222ec4290a02)) (q (w 0x143a0e9c1d303a2 0x218625c885d8446 0x3a2431c2b30a19 0x10b4000c00109ee) (w 0x4442aa809d0172 0x12dc02c88590226 0xadc2ac855f0a12 0x97442685950b26))))) (q (q (q (q (w 0x217c2e186070ade 0xe542fe879310c2 0x140430287ab08de 0x158401787d081d3) (w 0x80404e81df0906 0x161c2b781130222 0xade30285c30c0e 0xada241c34f0fa1)) (q (w 0x1e4c284805909ee 0x20ba15bc5010bfa 0x188433d82d1036e 0xadc34f87250df6) (w 0x37c0ef852c836f 0x164088820101b2 0x131c27042b78b92 0x123c2428721096a))) (q (q (w 0x179419983310e56 0x123e2fd85e90bfa 0x15bc0db842d056d 0x1e4c42f86070b0e) (w 0xea424783950bfa 0x140430287ab08de 0xade25b8508836f 0x8d411e8237036d)) (q (w 0xadc128827101d2 0x14042fe879308ba 0x6de02c81d281d3 0x1404303858701d2) (w 0xb0400080b881d3 0x15c404e842d0a1a 0x16442c81130222 0x15bc2c7855d07de)))) (q (q (q (w 0xe5442f85c30c0e 0x18143d5846f056e 0x14042fe879310c6 0x9c40748253036e) (w 0x117443086070b0e 0x628085fd0f26 0x2074c7b90171 0x1eac22e846f075e)) (q (w 0x628085d70c0a 0x212a0e9c44f0cf1 0x6ac0c487e50646 0xade27b823d832a) (w 0x18143d5800108d2 0x1e9a000c2510a02 0x1f2433c42ff85fe 0x9f21f7c85505fe))) (q (q (w 0x117614a87bd100e 0xd7a247c4ef0d81 0x77c29c85bb069e 0x164100434f83fa) (w 0x170c0fe835e896f 0x13c42b45098c0a 0x44404e85388aab 0x15660fe81df0226)) (q (w 0x19c22aec4ef0e21 0x12da2afc2d505a6 0xc041924561846e 0x13cc42d88548b77) (w 0x15bc30045e98aba 0x17a2310c6070bf7 0x149428f842909ee 0x13cc1f745e98002)))))) (q (q (q (q (q (w 0x19ee1cc835e87df 0x1c8a3dcc56f0c0d 0x19e437087bd8622 0x13cc22787a6900f) (w 0x119a1f7c80707de 0x62442847a7875e 0x113c3484851833e 0x21861be822890af)) (q (w 0xfbe29284f707dd 0x213a25bc1f1096d 0x1564424484f83be 0x21262f585f30a4e) (w 0x14aa22ec45d0ab9 0x219e088886581b2 0xe0424481fd03be 0x9742ca85b90452))) (q (q (w 0x21042ed85e5044a 0x16522dcc5e30ade 0x77c12e811110ca 0x16e4243822103fa) (w 0x15bc42085db0bca 0x13bc39945b98bc6 0x21a627786f890cb 0x7f408980a908ba)) (q (w 0x8a41c0848903b2 0x176c2f285e30ade 0x7f41a1845c8703 0x21241c0848703b2) (w 0x8ec0b880d701b2 0x16e411a8239046e 0x176c2f285750b0e 0x123c2f1856f1082)))) (q (q (q (w 0x2104433434390ca 0xbd403e81708703 0x16e605081310756 0x27c0b683ab00f9) (w 0x65429580d90b72 0x150c09983f08b73 0x4ce12e8593109a 0xca1f8c4ef0f01)) (q (w 0xfc40998393072e 0x15bc2b985b901be 0x15241c085670aca 0x9742ca85930b1a) (w 0x7f40fd81df06f2 0x211424384850442 0x21042ac4033832a 0x36406f852c8267))) (q (q (w 0x4cc2b2857302e2 0x7ee2f785f303be 0x155429380d90c01 0x13c29643799082) (w 0x5c410080d901be 0x15942b585730a52 0x17bc0fd848906f2 0x11720fdc8610bd6)) (q (w 0x44408980d70152 0xe4e26a855c86f3 0x15942b9817101ae 0x121c0ec81fd06f2) (w 0x8e411b823b03f6 0x119c4328033046a 0x972019c1950686 0xde41c082350b2a))))) (q (q (q (q (w 0x76411081fd03be 0x5c41cb807c83f7 0x165c12e820705ea 0xbd211ac5a70a96) (w 0x164c2d4825d040e 0xe5c03e85490a66 0x14b404f816f02da 0x444086804f046a)) (q (w 0x15f425b409f9082 0x157211ac0d90a6a 0x8040f4828f052a 0x27c06b8235009e) (w 0x7ec2b0884110d2 0x1e94390409f90d2 0x27a0fdc72b0df6 0x179c2b785870aea))) (q (q (w 0x6541a184670066 0x1ac2019c86903f6 0xcc35c869b0f4a 0x145a019c4f310d2) (w 0x135438684cd061e 0x14d42be409f88ba 0x1224100855503e2 0x13cc434809f03b2)) (q (w 0x219406b80d90152 0x179442081110226 0x178c2ed856f0b0e 0x8342d482f4813f) (w 0x5b60b8816d054a 0x14c0ca809f0f4d 0x16ea019c03304aa 0x1b0434d82d5052a)))) (q (q (q (w 0x13dc12888690066 0x149428f85e907de 0xe0c24540018002 0x894421403386fe) (w 0x40414a8678813f 0x211a0fdc2930516 0xffc05c42358706 0x155c2da8434854b)) (q (w 0x100c07480b901be 0xb5604e83eb06c6 0xb5410583990a11 0x77c0888113013a) (w 0x116c1f8827103fa 0x181c2b783eb08ae 0x82a17ac4590a02 0x2741f58235109e))) (q (q (w 0x444089867b0417 0x115c1f880590066 0x116c30285c30ade 0x17f42f282f50c0e) (w 0x123c43284590a02 0x9440ca8850846b 0xa542af827c85eb 0x21a417f88068687)) (q (w 0x1f4015835e85ff 0xae12e85930a92 0x1f61f681310ae1 0xd0c38687a30e0d) (w 0x28417380a90156 0x1e41a7807d02de 0x13cc17f816d0056 0x15a42b985c10bba)))))))) (q (q (q (q (q (q (q (w 0x4442b385650ad6 0x7f411081d907e2 0xe4c434402b90d2 0x8e411d817080fb) (w 0xdfc1c184848143 0x13cc17f80a10056 0x159c2b285e50ae6 0x7f403e80d70222)) (q (w 0x2ae3dc85008057 0xac06b845f0222 0xae0fe84f700fa 0x2840b6839b06bd) (w 0x140422f84f305fe 0x15b42b985c10c0a 0x35c08885650ad6 0x146a098c3f100fa))) (q (q (w 0x1ddc42b816f898e 0x13dc09841718f0e 0xae11081fd0056 0x14c03c81f10401) (w 0x17ac0b6809f0aee 0xbfc11282290142 0x14a401984f3090e 0x15942b585e50ae6)) (q (w 0x1e630083f10ace 0x8a203ec0d700f9 0x27e29684870bde 0x8d4015807d00f1) (w 0x219400082f509ee 0xfc4105402b891e 0x1a4203cc1110226 0x1e203ec1710622)))) (q (q (q (w 0x179400084570cf6 0x7f430285c30bfa 0x149428086070ade 0x19da03cc02b0356) (w 0x4c642a80a1889e 0x13cc09884ef00f9 0xa941f8836680fb 0x210409980030ab6)) (q (w 0x2740ef827100fa 0x15bc0fe81110226 0x6ac29285010c0e 0x403c846d0756) (w 0x149428086050f56 0x11b2001c02b0356 0x44c001837b05aa 0x9c40fe81df0222))) (q (q (w 0x181c2b781ab0002 0x149428086050f56 0x188428040038056 0x15e427981f080f3) (w 0x804089809d0a56 0xe342c3856f00b2 0x94c03c85010c0e 0x122203ec5250356)) (q (w 0xc03e81318aaa 0x1794303856f0356 0xac29285010bfa 0x162c39186888007) (w 0xabc18e82e705d2 0x384054852d04fa 0x44408980db01ca 0x94c0ec81fd03be))))) (q (q (q (q (w 0xcc04f407d84ae 0x101c1b28482813f 0x17ac2f885a50b8a 0x122c0f780b10452) (w 0x13c2aa82010226 0xcc03c80db013e 0x9fc150807d071a 0xc5c00081090006)) (q (w 0x161c2b785b30356 0x170c2fe85e50c0e 0xac29285010c0a 0xd7a001c48f10ca) (w 0x88c285402b80b2 0x13c435040338972 0x1f612882b680f3 0xd7a045c3af0115))) (q (q (w 0x22c10485430756 0xa42a3859900d2 0x3a42ab855b005e 0x444089809d0172) (w 0xff4200827100fa 0x1e430385530ade 0x140430285c310b2 0x7f411084050a3e)) (q (w 0x13c439f402983be 0xd7c1d5854300d3 0x2e40748557005e 0x6ac0888113013a) (w 0x9c40fe81df0052 0x181c2b783fd0802 0x18142e1885900f2 0xa6202851f0a02)))) (q (q (q (w 0x1fd403ec09d01d1 0xacc175831c8117 0x1e4138808a813f 0x8f41c686010262) (w 0xd82045c56f04a2 0x13dc04540b1875e 0x17942e188590052 0x140430385fd0c0a)) (q (w 0x4001851f080a 0xe25584e48003 0x600084f10e75 0x1dba014c1f30525) (w 0x35c300408b89de 0x5400885ca8173 0x89442e40db8016 0x22e28f808a81d3))) (q (q (w 0x812098c3ab08d9 0x1f2099c1df009e 0x80c0888113005a 0x4cc42c80590e2e) (w 0x18142b785870b86 0x147c20285010c0e 0x170c302413384e2 0x409985d682db)) (q (w 0x5c60d5884a8267 0x5e408780a902c1 0xb4c1e683c901ae 0x13c4330867f07d2) (w 0x5c402c835f068a 0x6241fd84550212 0x15bc2308195033e 0x140430386050b86)))))) (q (q (q (q (q (w 0x1402099c13308c6 0x76629283210bfe 0xf3a0efc70b101d 0x207c08841ef868a) (w 0x11a4214805907d2 0x181c302856f0f56 0x13c42eb851f0a02 0x4ce09984550212)) (q (w 0x7f6292851f0e21 0x1872104c7930a19 0x1c9c0fd86f504d6 0x62427b87e50646) (w 0x7a40d481950356 0x140430385870406 0x4099817100b2 0x4cc28f85d68267))) (q (q (w 0x5c626585148267 0x13dc37041fb889a 0x20c1da80968417 0x35c0f482928447) (w 0xa0408882030dda 0x16417385870ade 0x140430385b3063e 0x1c1429280010356)) (q (w 0x13dc37640018266 0x15bc30080d709aa 0x22e04585010c0e 0x189c169826b105d) (w 0x6540d486670d0a 0x40458189033e 0x625381330ed6 0x600084f10e6d)))) (q (q (q (w 0x22e12982570b1d 0x4ce26481f3092d 0x1762114c4f70dd1 0x1d4400a800b0022) (w 0x8ee17d8518846b 0xbda000c0010a05 0x16b418e423d8b52 0x12ac172425d8ad2)) (q (w 0xa8627d87748503 0x17941128221090d 0x99c17d85168443 0xade19e835c854b) (w 0x252169c00d010d 0x20c1da84270362 0x13ac00042d586de 0xbd627486fe8003))) (q (q (w 0x183217bc4fb0e79 0xbfe29184050582 0xa0e08885a30505 0x42a191c44f0cfd) (w 0x4043d4433d8ada 0xd3e2c181108687 0x11a21b1c4e90e85 0x98410e436587f6)) (q (w 0x12cc28a426184ce 0x7be06b81ee86f3 0xe06089878d08d9 0x1dec00a80110ba9) (w 0x14541268388871b 0x1bc0b143898a32 0xe5e26685168727 0x2c218ac3150a39))))) (q (q (q (q (w 0x10cc23640b180aa 0xed622383c88737 0xa1624a8285092d 0x52a1f6c2bb0a15) (w 0x1eac30243ef814a 0x6a41d7846c87e3 0xa9626382a48807 0x1e52203c03b06ad)) (q (w 0x4a2213c405058a 0x3dc1e6443580ba 0x116e1d0835688b3 0xde09180370251) (w 0xf9624a83e5092d 0x11760cd843108d9 0x7e222fc3a909c1 0x8fc0fc4461807e))) (q (q (w 0x5d40bc815e847f 0xafc074832082eb 0x5e60d5860081d3 0x146a231c0b30219) (w 0x13dc3974483899a 0x122e1de847c890b 0x1462244c4a30911 0xf543cc42ab8556)) (q (w 0x12de253835c891f 0x132c25cc4430a35 0xcc419984b68993 0xcc40ee84888667) (w 0x5b60b685008663 0xcce02c84a70666 0x122626584510a35 0xf3225bc3b308fd)))) (q (q (q (w 0x1e421d0c3cb0742 0x96c18f44e586a2 0x140e274871289d7 0x14261e480410795) (w 0x18fa293c03f0799 0xf4441a43338666 0x151e21f84768a67 0xfe22a4c24109c1)) (q (w 0x16fc2d643f9886e 0x155615d82748a97 0xeec2abc06f0135 0x1b8c28184848ab3) (w 0x140e2538500890b 0xe5a2adc3570791 0xb9c14943038606 0x5b60b6835c872f))) (q (q (w 0xc0419582a51031 0x1cac24287250d3e 0xd7624281cb0532 0x17942aec5fd0a01) (w 0xa42198c4a30662 0x13a439742918602 0x7c01281248abf 0x158601d8458804b)) (q (w 0x1576251860f0ab9 0x1b22198c3310abd 0x17a198c33109e2 0x4940918561038e) (w 0xd7438c4025804a 0x17e274872f0a3e 0x17c37d85210abd 0x1cca02fc71d0662))))))) (q (q (q (q (q (q (w 0x17e389805f09da 0x7c2092c44302e1 0xc4414941718af6 0xcce02f83328663) (w 0x17321aec2bb0639 0x1d04008800b002a 0x158618588208abf 0x9a4131821d059a)) (q (w 0x2ec06285cc8ae7 0x1074037815e8aeb 0x6b40cd86188aef 0x15f60d587c08af7) (w 0x2c00880150be9 0x102c1fc45838c9a 0x16363db851687f3 0xe363bd800b0719))) (q (q (w 0xe32231c18b08c5 0x11b21c6c4210822 0x143a2c9c3af0332 0x1ed41618275044e) (w 0x85c17042278f26 0x7442aa4217841e 0x1014160879483a3 0x97612e810c85c3)) (q (w 0x1ab22aac4e90d41 0x124425e4595894a 0x165e27986b08923 0xc720dbc71f036d) (w 0x13d435e4599831a 0x13dc34b45a38aaa 0x169e27b86bc8b4b 0x1e603c81d10d25)))) (q (q (q (w 0xb2a0e8c4c70509 0x13b43504285899a 0x74625481d08597 0x14422d3c5550b4d) (w 0x131c2cb45a98982 0x7241de847e8b2f 0xb2e16586c08b6b 0x140216dc2db0845)) (q (w 0x17f42aa86bd0b2a 0x1af403c85210f6a 0xf0203cc2cb0aaa 0xa32011c1630046) (w 0x165614c830101ee 0x1e434d85a70d2e 0xd5a2d3c5a30d4a 0x16922dcc515098e))) (q (q (w 0x16962aa86bd0602 0x1a9421f85970a35 0x16942aa86bd0b46 0x6da03cc0790d36) (w 0x147c2aa86bd094e 0x169c31a80790d52 0x1ae416585550d7a 0x17e02f863e80f3)) (q (w 0x206a0dbc1c30aed 0x69417f42cb852a 0xb561b482d485ff 0x92213c51f084d) (w 0x147c3ca40258532 0x9607b80248aab 0x15de26784430a29 0x36a0f0c1e104f1))))) (q (q (q (q (w 0xf642da40db8ed2 0x32c21a4597887e 0x168e27a8228886b 0x1d522d2c4d10a39) (w 0x1e1a2d3c6f709fa 0x68c32a45bb8a3e 0x66430b41a38c32 0x11f20d1c1a3031e)) (q (w 0x2122dfc3b7083a 0x64c08840858626 0xdec23445c581c6 0x1e4097437b88da) (w 0x14ae03c852a825f 0x14b229cc0790a71 0x1e429a452d80f2 0x163e03c858e8a6b))) (q (q (w 0x162a2c8c0790b21 0x1e4298458b80f2 0x83603c820c8a63 0x22a2b8c0790ae1) (w 0x1e4426408b80f2 0x1e603c807c8baf 0x15c203ec3f308a5 0xf543aa44538756)) (q (w 0xf7c32245dd8ca2 0x190a1e9c5dd07a6 0x1cc21edc73707b6 0x163a1efc0bb018a) (w 0xf4c1ed458f8a6a 0x7743a543db89fe 0x2c00885f68bbb 0xd9a2f3c75f002a)))) (q (q (q (w 0x70419445e98a72 0x17be29285008653 0x1982142c2850a2d 0xa5c41945ff8166) (w 0x187607b83ca8c1b 0x10ae217842b0b91 0x2a310c7b70a39 0x13a43a0463586f2)) (q (w 0x19ee27b86f28c7f 0x1a4e31f877f0602 0x81234bc4f50ea1 0x1a7e2c3869b83ba) (w 0x12cc24b80430929 0x1a9627b877e8d43 0x1dca354c4ed0f05 0x18fc3bf46ad89e6))) (q (q (w 0x1ae60c881108d63 0x145a35ec0bf06e9 0xa32349c4b30d26 0x118a230c28b08c2) (w 0x49a231c59f0ada 0xef426e4127807e 0x12cc1f2875f09bb 0x12cc26e43e58962)) (q (w 0x84c136826f0962 0x1a2a26ec6930432 0xc442d9831f0336 0x140428e860705ce) (w 0x12cc1aa84a7078e 0x1c2c292825106e2 0x125c35081f70d26 0x9bc1f2877f0966)))))) (q (q (q (q (q (w 0x1a4c10c821304da 0x1252360c4dd0ebe 0xf0c1aa46e38966 0xcda1aac6a106e2) (w 0x6ec09080c50176 0xc7c17387a28177 0x3dc05d866b034a 0x80c02380590c9a)) (q (w 0x140430385b30b0e 0x7dc1aa8751094e 0x1b0424b86a103d2 0x13743af85250dc6) (w 0x1adc25983e50efe 0x9bc136870b04a2 0x31610c86930426 0x14940d2883b0a01))) (q (q (w 0x165c28b875f05ce 0x126c13682510966 0x9bc06284a90efe 0x1a4c38582190426) (w 0x81430185ee83ef 0x1b642cb81dd0ebe 0x2ec0238491052e 0x1adc07b81f70cd6)) (q (w 0x1da424d826d04a2 0x84c13784a90efe 0x314349870b0432 0x1a7c30341f786a6) (w 0x149400085010db2 0x1da4349870b04a2 0x9b621f83788407 0x16410183558ebe)))) (q (q (q (w 0x1dfc24d81f70c9a 0x84c13780c50952 0x7de1e182190d26 0x7de0fb83c706f1) (w 0x80e36c84f10e81 0x181c2c381ff03ba 0x1c2c12885250a02 0x7a41aa87690d26)) (q (w 0x126c25981f70932 0x9bc06284a90efe 0x7de10c86930426 0x1a5a0ffc2bb0d51) (w 0x314254877f03ee 0x864349821304de 0x314254877f0cf6 0x864349821304de))) (q (q (w 0x7de06686bc818b 0x1a2c109c44f0a39 0x86625982e705de 0x156a18dc7af0635) (w 0xafc2b843558a12 0x7fe0ff874086f3 0x31635880c50d59 0x145a1e3c1ab063d)) (q (w 0x4821f2c4b305ce 0x149a203c3cd080e 0x9cc19040438086 0xc842c0820484e7) (w 0x12a625987e68923 0x1c2a26ec0ad0bd1 0x6403c45278d26 0x156e019858e80f3))))) (q (q (q (q (w 0x22a298c5310bd5 0x22c19045818a6a 0x17a607c87f68b2f 0x69c3af83bd0c51) (w 0xf9418f46038356 0x14841de862904b6 0x1384301863f0efe 0x16cc06284b10966)) (q (w 0xe642e446298c0e 0x11bc23683fd0802 0x6429686290ebe 0x444089802f013a) (w 0x1eac015805906c2 0x181c302856f0b86 0x148439284ad0a02 0x137c24d863f0efe))) (q (q (w 0x12cc27086030752 0x149c3bd80c50962 0xdfc23740198c9a 0x1d02017c3ad06c2) (w 0x6600c878309da 0x2762c581ed0a59 0x31606e80e70a71 0xd721b0c2b50a15)) (q (w 0xd2c296435d8356 0x7e00f83c086ff 0xe6631f84f50efd 0x1d7c1cc826d0ea1) (w 0x18fc253877e84db 0x114e1fe8452895b 0xeb620083ad08dd 0x84a258c65f0a01)))) (q (q (q (w 0x1a2c1cc87510966 0x9b429284b10336 0x1c2c31f877f07ca 0x12c40cd868b0622) (w 0x1dfc385826d0a4a 0x1d02109c3e50c7e 0x12c40cd868b091e 0x86413685250032)) (q (w 0x84c37983990ea2 0x84e385863f0efe 0x1dfc10984a90cf5 0x7fc10142138c7e) (w 0xa420ffc2130e16 0x62101c0190532 0xd941e041f783ee 0x7dc09180250312))) (q (q (w 0x9b414c82030086 0x1a92012c01907aa 0x1eac01286f30c7e 0x1dfc0ff85010c0a) (w 0xe643a887410c7e 0x9428f86a8804b 0x9b431f877f0e82 0x9407b867a804b)) (q (w 0x1dfc1cc87510032 0x6b427540258c7e 0x1d041ea83ca8087 0x10a41cc87510032) (w 0x18d41ba4123804a 0x10a409180f501da 0xdb41cc8751004a 0x12b400c837306e2))))))))) (q (q (q (q (q (q (q (q (w 0xf412481f88033 0x6cc1988311030e 0x196c1988654804b 0x9622280248247) (w 0x7de26384450fd1 0x804102823703e1 0x18e4277865283e3 0x80e415868283ff)) (q (w 0xa5c14781d7106d 0xb7419342138032 0x80e10186ea8433 0x162a136c297051d) (w 0x20ac346417182e2 0xa6441c428f8dea 0x7c62bc81f08523 0x1eda12ac2550b15))) (q (q (w 0xa4c00c83010d3a 0x95612c825486cb 0x162a12cc2b504e9 0x7e21b6c2eb05e2) (w 0xe9428e4371807a 0x75c1454373830e 0x80e101864686eb 0x87217dc01905f5)) (q (w 0x64167421d8032 0xb3600c82cc859f 0x202a168c01905a1 0x6440843998032) (w 0xb2e00c82ca874b 0x1eda0eac01903a9 0x6441b43e58032 0x2e00c800a8953)))) (q (q (q (w 0x42132c01904c9 0x6400a40118032 0x12b600c8656802b 0x98211dc0190475) (w 0x6415242618032 0x12ce00c87ca854b 0x15ca26fc0190b19 0x6431044ef8032)) (q (w 0x6600c82848a4f 0x17e2101c2030da1 0x20ac32a42858016 0x542e945738cb6) (w 0x5400882848af3 0x1636189821c850b 0x15e600580110af1 0x1692301c1a70c2d))) (q (q (w 0x65c30a43138626 0x18a617585708c43 0xc1e18683070439 0x17d231ac3a30a29) (w 0x18fe31880c101a2 0xbf617e82f90439 0x193607c80ff0bed 0x87232bc3b108f9)) (q (w 0x184a32fc3070faa 0x872335c3b30772 0xef424045618ac2 0x31c166827c8cf7) (w 0x10ae296842a818f 0x1a2e206841d0029 0x1a4e21c84430c25 0x12ea34bc7dd0219))))) (q (q (q (q (w 0xc2c3ea45318a62 0xdb6296836c8d3b 0x1202186c30d0525 0x4e40af469f876e) (w 0xba4176858e8d43 0xa2c297846085d3 0x1e8c26083e485db 0x43e3ee810e8a5f)) (q (w 0x1db22c7c4a30c91 0x1f7413d46a583ba 0xb7c26684de8d53 0x127424342cf859e) (w 0x12760ce866485bf 0x1ab602381e90fd9 0x442185c30b0b19 0x70c04c40498092))) (q (q (w 0x7ce0f9830c8b1b 0x52a186c1db04e9 0x16c39843f787ee 0x15d606485748d63) (w 0x187235bc447079d 0x1144042461d87aa 0x15861668560810b 0xd72259c1c50965)) (q (w 0x20c432f435d8a46 0x4e40c14307860e 0x6940d586308d7b 0x1b6600a867c8d83) (w 0x1b8e0eb84c7092d 0x9e2379c7b50c11 0x1d0a06ec0dd0d2e 0x1bcc2b3469789da)))) (q (q (q (w 0x44a379c0590226 0x2ae02c84a70156 0x1bee03580d302c5 0x157a385c083030d) (w 0x153220dc40b0836 0x83411e455f89ea 0x8f6120821c841b 0x1fba38bc56f0fd5)) (q (w 0x70c245471d8186 0x12c1a585448917 0x7c629581f08e3f 0x1c7a024c0e70091) (w 0x65433a40e781ce 0x9ce13982048a57 0x9ca211c2cf0845 0x178a139c5b30b0e))) (q (q (w 0xa122fdc46d0bf6 0x25220fc40f083e 0x774243471f80fe 0x1c863ce827a890f) (w 0x6218dc31b0c15 0x1c1a00cc2d905f6 0x13dc37a470789e6 0x1c9602a862c8e47)) (q (w 0x175a2f6c4f90bd9 0x1aa40894727846e 0x1cae15c80b30d53 0xf022cdc59b06bd) (w 0x10e442947338716 0x171602c85c48e83 0x1d6a182c3050911 0x774395448989f2)))))) (q (q (q (q (q (w 0x13e439e472b833a 0x1d7e2c4808a8ea3 0x2aa131c2630439 0xa6419547698152) (w 0x13c0624773838e 0x1dfe02787ea8ef7 0xc82147c28f0db5 0x140215ec2bd04ae)) (q (w 0x2b429c43f187e2 0x3fc1494783816a 0x166615c859881ff 0xab215bc051056d) (w 0x7d407f478d85f2 0x7d627486dc81ff 0x1e6619087af0c15 0x1b5a0f4c1e9072d))) (q (q (w 0x214c3b8406980d2 0x1d9a1cbc779087e 0x17bc2fe85e5090e 0x12bc38483970eba) (w 0x1e8c3bc43978e9e 0x1bc43b883970602 0x121e274873e872f 0xe5e24383970ef9)) (q (w 0x1d9c24384a30ef9 0x128c1cb80688947 0x121c3be406989e6 0xf441e4406980d2) (w 0x1b5c1f68708872f 0x2760f5809c890f 0xa4a0f5c4b507d9 0x6b423644a381ee)))) (q (q (q (w 0xaa40a981428bcb 0xf2a154c173014a 0x13b439b83f902e6 0x102c23d854d09ea) (w 0x1bc6284835682e7 0x125c09981d70439 0xf24284810506ae 0x130426c84d70796)) (q (w 0xfe409e81530a22 0x5cc23b847b06de 0x125a099c40b0276 0x136426b83250512) (w 0x50c28882f909b6 0x142405282a9020a 0xdbc1fc83550796 0x11ec0e2817308ee))) (q (q (w 0x13141de81cf0816 0xaa40a185110422 0x11ec1b583cb014a 0xfe40b9840b08ee) (w 0x70c09983be8277 0x11ec1b5836f0276 0xefa099c40b08ee 0x4cc0e4835510a6)) (q (w 0x11ec23b836b06de 0x13d439b41338816 0x153409984ed0277 0x4440f7835e8267) (w 0x181c302856f0b86 0x13cc429873c827b 0x36406f85388287 0x13cc3a6415386ce))))) (q (q (q (q (w 0x73e276873682e7 0x1b9a0f7c4f30e79 0x64c30c428989ee 0x64430f42a9834e) (w 0x8720c8c2a90cf2 0x1442014c2fd0052 0x216a16cc4c105b2 0x201439b42f98872)) (q (w 0x1a8a17ec55f09da 0x8dc10243bf89da 0x8de0ee80590fda 0x12da1fcc0530d71) (w 0x10443ed440b887a 0x133c1a88494892f 0xafc2918490892b 0x162a248c1ab04ae))) (q (q (w 0x12ca25bc0e910c6 0xb0c18644b38532 0x13160e88742861b 0xa7425e44d78ea2) (w 0x135c1ed8737098a 0x131439e429d8212 0x1134223828487b7 0x131627a86ce897b)) (q (w 0x136635f84e90d45 0x1aea26dc4c70d75 0x1a5235cc6b30dc6 0x242e682bb09e2) (w 0x1a9a35fc00f0026 0x66c25846cf89ea 0x10fc30e83148dc7 0x148435f86e30d56)))) (q (q (q (w 0x123c33e84ed0d86 0x17342e8821b042a 0x85600780130012 0x1784177848f0ce5) (w 0x173410a82e70946 0x2400985d103ae 0xb042584215801e 0x854367421b8a42)) (q (w 0x1acc26d86b90936 0x136431b84f3042b 0x187422d83cc862b 0xe5a22dc3d501ee) (w 0xd5c1e744db86ae 0x1ae61ce83568d67 0x2052232c43308c9 0x10641e042998532))) (q (q (w 0x1ae40dc88128d7f 0x4161e583c9020a 0x11ea35cc38708f5 0x1c2621b86cf8812) (w 0x136e1b7843709b5 0x4141d183010a35 0x1afa082c43f06ae 0x10dc28446bf87ba)) (q (w 0x44403c8112886f 0x135401f882280f3 0x6b43ff44d5852a 0x96c0cb83208e9b) (w 0x97e12f83988e9f 0xf2a0f3c27103cd 0xaec3e644498892 0x9e407084628ea3))))))) (q (q (q (q (q (q (w 0x16409e42798166 0x1641a787ec827b 0x1084208800a869f 0x1d9e1a887d288c7) (w 0x57234fc4150d3d 0x9ea3b8c0a3014a 0x52a13dc0b3058a 0xad404e479d87ea)) (q (w 0x1e602c80788f4f 0x1e7e0af879f02c5 0x13aa35fc0c90d7d 0xe1c14244eb832e) (w 0x19ea3d4c3f3073e 0x3b42fc467b8392 0x13b436f47af81ea 0xa123dcc6cd0f6f))) (q (q (w 0x20923e0c3b1076e 0x10a43ca47cb8202 0x1f4e40486dc8f9b 0x97e1d2825f04c9) (w 0x14b2132c6f10769 0x11ba025c0510096 0xf541e443a587e2 0x1b6c3d48852876b)) (q (w 0x1ea627986d48de3 0xe743c846f18de2 0x1bc637887d28f23 0xca23eac4bd10a5) (w 0x16c38f432984d6 0x1c7e3e0847680b7 0x11ee23f86f108f5 0x7a378c3530799)))) (q (q (q (w 0x7e1ea87af022a 0x20d421f811708f5 0x147c1d2411587aa 0xebc0cc84a70dbe) (w 0xfec30d84ed0dba 0x7c02e867509d2 0x1b1200fc7af01e2 0x1ad42aa411789ee)) (q (w 0xa4421086c70336 0xfcc20f82850dbe 0x187440083510852 0xf541fd811708b6) (w 0xd1428f816c8523 0x13b419c83cd0dbe 0x17e405f82910782 0x2fe250804707aa))) (q (q (w 0xa461ea803b0799 0xd14214851f0f85 0x6641e683cb0dbe 0x17430d84ed075e) (w 0x11c1ea8291017e 0x45436840bf8942 0xf0c3d080bf022b 0x45205fc1f507aa)) (q (w 0x11ea00fc0bf003e 0x10b42b840bf887e 0x3dc08b81f4822b 0x11a420287b88333) (w 0x186c05d8659031e 0x13cc36a83530b26 0xf0c3d0801f0d2a 0x10a441a86d1079a))))) (q (q (q (q (w 0x1eac0cc83d50796 0x1284280401f8c0a 0x20d4368401f803e 0x1eda05dc3d50332) (w 0x7d400f80bb0a3e 0x2ee20a8284803f 0x1a820ccc4110fb1 0xf4405f41f58822)) (q (w 0x65439a8674817f 0x18e40c480bf0da2 0x10143db40bf803e 0x166a19cc6590523) (w 0xea41a2863900aa 0x35c23b81cd0c36 0x20d421f839708f6 0x1f4c250801f07a2))) (q (q (w 0x216c08b4055817e 0x40c08b43538fa6 0xf2e0038796874b 0xb2416b80fd0051) (w 0x70403781630f2e 0x186c1f884028053 0x147c31c86950052 0x13cc36a84ed0dbe)) (q (w 0x10a422784bd088e 0x7c25080550da2 0x18e405f87690fa6 0x13b436f851f003e) (w 0x45c02a86d10fa6 0x154368833906a6 0xde2014c3fb0fa6 0x27c1e3832105e2)))) (q (q (q (w 0x162404585230356 0x18143d5846d0756 0xff436483770852 0x181c2d9809f0dae) (w 0x19d425084bd0a02 0x1b4429181ab089e 0x13a436e86c7087e 0x1edc00f86390052)) (q (w 0xfec1e8871e80ab 0xd143e840bf80aa 0xce41d283ce8673 0x13a436e801f0c72) (w 0x16e41e7433980aa 0x15bc05c805506d2 0x1edc29085010c0e 0x6ac27486dd0942))) (q (q (w 0x18e41b580bf0da2 0xd4e01486c7003e 0x1b6a0e1c1c308f1 0x2fc36d435386a6) (w 0x196420286d106f3 0xce21d2c7b706d6 0x15bc2e181ab00f2 0xf4430386050da2)) (q (w 0xd4c01385090a02 0x148436983a5029a 0x128436386c90f6e 0xa402a84e90dba) (w 0x2e2013c01f0c72 0x1404303856f0356 0x18e436386d10a4a 0x181c2b7817880f3)))))) (q (q (q (q (q (w 0xa436385250a02 0x1b74250801f0c72 0xeac1cd40b989d2 0x37c29685c902f3) (w 0x1b5c36480b901b2 0x140430287ab0356 0x18e401486c70a4a 0x13a436e84a1003e)) (q (w 0xe8c3f481168173 0x2e433a8497050a 0x1e41e78345056e 0x140430285c3004e) (w 0x18e401486c70a4a 0x13a436e84a1003e 0x1b441fe840100aa 0x1e627686df0da6))) (q (q (w 0x2fc28487d509b5 0x154013807907a2 0xa4436840278db6 0x86a03cc0270cb2) (w 0x128409986df107a 0x19640ce84e90dba 0x1b1c00f8639004e 0x15403c83d10052)) (q (w 0x2ea013c07906f2 0x3ac2e640298812 0x8ac11e405581e6 0x6941704079854e) (w 0x36406f836c8173 0xc8408882570177 0x12c430385b30ade 0x2fe25381930a06)))) (q (q (q (w 0x45e06c80df0a59 0x4ce37f82c10cc1 0x5b602c84a702d9 0x195210dc3b90b19) (w 0x3cc416423d8326 0x1e1441f870c850b 0x30406885d48523 0x8e41be85708183)) (q (w 0x218c190831d0a1e 0x73420540e981d2 0xbec27b8698854f 0x13c433a42b78602) (w 0x114c23642c18cfe 0x184a170c37b08d2 0x136219cc409082a 0x105c20d4215842a))) (q (q (w 0xdb622087ca86a7 0x2e2183c1b1060d 0x2b406e40b98a46 0xde629286e281bb) (w 0x177a1bec3a1080d 0x217c25b439b835a 0x41608283588747 0x3a205fc059017d)) (q (w 0x90c04340e990be 0x121a121c09b012a 0xf9428c4359895e 0xf1e1f2828a874b) (w 0xcde19b84590bc1 0x1aca1e6c3eb0a19 0x14221f5c00d01fa 0x1ae440943f1887e))))) (q (q (q (q (w 0x6bc35e44078882 0x10ec367440b8896 0xcf619e859e882f 0x146220dc4a50d35) (w 0x3b441a441f8896 0x1643c743d987b2 0x4343bd81128877 0x113c29584688883)) (q (w 0x130c00144538852 0xd061a083c088b3 0xd52131c26904c5 0xdbc212445b887e) (w 0x115c2cd436986d2 0x31429c804b01ce 0x39e253802a818b 0x1b6a22bc06d0fc1))) (q (q (w 0x114c28a44798f46 0x149428086050f56 0x7c31c80270942 0x202436e86db098e) (w 0x11dc1a88028803f 0x10fc3e0839707a2 0x1b6c00f86d10e82 0x202436e86cd098a)) (q (w 0x1ea423c83010d8e 0x11ba00fc8090dba 0x1bc04b402781d2 0x202427b86dc8053) (w 0xf0200fc01f0d8a 0x10640e14351870a 0xe161b783888387 0x105411a83050ea5)))) (q (q (q (w 0x114e2218656860b 0x12fc288807909c1 0x130c17d851688f3 0x1a9c26382a509c2) (w 0x14843808173076e 0x11ee3a981cf0eae 0x114c11a82f90b45 0x1484380875308f6)) (q (w 0x1cda23dc1cf0eae 0xec41c382350812 0x191413c86e88763 0x11fc28d83dd0602) (w 0x198c34084430996 0x102420c8305046a 0xec42ee8737082a 0x1d5c290870108f6))) (q (q (w 0x8a213cc753039e 0x1a9c13c801f0596 0x73c3ab85210e02 0xb4400f42298ea6) (w 0xb2e3d1817284f3 0x1d2428f81cf0ead 0xc042d141cf8452 0x11e2114c7530596)) (q (w 0x214c11a847508e6 0x1e8c3a084c70aee 0x1d240e781730d4e 0x1c0429087570a4a) (w 0x1c220e7c2290ea6 0x131c3f4422987a2 0x1fc05385ca846b 0x66406d42cb82fe)))))))) (q (q (q (q (q (q (q (w 0x5f6037808302fa 0x125c0ccc45101b5 0x5f4182c18505a3 0x6c4035815b0596) (w 0x1abc185806f02ae 0x23c1d3415780da 0x56404280da811f 0x2441d340858822)) (q (w 0x10401f84d3049e 0x1c742e5801102ee 0x55c0d88081010a 0x56609c806f00d6) (w 0x26201dc03b011d 0x90401d8045073a 0x5640c38247049a 0x5842e581390022))) (q (q (w 0x1bc0d880850e3a 0xee040815700d6 0xea022c4110ff5 0x61201dc06f05a2) (w 0x87409b830b08a2 0x20c03686af0076 0x6c40ab804501b6 0x6c4182403b80de)) (q (w 0x172c03f815500de 0xc2c035803b0186 0xee39d806d0d5e 0x1cea022c0c30e75) (w 0x125c39d40858842 0x57c042808f81b6 0xec0d88083008a 0xe7c06d40c3826a)))) (q (q (q (w 0x1e41f98097070e 0x114357815d02be 0xec0d880c30302 0x13f43a540c3826a) (w 0x30c07c80fb0dda 0x3ee1f981988187 0x3ec0c28083011d 0x28c0af80850362)) (q (w 0x30c09a803b0362 0xfcc04280da811f 0x4d40bf80830306 0x1140af40838362) (w 0xec0d8808f0106 0x1ca201dc0c3026a 0x10541a04045889a 0x21607a86f08107))) (q (q (w 0x23e10e82b70559 0xe92061c295003d 0x13d40b940db887e 0x4de278801e81f7) (w 0x8fa09cc4050cc1 0x13720aac325054a 0xa743214157816a 0x56e22586bc82b3)) (q (w 0x2d4056837f0189 0x5de0ee8640818b 0x20720bec2bf0b21 0x94c170417f861e) (w 0x66c04f832104ae 0x31422041818862 0xff41d585c906ce 0x10ac234846d06f6))))) (q (q (q (q (w 0x176c024802f0fd6 0x16430785670b7a 0xbe0ee80dd094a 0x572000c001003d) (w 0x13a439c40c58f3a 0x61626b873681bb 0x66620e840d0015 0x58a0c2c4e90309)) (q (w 0x13b43734241859a 0x7460e88362848f 0x93600584630681 0x12e2127c4e90c85) (w 0xb0c3d34295899e 0x16a156c27f090a 0x7743a8405b836a 0xb2e1d7862a857f))) (q (q (w 0x1443f587dd03c1 0x7b41a74051816a 0x43c30440e581ca 0x13e05a804f021f) (w 0x1ff20f0c1950de5 0x124417441ed89ce 0x77415f80e5015a 0x121402c84a50de6)) (q (w 0x6ac028852304fe 0x150430883ec80a3 0x12a072c2bb04ea 0x1cea13ac111015a) (w 0x16408742bf80a2 0xd3c05682ac821f 0x183c0708195021e 0x65402786010ace)))) (q (q (q (w 0x12c088404f81c2 0xf2431a8354821f 0x180a168c43f055b 0x168427042e9833a) (w 0x7041358556860b 0xc9622883728617 0x3a21a0c4510e15 0x10f436540e9879a)) (q (w 0x13342a4851686ab 0x12e02587ea86e7 0x992098c42f0261 0x1e52132c36f088e) (w 0x354120437b87fa 0xf74066808281ab 0x336188841e8107 0x7a120c2dd003d))) (q (q (w 0xb1c00f41e383c6 0x9f613e801e858f 0x7a16ec79b003d 0x2f400f40d181a2) (w 0x32e065801e817b 0xa8a14bc297003d 0x9c414f42a384e2 0xb8e13882e2853f)) (q (w 0x7a166c2cd003d 0xc9c00f437f9056 0x85e1388216864f 0x7a1cec4ef003d) (w 0x183400f439f886a 0x84e109801e874f 0x7a136c26d003d 0x158400f43b18c7e)))))) (q (q (q (q (q (w 0x86610c801e8793 0x7a1f9c573003d 0x9c43cf40c7818e 0x10be26a801e8857) (w 0x7a138c27106b1 0x35400f40c18182 0x3561ed8744803f 0xd66008800b0db1)) (q (w 0x10d616687cf0791 0x122a0bec2b302f9 0x16fa159c439081a 0x111c28a443d8366) (w 0x11ce27d86e68897 0x1be223ac1d105ed 0x1d94348875706da 0x10240ef436d8e8e))) (q (q (w 0x161c0f84409882a 0x316062816288f3 0x12ea23dc21105ae 0x14341f683838706) (w 0x1f143aa44878576 0xd840ee83828943 0x181c2a0820704b2 0x5ca103c5fd0f26)) (q (w 0x168c38087530f4a 0xb1429e41738942 0x1104024878286c3 0x11061d785e48707) (w 0xe761ce806b0445 0xaec190822507d9 0xfb62108392844b 0x128603580d102c5)))) (q (q (q (w 0xf5c3eb843706ad 0x3a21b7c1d106de 0x352074c3950576 0x10de27b84ed09f6) (w 0xc1225bc5ff0c85 0x5e408a430587f6 0x13cc325411585c2 0x96c18d864885c3)) (q (w 0x19240ee80e48637 0x98c1de84e1096a 0xde4323831b0c2a 0xb8426388270576) (w 0xc24319864f0b1e 0xb9c31b85210622 0x1d1a072c3010c7a 0x16cc01342e18272))) (q (q (w 0x1eac2fe87930c0e 0x3dc1d340278c0a 0x3b407a87308637 0x12e61ea874481eb) (w 0xdc094801d0ba9 0xde0ac8744803b 0xa74094c4750dcd 0x774390841a82b3)) (q (w 0x5662748158853b 0xa662f08299066d 0xd4223ac38709c1 0x12ee26184e1070e) (w 0x1e8c18084f70dd5 0x12a225ec1d10ec6 0x8ca254c0f7052e 0xdfc34344c584ce))))) (q (q (q (q (w 0xdfc16044d38c96 0x7c125851689ab 0xf9c12644d78842 0x1144231817487cf) (w 0x66c26a882682eb 0xa61dc802888a3 0xecc1de83850021 0x26610d8099095a)) (q (w 0x83c10dc2450a4d 0x2441dc801f095a 0x86c13740918832 0x1b403784ad0916) (w 0x106404c8091012a 0x1b43b880c48123 0x19fa04cc2110482 0x7e409380c587ba))) (q (q (w 0xa5c1bf83a704da 0x316062839e824f 0x49c07980eb0cfa 0x6840c686830c32) (w 0xa5c1bf84510312 0x13e4340421b904e 0x1a0c269812701ee 0x1afc02a412786fe)) (q (w 0x3ac0798017066a 0xe7c09b862280ab 0x7ba02ac29700aa 0xf741f0874507ba) (w 0x65c18b831500aa 0x624228821b024e 0x24c2304245904e 0x1741f288190516)))) (q (q (q (w 0x17dc3d9806b0132 0x3ac12286650c4a 0xdfc18b831501e6 0x86c0938197052e) (w 0x24e0c48451104e 0x7e401c80cf023d 0x86c04983a704da 0x24e0c48827052e)) (q (w 0xc440c3808106e1 0xba432a8123088a 0x6740c9818904fe 0xa41ac40cf8126) (w 0x92c28d84390886 0x7e411f830f0492 0x7c33f4029804a 0x110c1ac841d01e7))) (q (q (w 0x1b418781890872 0xaa40c9867307ca 0x58c24580c0823f 0x49e20c867e8247) (w 0x904036811f0246 0x624014829307ca 0x33c01286730552 0x3ca014c0930326)) (q (w 0xf94187806d024e 0x19fa079c0250ce6 0xa4c01c803d0122 0xaa4339802901e6) (w 0x64c0c48317004a 0x1ce2012c0cf0126 0xd042f3806f09ae 0x1a0c188833102b6))))))) (q (q (q (q (q (q (w 0x9433286ab0c4a 0x64c0d581a70312 0x1d22012c093033a 0x203434181010912) (w 0x24c0d58193004a 0x24c0c982c10622 0x8d40ce866c804b 0x8d43278025088a)) (q (w 0xe60128029888a 0x1d0c20c8313003d 0x1aec222862b00d6 0x193c0d38445046a) (w 0x3e411a85d50072 0x3bc222831101fe 0x1a3200fc0250312 0xe6327801f0326))) (q (q (w 0x57410e84710555 0x78c00e8021064e 0x5fc2ea80c7059a 0xe414b82850f66) (w 0x7601281890d76 0x5741f7821109bd 0x5fc06382cd03ca 0x123414b82150f66)) (q (w 0xfc02084988043 0x131c3a08021020e 0x940c48317003a 0x8b413e401d803e) (w 0xa1c18783e5059a 0x58414a868a8043 0x64431086328073 0x10e42218015036e)))) (q (q (q (w 0xe416684d10a36 0x28c07580a50042 0x62418b801d0026 0x18ca00ec01f004a) (w 0x18c2010c19d031a 0x152010c021047a 0x6340cb866107ba 0x7c00e80210312)) (q (w 0x68406286188073 0x840c483f30cfa 0xf410a8038807b 0x8414b828501d6) (w 0x123418b827f003a 0x147200ec01f004a 0xe62508199099e 0xe601c85a50599))) (q (q (w 0x17d40ff861501ca 0x64c0cb83150ca2 0x940e88189062e 0x8408180fd087e) (w 0xfe00f801d01ee 0x34404c83e50071 0x18cc339867d0552 0x3f40818021007e)) (q (w 0x7c00e80f7087e 0x191a00ec0250312 0x7e2be86830326 0x146201cc0f70202) (w 0x1ac068873902ea 0x69c0d586250c9a 0xfe00e801f0622 0x125c327839d07cd))))) (q (q (q (q (w 0x80c0d686150c86 0xfc18a85f50762 0x59418880ff01f2 0x62418b827f003e) (w 0x7401c802503a2 0xc243ce403f829a 0x79403e815d0a32 0x4dc063832706d2)) (q (w 0x158c3d9817f059a 0xdfc14b821501d6 0x12340c48317007e 0xe600e8039004a) (w 0xfe0d2819b0ca9 0xfc101818d0cc9 0x9fc084837f007f 0x191a020c039003a))) (q (q (w 0x10402ac6c1093a 0x15200ec01d0072 0x8601280210052 0x1cc0b183250331) (w 0xb3406081350baa 0x75c11a81830cbe 0x3fc0f98331088a 0x64c16040298622)) (q (w 0x624012801d0052 0x190a014c021104e 0xd0421a85830842 0x191c1d881ad0c2a) (w 0x7c0c4815b029a 0x3441f687388073 0x1b42f382dd0bee 0x69c0d586250682)))) (q (q (q (w 0x75c1e482cd0072 0x3fc0f9833102b6 0x84014801f0622 0x86012801d0312) (w 0x15ec31281970405 0x8bc21283870fe2 0x754116836907ea 0x1ecc09b80c70432)) (q (w 0x62413f803f0ac6 0x8541d3837f0212 0xa5c146826d062e 0x7401082130422) (w 0x1a2a014c025091a 0x8b4206814b0aee 0xdfc3d980c70432 0x84410a83a7052e))) (q (q (w 0xf201cc48d0426 0x29c09b8661031a 0xa5c142837f04fe 0x7401080290072) (w 0xf618b8189004a 0x2f400b818d0cf9 0x63414740178196 0x4dc0a386610e82)) (q (w 0xa401c8017007a 0xa5c14282130422 0x9400e802106fe 0x5e0c4831704fe) (w 0x7634781930ca1 0x86337819d0ca1 0x1b0a012c4f50e61 0xf341bd4029877e)))))) (q (q (q (q (q (w 0xf627485cc8073 0xfe2e984ed0b99 0xc2a020c0d30499 0x7441c440558776) (w 0x246252823680fb 0x14c2049c1c104bd 0x75c0aa4099895e 0x29e29181808147)) (q (w 0x176205ec3fd0e29 0x30627a84f7066e 0x17641ea84f70531 0x31418a80c0818b) (w 0x13d408485d907aa 0x13602685808183 0x1cc2060c0c10b99 0x156a060c0c1007a))) (q (q (w 0x24420d8259005a 0xb602c81dd0fe6 0x2ac30080ad0b96 0x15042c385c7065e) (w 0x15bc3bf85fd0f26 0x147c25385010c0e 0x17d401e8731007e 0xcc39340c58182)) (q (w 0x96402c82050402 0x17f42c385410f26 0x129c0ee85010c0e 0x1cc401f851f0b8e) (w 0x17d406281a9007a 0x312019c5cb0182 0x3042fa80330356 0xaec2ae85ca8067)))) (q (q (q (w 0xf4398803f0a42 0xfe21f8852807b 0x3162ea80330bee 0xf4421f8105072d) (w 0x17dc01e85d1018a 0xce06085cd0066 0xcc2ec81d10bd9 0x9601985d9004a)) (q (w 0x14b404582070745 0x17cc13b80ad0a6a 0xaec1c180490efe 0x181c2a0856f0b66) (w 0x1732019c5fd0f26 0x9a01ec025026e 0xe542fe8793079a 0x9e30287ab08de))) (q (q (w 0x199c342803b0c4d 0x1fb4026853a8077 0xf5c1aa4049894a 0x26c01a8096809b) (w 0x6e00d80608183 0x1d6a039c07308f5 0xad413b40c589e6 0x32e2db833e818f)) (q (w 0xa2a062c4bd0189 0xc04061842f0146 0x33e18082ec8147 0x1ce2068c0c50ec1) (w 0x1484075c76509da 0x1ada079c0d10e06 0x9941ab83e901da 0x3f627686fe81f3))))) (q (q (q (q (w 0x2940fc83650511 0x131415b808f0f46 0x158c288839103ce 0x6401e84ed097e) (w 0x29607e83030052 0x8ec16c840f01f1 0x29400a844710a6 0x7ec27f803d01fa)) (q (w 0x13dc12340a58052 0x111c42d80fc81f3 0xe1c130800281ff 0x640a285110f1a) (w 0x12fc21180fd0e6a 0x13fc07c80ff0016 0x294003802903f6 0x149428f855f039e))) (q (q (w 0x11d4288400381e6 0x12fc07e8019054a 0x131c225800b01f3 0x73c0fd80a50006) (w 0x149428f80290abe 0x3e4008400381e6 0x2960fd84c70896 0xe4404781e70989)) (q (w 0x158c16d8511028a 0xc0c39a836b097e 0xbdc37340198032 0x216c11d82d9081e) (w 0x7ec00c8011088e 0xc0528005001a 0x147c014855f039e 0x149407e80f30a4a)))) (q (q (q (w 0x13dc37c400381e6 0x362798776800b 0x6600687a50009 0x3cc00181fd0a3e) (w 0x132c3c884e28007 0xc34b85ba8053 0x10fc0a1400381e6 0x1d0c2af81cf0006)) (q (w 0x2962d483a4811f 0x1bfa047c4ed011d 0x3ce04787470a42 0x1c1a07cc08f0019) (w 0x1d1a07cc0f90a42 0x73a07ec08f0a42 0x11dc1e880ff89ea 0x15e420a8101876e))) (q (q (w 0x3e429080fd0e82 0x23c00184ff0522 0x3fc1e884e48207 0x3e407e8103020b) (w 0x10fc07f40fd8006 0x3f600180fd0207 0x1d04204810103bd 0x3e407984ff0522)) (q (w 0x41407e8003011e 0x40c07980f90006 0x201407f408f8006 0x3ce001808f0e46) (w 0xc21f83d10559 0xf207cc0fb0512 0x2e00a80110016 0x461db84c309c1)))))))))) (q (q (w 0x99c00885770015 0x1d0426387a3056e 0x3cc047800301f2 0x240078024802b) (w 0x3e422c80da81f3 0x2c1db843f07d6 0x3ec17c83010992 0xc047801509fe)) (w 0xfd81e6 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53332085735449),(1,15033442425),(2,138550679928953),(5,14631420108),(6,138553901154425),(8,8892402623948134940845),(10,12214870137),(11,100609676443681),(12,1135039610201538681),(13,83572884054150),(14,9150296712871999447073),(15,1008893188150665249),(16,9150287705672744706081),(17,66498890031614532596768916),(18,80273342496821),(19,62642465759307757702172637904922705952),(20,8892375597403239735472),(21,1477237857751449625),(22,34714098604285110641188684944827163480005403623428),(23,174245343201140143798435789138467724984345),(25,4203864715266223567651590243375401452163039257),(27,116560514449432),(28,114852675792875927084957728),(29,662084122818347024),(30,9798992004),(31,132506655138007),(32,8043753310768690602117),(33,11806492721257092988945),(34,1117015317564457080),(36,49183586029543711984514224050252431364),(37,983009018435173888415909429253),(38,9187564039927376830671),(39,309517050082244038691221921817),(40,309517050082244044188914458649),(42,8892253987565024190600),(45,7674561691126296838279),(47,548888),(52,7181353014),(57,477897147109524877472645136517),(60,105016045478050),(62,136905305604302),(65,1013427027905290373),(66,1040450275608043655),(69,1819512527936503857),(71,12885958777),(72,1333121018596024345),(73,7121271975399509958801),(76,4021840609816753848364),(78,262463237744594294381683556356),(79,96718788498638895130607647),(80,1004420926617862174),(81,1085473625686335540),(82,76473450421188899477315746),(83,58492522495126516876928229926137987103),(85,576527274904592404),(88,12101532540045589946385),(92,563003286044024861),(93,2150098845719631791801134525636612),(94,106390195055573522861785119),(95,2596448042795890359064139751694340),(96,7674638256168252833927),(97,106115288719412),(98,1085490668451602528),(99,1387177408666705940),(101,1787984032748314628),(102,14698340511),(103,1035934029785268407),(104,123158255312992),(106,14228062310),(109,1013428125940678818),(110,16711942240),(114,7047480478460130828312),(115,1477247203600285721),(116,517282369436115804091863496497535360868384),(117,15033401440),(121,16107184249),(122,9150553418602596302968),(124,10939940917),(125,15436791929),(126,1035924679976493109),(129,123710024458361),(135,119996218070688392208891922),(138,3925105400284590803144216902139943500411830303),(139,14647012049144898576388),(146,16175079631),(148,16711844022),(151,2150128559605231334346751075393563),(152,12987084341975980826656),(153,954868684588818493),(155,1744948),(156,954848891298914397),(157,14363033721),(158,113949449821378626615246873),(169,2150158270771006118226982751887364),(171,2150158270771006118239077379776518),(172,2039961),(182,576527277455081497),(183,132506655113406),(184,262474118076966323544475885574),(185,14362001472),(187,1878060425221546037),(188,12987084341975443570719),(189,552184128157874140629813043340),(190,15089999660526313381934),(194,2040022),(209,711654512695975969),(225,68010268680586249578455185),(232,2040039),(233,1004420927289032734),(236,36573843402994766131363872),(240,3726679181192323080212),(243,11074043957),(244,100615380787239),(245,14020592919508079353909),(246,2039932),(247,15436775545),(248,49183545467200384353816668648668971012),(250,66196547657539709675143308),(251,1085494518890291359),(253,16174997711),(259,113954688304893938291400757),(260,1878071421747036220),(261,105565331071040),(262,32038858770779428822024222),(267,1135012671898640437),(270,102266259734690),(272,1878058225996537901),(273,72845418376549429549342860),(274,940931148645387647818062471200),(275,15385161086951720656941),(276,1013430327111753888),(279,113260906135695),(285,122058744103074),(289,515045321926098099812703469702),(295,16711352344),(298,1783483730447704081),(300,1387177408666705956),(302,316932297389292586809755353108),(304,1085473625552068770),(305,1085469776657268881),(306,126458535805143),(312,14020390257524848025653),(313,8782600302465699976346645444075528),(314,983009018435173888415909462037),(316,869298643609600052),(317,11363757328497979400217),(320,9150670558927454314672),(321,18740379517029239962648584),(324,14228570233),(331,101717107744820),(334,3726512548007251181576),(335,1116994424628510773),(336,136354877866039),(337,1116998273120534581),(338,1085494516742758562),(339,8302007728900203356305),(345,1085491219952541841),(350,11806492703663564521501),(351,524924359500010822247037444121),(355,106115557187636),(357,131951059804241),(358,851275997957562420),(359,9335137972723360481437),(360,126458938458327),(361,927837191354343567),(362,5111763974927156791759565879345288),(367,1603340847884836900),(368,1135023664799686749),(369,1135012671898484789),(370,1085498367650930864),(378,16711680064),(380,123709756547255),(381,106115691282594),(382,139103321989303),(383,563003284097843229),(385,16174817455),(386,940907276419166379295527403645),(387,549700692145365843257385468049),(390,169333179719725),(397,968374536943902772),(401,122609976639518),(404,8892199942722308776081),(409,8590925891),(412,9150598491986426708088),(414,11400231966485950660616),(416,7637807818416556523665),(417,118209849516191),(423,3726481014562448678934),(424,8117540287063730528404),(425,139103322218702),(427,126457663250566),(430,96718677692073663508422681),(432,1878069767647240212),(433,2040048),(435,15053020595190753755202),(438,9297717512285737893918),(439,136904298946775),(441,132506990543023),(442,104465954168995),(444,36573843402994766265679903),(445,38690238350587407987343392),(446,69521204589642911155667092),(447,100615985504308),(448,316941969976531196553111699464),(454,1080985420899664029),(457,66498484090639526938181777),(459,1013431976379195590),(460,869298643609600157),(461,4722803382615397597201),(464,118761685901462),(466,122058073014434),(470,12987084357369814687776),(474,999917329072046233),(483,828762948294197410),(485,544759509646406076895413239941),(489,977398225181523992),(492,123709487784083),(493,16711843942),(495,9150292209824074612856),(498,105015642783906),(501,8486502191234995904659),(504,123709555400839),(507,1004404982089474194),(508,1261024939771871249),(513,12987084341976450146321),(515,8302007728900068868255),(517,8080529675635695755414),(523,8302021240249243664543),(525,1333121018596032520),(527,14698397855),(529,9335137981519453503645),(531,37783396411923843879534621),(533,5111711971772292256281481385705525),(539,2072631),(541,38689205319407377899003924),(542,8892344075503711543453),(544,12987084341976450474001),(548,986407080079646870),(549,15973703895),(553,1085491220020060320),(555,72845455256526777952116878),(557,1035951623850614990),(558,106390194929467234999345183),(559,1085498367919128657),(562,106390194929469983778529311),(569,14228570215),(572,71946574895017068677294364555969871876),(577,132506050871471),(578,1491011),(579,940944446829403427981243097132),(581,8892344075504718160017),(583,118211795476633),(584,309516445471616158100183261192),(585,2039860),(586,127558852731087),(587,120410818732189),(593,968378385771577497),(596,7932924204995788873780),(600,38690090808144070837764128),(601,72846082535909921343643801),(603,954848893110493205),(604,1117012019029155960),(605,596759037991773182212183531668),(612,132506252337342),(623,130854166036642),(626,127008090284239),(629,11806492703664705363985),(641,25233981561),(644,122060287959175),(660,3481897),(662,1787965337157812228),(663,9335137999114860945570),(665,123709488275606),(666,1823994134176776196),(667,3514653),(670,229252201357332),(671,16980574328),(672,3547445),(673,14352044320389790793794),(674,28412966809682178847457288),(675,1013430876934693072),(677,2695489),(678,2072696),(679,3481873),(680,3514641),(681,3547409),(684,72845344589573134576918664),(687,2072663),(689,2072628),(692,3449113),(694,3514649),(695,3547417),(696,262470492037476332793191841836),(698,86321931657350),(707,3547433),(708,14942340130748496445506),(709,1783483730447679532),(713,12987084341976450195473),(714,118210453495961),(715,1000352270531000332620770263072),(716,96718788228421267818274845),(717,31435023104301719850500104),(723,136353804632184),(729,3547457),(730,8892344075504449691793),(735,8892344075503711551645),(736,3481929),(737,3514697),(738,1261055728781877273),(740,14610298737421724516418),(743,3383639),(747,32038895664264827462058000),(756,959367336615452819),(759,1693419987324903489),(765,38689205319400780829237270),(767,954848886466486293),(768,153933775577110),(773,169331569164341),(775,229254952878133),(777,1117012568181407864),(782,999917329071923353),(788,17614096554156082120668585983056642079),(821,9150598490336890331256),(829,8892344074404938064017),(841,1117016417612955768),(846,8191196629828961018006),(847,8892344072205713907872),(850,136347495342117),(852,18135842811238431282331656),(854,1333157308117327925),(856,74959046177398833338679416),(869,8892344075504718643407),(882,1085491220020134095),(893,66498779238544706290983045),(894,38688024574642833754193952),(907,15975119076206586167301),(909,968361341596369043),(913,16107618425),(914,1116971880478351369),(917,3726535066004113006600),(918,14899749023),(921,8744747601617900642452),(922,14429986975),(928,132506655138011),(934,11806492721257092972561),(935,11806492703664571146257),(943,262470492037476332793661702193),(947,1040455223477985487),(953,7121298996998213673105),(959,1261037034869563397),(965,96718788228420168440864797),(968,118761685917903),(969,3416445),(970,38690238350587408054452256),(971,544759509646406076895413289100),(972,38689352762737987605102624),(977,16175128766),(978,132506654875831),(981,3514721),(982,2892097),(984,11806776465076047446048),(985,86321931657268),(986,3416373),(989,703187724824897537175839735820),(990,14429905055),(991,116557896753201),(993,316944085707459063382506995720),(995,1261090910939324424),(996,14899667103),(998,67402337373001732044849184),(999,66497856833787026402869393),(1007,2924873),(1009,316941969902744220258273493000),(1014,1333121018595950600),(1016,62870636653085369849487502),(1017,1333121018595950617),(1020,235299515310100),(1025,15101255870),(1035,8892344072205848141984),(1044,1117016417209884792),(1065,16175128798),(1067,1135029716073283614),(1069,14899749047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732010,get4 s2732010 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732010 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x10fc06d83eb01f1 0x132407e826701f6 0x3cc04780150602 0x133414040db8006) (w 0xdd4163827904c2 0x36c18080c30146 0xc04264800b09fe 0xc047801505f2)) (q (w 0x40c0b740a381e6 0xc00a83010146 0x2a001c0f3011e 0x205c00540158d3e) (w 0xf440dc8407082e 0x205c1148014811f 0x9c43c0401587a2 0x4cc01384688147))) (q (q (w 0x18143d587130272 0x30e1d58464804f 0x36e264841f0015 0x2c22384130149) (w 0x2960fd8423059e 0x6d420583410015 0x19840d2802681e7 0x9e00187470dfe)) (q (w 0x3e627984f70ddd 0x2a07dc3b70015 0x3f6263844b092a 0xa3207fc1bb0725) (w 0xa5c00b80f70f62 0x74c0ca863c8203 0x41603082428207 0x1dca083c3ad0229)))) (q (q (q (w 0x6940ec411f8602 0x1cb2075c2b901d6 0x48e37086770142 0x1f3a093c2b50a19) (w 0x12a43d981bb059a 0x8e408341398636 0xde417581d9044a 0x27c08341438336)) (q (w 0x26c02e8024828b 0xeec131807f026a 0x61c183818300ea 0x6c407780f30d3a) (w 0x3ce07780f280eb 0x188c22e826308bd 0xc4402184c10cfe 0xb9c184851307ca))) (q (q (w 0x29433040438d46 0x10c33f87370b32 0x1e8c28a82e70622 0x10e26386a30ac6) (w 0xa8a09ac2eb0229 0x4d433f834300ea 0xb9c129850d0802 0x13fc11284b103b2)) (q (w 0x1e4c389873f0d46 0x188c18b80270bfa 0x10c3a382bb0e9a 0x1d0c0f786050f56) (w 0x140430385b30e72 0xc4403a41478006 0x66c0d5867f0c86 0xaec3a68623028e))))) (q (q (q (q (w 0x10c01387470d46 0x181c2d986050f56 0xc280874303de 0x51203ac3170e72) (w 0x40410f867f04a6 0x5c32184a906fe 0x1a8c39b80750002 0x10c3a387130e7e)) (q (w 0x181c2d986050f56 0x1d0c39c81ef0a02 0xc8a03ac4f50006 0x1e4c389873f0286) (w 0xaec30287ab0bfa 0x140430385b30e72 0xaec05341438006 0x2a40bd815e828b))) (q (q (w 0x83407980c700de 0x190c0dd81450cfe 0xb9c12882530066 0x12c40ec83fb0752) (w 0x1cfc112846908da 0x1e4c2a086e70e26 0x10a430287ab0bfa 0x16cc15d874d0c46)) (q (w 0xce00185010c0e 0x48439d80470835 0x183c01d404787c6 0x9442ac805d004a) (w 0x1bc02d8575008e 0xc4407780f30776 0x66c0d5867f0c86 0x50c39b80330312)))) (q (q (q (w 0x13fc15d874d0c46 0x5343a385870bfa 0x18143d58043004e 0x1d0c0f786070b66) (w 0xc5c39c80030a02 0x1efa019c6e700ea 0x432181010272 0x13d435180030e6e)) (q (w 0xcc00b846907f6 0x10c01380750852 0x181c30285b30f56 0x1ce418b80030a02) (w 0x13dc373874303de 0x4403c8510804f 0x14bc26f83530016 0x1d0426381250f46))) (q (q (w 0x9a40f584e08023 0x4ea019c4c7074a 0xef4019803b887e 0x16cc15d874f0c46) (w 0x14042fe87930c0e 0x1d1c0fb867f0006 0x9c37381ef0022 0x122a019c6a30e86)) (q (w 0x4cc12883bd060a 0x13ac258831f0c46 0x16cc18b851b05ce 0x14042fe87930c0e) (w 0x7dc33f84c70006 0x9c0f780110e8e 0xcc00b86a30e86 0x13dc013803b0dce)))))) (q (q (q (q (q (w 0xeb40a94011894e 0x181c2b7860102f2 0x18143d58195017a 0x181c02c8717002f) (w 0x1e941444027832a 0x1d0c0f780110dfe 0xd6c3e383ce8023 0x3c01e4033868a)) (q (w 0x41a004c0130012 0x16cc3c987ab044a 0x17f430282eb05e2 0x66c2f783790c0e) (w 0x1a437086770576 0x3e27b84850006 0x4e00884ed0f0d 0x16400182730155))) (q (q (w 0x9c3de868c8077 0x129c28083330c9e 0x1a4008861d0006 0x4c1e1872304fe) (w 0x13b400240438ec2 0xf0c00740058022 0x4424784a7000a 0xd5c2558028801f)) (q (w 0x3c11d826710a6 0x13fc1ea83b50a12 0x3e00480430022 0x3e00784f70c75) (w 0x5b42e4802d0195 0xeb401c80ad0756 0x2ac3bf813d0066 0x129c15d81ab0c02)))) (q (q (q (w 0x181c2a085870ade 0x18143d585fd0f26 0x82c014c0030a06 0x140c2fe879304e2) (w 0x48a019c4850006 0x140c242802709ee 0x13dc03440398006 0xcc18b83c30072)) (q (w 0x162a002c005001e 0xc05f81170562 0x3c3e48690801f 0x1dfc01d825304ae) (w 0x1a438881ab0c02 0x194c19983c304fe 0x140c303856f094e 0x64008861d0006))) (q (q (w 0x44002804309da 0x9c1a18678801f 0x1d7c0ec40298052 0x5e405e809f075a) (w 0xd0c15d8633003e 0xf0c13f80690c7a 0x13fc151800f0666 0x1eac30385b3094e)) (q (w 0x187400185030c0a 0x140c0148011000a 0xccc1e1827f00d2 0x1874151800f0006) (w 0x216c27f8011000a 0x1dfc05f4005800a 0x1c643ae8683003e 0xc28186070ade))))) (q (q (q (q (w 0x187415183430c8e 0x1c0c15d84f70dd6 0x143b284ff018a 0x16008804309da) (w 0x1600281370021 0x76418f82f102f9 0x5e41b385890116 0x16cc25380bd013e)) (q (w 0x18143d583ad0c0e 0x1bd2007c0030a06 0x3e43b3800b0e82 0x18ec1ec80250106) (w 0x4400283d107e2 0xea423f402589ee 0x170c08880e70312 0x140c30386050ade))) (q (q (w 0xc012802980b2 0xd1429980d707a2 0x4dc0088005072e 0x70c33840258022) (w 0x39c317818b0752 0x15bc2e183f90222 0x16428186070c0a 0x1154001865306da)) (q (w 0x39440180048067 0xa400880250c3a 0xf441e180030066 0xe5c1a2853301ae) (w 0x9430e827f09da 0x3fa002c0050022 0x89408a40258192 0xbac2d987930f56)))) (q (q (q (w 0x181c2fe860505e2 0xaec00185ef06f2 0xa4213865c8053 0xce0d581028053) (w 0x94157860f0edd 0xabc307876a8073 0xfec33680250077 0x11a4213864f0596)) (q (w 0x2c214801108da 0x17f4002844d088e 0x129c28086050f56 0x8a021c0130006) (w 0x11341c680c90076 0x129c28085fd000a 0xf5402181890006 0x63c346403b8022))) (q (q (w 0x11c01d866c808f 0x193c002844f0086 0x4c013868c8077 0x140419987790076) (w 0x129c002844f0006 0x2a009c011026e 0x94c31440398072 0x16cc0758599057a)) (q (w 0xee00185010c0e 0x4427680190e21 0x19c41ff803a8033 0x11a40bc83fb0072) (w 0x164c31780190336 0x10a432988570f02 0x4c2768377087e 0x1422684470016))))))) (q (q (q (q (q (q (w 0x1eac2fe805f0022 0xc25385010c0a 0xabc30787048073 0x3c014861f004a) (w 0xfec23683af06ee 0x10a430287ab08d2 0x14042fe87930146 0x111c00584ed094e)) (q (w 0x440018005089a 0xaec04581d8801f 0x19e4007863c804b 0x16242f58207004a) (w 0xddc22780a30a86 0x1134223800b09da 0x17f43c9805f0022 0x11a41fe846d0756))) (q (q (w 0x129c28086050f56 0xe400284290006 0xe2c1b98398801f 0x3240de83c10046) (w 0x13dc32d40258012 0x9430b826b023e 0x111c005801107aa 0xebc1d48427089a)) (q (w 0x1eac23483fb08da 0xc25385010c0a 0xa600980050852 0x25c0608303010d) (w 0x9ac0e0803b80de 0x3c01486310c2a 0x11b421383a9075e 0x111c005844f0852)))) (q (q (q (w 0x1eac0098005089a 0xc25385010c0a 0xb4c22b400f8072 0x3242158797041e) (w 0x19741dd806f0842 0x164c0c7819b0c3e 0x1a12014c1890016 0xa40e982bb0c1e)) (q (w 0x7c31e40298852 0xd44012401f8052 0x5da012c4210192 0x131c2708667096a) (w 0x63c32d84fb0cd2 0xc25385010bfa 0xa427b80a08053 0x68c1dd826b023e))) (q (q (w 0x113c00883d5004a 0x1422684470016 0x9ac01d40298026 0x63c30a86310776) (w 0x7c01486330b26 0x1eac01c800f0312 0xc28085fd0c0a 0x129c227843f0852)) (q (w 0x111c005801309da 0x4dc0088005089a 0x12340f8400f8022 0x1dbc00680df03ba) (w 0xccc02c885709ee 0x15bc3bf86010b0e 0x140405580ad0c0e 0x1427684a7001e))))) (q (q (q (q (w 0x1a12006c0030022 0x3400b801f805a 0xccc276844f0146 0x17f43c985410b0e) (w 0x181c2b7877f0c02 0x3c28080ab015a 0x440028003094e 0x9c0708068801b)) (q (w 0x5c344801e802f 0x2b400683170032 0xf0c05586010efe 0xccc0098005089e) (w 0x181c2a085870ade 0x3c28085fd0f26 0xf2a006c003094e 0x108406081050036))) (q (q (w 0xeec135805500de 0x65401986190caa 0x4240058189033e 0x5c0068000802f) (w 0x140430287ab0806 0xf0c0018013001e 0x111c22684290022 0x62538005089e)) (q (w 0x3615d84ed0ec9 0x1c0c006860f0eb1 0x4409b85010bfa 0x10fc0008003094e) (w 0x4068400d800a 0x60068005087e 0x45a002c27504b9 0x172400280d90096)))) (q (q (q (w 0x16c42b487ab02f2 0xaec291835d0b5a 0x6bc1be40058356 0x19441e980c901e2) (w 0x1c6c01e400d8786 0x2141d084490082 0x19441e980c901e2 0x1dfc05d400f8786)) (q (w 0xeac219856f0bf6 0x148c09a85710bc6 0x1417582f10356 0x95c0ed86fc8027) (w 0x1df415d85230026 0x124200bc1ab0e5e 0x1443b6401983b6 0x1a3c00dc3430dee))) (q (q (w 0xc5c08482a3002e 0x1ab409040178efa 0xbbc37b80f70946 0x148c0cd831d05ce) (w 0x3c006401f8576 0x18b40dd801f0d1e 0x183c2d5857f0e9a 0x19441e980c90eda)) (q (w 0xaec29183c3002e 0x4a006c7450cde 0x19fc24f80590032 0x13a406a873f0e26) (w 0x1f2415f86e68027 0x13a439f81650646 0x10041fe800d0026 0xdc2394013880a)))))) (q (q (q (q (q (w 0x3400984e901aa 0x36202840107fa 0x34009c4ed0f11 0x66395876c802f) (w 0x5c3a2402780b2 0x151a006c00d03da 0x1341b7800b076e 0x5e274873907ae)) (q (w 0x1f2014c36f01f5 0xb621f84770f22 0x341fd801706c5 0xb61eb802c802f) (w 0xb423b86cb0051 0x116a014c3d7087e 0x10fc3c286e510a6 0xb63a283d107f6))) (q (q (w 0x3600680170ec6 0x6cc229843d0015 0x1d140df8014802f 0x2c3a082648067) (w 0xde2a386e5076e 0xe6201cc47301a9 0xa6c067803b8606 0x4a400482e103a2)) (q (w 0xd1c1a681568083 0x13a402087428087 0x37400684e705ea 0x57a023c53f0083) (w 0x1bec03582c907ee 0x12e06980070382 0x1361c085070d51 0x1db4027885b0ded)))) (q (q (q (w 0x1cd434786510efa 0x37c021847880a3 0x11b42fd87c30bc6 0x2b405a819500b2) (w 0x10c29481f080bf 0xd3c2cd856b0062 0x2d40ee80590c02 0x183c2bf4075815a)) (q (w 0x77439781f100f3 0xb7c3ef802a80fb 0x1d406f807d0086 0x2b402f85050a0e) (w 0x774027804d016a 0x1004397877d0eda 0x1a3c0ca805907fa 0xae006870f0e6a))) (q (q (w 0x1bc04b803500c1 0x704135804b00aa 0xac1d483af0c5a 0x1cd40288429008a) (w 0x19443c2800d0e1e 0x1e243a284050cde 0x1041fd8763008e 0x3f415282e48057)) (q (w 0x126c24f8775098e 0x10438787850056 0x1bda015c009001a 0xaa01ac43705fa) (w 0x543a2402d805a 0xac014802c8083 0x15343c4402987f6 0x1e1401d80228057))))) (q (q (q (q (w 0x19bc1e980c9037a 0x1d8c01584050e8a 0xa408483fb0786 0x8e004800d0e1e) (w 0x72c3a280150f09 0x8c006870f0052 0x2a006c02902b2 0x1f8a011c4210822)) (q (w 0xa63168725075e 0xb615a82c30b15 0x4a023c2230c25 0x11ba025c56706c2) (w 0x16c42f1846901d2 0x159c2b6856f0f26 0x17240b5810e809b 0xeb406180bd000a))) (q (q (w 0x160d5804d08d2 0x67c02c804b0225 0x19bc32880b30ec6 0xca4180829e8097) (w 0x10a411d82d7065a 0xa421d826b0382 0x3439a868f032a 0x12c3c287630ca2)) (q (w 0x4a014c70f0012 0x3402c8113009a 0x194401481ab0e5e 0x1cd438740138ec6) (w 0x27417982828053 0x89c2f18127020e 0x18042b3856f0f26 0x16405680b501c2)))) (q (q (q (w 0xb41044051832a 0x45c12a808d00f6 0x154c3c98601024e 0x11bc2f185db0ade) (w 0x65402c80b5075e 0xe643e68482805b 0xb43168329055e 0x1e2402886f70602)) (q (w 0xa4347819509da 0x1c3c397877d001a 0x1e22014c7630012 0x6e3be84ed0036) (w 0x16cc29a809f0b2d 0x1430085e301be 0x13b43c4804d0576 0x1df4006801b0d1e))) (q (q (w 0xc5c15181ab0e5e 0x4c05a80ad0052 0x1e143b186510096 0x1a9413d40138e8a) (w 0x159c3da853f0f12 0x2cc0cf80590226 0x6e328866f0ec6 0x232014c5230055)) (q (w 0x42c08b816704aa 0xb6096805300ca 0x1cd434781e10ed9 0xd7a025c7630ca2) (w 0x162c1d7852d0062 0x106c3f982210bae 0x14a42e082590122 0x1642b3856b0f6a)))))))) (q (q (q (q (q (q (q (w 0x119a018c4a503ba 0x15443d5808d02d2 0x1461d7841b0b0a 0x119c19d842d0085) (w 0x1eac0f880b106be 0x16742cf85290b82 0xebc028825504b2 0x774056819500b2)) (q (w 0x45c06f804f094a 0xec1944043816a 0xc430080430c5a 0x1db402786f70602) (w 0x65402580b5015a 0x13b43c487350d1e 0x1e14397877d001a 0x1c3c32887630036))) (q (q (w 0x1d8c01487450012 0x19ac24040138026 0xf4415382290672 0xcf413b401b839a) (w 0xbea014c2c50166 0x2410e403b8012 0x13e004823a8097 0x12ca028c0090549)) (q (w 0x2404940538012 0x17e00483a480ab 0x292030c00904c5 0x241e340758012) (w 0x544044802c8013 0x153c2b68537029e 0xa7413d859d0b3e 0xb14059805903ba)))) (q (q (q (w 0x714316866f0eda 0x5400d868f0312 0x1cbc3be800d011e 0x1e1401a87890ca2) (w 0x563a280130e1e 0x4c1e88419006d 0x14cc06b80288037 0x843a284ed0f12)) (q (w 0x16400a80130cde 0x6c3a240138ca2 0x1bda009c0130f0a 0x19404e40158542) (w 0xe3c399401b80ce 0xeec04d84e10232 0x6c3f64021838e 0x8c401d401b80ae))) (q (q (w 0x84195832d09c2 0x6c31681c70776 0x53c031812b025a 0x14a4397877d0f76) (w 0x182c2cf85370b3a 0xea00dc18f058a 0x6c05487a30976 0x1394225868f0016)) (q (w 0x1db42638051091e 0x42400683c307a6 0x1d8c3c2866f0026 0x5429f87450f12) (w 0x4a005c70f0dee 0x2e387800b0b2a 0x1c3c00581cb0081 0x4ba005c7850026))))) (q (q (q (q (w 0x53c23582bd0756 0x14dc3d585ab05e2 0xae43fc836105fe 0x1e2a00ac523034a) (w 0x13b434787890a46 0x1ed42d58745091e 0xae4009876d0c16 0x6e00587630cde)) (q (w 0xc7404f81e90091 0x16ac2bf80af016e 0x1db41bb860f002a 0x18743478429008a) (w 0x1df4397800d091e 0x3dc33781a50572 0x148c009801b0dee 0x1d8c005853f0f12))) (q (q (w 0x3dc299800b8e8a 0xa8437b87450026 0x2e3c2800b007e 0x13a00ac4b90025) (w 0x11407680f500e6 0x6f4064802506fa 0x1c3c00a87450e6a 0x1e2200dc00b0026)) (q (w 0x96c3cc40218a46 0xdf40dd862d0eda 0x13ec0cd86f701ee 0x1e2434785230576) (w 0x1d1427680c9091e 0x5400d800b0026 0x563b187850eea 0x5400dc0330f09)))) (q (q (q (w 0x3a00ac0130016 0x2c00987450212 0x112c309400f802a 0xf5426384e5004a) (w 0x1c3c009800b002a 0x7a00ac7450f0a 0x18b42d5857f0376 0x148c15d839b0c1e)) (q (w 0x3241ea87890eda 0x2c009800d09da 0x54007868f0ec6 0x2c009801b0e8a) (w 0x2a007c3630017 0x1ef4373401389d2 0x1cec0f0867e802b 0x188c02186008037))) (q (q (w 0x19fc0188055032a 0x17fc05687130e76 0x1b9c14d801b016a 0x1d1c27d8069002a) (w 0x190c27383c307b6 0x4e005800d0026 0x560e883d705a1 0xbd4005801301ba)) (q (w 0x36400240138016 0xaec29e810d0bb6 0x7e0d58523009a 0x16cc139809f0115) (w 0x1406f85e30a6a 0x13405a80ad0c02 0x1d1c33f8523003e 0x1602c81ab0e26)))))) (q (q (q (q (q (w 0x7e00584e90071 0x1ef403a84b70035 0x2c00784e9003e 0x1ef439f8004801f) (w 0x3c39e849f08e6 0x2c00984e903a2 0x5439c4005801a 0x93c00584e9000a)) (q (w 0x1600581590016 0x1dd400284f90ea9 0x3600285a68017 0x2441a5830d02e1) (w 0x14a412c83c50fda 0x15942b587b50b9e 0x3e0ee80590ace 0x3400587a50f09))) (q (q (w 0x1e22009c70f0017 0x5600287550abe 0x1df40d5802f0ed9 0x543aa82bb0a46) (w 0x194400980050ec6 0x125c00b401b8e5e 0x6c3c287450832 0xc4421e80da802f)) (q (w 0x4c00c866e803f 0x5c00cc65100b2 0x9c32840258852 0x106c3b640278026) (w 0x1064245862d04b6 0x14a4013866f0e8a 0x9434785c50ad6 0x1e143aa842900b2)))) (q (q (q (w 0x4c00d8651000a 0x6c2228016804b 0x3c3b640178032 0x171427e85450692) (w 0x5c347801d01c6 0x1400987550efa 0x16401280150ca2 0x17a401e400f8ca2)) (q (w 0x11043d6874c802b 0x6602e86b0802f 0x11a00dc2d50045 0x7d421582690ab2) (w 0x115400d800f0192 0x8200dc013062e 0x2e43c4401d8abe 0x3340a4402189da))) (q (q (w 0x60c003805f0422 0x1e18880ef036a 0x1c426181e70465 0x50402580610c26) (w 0x1fc003803d027e 0xd040c381830102 0x10141cd862d036a 0x1e142a6878905c6)) (q (w 0x3bc188814d062e 0x7400782b9001a 0x1e00287550026 0x1d1400384290041) (w 0x10c405c40078026 0x4c003868f0056 0x6a003c0050eaa 0x624007805d00d6))))) (q (q (q (q (w 0x1a3c2a681ad0c5a 0x19bc3c280130336 0x1dc0464021800e 0x10a42d781870a9e) (w 0xebc12d80170e9a 0x1bc00d401780ae 0x5c31680f30032 0x6bc18880ef0bd2)) (q (w 0x143aa801d001e 0x342a687890576 0x4c003866f0f0a 0x142c1298098802f) (w 0x27c190860b061a 0x176c2d985410f26 0x121a00cc2bb0bc6 0x1e4c2f8860b061a))) (q (q (w 0x4c42d585890f6a 0x1e542008019014e 0x1a3c15d843106f6 0x1cbc2a68789002e) (w 0x1d54009801d0efa 0x5200bc745000a 0xeec037805b0042 0x66c347831101e6)) (q (w 0x1e14003866f001a 0x4c00b81ad0c5a 0x21a003c745001e 0x8ac03687f10182) (w 0x4e0b1842b042e 0xae43b680790835 0x1c3c12d80570cde 0x1a4c2da400b8016)))) (q (q (q (w 0x1d140e483dd0d3e 0x1d8c007800b0c5a 0x7a005c785000e 0x152c18c4015888a) (w 0xd2424f82e706be 0x184c3a087750a32 0x114c23e85bf0752 0xedc4148480802f)) (q (w 0x96c0cb80170d26 0x1e2415d875500ae 0x14c38780050a7e 0x1e1400680150d1e) (w 0x1c3b1800b037e 0x8bc0044017801e 0x46c060809504d2 0x1bc00983df023a))) (q (q (w 0xef4159867b0c26 0x14c22980170c5a 0x5400781bf0a7e 0x1d8c00687850016) (w 0x10643a24009800e 0x1c3b1800b0012 0x1c0028184800f 0x12003c4f5000b)) (q (w 0x4400240098002 0x3600087568017 0x1400684ed0015 0x40b94007800e) (w 0x183c3a54001800a 0x140c2fe82bb0012 0x1400380010006 0x4dc000c00509ea))))))) (w 0x600084928007 0xc00080110e89 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h36 h42 h44 h56 h59 h63 h114 h122 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732010 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u20 Z1013 20) u28 28),Z2343,Z3861⟩,⟨Z334,Z1358,(R Z2487 u128 128),Z3971⟩,⟨Z557,(R u127 Z1586 127),(R (R (R Z3078 u28 28) u44 44) u58 58),Z4069⟩,⟨Z772,(R u37 Z1911 37),Z3510,Z4158⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1077 21),Z2373,Z3904⟩,⟨(R (R Z429 u25 25) u41 41),(R Z1445 u84 84),(R u36 Z2661 36),(R Z3995 u42 42)⟩,⟨Z613,(R Z1632 u28 28),Z3277,Z4089⟩,⟨Z791,(R u101 Z1995 101),Z3570,Z791⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1157 85),Z2415,Z3927⟩,⟨Z491,Z1516,Z2794,Z4013⟩,⟨Z657,Z1756,Z3339,(R Z4119 u42 42)⟩,⟨Z817,(R Z2165 u105 105),Z3656,Z817⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1217,Z2450,(R Z3950 u42 42)⟩,⟨Z518,Z1548,(R Z2909 u128 128),Z4050⟩,⟨Z720,(R (R u36 Z1844 36) u44 44),Z3427,(R Z4137 u56 56)⟩,⟨Z903,Z2268,Z3763,Z903⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1048 21),Z2356,Z3866⟩,⟨Z369,Z1375,(R (R Z2565 u49 49) u58 58),Z3975⟩,⟨Z565,(R u127 Z1592 127),(R (R Z3179 u58 58) u61 61),Z4073⟩,⟨Z777,(R u101 Z1934 101),Z3517,Z4165⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1103 85),Z2382,Z3913⟩,⟨Z459,(R u85 Z1481 85),Z2678,Z3999⟩,⟨Z617,(R Z1656 u128 128),Z3318,Z4094⟩,⟨Z795,Z2011,Z3610,Z795⟩⟩,⟨⟨(R u20 Z149 20),(R u85 Z1167 85),Z2421,(R Z3932 u114 114)⟩,⟨Z498,Z1529,Z2839,Z4036⟩,⟨(R Z669 u69 69),(R u36 Z1773 36),Z3382,Z4124⟩,⟨Z821,(R (R Z2217 u105 105) u123 123),Z3665,Z821⟩⟩,⟨⟨(R Z272 u5 5),Z1224,(R Z2458 u44 44),Z3954⟩,⟨Z538,Z1554,(R u122 (R u121 Z2975 121) 122),Z4055⟩,⟨Z742,(R u101 Z1889 101),Z3434,(R Z4143 u114 114)⟩,⟨Z936,(R Z2275 u100 100),Z3784,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1062 85),Z2362,Z3879⟩,⟨Z395,(R Z1392 u123 123),Z2630,Z3979⟩,⟨(R (R Z590 u28 28) u44 44),(R u127 Z1598 127),(R (R Z3208 u125 125) u128 128),Z4077⟩,⟨Z782,(R u101 Z1940 101),Z3525,Z782⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1111 85),Z2389,Z3918⟩,⟨Z470,Z1501,(R u101 (R u85 Z2736 85) 101),Z4003⟩,⟨Z630,(R u37 (R u1 Z1666 1) 37),Z3323,Z4098⟩,⟨Z805,Z2045,Z3618,Z805⟩⟩,⟨⟨(R u36 Z156 36),Z1182,(R u127 Z2428 127),Z3937⟩,⟨Z502,Z1537,(R u127 Z2850 127),Z4041⟩,⟨Z697,Z1808,Z3397,Z4128⟩,⟨(R u21 (R u1 Z836 1) 21),Z2250,Z3741,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z289,Z1288,Z2462,Z3959⟩,⟨Z545,Z1561,(R u122 (R u121 Z2982 121) 122),Z4059⟩,⟨Z749,(R u101 Z1896 101),Z3456,Z4148⟩,⟨Z962,(R (R Z2299 u41 41) u61 61),Z3816,Z962⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1068 85),Z2368,Z3897⟩,⟨Z404,Z1426,(R (R Z2646 u113 113) u123 123),Z3986⟩,⟨Z605,(R Z1627 u28 28),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z4085⟩,⟨Z786,(R u37 Z1969 37),Z3548,Z786⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1131 21),(R u127 Z2411 127),Z3923⟩,⟨(R Z484 u42 42),Z1512,Z2771,(R Z4009 u56 56)⟩,⟨Z648,Z1712,Z3327,(R Z4115 u42 42)⟩,⟨Z813,Z2052,Z3642,Z813⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u20 Z1194 20),Z2438,Z3944⟩,⟨Z513,Z1541,Z2897,Z4045⟩,⟨Z706,(R Z1815 u100 100),Z3413,(R Z4133 u114 114)⟩,⟨Z883,Z2256,Z3756,Z883⟩⟩,⟨⟨Z305,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2483,Z3966⟩,⟨Z550,Z1580,(R u59 (R u57 Z3013 57) 59),Z4063⟩,⟨Z763,(R u37 Z1906 37),Z3500,(R Z4154 u56 56)⟩,⟨(R Z985 u84 84),(R (R Z2325 u105 105) u125 125),Z3854,(R Z985 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u20 Z1014 20) u28 28),Z2344,Z3862⟩,⟨Z335,(R (R Z1362 u25 25) u28 28),Z2560,Z3972⟩,⟨Z558,(R u127 Z1588 127),(R (R Z3103 u123 123) u128 128),Z4070⟩,⟨Z773,(R u37 Z1913 37),Z3512,Z4159⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1078 21),Z2375,(R Z3907 u42 42)⟩,⟨(R u65 Z434 65),(R Z1446 u84 84),(R u20 Z2662 20),(R Z3996 u42 42)⟩,⟨Z614,Z1653,Z3280,Z4090⟩,⟨Z792,(R u101 Z1996 101),Z3572,Z792⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1158 85),(R u127 Z2416 127),(R Z3929 u42 42)⟩,⟨Z492,Z1518,Z2795,Z4014⟩,⟨(R Z665 u69 69),(R (R Z1761 u100 100) u114 114),Z3340,(R (R Z4120 u42 42) u56 56)⟩,⟨Z818,Z2170,Z3658,Z818⟩⟩,⟨⟨Z247,Z1218,Z2451,Z3951⟩,⟨Z519,Z1549,(R Z2910 u128 128),Z4051⟩,⟨Z723,(R u37 Z1873 37),Z3428,Z4138⟩,⟨Z926,(R Z2270 u100 100),Z3764,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1052 21),Z2358,Z3868⟩,⟨Z375,(R (R Z1389 u89 89) u123 123),(R Z2567 u58 58),Z3976⟩,⟨(R Z586 u28 28),(R u127 Z1595 127),(R (R Z3180 u58 58) u61 61),Z4074⟩,⟨Z778,(R u101 Z1937 101),Z3521,Z778⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1104 85),Z2383,(R Z3914 u56 56)⟩,⟨Z460,(R u85 Z1487 85),(R (R (R Z2697 u84 84) u100 100) u114 114),Z4000⟩,⟨Z619,(R Z1657 u128 128),Z3319,(R Z4095 u56 56)⟩,⟨Z796,(R u36 Z2016 36),Z3615,Z796⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1168 85),(R u127 Z2424 127),Z3933⟩,⟨Z499,Z1530,(R u127 Z2840 127),Z4037⟩,⟨(R Z670 u69 69),(R u36 Z1774 36),Z3385,(R Z4125 u114 114)⟩,⟨Z822,(R (R Z2219 u105 105) u123 123),Z3668,Z822⟩⟩,⟨⟨Z284,Z1228,Z2459,Z3956⟩,⟨Z541,Z1556,(R u122 (R u121 Z2976 121) 122),Z4056⟩,⟨Z743,(R u101 Z1891 101),Z3436,(R (R Z4144 u56 56) u114 114)⟩,⟨(R u20 Z941 20),(R u37 Z2278 37),Z3810,(R u20 Z941 20)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1064 85),Z2365,Z3881⟩,⟨Z400,(R (R Z1393 u89 89) u123 123),Z2639,Z3983⟩,⟨(R (R Z591 u28 28) u44 44),(R u127 Z1599 127),(R u127 Z3257 127),(R Z4081 u42 42)⟩,⟨Z783,(R u37 Z1959 37),Z3545,Z783⟩⟩,⟨⟨Z113,Z1128,Z2391,Z3919⟩,⟨Z471,Z1504,(R u101 (R u85 Z2742 85) 101),Z4004⟩,⟨Z634,(R u37 (R u1 Z1672 1) 37),Z3324,Z4099⟩,⟨Z807,Z2046,Z3619,Z807⟩⟩,⟨⟨(R u20 Z158 20),(R u20 Z1187 20),Z2430,Z3938⟩,⟨Z503,Z1538,(R u127 Z2852 127),(R Z4042 u114 114)⟩,⟨Z700,Z1811,Z3399,(R Z4129 u56 56)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2252,Z3747,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z290,Z1305,Z2465,Z3962⟩,⟨Z546,Z1570,(R u59 (R u57 Z3001 57) 59),Z4060⟩,⟨Z751,(R u101 Z1901 101),Z3460,Z4149⟩,⟨Z980,(R u101 Z2304 101),Z3817,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1069 85),Z2369,Z3901⟩,⟨Z405,Z1427,Z2647,Z3987⟩,⟨Z606,(R Z1628 u28 28),(R (R u127 (R Z3262 u123 123) 127) u128 128),Z4086⟩,⟨Z787,(R u37 Z1971 37),Z3564,Z787⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1132 21),Z2412,Z3924⟩,⟨Z486,Z1513,(R Z2776 u56 56),(R Z4010 u56 56)⟩,⟨Z651,(R u36 Z1724 36),Z3328,(R (R Z4116 u42 42) u114 114)⟩,⟨Z814,Z2053,Z3651,Z814⟩⟩,⟨⟨Z172,(R u20 Z1199 20),Z2439,Z3945⟩,⟨Z515,Z1542,Z2901,(R Z4046 u56 56)⟩,⟨Z714,(R u36 Z1825 36),Z3417,Z4134⟩,⟨(R u20 Z894 20),Z2259,Z3759,(R u20 Z894 20)⟩⟩,⟨⟨Z308,(R (R Z1314 u28 28) u58 58),(R Z2484 u128 128),Z3967⟩,⟨Z551,(R u127 Z1583 127),(R u59 (R u57 Z3014 57) 59),Z4065⟩,⟨Z765,(R u37 Z1907 37),Z3501,(R Z4155 u56 56)⟩,⟨(R u20 Z990 20),Z2329,Z3858,(R u20 Z990 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u20 Z1015 20) u28 28),Z2345,Z3863⟩,⟨Z346,Z1372,(R (R Z2562 u49 49) u58 58),(R Z3973 u114 114)⟩,⟨Z559,(R u127 Z1589 127),Z3172,(R Z4071 u114 114)⟩,⟨Z774,(R u101 Z1932 101),Z3514,(R Z4162 u56 56)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1080 21),Z2376,Z3909⟩,⟨(R u65 Z443 65),(R u21 Z1461 21),(R u36 (R u20 Z2663 20) 36),Z3997⟩,⟨Z615,(R Z1654 u128 128),Z3283,Z4092⟩,⟨Z793,(R u101 Z2000 101),Z3606,Z793⟩⟩,⟨⟨Z139,(R u85 Z1159 85),(R u127 Z2418 127),Z3930⟩,⟨Z496,Z1519,(R Z2802 u114 114),Z4034⟩,⟨(R Z666 u69 69),Z1765,Z3341,(R Z4121 u42 42)⟩,⟨Z819,(R (R Z2192 u41 41) u44 44),Z3661,Z819⟩⟩,⟨⟨Z258,Z1222,(R Z2456 u44 44),Z3952⟩,⟨Z520,Z1552,(R Z2911 u128 128),Z4052⟩,⟨Z724,(R u37 Z1879 37),Z3432,Z4139⟩,⟨(R (R Z932 u84 84) u114 114),(R Z2271 u100 100),Z3776,(R (R Z932 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 (R Z1059 u5 5) 21),Z2359,Z3874⟩,⟨Z378,(R (R Z1390 u89 89) u123 123),Z2594,(R Z3977 u56 56)⟩,⟨(R (R Z588 u28 28) u44 44),Z1596,(R (R Z3181 u58 58) u61 61),(R Z4075 u56 56)⟩,⟨Z780,(R u101 Z1938 101),Z3522,Z780⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1107 85),Z2386,Z3915⟩,⟨Z462,(R (R Z1496 u89 89) u125 125),Z2700,(R Z4001 u114 114)⟩,⟨Z621,(R Z1658 u128 128),Z3321,(R Z4096 u56 56)⟩,⟨Z797,(R u36 Z2022 36),Z3616,Z797⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R u85 Z1170 85),(R u127 Z2425 127),Z3935⟩,⟨Z500,Z1532,(R u127 Z2841 127),(R Z4039 u42 42)⟩,⟨Z671,(R u36 Z1775 36),Z3386,Z4126⟩,⟨Z823,(R (R Z2220 u105 105) u123 123),Z3670,Z823⟩⟩,⟨⟨Z287,(R Z1229 u84 84),(R Z2460 u44 44),(R Z3957 u56 56)⟩,⟨Z542,Z1558,(R u122 (R u121 Z2978 121) 122),(R Z4057 u114 114)⟩,⟨Z746,(R u101 Z1892 101),Z3437,(R Z4145 u114 114)⟩,⟨(R u20 Z944 20),(R u37 Z2285 37),Z3811,(R u20 Z944 20)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1065 85),Z2366,Z3895⟩,⟨Z401,Z1421,(R (R Z2641 u113 113) u123 123),Z3984⟩,⟨Z593,Z1600,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z4082 u42 42)⟩,⟨Z784,(R u37 Z1960 37),Z3546,Z784⟩⟩,⟨⟨(R u65 Z115 65),Z1129,(R Z2408 u63 63),Z3920⟩,⟨Z473,Z1507,Z2753,Z4007⟩,⟨Z645,(R u101 (R u65 Z1692 65) 101),Z3325,Z4100⟩,⟨Z808,Z2047,Z3620,Z808⟩⟩,⟨⟨(R u36 Z159 36),(R u20 Z1188 20),Z2435,Z3940⟩,⟨Z504,Z1539,Z2855,Z4043⟩,⟨Z702,(R Z1813 u100 100),Z3403,Z4130⟩,⟨(R u85 (R u65 Z862 65) 85),Z2253,Z3750,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z293,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2470,Z3964⟩,⟨Z547,(R Z1575 u63 63),(R u59 (R u57 Z3002 57) 59),(R Z4061 u56 56)⟩,⟨Z757,(R u101 (R Z1904 u69 69) 101),Z3467,Z4151⟩,⟨Z982,(R u101 Z2311 101),Z3823,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 (R Z1075 u69 69) 85),Z2370,Z3902⟩,⟨(R u1 Z408 1),Z1430,(R u20 Z2651 20),Z3988⟩,⟨Z607,(R Z1629 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z4087 u114 114)⟩,⟨Z789,(R u101 Z1985 101),Z3568,Z789⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1133 21),Z2413,Z3925⟩,⟨Z488,Z1514,(R Z2777 u56 56),Z4011⟩,⟨Z654,(R u36 Z1728 36),Z3331,(R Z4117 u42 42)⟩,⟨Z815,Z2057,Z3653,Z815⟩⟩,⟨⟨Z178,(R Z1206 u56 56),Z2444,Z3946⟩,⟨Z516,Z1543,(R Z2906 u128 128),Z4047⟩,⟨Z718,(R (R u36 Z1842 36) u44 44),Z3418,Z4135⟩,⟨(R u20 Z898 20),Z2262,Z3760,(R u20 Z898 20)⟩⟩,⟨⟨(R Z323 u5 5),(R Z1335 u89 89),(R Z2485 u128 128),Z3968⟩,⟨Z554,Z1584,(R u59 (R u57 Z3015 57) 59),Z4066⟩,⟨Z768,(R u37 Z1908 37),Z3505,Z4156⟩,⟨(R u20 Z1001 20),Z2332,Z3859,(R u20 Z1001 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1046 21),(R Z2354 u42 42),Z3864⟩,⟨(R Z352 u69 69),Z1373,(R (R Z2563 u49 49) u58 58),Z3974⟩,⟨Z560,Z1591,Z3174,Z4072⟩,⟨Z775,(R u101 Z1933 101),Z3515,(R Z4163 u56 56)⟩⟩,⟨⟨Z88,(R u21 Z1083 21),Z2379,(R Z3910 u114 114)⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1475 85),(R u36 (R u20 Z2667 20) 36),Z3998⟩,⟨Z616,(R Z1655 u128 128),Z3317,Z4093⟩,⟨Z794,Z2009,Z3609,Z794⟩⟩,⟨⟨Z141,(R u85 Z1166 85),(R u127 Z2420 127),Z3931⟩,⟨Z497,Z1527,(R u127 Z2837 127),Z4035⟩,⟨(R Z668 u69 69),(R u36 Z1771 36),Z3376,(R Z4122 u42 42)⟩,⟨Z820,Z2201,Z3663,Z820⟩⟩,⟨⟨Z261,Z1223,(R Z2457 u44 44),(R Z3953 u114 114)⟩,⟨Z521,Z1553,(R u122 (R u121 Z2973 121) 122),(R Z4054 u42 42)⟩,⟨Z735,(R u37 (R Z1888 u5 5) 37),Z3433,(R Z4142 u114 114)⟩,⟨(R (R Z933 u84 84) u114 114),(R Z2274 u100 100),Z3783,(R (R Z933 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1060 85),Z2361,Z3875⟩,⟨Z392,(R (R Z1391 u89 89) u123 123),(R Z2617 u49 49),Z3978⟩,⟨(R (R Z589 u28 28) u44 44),(R u127 Z1597 127),(R Z3184 u58 58),Z4076⟩,⟨Z781,(R u101 Z1939 101),Z3524,Z781⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1108 85),Z2387,Z3916⟩,⟨Z465,Z1500,(R u37 (R u21 Z2710 21) 37),(R Z4002 u114 114)⟩,⟨Z622,Z1659,Z3322,Z4097⟩,⟨Z804,(R u36 Z2029 36),Z3617,Z804⟩⟩,⟨⟨(R u20 Z155 20),Z1180,(R u127 Z2427 127),(R Z3936 u56 56)⟩,⟨Z501,Z1536,(R u127 Z2849 127),Z4040⟩,⟨Z694,Z1791,Z3395,Z4127⟩,⟨Z824,(R (R Z2222 u105 105) u123 123),Z3716,Z824⟩⟩,⟨⟨Z288,(R Z1230 u84 84),(R Z2461 u44 44),Z3958⟩,⟨Z544,Z1559,(R u122 (R u121 Z2979 121) 122),Z4058⟩,⟨Z747,(R u101 Z1895 101),Z3439,(R Z4146 u114 114)⟩,⟨(R u20 Z945 20),(R u37 Z2291 37),Z3813,(R u20 Z945 20)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1066 85),Z2367,Z3896⟩,⟨Z403,Z1423,(R (R Z2642 u113 113) u123 123),Z3985⟩,⟨Z596,Z1606,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z4084⟩,⟨Z785,(R u37 Z1962 37),Z3547,Z785⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1130 21),Z2409,Z3921⟩,⟨Z476,Z1510,Z2770,Z4008⟩,⟨Z647,(R u101 (R u65 Z1698 65) 101),Z3326,(R Z4114 u42 42)⟩,⟨Z811,Z2051,Z3635,Z811⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u20 Z1193 20),Z2437,Z3942⟩,⟨Z512,Z1540,Z2888,Z4044⟩,⟨Z705,(R Z1814 u100 100),Z3412,Z4131⟩,⟨(R u85 (R u65 Z868 65) 85),Z2255,Z3752,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z300,(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2482 u128 128),Z3965⟩,⟨Z548,(R Z1579 u63 63),(R u59 (R u57 Z3003 57) 59),Z4062⟩,⟨Z762,Z1905,Z3498,Z4152⟩,⟨(R Z983 u84 84),(R u101 Z2317 101),Z3830,(R Z983 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1076,Z2372,Z3903⟩,⟨(R u1 Z411 1),(R Z1444 u84 84),(R u36 (R u20 Z2657 20) 36),Z3991⟩,⟨Z612,(R Z1631 u28 28),Z3276,(R Z4088 u114 114)⟩,⟨Z790,(R u101 Z1986 101),Z3569,Z790⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1156 85),(R u127 Z2414 127),Z3926⟩,⟨Z489,Z1515,Z2793,Z4012⟩,⟨Z656,(R Z1737 u42 42),Z3337,(R Z4118 u42 42)⟩,⟨Z816,(R Z2060 u100 100),Z3654,Z816⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1216,Z2449,Z3948⟩,⟨Z517,Z1546,(R Z2907 u128 128),Z4048⟩,⟨Z719,(R (R u36 Z1843 36) u44 44),Z3422,Z4136⟩,⟨(R u20 Z899 20),Z2265,Z3762,(R u20 Z899 20)⟩⟩,⟨⟨Z331,Z1341,(R Z2486 u128 128),(R Z3970 u42 42)⟩,⟨Z555,Z1585,Z3052,(R Z4068 u42 42)⟩,⟨Z771,(R u37 Z1910 37),Z3509,Z4157⟩,⟨(R (R u20 Z1011 20) u28 28),Z2333,Z3860,(R (R u20 Z1011 20) u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
