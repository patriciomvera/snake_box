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
private def s2733668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 87421577519247) (lf 16644923512) (lf 87421577519247) (lf 87421577519247)) (lf 139100905906333) (lf 14967070879)) (node (node (lf 24740957921293) (lf 98965710602256) (lf 24740957921293) (lf 24740957921293)) (lf 3557138469) (lf 6778560517) (lf 16644964585)) (node (node (lf 99516339658901) (lf 15771877406) (lf 99516339658901) (lf 99516339658901)) (lf 3288719399) (lf 14027448519) (lf 2072827)) (node (node (lf 119309428007061) (lf 12885721152) (lf 119309428007061) (lf 119309428007061)) (lf 105015642841255) (lf 123709622493337) (lf 3293461))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (lf 53328528793629) (lf 11732412989545260630046) (lf 12986944728738600452128)) (node (node (lf 9961593105863934074886) (lf 10200834072) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 88859811120685952352403462) (lf 963883583311200390) (lf 1135039063399416012)) (node (node (lf 17044108140551) (lf 14362632278) (lf 17044108140551) (lf 17044108140551)) (lf 8781505959783715618958) (lf 123709085573265) (lf 139105067049149)) (node (node (lf 102815008792731) (lf 15436636262) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184537) (lf 14967070875) (lf 3522847))) (node (node (node (lf 4764917767) (lf 3506533) (lf 4764917767) (lf 4764917767)) (lf 53330676293649) (lf 12819226783) (lf 1013431976446263456)) (node (node (lf 6493974569610265067656) (lf 138548666662936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 876589) (lf 1695939) (lf 132507192074449)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (lf 1080969475564880044) (lf 14698569875) (lf 70926889394241)) (node (node (lf 85837127663781805736230924) (lf 1966292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9224227824150620029082) (lf 123709890928845) (lf 3260715))) (node (node (node (lf 1677795335) (lf 3473785) (lf 1677795335) (lf 1677795335)) (lf 123708011454621) (lf 106115557105825) (lf 1071984270166999206)) (node (node (lf 1220629) (lf 16107405340) (lf 1220629) (lf 1220629)) (lf 4094042157) (lf 14832771277) (lf 1728691)) (node (node (lf 1261021641035644936) (lf 13087719478) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103915996995749) (lf 119311441649815) (lf 3358983)) (node (node (lf 8117414157133615939732) (lf 136354475212896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714816837451367415836) (lf 53332690034719) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 122606218043535) (lf 16913399932) (lf 122606218043535) (lf 122606218043535)) (lf 9298023808194401632412) (lf 14966972575)) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (lf 6778298373) (lf 116561454579844) (lf 1958123)) (node (node (lf 117110136316053) (lf 12080021539) (lf 117110136316053) (lf 117110136316053)) (lf 4228243495) (lf 16040714439) (lf 2056379)) (node (node (lf 7969822186296669536392) (lf 16107700288) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 1008925627905638552) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (lf 35736342749201) (lf 106115691372719) (lf 12987084341976316379168)) (node (node (lf 113811198713999) (lf 105563317338136) (lf 113811198713999) (lf 113811198713999)) (lf 819750800901554310) (lf 1477237857751449668) (lf 16175194343)) (node (node (lf 47830433718279) (lf 1335396) (lf 47830433718279) (lf 47830433718279)) (lf 4362477613) (lf 132505178579089) (lf 1139548160517701820)) (node (node (lf 102815008776339) (lf 1966147) (lf 102815008776339) (lf 102815008776339)) (lf 1116998273120764056) (lf 68725987057755) (lf 3211559))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (lf 123705863954589) (lf 11806208975238779502624) (lf 1603340847951945796)) (node (node (lf 7674638256168252850312) (lf 98966515908636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433773) (lf 1925339) (lf 132507057660081)) (node (node (lf 118208171532423) (lf 14228553780) (lf 118208171532423) (lf 118208171532423)) (lf 12148170899) (lf 121510599237781) (lf 3195139)) (node (node (lf 103914386186389) (lf 14362116182) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311931) (lf 123709890863261) (lf 3211569))) (node (node (node (lf 1677860873) (lf 3219847) (lf 1677860873) (lf 1677860873)) (lf 123708011454609) (lf 869299194305052832) (lf 1908841)) (node (node (lf 15944596496389) (lf 10940039198) (lf 15944596496389) (lf 15944596496389)) (lf 7315234829) (lf 15906480325) (lf 991287)) (node (node (lf 101715094462613) (lf 12214632502) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 999917878962176198) (lf 3260685)) (node (node (lf 1302559) (lf 1925220) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 12913148743045081579550) (lf 3211583)))) (node (node (node (node (lf 1597575) (lf 3490121) (lf 1597575) (lf 1597575)) (lf 8191210140627843104918) (lf 35738356244535) (lf 70925010329693)) (node (node (lf 95118293049477) (lf 9664495632) (lf 95118293049477) (lf 95118293049477)) (lf 94569074278532) (lf 6912925767) (lf 68726792429645)) (node (node (lf 117110136283269) (lf 12885426211) (lf 117110136283269) (lf 117110136283269)) (lf 11879702671) (lf 16040714383) (lf 68726792364093)) (node (node (lf 17044376608787) (lf 1736899) (lf 17044376608787) (lf 17044376608787)) (lf 101717107974297) (lf 1794139) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (lf 35736342732825) (lf 12953575599) (lf 123710025179345)) (node (node (lf 927837190414786694) (lf 117657945423896) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288637449) (lf 647245) (lf 16175194287)) (node (node (lf 100615582834835) (lf 1335403) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783057) (lf 1080978823360118928) (lf 16040845503)) (node (node (lf 981886983952629915) (lf 16912449603) (lf 981886983952629915) (lf 981886983952629915)) (lf 1414164371881811994) (lf 68725987057693) (lf 3408169))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (lf 106113677910161) (lf 11806492703664571285536) (lf 1892455)) (node (node (lf 1812111379) (lf 13087506460) (lf 1812111379) (lf 1812111379)) (lf 1433763) (lf 6241787981) (lf 1085498367919390896)) (node (node (lf 7895918115861830975622) (lf 126455917625396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 972894631594852500) (lf 3285391)) (node (node (lf 121508719730843) (lf 16107880534) (lf 121508719730843) (lf 121508719730843)) (lf 35738221977629) (lf 139103053717661) (lf 3391797))) (node (node (node (lf 84122371432583) (lf 3473789) (lf 84122371432583) (lf 84122371432583)) (lf 1335331) (lf 565315) (lf 8121032805)) (node (node (lf 10182836931262867980292) (lf 10603749406) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12684992677) (lf 15906480269) (lf 1684412238180040758)) (node (node (lf 119307817394327) (lf 16107618358) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 999917328870719638) (lf 3260687)) (node (node (lf 52231030431767) (lf 15435915366) (lf 52231030431767) (lf 52231030431767)) (lf 106115557138589) (lf 123710025162959) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (lf 1318945) (lf 35738356146207) (lf 70925010313297)) (node (node (lf 918828892453707908) (lf 136349106503696) (lf 918828892453707908) (lf 918828892453707908)) (lf 6912598055) (lf 127008023109831) (lf 139104396091597)) (node (node (lf 1237015) (lf 1597603) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 6510223437) (lf 14020102025498287898684)) (node (node (lf 50031738740763) (lf 15033983072) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297241) (lf 1558297154291458074) (lf 3391773))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (lf 53330676293661) (lf 12819325087) (lf 1013431976714764496)) (node (node (lf 82209907356971112272592904) (lf 10201423896) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1333122667527847944) (lf 1695949) (lf 8855513644349823500462)) (node (node (lf 118208171548823) (lf 16643981347) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607917) (lf 14698586323) (lf 15973728446)) (node (node (lf 51131384569883) (lf 1736804) (lf 51131384569883) (lf 51131384569883)) (lf 16845873339) (lf 123709890977949) (lf 3522857))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (lf 106113677893785) (lf 106115691389105) (lf 131407277777063)) (node (node (lf 12013707411) (lf 10469802012) (lf 12013707411) (lf 12013707411)) (lf 1925307) (lf 7315497029) (lf 2056403)) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (lf 169328347742228) (lf 1540282755446259734) (lf 3350935)) (node (node (lf 121508719763613) (lf 126458870415456) (lf 121508719763613) (lf 121508719763613)) (lf 68723839311901) (lf 9298167940976811278492) (lf 3522869))) (node (node (node (lf 83572548509830) (lf 85771570872336) (lf 83572548509830) (lf 83572548509830)) (lf 1368227) (lf 1728707) (lf 136905372803303)) (node (node (lf 99516339626131) (lf 123155906297886) (lf 99516339626131) (lf 99516339626131)) (lf 15906349229) (lf 6376005711) (lf 16712007864)) (node (node (lf 101715631349909) (lf 13087801408) (lf 101715631349909) (lf 101715631349909)) (lf 101717107957911) (lf 136904298930391) (lf 3391763)) (node (node (lf 86441664369572614550765582) (lf 138553901154406) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472861) (lf 123710025097375) (lf 3506497))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105014032031895) (lf 16912449643) (lf 105014032031895) (lf 105014032031895)) (lf 7084401006900703232156) (lf 14967038159)) (node (node (lf 9887797121270329483268) (lf 100065222246416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 6778363941) (lf 11953940561512599404548) (lf 1925227)) (node (node (lf 117108525703317) (lf 16107421726) (lf 117108525703317) (lf 117108525703317)) (lf 4228259887) (lf 14966989007) (lf 16980599003)) (node (node (lf 6789122479188201341064) (lf 126456722931776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642742935) (lf 136903762026649) (lf 3162391))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (lf 18144022437905) (lf 106115691405495) (lf 12987084341976450695200)) (node (node (lf 87420906365063) (lf 10939990040) (lf 87420906365063) (lf 87420906365063)) (lf 100617059360903) (lf 1035941177349128326) (lf 1135039063399415980)) (node (node (lf 30238650343447) (lf 15033172003) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 132505178595473) (lf 139105000063196)) (node (node (lf 120407194837147) (lf 1925187) (lf 120407194837147) (lf 120407194837147)) (lf 864792845495992472) (lf 16846119067) (lf 3178789))) (node (node (node (lf 4765048839) (lf 3539301) (lf 4765048839) (lf 4765048839)) (lf 88521357631641) (lf 7084410014100092207262) (lf 1013430876934635680)) (node (node (lf 7674566190327676371080) (lf 86871887822876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 483375) (lf 1794255) (lf 132507192074417)) (node (node (lf 118208171532435) (lf 105565196386356) (lf 118208171532435) (lf 118208171532435)) (lf 1080961229026328720) (lf 121510599237843) (lf 70926620958785)) (node (node (lf 88521223397525) (lf 16644735096) (lf 88521223397525) (lf 88521223397525)) (lf 1548349) (lf 139103322218709) (lf 3309867))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (lf 106113677861009) (lf 7121298999747529801888) (lf 1044962122311188646)) (node (node (lf 15944596496403) (lf 136349911810076) (lf 15944596496403) (lf 15944596496403)) (lf 7315267629) (lf 15906513101) (lf 137454121795762)) (node (node (lf 1261025489527685128) (lf 14228570166) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103916265447589) (lf 122609976631447) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 138553498501216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187765) (lf 53332690001999) (lf 3178813)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 122608365592727) (lf 138555109113976) (lf 122608365592727) (lf 122608365592727)) (lf 9298010295745849426076) (lf 8265145767599913156766)) (node (node (lf 95118293082253) (lf 14228258832) (lf 95118293082253) (lf 95118293082253)) (lf 55528894275589) (lf 1630279) (lf 1925347)) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (lf 3154436111) (lf 13893165199) (lf 2072701)) (node (node (lf 7969822190145161576584) (lf 136352327729216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 1117012018962530456) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (lf 53328528793617) (lf 106115691372703) (lf 123710025212121)) (node (node (lf 96217938911367) (lf 10201096216) (lf 96217938911367) (lf 96217938911367)) (lf 1035923583015338118) (lf 1477237857080344584) (lf 132507192058063)) (node (node (lf 47832447000599) (lf 15435874339) (lf 47832447000599) (lf 47832447000599)) (lf 3288702993) (lf 132506252353681) (lf 139104060407996)) (node (node (lf 120407194820755) (lf 1966275) (lf 120407194820755) (lf 120407194820755)) (lf 4228358203) (lf 53332555816989) (lf 3227943))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (lf 88521357598865) (lf 11806492703664705601584) (lf 1603340847951945764)) (node (node (lf 7674638256168252833928) (lf 100066027552796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417379) (lf 1053962173398220994) (lf 1085498367919587536)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 121510330671253) (lf 3227907)) (node (node (lf 121506572230805) (lf 126458199326806) (lf 121506572230805) (lf 121506572230805)) (lf 68723570860085) (lf 139103322218653) (lf 3244337))) (node (node (node (lf 1677860873) (lf 3391869) (lf 1677860873) (lf 1677860873)) (lf 7084274890716363292816) (lf 869299194036617376) (lf 7047274597)) (node (node (lf 29139004497941) (lf 98966650126366) (lf 29139004497941) (lf 29139004497941)) (lf 11879686309) (lf 13758931085) (lf 843863)) (node (node (lf 119307280507029) (lf 126456051843126) (lf 119307280507029) (lf 119307280507029)) (lf 828761849185206420) (lf 999917878962176150) (lf 3162383)) (node (node (lf 17044242358287) (lf 1966180) (lf 17044242358287) (lf 17044242358287)) (lf 139100906021045) (lf 123710025195735) (lf 3244351)))) (node (node (node (node (lf 1335443) (lf 3539273) (lf 1335443) (lf 1335443)) (lf 8191210140627843104910) (lf 35738356244511) (lf 53332690051105)) (node (node (lf 112710479093893) (lf 126453501706256) (lf 112710479093893) (lf 112710479093893)) (lf 98967120789636) (lf 5839052807) (lf 68726792429613)) (node (node (lf 6641530511650192507012) (lf 12886237248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040468655) (lf 8781650092566125265038) (lf 1711438235534458972)) (node (node (lf 32437673631771) (lf 14362001475) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297269) (lf 6376104027) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (lf 53328528777241) (lf 12953575583) (lf 123710025179297)) (node (node (lf 927837191354310790) (lf 123155503644696) (lf 927837191354310790) (lf 927837191354310790)) (lf 7046832137) (lf 745549) (lf 16040911055)) (node (node (lf 118207768879251) (lf 1925283) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607919) (lf 1080987069898670224) (lf 16779165918)) (node (node (lf 981886983818403986) (lf 16913031292) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819341499) (lf 12839492372788972978204) (lf 3424553))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (lf 123705863954577) (lf 106115691421881) (lf 13208364209916567142438)) (node (node (lf 1234000593027235859) (lf 14228357148) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1532079) (lf 7315529805) (lf 1085498367650955440)) (node (node (lf 7896026205551489900690) (lf 12080472116) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 33538661720085) (lf 990909030104334484) (lf 3293443)) (node (node (lf 88521223348365) (lf 136353804124246) (lf 88521223348365) (lf 88521223348365)) (lf 68723839311925) (lf 139103053652125) (lf 3424565))) (node (node (node (lf 84122371432581) (lf 3539325) (lf 84122371432581) (lf 84122371432581)) (lf 303139) (lf 581699) (lf 8121032805)) (node (node (lf 86321931657363) (lf 13087522846) (lf 86321931657363) (lf 86321931657363)) (lf 11611185293) (lf 8707854109071898083468) (lf 2039929)) (node (node (lf 101715094462601) (lf 136351656640566) (lf 101715094462601) (lf 101715094462601)) (lf 34638307581975) (lf 123709622509781) (lf 3457297)) (node (node (lf 86441664234464075638292494) (lf 15772467302) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 139101174472885) (lf 15101321431) (lf 3408193)))) (node (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (lf 18144022470681) (lf 34638576148511) (lf 53332555735073)) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (lf 3691307015) (lf 118211393151111) (lf 139104396091565)) (node (node (lf 17044108140563) (lf 1736739) (lf 17044108140563) (lf 17044108140563)) (lf 12819226767) (lf 6510223377) (lf 1711436585126035516)) (node (node (lf 10404224882845128286226) (lf 819267) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703129) (lf 14967087323) (lf 3490077))) (node (node (node (lf 1543626759) (lf 3375461) (lf 1543626759) (lf 1543626759)) (lf 35736342700049) (lf 105015642808479) (lf 8302034753247350751392)) (node (node (lf 82209907429036952849072136) (lf 15771828248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1333122667527831560) (lf 1679555) (lf 132507192107241)) (node (node (lf 100615582834823) (lf 16644333688) (lf 100615582834823) (lf 100615582834823)) (lf 132503030833297) (lf 14295916691) (lf 137454927200446)) (node (node (lf 51131384569877) (lf 15436775526) (lf 51131384569877) (lf 51131384569877)) (lf 12819325107) (lf 139103053766869) (lf 3162411))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863938201) (lf 106115691389089) (lf 128108608413863)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (lf 1053944579064430754) (lf 7315628109) (lf 2056371)) (node (node (lf 10330320810210796666888) (lf 138550545711156) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674136010772) (lf 122610110882003) (lf 3416479)) (node (node (lf 103914386137229) (lf 15033262176) (lf 103914386137229) (lf 103914386137229)) (lf 68723570810925) (lf 9298154428528259072156) (lf 3359031))) (node (node (node (lf 83572548509828) (lf 86871082516496) (lf 83572548509828) (lf 83572548509828)) (lf 1466531) (lf 1859779) (lf 136355549880550)) (node (node (lf 117108525670547) (lf 10604019742) (lf 117108525670547) (lf 117108525670547)) (lf 15906218125) (lf 5436465167) (lf 16711876792)) (node (node (lf 119307817394325) (lf 14228652096) (lf 119307817394325) (lf 119307817394325)) (lf 105015777091751) (lf 123709622509721) (lf 3178773)) (node (node (lf 88521357615255) (lf 1966187) (lf 88521357615255) (lf 88521357615255)) (lf 103915996946589) (lf 15101321375) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 122606218076311) (lf 16913358972) (lf 122606218076311) (lf 122606218076311)) (lf 9298023808194401697964) (lf 122609976598687)) (node (node (lf 9887797121271134789636) (lf 105562780467216) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3557072901) (lf 117111747289221) (lf 893035)) (node (node (lf 99516071190661) (lf 136350046027806) (lf 99516071190661) (lf 99516071190661)) (lf 3288719375) (lf 16040730831) (lf 16980598971)) (node (node (lf 7969714099905612644488) (lf 12885778496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530086) (lf 136904298930329) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (lf 35736342749209) (lf 106115691405471) (lf 106390194929471084095471648)) (node (node (lf 96217938927759) (lf 98966247473176) (lf 96217938927759) (lf 96217938927759)) (lf 127005875364007) (lf 1035945575395639430) (lf 1080994218401956012)) (node (node (lf 47830836387863) (lf 15033720928) (lf 47830836387863) (lf 47830836387863)) (lf 4362477615) (lf 132506252353741) (lf 139105000063164)) (node (node (lf 120407060603027) (lf 1597547) (lf 120407060603027) (lf 120407060603027)) (lf 1116994424628740248) (lf 9224371956933029675162) (lf 3326245))) (node (node (node (lf 79187223900077411688054791) (lf 3359079) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88521357631633) (lf 1581121) (lf 1053968771877191842)) (node (node (lf 7674638247921714299016) (lf 10469269532) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 876591) (lf 1925327) (lf 132507057856721)) (node (node (lf 118209782145171) (lf 12080144436) (lf 118209782145171) (lf 118209782145171)) (lf 12282405043) (lf 119311307530389) (lf 3162371)) (node (node (lf 103914654638235) (lf 16913170556) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026805) (lf 123709890928797) (lf 3326251))) (node (node (node (lf 1677795333) (lf 3539321) (lf 1677795333) (lf 1677795333)) (lf 123705863905425) (lf 869299194305118384) (lf 1071984270166769830)) (node (node (lf 29138736029715) (lf 138548935098396) (lf 29138736029715) (lf 29138736029715)) (lf 7315234853) (lf 14027432077) (lf 991335)) (node (node (lf 1261025489527668744) (lf 117659958689846) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916265447573) (lf 118211661586583) (lf 3178765)) (node (node (lf 8117414155484147122316) (lf 15435874404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187741) (lf 53332690001951) (lf 3244349)))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1204359) (lf 1204359)) (lf 7010483411371519295630) (lf 9298023808193998979228) (lf 1843297)) (node (node (lf 112710479126669) (lf 117657408552976) (lf 112710479126669) (lf 112710479126669)) (lf 88255274414894044026257412) (lf 5839118407) (lf 2056427)) (node (node (lf 117108525670533) (lf 12214255651) (lf 117108525670533) (lf 117108525670533)) (lf 11879702695) (lf 16040845519) (lf 70926889492573)) (node (node (lf 7969822190145161560200) (lf 138551351017536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855784546461073558) (lf 1117015867454570648) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3293535) (lf 11074117765) (lf 11074117765)) (lf 53330676293663) (lf 12953575607) (lf 123710025212113)) (node (node (lf 113811198828687) (lf 13087473688) (lf 113811198828687) (lf 113811198828687)) (lf 1035927981061849222) (lf 1477237857751449608) (lf 132507192058031)) (node (node (lf 84023517546408279781031942) (lf 15436374118) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362477585) (lf 1080987069898670284) (lf 16846282975)) (node (node (lf 837756402579759250) (lf 16643981379) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124059) (lf 68725987057741) (lf 3260711))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (lf 106113677910169) (lf 11806492703664705601568) (lf 1603338648727093284)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (lf 1532077) (lf 1679437) (lf 1085498367919587504)) (node (node (lf 118209782145159) (lf 123157382692916) (lf 118209782145159) (lf 118209782145159)) (lf 12282388627) (lf 990910679573217476) (lf 3252619)) (node (node (lf 103914386186381) (lf 14362173526) (lf 103914386186381) (lf 103914386186381)) (lf 68723570860061) (lf 139103053717709) (lf 3260721))) (node (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (lf 8264866511433774596240) (lf 869298094524989600) (lf 8121032807)) (node (node (lf 29138736029701) (lf 100066161770526) (lf 29138736029701) (lf 29138736029701)) (lf 12685025453) (lf 15906611405) (lf 843831)) (node (node (lf 88520954929289) (lf 12214689846) (lf 88520954929289) (lf 88520954929289)) (lf 846776247694688404) (lf 972895731106496662) (lf 3211535)) (node (node (lf 52231030431771) (lf 16643981412) (lf 52231030431771) (lf 52231030431771)) (lf 139100906021021) (lf 15101321435) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 8191210140627843072142) (lf 35738356211759) (lf 70925010329681)) (node (node (lf 112711552835717) (lf 15771762704) (lf 112711552835717) (lf 112711552835717)) (lf 1368103) (lf 6912794631) (lf 13429720636300764741676)) (node (node (lf 7822122132367603810436) (lf 1597475) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226791) (lf 1712209) (lf 1711438235534458940)) (node (node (lf 50029859676187) (lf 14362894422) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719513) (lf 6241869851) (lf 3293467))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (lf 35736342732817) (lf 105015911309471) (lf 123710025113761)) (node (node (lf 1187857) (lf 10201366552) (lf 1187857) (lf 1187857)) (lf 1333122667527847972) (lf 745551) (lf 16040911023)) (node (node (lf 87421443301511) (lf 1966115) (lf 87421443301511) (lf 87421443301511)) (lf 132503030849681) (lf 1080987069898653840) (lf 16779165886)) (node (node (lf 981886983952621714) (lf 14363033686) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107379) (lf 123709890978005) (lf 3457321))) (node (node (node (lf 11208417415) (lf 3162487) (lf 11208417415) (lf 11208417415)) (lf 123708011454623) (lf 106115691421873) (lf 128108608643271)) (node (node (lf 10134659219) (lf 117658213859356) (lf 10134659219) (lf 10134659219)) (lf 1925295) (lf 5436448781) (lf 1085497268139327664)) (node (node (lf 7896026202252887867526) (lf 15772057652) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 169328817643556) (lf 990910679573102740) (lf 3318163)) (node (node (lf 103914654638229) (lf 138552827412566) (lf 103914654638229) (lf 103914654638229)) (lf 35738221912093) (lf 9298167940976811344076) (lf 3473717))) (node (node (node (lf 79174032212100) (lf 3383707) (lf 79174032212100) (lf 79174032212100)) (lf 319523) (lf 1614019) (lf 860261)) (node (node (lf 99516071190675) (lf 14228373534) (lf 99516071190675) (lf 99516071190675)) (lf 15906218149) (lf 1695823) (lf 206716776947816)) (node (node (lf 119307280507017) (lf 138550679928886) (lf 119307280507017) (lf 119307280507017)) (lf 1396149973036613654) (lf 136903762043093) (lf 3490065)) (node (node (lf 86441664369572614550798358) (lf 16108011622) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557073053) (lf 123710025162911) (lf 3440961)))) (node (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (lf 18144022470673) (lf 34638307647519) (lf 70925010313249)) (node (node (lf 17043571204103) (lf 85772107743256) (lf 17043571204103) (lf 17043571204103)) (lf 6912663591) (lf 127007486173319) (lf 132507057627309)) (node (node (lf 30238247673875) (lf 1736867) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 12396644407632502292496) (lf 14020102025498287898684)) (node (node (lf 10404368998033204142098) (lf 1597540) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184565) (lf 16846135515) (lf 3522845))) (node (node (node (lf 4764852231) (lf 3391845) (lf 4764852231) (lf 4764852231)) (lf 53328528744465) (lf 12819292335) (lf 1013431976714764448)) (node (node (lf 114908697043081) (lf 16107372568) (lf 114908697043081) (lf 114908697043081)) (lf 385069) (lf 1794253) (lf 132507192107217)) (node (node (lf 118207768879239) (lf 16912449571) (lf 118207768879239) (lf 118207768879239)) (lf 132504104607889) (lf 14698602707) (lf 70926889590881)) (node (node (lf 85837127663781805736280084) (lf 1736811) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819325083) (lf 121510733455517) (lf 3195179))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 106113677893777) (lf 106115557171377) (lf 131407143297191)) (node (node (lf 14161207443) (lf 10469859356) (lf 14161207443) (lf 14161207443)) (lf 1417261) (lf 7315496973) (lf 1859795)) (node (node (lf 10330320810210796666888) (lf 105565330604086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674136010772) (lf 122610110881991) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 15772418144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570810909) (lf 1826911) (lf 3522871))) (node (node (node (lf 1155085) (lf 9663963152) (lf 1155085) (lf 1155085)) (lf 1859747) (lf 1613893) (lf 16108036326)) (node (node (lf 117110136283283) (lf 126454441230366) (lf 117110136283283) (lf 117110136283283)) (lf 8707709976289488437388) (lf 6375989319) (lf 136904768684216)) (node (node (lf 101715094446217) (lf 117660629778496) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091735) (lf 136903762043033) (lf 3195157)) (node (node (lf 105014166282391) (lf 1966315) (lf 105014166282391) (lf 105014166282391)) (lf 139100905971885) (lf 14967070935) (lf 3547567))))) (node (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 122606218076303) (lf 16644964472) (lf 122606218076303) (lf 122606218076303)) (lf 9298023808194401697948) (lf 14967038111)) (node (node (lf 86321394720901) (lf 9664225296) (lf 86321394720901) (lf 86321394720901)) (lf 6778429477) (lf 112163408068740) (lf 1941739)) (node (node (lf 117108257235077) (lf 138549069316126) (lf 117108257235077) (lf 117108257235077)) (lf 7449485359) (lf 14966972615) (lf 2056411)) (node (node (lf 7969822190145161576596) (lf 15772155968) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552530070) (lf 1117015867454570708) (lf 3293463))) (node (node (node (lf 10000343173) (lf 3293533) (lf 10000343173) (lf 10000343173)) (lf 53328528793625) (lf 12953575611) (lf 12987084341976450596896)) (node (node (lf 113810124972175) (lf 100065759117336) (lf 113810124972175) (lf 113810124972175)) (lf 127005875298439) (lf 5436399625) (lf 1135037413930401964)) (node (node (lf 30238247673863) (lf 819235) (lf 30238247673863) (lf 30238247673863)) (lf 3288719377) (lf 123709085556881) (lf 139104999932092)) (node (node (lf 120409073885339) (lf 1925315) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120780440) (lf 1810525) (lf 3162407))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (lf 106113677910173) (lf 70922862583857) (lf 59930162274341)) (node (node (lf 7674638256168252850316) (lf 10940022812) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 10994736881380318609442) (lf 1794243) (lf 132507057856689)) (node (node (lf 100615985488007) (lf 13087703092) (lf 100615985488007) (lf 100615985488007)) (lf 12550840499) (lf 121510330785989) (lf 3187075)) (node (node (lf 86322065875085) (lf 123159664394326) (lf 86322065875085) (lf 86322065875085)) (lf 35738222026781) (lf 139103322218701) (lf 3178801))) (node (node (node (lf 1677795333) (lf 3187075) (lf 1677795333) (lf 1677795333)) (lf 123708011454617) (lf 869299194305118368) (lf 1071983720075411622)) (node (node (lf 29139004465171) (lf 10603487262) (lf 29139004465171) (lf 29139004465171)) (lf 7315365933) (lf 14832738501) (lf 991319)) (node (node (lf 88520954929301) (lf 123157516910646) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571364) (lf 122609976533143) (lf 3244301)) (node (node (lf 8117414157133615890572) (lf 876644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472891) (lf 53332689936415) (lf 3162431)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (lf 8191075032088930599054) (lf 1564735) (lf 53332690051153)) (node (node (lf 112711552868493) (lf 123154966773776) (lf 112711552868493) (lf 112711552868493)) (lf 99517413499013) (lf 6912860231) (lf 1941613)) (node (node (lf 117110136348821) (lf 12215148598) (lf 117110136348821) (lf 117110136348821)) (lf 12819243183) (lf 14966972559) (lf 70926889361469)) (node (node (lf 1269787) (lf 1736771) (lf 1269787) (lf 1269787)) (lf 106115288719541) (lf 1117015867454554264) (lf 3473689))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 18143888220177) (lf 106115691307167) (lf 123710025212065)) (node (node (lf 927828394321764486) (lf 14228324376) (lf 927828394321764486) (lf 927828394321764486)) (lf 3288653861) (lf 1477237857751433224) (lf 16175194319)) (node (node (lf 87421443301523) (lf 1925155) (lf 87421443301523) (lf 87421443301523)) (lf 11215908654132681342992) (lf 1008921229322190992) (lf 16846151871)) (node (node (lf 981871590655615122) (lf 16644595832) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228341787) (lf 53332555702301) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (lf 123705863954585) (lf 11806492703664705503264) (lf 13134568226422339960868)) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (lf 1925293) (lf 5436448837) (lf 8892402629997261095088)) (node (node (lf 6715326495144419672198) (lf 12080414772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 6863008549520194945170) (lf 990910679573217428) (lf 3260675)) (node (node (lf 121506572230797) (lf 15772336214) (lf 121506572230797) (lf 121506572230797)) (lf 35738221977645) (lf 121510330736797) (lf 3326257))) (node (node (node (lf 204809) (lf 3441021) (lf 204809) (lf 204809)) (lf 8265006124671624773776) (lf 1597507) (lf 860263)) (node (node (lf 29139004465157) (lf 105563719991326) (lf 29139004465157) (lf 29139004465157)) (lf 15906250925) (lf 14832738445) (lf 712759)) (node (node (lf 101715631349911) (lf 15772074038) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163456660) (lf 999917878962077846) (lf 3244303)) (node (node (lf 52228882882575) (lf 16912449636) (lf 52228882882575) (lf 52228882882575)) (lf 106115557138605) (lf 123710025195679) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (lf 8191210140077751713934) (lf 35738356211743) (lf 53332689952801)) (node (node (lf 112711552966797) (lf 16107307024) (lf 112711552966797) (lf 112711552966797)) (lf 3691372583) (lf 98531217821735768159698950) (lf 13429788191944845393964)) (node (node (lf 7822230218758660702340) (lf 1335363) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11745419407) (lf 6510223439) (lf 1711438235534327868)) (node (node (lf 32437673615379) (lf 15033172035) (lf 32437673615379) (lf 32437673615379)) (lf 136902151184567) (lf 6376087579) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 53328528777233) (lf 12819325111) (lf 123709890961569)) (node (node (lf 44533509398541) (lf 126454038577176) (lf 44533509398541) (lf 44533509398541)) (lf 1333122666856742920) (lf 12175328519692063703106) (lf 16040714415)) (node (node (lf 100615985504407) (lf 1966243) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 14430150867) (lf 16779034814)) (node (node (lf 1286173) (lf 15034122336) (lf 1286173) (lf 1286173)) (lf 12685107355) (lf 139103322218715) (lf 3506473))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 88521223381137) (lf 106115691421857) (lf 131407277777095)) (node (node (lf 10403094675) (lf 123155772080156) (lf 10403094675) (lf 10403094675)) (lf 1532067) (lf 6241755205) (lf 2056419)) (node (node (lf 7896026205551422750854) (lf 16107601972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 169328817643540) (lf 1761367) (lf 3326211)) (node (node (lf 121506840682645) (lf 15033204832) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311917) (lf 8265136760400524181660) (lf 3506485))) (node (node (node (lf 83572078723204) (lf 83572547584016) (lf 83572078723204) (lf 83572078723204)) (lf 1351843) (lf 1630403) (lf 991337)) (node (node (lf 117108257235091) (lf 117658348077086) (lf 117108257235091) (lf 117108257235091)) (lf 12684992653) (lf 5436465223) (lf 16712007896)) (node (node (lf 119309428007063) (lf 12885450816) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091763) (lf 119311441764505) (lf 3522833)) (node (node (lf 86441664369572614550798350) (lf 136354877866086) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472877) (lf 15101321423) (lf 3473729)))) (node (node (node (node (lf 2483200005) (lf 3293521) (lf 2483200005) (lf 2483200005)) (lf 35736342749213) (lf 11732417495893935570990) (lf 12987084341976450695248)) (node (node (lf 25840603766799) (lf 86871619387416) (lf 25840603766799) (lf 25840603766799)) (lf 6912532487) (lf 127008023044231) (lf 139104127393965)) (node (node (lf 47830433718291) (lf 14362001443) (lf 47830433718291) (lf 47830433718291)) (lf 16040452239) (lf 132506252353743) (lf 139105067180221)) (node (node (lf 87421711769747) (lf 15435874371) (lf 87421711769747) (lf 87421711769747)) (lf 136901614280857) (lf 14832853147) (lf 3359007))) (node (node (node (lf 2617434119) (lf 3457381) (lf 2617434119) (lf 2617434119)) (lf 53330676293657) (lf 12819292319) (lf 1013431976714698912)) (node (node (lf 114910844559501) (lf 136349643374616) (lf 114910844559501) (lf 114910844559501)) (lf 483373) (lf 1925325) (lf 132507192107185)) (node (node (lf 118209782161559) (lf 16912769148) (lf 118209782161559) (lf 118209782161559)) (lf 864788446912544912) (lf 14430134419) (lf 70926889590849)) (node (node (lf 85837127663781805736280076) (lf 1925332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16845856923) (lf 139103053766813) (lf 3244331))) (node (node (node (lf 1677795335) (lf 3449251) (lf 1677795335) (lf 1677795335)) (lf 123705863938193) (lf 106115557171361) (lf 1071984270166999238)) (node (node (lf 7748434236364146507923) (lf 15771861020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288703013) (lf 14027432133) (lf 1859763)) (node (node (lf 1261025489527685140) (lf 12214362166) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101716973740181) (lf 122610110881943) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 16107962464) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 95509714830349899919687724) (lf 53332690034775) (lf 3359035))) (node (node (node (lf 15944059559941) (lf 10939924496) (lf 15944059559941) (lf 15944059559941)) (lf 1351717) (lf 6778626117) (lf 16644907238)) (node (node (lf 86321931657349) (lf 10604077086) (lf 86321931657349) (lf 86321931657349)) (lf 1433647) (lf 5302181903) (lf 136904768684216)) (node (node (lf 119307280490633) (lf 123158187999296) (lf 119307280490633) (lf 119307280490633)) (lf 101717107859607) (lf 136904298930389) (lf 3277077)) (node (node (lf 122606352326807) (lf 16643981419) (lf 122606352326807) (lf 122606352326807)) (lf 139100905971869) (lf 122610245099679) (lf 3227973))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283610f84170899 0x283e3c6885f1065 0xfec1b74a118c46 0xe1a509c10b051e) (w 0xbcc0ee4a15868a 0x10c416d4a1785e2 0x21b441e4427884e 0x1d8c4108558907b)) (q (w 0x17943b1c1630f12 0x286e2f285589433 0x208250ec6030ad1 0x21d43ed482190ea) (w 0x21aa50fc7890fb7 0x288e4188a2190da 0x289627584e703c9 0x289e02f80650005))) (q (q (w 0x121a514c6d90e65 0x14e42a6854f0066 0x70c06b81ac9457 0x79c1db81b48387) (w 0x20843c44a2d83be 0x28c636c854e945f 0x1c043914a338e46 0x28de09c856a946b)) (q (w 0x28e60cf80f903b9 0x286a51dc0eb06ad 0x21443d64a1b824a 0x109421782da8f5b) (w 0x1e664368798884b 0x153a51ec7010e4d 0x9544c54a3f8212 0x1fca520c9e1120a)))) (q (q (q (w 0x21a440b4a4390da 0x1db625b876d148b 0x1c9a523c3f31479 0x1f4a524c70107fa) (w 0x181c2b547d390be 0x252c47589490a6e 0x293621987369497 0x10b4527c6a90e69)) (q (w 0x241c4818a518e02 0xe2a529c8ed11fa 0x10fc1c34a55887e 0x296641b883494af) (w 0x290c3e84a5b8ff2 0x297e52b895c94bb 0x1dc2530c7010e49 0x165431047518ea2))) (q (q (w 0x42446945958b2e 0x1a6451a47719192 0x1d563aa878694c7 0x1e6a3c3c6db0e49) (w 0x20bc40d475d8eba 0x1e6e16384b70f86 0x299634486b105b5 0x299e07e834906d1)) (q (w 0x29a6126843308d5 0x1f1616387590f89 0x1c9a535c5370a9d 0x1a6c16d4a6d87fe) (w 0xb6a537c437087a 0x103c2274a718e0a 0x28de3038a3694e7 0x29d608081031291))))) (q (q (q (q (w 0xd141b447718ee2 0x189c52d844e94ef 0x29ee17582da94f3 0x5a53ec86d0fa1) (w 0x1caa4d7c93b135e 0x1f5a53fc5d30d32 0x1c045364a81906e 0xffc1b44a838ba2)) (q (w 0x2a1e21b82da950b 0x2172544ca5d08a1 0x2a2e3fa885d90be 0xe22422c8751089) (w 0x1c0c2d24a8d8dc2 0x2a462e38638951f 0x28f23e1c7c3058d 0x17ec3204a938b86))) (q (q (w 0x172c5364a95849e 0x166c27384ca952f 0x2a6632086430a0e 0x6962a081a50b49) (w 0x150612c81010319 0x23ce47488f3002d 0x243a54dc5b10381 0x2a7613c827b0712)) (q (w 0x2a1254fc2f50d99 0xfe42364a85868a 0x1f4c4374aa184b2 0x16c41ee871706ae) (w 0xd7c3714aa381d6 0x22941c988a6954b 0xe641cf8940954f 0x290c4354aa7954e)))) (q (q (q (w 0x1ec2521c44d10d7 0x622554c7d110da 0xcb44454aab81c2 0x1ecc42f87f4955b) (w 0x2ac6116889e955f 0x2032559c27f0569 0x2ad6419880d90be 0xaa255bc627095a)) (q (w 0x2aee1bd8ab9862a 0x21da55ec7010e65 0x215c3a54abf80da 0x2b0e00187bf1583) (w 0x1eca562c3fd05b5 0xfac56247b390be 0xc5608818958b 0x288c38b4ac1896e))) (q (q (w 0xdaa563c6291447 0x16fc2d24ac9868a 0x2340614acb8346 0xfb420082da959b) (w 0x2b46143864c959f 0x37a3abc7590ead 0xd2c37147598692 0x2b5614382b495a7)) (q (w 0x193256bc34b05b5 0x119a56cc2870cea 0x296c2264adb8846 0x188a56fc62315bb) (w 0x290c38b4ae18e82 0x2b8e52e844c9487 0x1a742654ae586ae 0x11dc36986cd0a02)))))) (q (q (q (q (q (w 0x2ba6511862295cf 0x2bae36982ef0d95 0x1ce4576c55d0ded 0x2bc62ba86f695df) (w 0x2bce3658aeb0d4d 0x2ae602c82791571 0x2bd639c85070941 0x155c02c84771572)) (q (w 0x2bd623b8af49573 0x2ae457a837b0df1 0x197432d80590aae 0x9e455d8aee9573) (w 0x1c2416d4abb80b2 0x2bac399830d15df 0x128428085070da6 0x1be455d89cf13a2))) (q (q (w 0x16413c84771572 0x1c5255cc65d0cb6 0x49450c4abb90d6 0x204641b88109433) (w 0x5943c9c75f0f25 0x11ac1fa842495eb 0x58a57bc24708da 0x1d2c0014af98232)) (q (w 0x1e2c0b24afb8e9a 0xc54186846495fb 0x2846508816495ff 0x1b3436984e30d4d) (w 0x2c0e33a84aa9603 0x58a582c1a10421 0x1bc5814b0780d2 0xa9456b83869607)))) (q (q (q (w 0xd141b34ad784f2 0x1ee63af87b89613 0x1f623eec75f0fb9 0x2b0c163475f8ebe) (w 0x2b0e34787128fb3 0x18a2564c3931591 0x1efc1634b0b956a 0x2c3603784aa8f7f)) (q (w 0x12da587c67513d5 0xf8c16d48199032 0xfec1f482da9623 0x2c4e4c388cd07d3) (w 0x180458ac1a30b49 0x21b43c54b178e0e 0x20f44054b198fa2 0x2c7601883689637))) (q (q (w 0xda258fc02900ed 0x214c4074b2185e2 0x2c22591c78f101f 0x283c3144b258726) (w 0x1d2c5134b2782ca 0xe4c50a474b8e9a 0x8fc11988cc8e9b 0x1d1c3a28002944f)) (q (w 0x1d1e42987b48e8b 0x10b439a47b58f1e 0x2cae08c85589653 0x1cea577c68d15dd) (w 0x58a596c7070c02 0x89c50c4b2f824e 0x1e3642f878c9433 0xd2c1e0485f8fea))))) (q (q (q (q (w 0x2cce070815e9663 0x259259ac7010e69 0x23b259bc97d072e 0x11dc2504b39824a) (w 0x2cee58c83588943 0x153a59ec0eb11c1 0x58a59fc0e10b4e 0xee42044b4180de)) (q (w 0x3b40b24b4385f2 0xa1c33a82b6968b 0x2d260cf81e0968f 0xd5a5a5c08b018d) (w 0xd5a3adc75b0fa2 0x1d8a3e8c7911502 0x1e643c54a8180de 0x2c8c0b14b4d837a))) (q (q (w 0x2d3e19d80c69647 0x2d1a5a8c0e10aa5 0x1bc0b24b5380de 0x3ec0cf80de96ab) (w 0x38457a883896af 0x1f5c1ab4af58c46 0x2d6e2c1894896b3 0x1bf25aec0730185)) (q (w 0x17442a74b5f8b06 0x2d8e0d181e096c3 0x15aa571cae306a9 0x20d43144b658a6e) (w 0x11443fc88370a36 0x29144154835865a 0x302415c5e9096e 0x21c5ae4a45862e)))) (q (q (q (w 0x2d9e1db840496bb 0x1142058c3170161 0xe7c37e4b69865a 0x2c461f78b108dfb) (w 0x10325b5c2f10811 0xaa2203c407059a 0x160c37b440d84f2 0x2dbe1c986f896db)) (q (w 0xe1a5b8c5370aa1 0x2d7a5b9c399026e 0x138c3664b758742 0xc5c0594b778da6) (w 0xae43da816496f3 0x2df603782b896f7 0x2dfe37d857f1291 0x2e06009800f02a1))) (q (q (w 0x11ac23383311621 0x11b419b84269707 0x15e437d4b8588ce 0x1b6c1758366970f) (w 0x5725c4c2ef0e4a 0x2b4109415d945e 0x2e2e05280c8945f 0x6560c981950f35)) (q (w 0x1be25c6c57f0df5 0x140a84b8f8cf2 0xd140a94b91800e 0xa4417883690692) (w 0x54e5c88b810526 0xb6a5c9c08b03cd 0xbb41a14b958d6a 0xd0e23584670626))))))) (q (q (q (q (q (q (w 0x7925cbc5f10ad1 0xb3404a81b507ea 0xd1458e8b24812b 0x2e662b98b70963b) (w 0x2e6e29e85eb0ad1 0x2e760a2853f0ad9 0x2e7e23682eb06dd 0x2e8621685f30e6d)) (q (w 0x2e8e1f98a051621 0x2e961f283f505b5 0x23ba5d3c5fb0e6d 0x297e08c812514be) (w 0xb341a3829106cd 0x15c02c83889753 0x35401889ae9757 0x2eb61a283691612))) (q (q (w 0x6ca5d7c3150555 0x12c0c54bb18b3e 0xe1c5d58bae9767 0x2ebe09f856d0712) (w 0x4140c6802906d5 0x2ede199846a976b 0x11ac23684291749 0xb6c5d28ada9773)) (q (w 0x2b6e5dc83390666 0x10925ddc8371081 0x2ef6233846d0672 0x19025dfc51f0c81) (w 0x4fc54e4bc18bea 0x19025d7cbaf1787 0xaaa5e2c51f0be2 0xe1c13c830d0276)))) (q (q (q (w 0x19641c24bc7870a 0x27025e4c42d0e6a 0x196c1c44bcb8cf2 0x20fa5e6c13f0ada) (w 0x19e437f483f90a6 0xda41d98b6a979f 0xc342354b6b86d6 0xfbc588842517a3)) (q (w 0x11b419b842497a7 0x2941904bd588ce 0x2c445e984250662 0xb6a5e9cbd507de) (w 0x11b421184290672 0xa941c24bd788ce 0x2f6e21182da97b3 0xe125eec1a10781))) (q (q (w 0x15cc5b24bdf885a 0x9c014836e97c3 0x2f960d081e097c7 0xc541c180550551) (w 0x29ee1878a7a8553 0x29ea5f3c5811385 0x11b41b4836f068e 0x2fae084855097d3)) (q (w 0x199c5f6c6d70e69 0x2fc629b8bea97df 0xa5f9c4e30c85 0xa744fb47578eae) (w 0x2fde2f9856e97eb 0xe125fcc3331621 0xe225e8c42917a2 0x10a45884bfb854e))))) (q (q (q (q (w 0x8525fec46d08d6 0x1aa41554bff814a 0x300639a83850d62 0x1022543c43d150d) (w 0xc641c24c0385a6 0x1c0421e8735180b 0x285418a8388980f 0x2c841b54c09868a)) (q (w 0x302e2f9856a9643 0x3036003800502ad 0x1fea607c32d112d 0xc5c10a47fb8ffa) (w 0x304e5438a149823 0x144a60ac42d1429 0x301c5624c17814e 0x2bbc39a4c19868a))) (q (q (w 0x2eee5dd87909837 0x307602580510181 0x307e12a842508d5 0x2f0a610c0550709) (w 0x170c2a74bc386e2 0xfdc1f382da9847 0xb24169840a984b 0x30941898b348817)) (q (w 0x30a636d8734984f 0x1e82615c02b0aa1 0x2a2c22747a18ffa 0x25d41ec88ca985b) (w 0x1cdc3588aee985f 0xf6446d4c318e72 0x103c39b4c3393f2 0x30de39f8a08986b)))) (q (q (q (w 0x30e61a2813714ad 0x2fe65fe8bf917ad 0x30ee1f7833908d9 0x2bbc16d84390e6d) (w 0x1b6c3438724987b 0xfcc233836917d2 0xb4179829097d3 0x2de60288b78987f)) (q (w 0xaa2058c0510161 0x9dc61f42a984f2 0xab613c82ac987f 0x1ae21a7c27b069d) (w 0x11dc25146b98d12 0x191623d86448947 0x1222243c475090d 0x9e4155448988ea))) (q (q (w 0x129623b84a48557 0x1a92350c6870d41 0x1a1c35146a58d0e 0x1a9e34386a68d47) (w 0xa4a148c2770521 0x1c7c5a1429384ee 0x2d0e1c78c148e3f 0x2fc260ac3911871)) (q (w 0x9dc53d4bf18aee 0x1a5e342869694f7 0xa8234ac6850d29 0x11c424142a184ea) (w 0x125e23984968907 0x1502146c2730519 0x244c58945418736 0x2c761c98b1c9627)))))) (q (q (q (q (q (w 0x2e225aec25716b9 0x11d454c4b8987fa 0x2b9e1678ae69533 0x2ea252fc12b14bd) (w 0x9445ea4ba985ae 0x28ae2638a2a97ab 0x2f4a04ac4bd0129 0xdc45d74bd384a2)) (q (w 0x1d4e3a98002975f 0xa3a4c7490005 0x1d8402240038e9e 0x34e3bc80d2808b) (w 0xb1a3a7c7bb058d 0x1f0416347618f7a 0x1de63ef83b0858f 0x12da1d8c7e10761))) (q (q (w 0x205c25b47bb902a 0x1f0640d84b68f7b 0x166225bc81d096d 0x20942cc47df9046) (w 0x1bc642a86f08b33 0x1123cfc8750f3d 0x21d43bc404590ea 0x34e43680d28ef3)) (q (w 0x1dca3efc86d0fbd 0x20dc3ba477390a6 0x1e4641b87908eeb 0x1dda3cec7fd0f39) (w 0x219c3f347778ffa 0x1dae433876a8fc3 0x1e9a3c1c8670f05 0x219c40247a790ce)))) (q (q (q (w 0x1ff643388288fcf 0x1eea3a7c8670e9d 0x219c37847bb90ce 0x1df6434877c8de3) (w 0x1d22402c8691091 0x21a43b0474990d2 0x1ef643487bc8ec3 0x1ffa3d5c8570f55)) (q (w 0x215c40347ff90ae 0x1da64288768900f 0xa3e6c8510f99 0x2144163400390a2) (w 0x1e064178780858f 0x20023cac82f0f29 0x20bc40f4801905e 0x205e4178826902b))) (q (q (w 0x1d4a40dc82f1059 0x20bc3e04753905e 0x1e963f787a48f83 0x1f3a3cbc7ef0f2d) (w 0x269c00b47cf8fde 0x130626080168fdf 0x5a23cc479002d 0x245400b447588ea)) (q (w 0x207e4d28016903b 0x5a237c46f002d 0x11ec00b447788ee 0x12ee25d801688f7) (w 0x5a263c4c7002d 0x264400b4823933a 0x209e4bc8016904b 0x5a414c9b3002d))))) (q (q (q (q (w 0x265400b482d9356 0x20de4b08016905f 0x5a424c9a1002d 0x266400b4851915a) (w 0x21564a3801690a7 0x5a42bc889002d 0x54265401791a2 0x219e48c84ca802b)) (q (w 0x132a005c00b0995 0x24cc43340118022 0x1fbe49987ee8997 0x2072322c27d0c89) (w 0x24c440f481d84e2 0x11be48b846e903f 0x208a23dc27d08f5 0x247441248239252))) (q (q (w 0x209e4898826904b 0x20b2414c93f1051 0x2484417482d926e 0x20de4878836905f) (w 0x2142424c92d1091 0x249442948519146 0x2156485885490a7 0x5a42bc87f10ad)) (q (w 0x2b5c1c54017918e 0x21a625e8a2a90cf 0x309a04ac0070129 0xa1c1ac445588aa) (w 0x44005847890db 0x14ec51486af10eb 0x2226143864e90ff 0x21d2456c28706a9)))) (q (q (q (w 0x1a1c34c887f0bee 0x153c519853b0a72 0xf4c47248758b86 0xa414848d187a2) (w 0x22b248ac36b1642 0x544d7491994fa 0x251e500800b0022 0x11d24b0c83d0c95)) (q (w 0x424bcc13b0262 0x1c9a4c8c5ed0bee 0x2666352899585f2 0x153c2aa84e90db2) (w 0x26862e1899d9466 0x1c24590840906d1 0x2a1c1c349a58db6 0x26ae545844c934f))) (q (q (w 0x2af439b831d0885 0x19c44dc49b38e02 0xf4c1ec88c89457 0x26664cc872295af) (w 0x17dc613c51f0c71 0x153427489989873 0x31062e18a350e02 0x1caa338c671129d)) (q (w 0x10c42354c438ba2 0x11566128455188b 0x2f6a544ca8906a9 0x11b42338331066e) (w 0x311e214846a97b7 0x31265ed8c250662 0x119a625c47d0aa5 0x30741c4445588aa)))))))) (q (q (q (q (q (q (q (w 0x313e08c856c989b 0xd1c628c03106cd 0xc3c16d8ba99752 0x2fa423684671712) (w 0x2fa661f81e69713 0x2c2c2574c5386de 0x13b417a86a49617 0x1c9c1778a7098ab)) (q (w 0x15d437d4a718e56 0xa6414f87d898af 0x1f6638087368533 0xa425c4c3f31711) (w 0xd9c1b4803105ea 0x316639587270db6 0x2ea61a38ba906d1 0xcde19b833105b5))) (q (q (w 0x59262dc11d15f5 0x17843114c5d81d2 0x2f761a38bdc98bf 0xcde23483370e0a) (w 0x31860b183730571 0x318e13a82730569 0x1c0c2ff853d1595 0x14fc0a180de9597)) (q (w 0x319607c819f0692 0x31863dc879318c1 0x4b43c2c0030f09 0x1d5a634c03f18cf) (w 0x10ac1c34c6b824e 0xd141c7814b18db 0x31c63a3886098df 0x181c3ec4c738dea)))) (q (q (q (w 0x31de3478a6098eb 0x31e6238899b0c92 0x31ee216843311d9 0x2c2263ec11b02bd) (w 0x17f44a34c7f871e 0x2cd43ec850d1903 0x38413f836c9907 0x321e3828726990b)) (q (w 0x1e340b28c850575 0x10cc3ec4c898f66 0xc3bf4c8b8c0e 0x323e2758098991b) (w 0xae407180e918d1 0x1ee43c9816502c6 0x324601a848698d3 0x154c36d84e906da))) (q (q (w 0x174408787270e56 0x4444134c938a6e 0x474071815e992b 0x31843a587be992f) (w 0xf542278411082a 0x1ee463187fb08a2 0x32423a5c793192e 0x1bc6304c9989d2)) (q (w 0x3276087854e9937 0x320c64fc4ed0e4d 0x153a641c70114c2 0x38c3a94ca18222) (w 0x4400a88269947 0x81c0634ca58016 0x8642348a26840f 0x8cc51388c30866))))) (q (q (q (q (w 0x10cc2344ca7844e 0x32ae1c783869953 0x8cc5138c6f1195 0x17c0908162995b) (w 0x9cc3258926995f 0x316e0938c5a9963 0x23ba659c27f1611 0x3a46354cb58296)) (q (w 0x31ae0b28c9702c6 0x8cc1138cad1185 0x1a1438a8a02992f 0x32de14782fc995b) (w 0x32e6275802f090d 0x32ee08781e70aa6 0x251a1e6c3cd0e2d 0x1a6c5304cbd8b7a))) (q (q (w 0xb04162832e997f 0xb160908ac08583 0x298434d84270fb1 0x330607081649583) (w 0xdbc1b68345074d 0x58c01f82b69987 0x33163dc879300be 0x1f62663c69b084d)) (q (w 0x31bc4834cc9887e 0x33361238ca89997 0xcbc34b88050f91 0x334617184d3199f) (w 0x334e3dd88470d2d 0x334a66ac065056d 0x324c47a4cd38d0a 0xfcc6548cd787e6)))) (q (q (q (w 0x86419183f3194e 0xffc65d4ca7844e 0x25ec51385370ba2 0x329e11f8219194e) (w 0xada66cc2e319a5 0x1d3c3e34cdb84fe 0x843274cdd865e 0x33861f88ca899bf)) (q (w 0x329c472898d120e 0x864119823f044e 0xb8c34b4ca78646 0x339609188f499c7) (w 0x339e1a2838f06d1 0x25ac674c6a91579 0x840b24ceb92e2 0x33be0378cc099db))) (q (q (w 0x2b044b84cf199ce 0x33c4679c96f121e 0xfcc2ee88650f26 0x11cc2388b0299e3) (w 0x188c3748cf099eb 0x33c637a886314b2 0xd1437186a90c89 0x33de29b8701157a)) (q (w 0x331402086471605 0x211c2f08783025a 0x33d4171869719a6 0x59406788631022) (w 0x21943c9806f02c6 0x23fc664896c8d2f 0x2572669c5dd1056 0x25ec4c4898719ee)))))) (q (q (q (q (q (w 0x330c13f864a99ef 0x334c0f8844d0786 0x12043c24cd382b2 0x20f4662864f025a) (w 0x218c4088cf510b6 0x1bc0b18165019e 0x2b123c2c8650f26 0x33e613c86890632)) (q (w 0xf0c226840f0fb1 0x17843c2827f1986 0x1a5c6588cf719a6 0x33d40b2816301c2) (w 0x1fec0ac806f0a32 0x216c41e88650f26 0x177437a88631022 0x10443e14cfb89f2))) (q (q (w 0x33c43748cfa99fb 0x296465386290c46 0x30c2678c6f510c6 0xe3c216846507de) (w 0x30c41f78ca899f7 0x48c483843304a2 0x1bc28d81631136 0x1e4c1918cfb12ea)) (q (w 0x20aa67fc93f10ca 0x1c7c36742c5858a 0xa9432d873b07d2 0x330c37289f90d52) (w 0x1e1421f827f071a 0x120416285e1120e 0x4642b8848b1606 0x58c34b80e1019e)))) (q (q (q (w 0xd14037851902ca 0x1e4c191815912ea 0x1454431881110ca 0x24f4501893f09f2) (w 0x33fc29b8a051362 0x196e37a85dd1412 0x3c420883c70761 0xc3a9877f0f86)) (q (w 0x122c2cb8b030902 0x49c09185711056 0x5940b180cf0232 0xca432d806f0a32) (w 0x14dc67f898d064a 0x280c49e89b1138a 0x177427c8cf11412 0xd4465386290c46))) (q (q (w 0x2044432879310ba 0xec637a886314b2 0x196e19787cf096d 0x118c1c78ca911d9) (w 0xdd2231cc7b07e2 0x15c234bc3030602 0x122c29b86cf8296 0x12b44bd88ef12ba)) (q (w 0x86464b846300de 0xada38fc227047e 0x1a1438947858512 0x185c374871e8f9f) (w 0x1bd443188110646 0x9cc15b46178bba 0xb8438e471f84ea 0x1c5a653c69310bb))))) (q (q (q (q (w 0x1ba40964cf18792 0x3c42f0812d8002 0x5940b187bd019e 0x1c4c348806f19ea) (w 0x1f1c1e6877d0f06 0x1e4c1978cdd0f92 0x329c3e7881110ca 0x18a427c885b1442)) (q (w 0xf3637a886314b2 0x191c63380411605 0x58c15b80cf0512 0x21943dc879302ca) (w 0x2c0a3bec8631022 0x1ba43be4783892e 0x216c510871300de 0x944654477d8dea))) (q (q (w 0x25dc44388f11622 0x1df63be89171346 0x46c090828915f5 0x20640378163056e) (w 0x340635486d099ff 0x194c324899f0d1e 0x20f423984711352 0x194e42c884510b6)) (q (w 0x1e4c3be85e119fd 0x28843e788650f72 0x145432984f910b6 0x1bd44318a590c52) (w 0x1df634887128ca7 0xbfc18383010ca5 0x1df41918351079a 0x1bd442d8a210c2e)))) (q (q (q (w 0xf36037871e860f 0x1bd443287b9060e 0xf6409680f0860f 0x1e6c06785e10e2e) (w 0x1bc67a816502c6 0x1e4c3e187810eaa 0x13e43e7881110ca 0x218c52c86290efa)) (q (w 0x1bd442d8a2119e2 0xc1c19283cd025b 0x329c43287b906a2 0x1bd442d8a210c2e) (w 0x194e64680f0860f 0x1d5647a8ccd11a5 0x185c314851b060d 0x1bd41d8886314b2))) (q (q (w 0xec630388ee860f 0x2c4c30bc27f1985 0x85414a80a5056e 0x181c1a2814b071a) (w 0x22144ae810f087e 0x118c037897b11de 0x8cc10c8159192e 0x211611e8227047e)) (q (w 0xc1c3118c8d8dd2 0x219443187b914b2 0x25d2183c3230dea 0x31bc5294ca799d6) (w 0x263466488ee99d7 0xdba67fcca719d6 0x340e1c78a9d1746 0x2444560c3f31581))))))) (q (q (q (q (q (q (w 0x9c4497893d126a 0x202424b84ac9a0b 0xac414488098eae 0x342603782b69a0f) (w 0x218c40882b10959 0x33b60328cec9a17 0x5940b180cf0ead 0x2632686c2b10512)) (q (w 0xfc44724cf799ee 0xfcc6734d0f87e6 0x282449f8cfa9a23 0x34561808d089a27) (w 0xfcc68bc42d08c9 0x329c1c78d131a33 0x344e1918cf70dca 0x219468dc7931681))) (q (q (w 0x17743748d129a3b 0x344e18387430e7a 0x12b267fc6e519fd 0x1e4c4324d1f89fa) (w 0x10fc30387369a43 0x2634477895d0e02 0x1b943038a529a47 0x1882529cd2319fe)) (q (w 0x335c4614cff8a36 0x343c2348433120e 0x289c541897a99af 0x8cc10c8cd7131a) (w 0x34963548b3499af 0x338a693c607120d 0x1aa43694d2989a6 0x1d0c3748a529a57)))) (q (q (q (w 0x2bec4254a538e7a 0x34be1508d089a5b 0x335266fc28919bd 0x211c42787451a1a) (w 0x261c562836c99ab 0xd14681898d1226 0x34c608d87489a07 0xac41448d3382c6)) (q (w 0x201467184d90c9a 0x20f4171832f0f92 0x20e43c98caf1062 0x58c69887c8900b) (w 0xb7c1588289065e 0x20c441e88050c96 0x201641c8793195e 0x26c44bb83f318f1))) (q (q (w 0x25741f98a6098f3 0x5940708d0312ea 0x1364326827f0562 0x20e43c9868f19c6) (w 0x2cd2698c831107a 0xfcc3548a61198e 0x25bc487897112d6 0x340a663c97512ba)) (q (w 0x192c13f82b11982 0x46408d8cd51a62 0xc0c180830503f2 0x1e843dc880505fe) (w 0x1e4c6578831107a 0xfcc63b48059072 0x201449e89111962 0x2016418883d18f2))))) (q (q (q (q (w 0x7e263bccaf1a65 0x65c28b841f0142 0x145c0504cc181a6 0x46c66080d103e6) (w 0x2c22660c2270e92 0x166266ac38f07e6 0x1f1c66e87bb0332 0x33544c24599865e)) (q (w 0x13ec0224d319406 0x484698859909ee 0x1e243c9879f1982 0x1f843b58c770f16) (w 0x133c19787c90f8e 0xb7c15882af0512 0x3344325864904fe 0x32bc6864045844e))) (q (q (w 0x46c0908afa855f 0xabc3c4879f03f2 0x1666425884f0512 0x33b43a2811b1681) (w 0x19457d47e1995e 0x7e415b811b0242 0x1e243c7879f0e8e 0x212c2cc864d0fc2)) (q (w 0x340a2cccd29108e 0x58c0b2811901c2 0x23345898c928fc3 0x7045a1898d12f6) (w 0x1d9c3f2808307be 0x4846818afb01c2 0x1e7c0fc81190236 0x1f843c587890f32)))) (q (q (q (w 0x9fc1588289099e 0xc142cc864b0c92 0xb0c15e83030602 0xd4463c804505fe) (w 0x11611388050c42 0x31dc17f87c9065d 0xb7c15882890fc2 0x13ec05042bd84fe)) (q (w 0xcbc15f841f03f2 0xb0e3f5876f0f96 0x1fb419782bf083d 0x2843b587510f8e) (w 0x3440fa81f309f6 0x57c03282c315f6 0x34ba068ccaf02c6 0xb0e08d87530f5e))) (q (q (w 0x26344bd8a831199 0xa540748389071e 0xb0c03282b702ca 0x331c1a280d10232) (w 0x331c15e8d15195e 0x25dc528899e81a3 0x34215ec9b11352 0x210c3c987b90f42)) (q (w 0x89c4028621008a 0x24aa022ccc7057a 0x24f449a891114a2 0x1163728cc7008a) (w 0x2624358843d1669 0x3466818b43131a 0x33b415087530f5d 0x34413f864d056e)))))) (q (q (q (q (q (w 0x46c07086e5198e 0x58c0b28c790232 0x1e4c3dc883d195e 0x20da15ec8391062) (w 0x180c0058011002a 0x2984679859b09da 0x25744b783f3147a 0x29bc53042c392ea)) (q (w 0xd8c4c68989130e 0xd141c68389071e 0x1fb420f436384ee 0x7e40f983af058e) (w 0x89c15e8cfe83e7 0x116022832700d2 0x24441f9838f1a2d 0xc8c1618045127a))) (q (q (w 0x1cf46898a530dd2 0x193a022c3070e86 0x333a15ec4d709b6 0xe3c477430785c6) (w 0xd141c683850296 0x107e34d842487bf 0x16661b686db0e4d 0x3c23a8c4db19b1)) (q (w 0x291c4c2476f8b56 0x1ff42f447999406 0x194c07881210ef6 0x33c2c984b10b5e) (w 0xb1427e8d0a8f97 0x58c0b280cf0f96 0x1e641a882b10512 0x164c30786130b4e)))) (q (q (q (w 0x184437a88650f26 0x1d4466f82c48fc3 0x347c3f2c0cf0b26 0x1bc15e816302ca) (w 0x1e4c30785a70f32 0x219430988631022 0x1bd442d883d0fc2 0x20f46828c790c22)) (q (w 0x177430886f510b6 0xc8c1138cd68c23 0xe3c687836e8c27 0xb0c6758d228fc3) (w 0x28401e84ac8fd7 0xf619787c70ed6 0x65e2ca81970f35 0x26344c48d251305))) (q (q (w 0x103c07080e30fc2 0x341c0cb81f501a6 0x1fac0f9803d013a 0x1e7c40788330dca) (w 0x1e2c3c4878f0f1a 0x9fc2d3879902c6 0xf616182b105be 0x1c0439383651831)) (q (w 0x2d0c4c68913130e 0x7e2068c2c301a2 0x1922069c303060a 0x34c01e84d709b6) (w 0x20f43cf86e50fd6 0x4640b1878b0f12 0xac413f85a701a2 0x65e69086f4807b))))) (q (q (q (q (w 0xf408c861902c6 0x9fc2d386e901a2 0x13fc256403d8562 0x1b943f580d303e6) (w 0x203c43186f50c32 0x1e243c787910f3e 0x1e64068811902c6 0x1aa439c43058b4e)) (q (w 0x28244fc8d2709ff 0xf437483048b2b 0xf613f82df0562 0x1a404e82a1056d) (w 0x211c0f983070f4e 0x1fac1718ce301a6 0x1d1c15e86e50c96 0x1e243c7883d0f3e))) (q (q (w 0x2762d387990f16 0x7ce6918d111995 0x202204ec09d1681 0x1864372864d19da) (w 0x21840f986f5195e 0x384067883d1022 0x5943d887b70e8e 0x31ec65541f3856e)) (q (w 0x7ca182c3451a46 0x34b467141f380de 0x20f4326864b19da 0x7cc2588d090f62) (w 0x3441b18295195e 0x464182811b0b4e 0x212c67141f38586 0x194183cafb0c96)))) (q (q (q (w 0x20f43a382bd056e 0x7cc090878b0f1e 0xd8c14a83050236 0xb0c04e811901a2) (w 0x1ba4308803d0b4e 0x244201ec0450c26 0x25da04ec93d148e 0x27401e89b1148e)) (q (w 0x280a01ec0450b4e 0x11143f2875119a6 0x164c0b1816501c2 0x7ce21f8906813b) (w 0x347c04e43638b2a 0x20f43fd80450c1e 0xac4431881110b6 0x1d0c37a88650f26))) (q (q (w 0x154a04ec03d047e 0x181c47644b18a6e 0x2cd2308cca70b2b 0x1134207838d19f2) (w 0x184e1a285990786 0x464372861106c6 0x280c309896c86c7 0xc3bf876f096e)) (q (w 0xd441b18caf055e 0xa2413f87fb0b4e 0x59406780e10232 0x21943c982b102c6) (w 0xe11f87430dea 0x104c22683ad03ed 0x7de6578afb0f7e 0x27431385170005))))))))) (q (q (q (q (q (q (q (q (w 0x1bd44318a59008a 0xe01e823f0e86 0xc26887cb0c4d 0xac4144816302ca) (w 0x1e4c11f804506a2 0x1bd44318a5910ca 0x1bd2001c03d0e86 0x1b94150409d9a3a)) (q (w 0x33c3a487a906c7 0x11321d6c2b702ca 0x1bc1d646118786 0x219466287b90f26) (w 0x8fc192809d0dea 0x33b432643ad8e86 0x8fc00183ad0c27 0x216c41e88650f26))) (q (q (w 0xe01e87430dea 0x1efc5018c7511fd 0xf0c226840f0822 0x48c0708afb06de) (w 0x58c0b2811d024e 0xc9413f82b10512 0xaf418343ad8652 0x16cc25a8782860f)) (q (w 0x211c42687e7102e 0x193c14e80e919c6 0x19467682b702ca 0xaf404e811d060e) (w 0xdc41d383ad198a 0x111402281590006 0x1ee43c987fb047e 0x204442d883d10ca)))) (q (q (q (w 0xf43a186f510c6 0x1c0434787228007 0xaf649e8cb1013b 0x11c44d8809d0c91) (w 0x216c41e82bd0006 0x169c01e87430dea 0x1bc2564003808a 0x276342864a807b)) (q (w 0xaf634982e10e29 0xb8629b810f1895 0x9cc48d88c50c9a 0x1ee41918c8c860f) (w 0xeb639e86f510ca 0x32aa05cc51b0171 0x145c25644b5868a 0x2e416087bb0b67))) (q (q (w 0xec3b487cd010a 0x194c3bd877f0082 0x58c0b280cf01e2 0x16a42d68351075a) (w 0xc1c43287770f26 0x204467a885b107a 0x16c439e86f510c6 0xa2415882df0b4e)) (q (w 0x1eec25889bc8077 0x12b4581851708fa 0x3c4329877b0082 0x58c0b280e1019e) (w 0xac4144803b047e 0x1e4c2d485ad06a2 0x216c41e830710ca 0x1bd4431881119ea))))) (q (q (q (q (w 0xee2d385b10e7a 0x189a042c0cf0ca5 0x12dc2f381f709f6 0x2e611f875718ce) (w 0x2d520fbc03508e9 0x104c22642b1810a 0x1c4422642c18792 0xd4415843ad86e6)) (q (w 0x33145a08613060e 0x1ee43c98323108a 0xc1e28d84ae8563 0x33d401d86e90561) (w 0x216c431883d1022 0x1cf42d886f510ca 0xe02285a70006 0x13a401dc67f0da9))) (q (q (w 0x6424b84870ca2 0x20640208085100e 0x186c28b816302ca 0x1bc25784ab0a2a) (w 0x1e4c40884b108fa 0x23644328863021e 0x16a42d886f51372 0xc8c1a8873d0b5a)) (q (w 0x27ac4cd892713ce 0x324a022c5a70006 0xa941c642b187fe 0x19145628a870d27) (w 0x1c8c371872705f2 0x2e236ac3450e02 0x1bc0b280cf01d2 0x2e64cd892713ce)))) (q (q (q (w 0x12b43d185170f75 0x17c0208cc5051a 0x16bc5a080b90002 0x296415888d90b56) (w 0x1fec3c987a11022 0xca437a886510c6 0x279c1a88743064a 0x1a6c14840b99336)) (q (w 0x335468880310e56 0x25a405c898107e6 0x91465d40b98b4e 0x11322d7c53707fe) (w 0x3a40dd875319fa 0x16bc46c806f02ca 0x48c08e812711f6 0x21943fd87931682))) (q (q (w 0xc9419486f51122 0x249c4f38743065a 0x26020ddc5a71336 0x169c05c81bb148e) (w 0x331464281648173 0x2cba0ddc79300be 0x2e44dc45af80be 0x107c19b40b993de)) (q (w 0x23ec44883ff0e56 0x89c11e88d91302 0x2e410c8233047e 0x24a42d3804513de) (w 0x11600189eb13d2 0x14642558ced0905 0x14dc2b8848b00de 0x4645a040b99372)))))) (q (q (q (q (q (w 0xa346628756866f 0x58c0b28ced019e 0x200c03784ab0f4a 0xcdc2b880b90916) (w 0x1e4c4cd892706a2 0xada146c9b90a6e 0x8fc146441f803e 0x218c40888650652)) (q (w 0x18a42ee87430dea 0x1bd44318a590c46 0x2d0a146c743047e 0x1bd44328793066e) (w 0x1cf468c89ee8ea3 0x26044b4838f0ea2 0x2e640180b88ea3 0x208c4f2849f0ae1))) (q (q (w 0x236415b8c65053a 0x1940b28c6b003e 0x266c49387570032 0x23ec08e81190b5e) (w 0x14dc08c80b90246 0x18a45a085dd1372 0x1ee44088a590c46 0x1bd443288630f26)) (q (w 0x2e6191828d0ea2 0x2c00a80111045 0x2cd43ec850d0ea3 0x1a6434d85bb084e) (w 0x27bc1f98a61147a 0x1da64f489290e7a 0x89c46c8ce111f5 0x1da405c82190466)))) (q (q (q (w 0x26044f583231372 0xe0018045051a 0x1d42022c2e310b9 0x2cd43ec850d0bfa) (w 0x298434c869b084e 0x24a439e89ef07e6 0x7c421040b993d2 0x1da628b8626851b)) (q (w 0x1e6c3b087e9051a 0x1ee4631886314b2 0x1fec228844f0756 0xa363a186f510ca) (w 0xa343b5c30916f9 0x21943fd844f0f72 0x1e4c5a087430dea 0x21943fd845107ae))) (q (q (w 0x1922146c7430dea 0xa344de88dd05c2 0x16b42d485b10e22 0x114442d883d0b4e) (w 0x1d0c37a88650ff6 0xad46628362851b 0x1fb43b087ad0506 0x10843dc8c630fd2)) (q (w 0x1fec22784510756 0xd8e3a186f510ca 0x1c4614480650575 0x218c4088cf50519) (w 0x31f2146c7430dea 0x1f8c3a983e101c6 0xaea071c74f0f86 0x38c14183e180de))))) (q (q (q (q (w 0x318c3c98363195e 0x1fec228844f0756 0x1bd443287b90e22 0x33bc66140e38e86) (w 0xd8e0ac809d04fe 0x1fec22787b90ed5 0xeae3a186f510ca 0xd8c1d58cf501c5)) (q (w 0x1e4c2228351051a 0x218c408885b107a 0x21943fd84510786 0x113c64d87430dea) (w 0x1d0c37a88650ff6 0xfc04240e38006 0x318c15c816302ca 0x33d41b1c06f051b))) (q (q (w 0x1e4c3dc88110e22 0x1bd41d5c86510c6 0x1d861a8873d0b62 0x1b523b5cc9512f5) (w 0x33da3b7c9871226 0x5143b5854f0abe 0x25ec29b876f029a 0x1d1c15c476b931a)) (q (w 0x58c14a878f0edf 0xe3c08c83850ef7 0x12d61a2876b096a 0x26344bd82b11199) (w 0x5943da82ba8563 0x2c24070827f0ed7 0x343c1c7877f99ce 0x324a3c1c06f0562)))) (q (q (q (w 0x232c4b189751a1e 0x218a3c1c78312ba 0x306458447999022 0xaec13f80d106fa) (w 0x261c489898d0b4e 0x46436a40d180de 0x3443db879102c6 0x25ec29b806f096a)) (q (w 0x169c4c68913130e 0x24fc5d140d18ec2 0x10a43bf86d587e6 0x3441c7806f096a) (w 0x1d8416187610b4e 0x1992068c0e30006 0x291c4e240e38d52 0x34637480d08ec3))) (q (q (w 0x59415d80e10c2d 0x1ec441e864c8c2f 0x6d23d0c2bb0eff 0xb8425747a3848e) (w 0x8fc513897b00de 0x14dc087855285c3 0x222c19e87548f4b 0x11f41f887a51382)) (q (w 0x1bd44318811095e 0x46430385708eab 0x14dc2a980e102c2 0x1e4c3aa88d31186) (w 0x12b424584af08fa 0x218c40882e100de 0x8cc113823d0c36 0x187437a88650b4e))))))) (q (q (q (q (q (q (w 0x2fa466140d181a2 0x7de13b81f685c3 0x114430dca8b0de9 0x1ee4146461d8e86) (w 0x1bd443287558f26 0x18744bb82b10e7a 0x9fc1448cc30786 0x43c3d2847d0f42)) (q (w 0xa323d3c35102b2 0x1e4c3dc87ad8e22 0x1f1e3a186f510ca 0x23323e5c98f12f6) (w 0x1f2c3d388cf0f8e 0x1e9e001835100de 0x188c63081f118d1 0x113c0b18c6319ea))) (q (q (w 0x1e4c3dc881114b2 0x1bd443288630ff6 0x185a3e3c06f0e86 0x185e0ac87930f72) (w 0x1bd439e8a3d1319 0x6fa3e5c61710ca 0x12dc3b385970106 0x145c28d8afb0eae)) (q (w 0xfc06782830a32 0xaec15c86290c46 0x29640b181650e22 0x218c3c987b90f3a) (w 0x1d9e03786f510ca 0x298c3e6c9871949 0x1ac455e86030bfa 0x1d9c39e898d158a)))) (q (q (q (w 0x244c4c387cb0786 0x25dc4888989130a 0xc3d3806f0f8e 0x1ba43c147a781a2) (w 0xd441d586f50e7a 0x1cf43b043ab888a 0x1e0e24585708ec3 0x1774258847d0956)) (q (w 0x58c31180e10232 0x1e4c4088a5902ca 0x1bc37a886510c6 0x1b6c52647cb8a6e) (w 0x16641b68d27120e 0xb0c3d0812304fe 0x3842588ce708fa 0x1666222816502c6))) (q (q (w 0x1ba43728c7f198d 0x1e3c3a382bb04fe 0x331a2ccc4450b32 0x19fc32886e9096a) (w 0x109c19986b11602 0x1b54504893f140a 0x1cf42cc83f307de 0x1e9c03784450f96)) (q (w 0x15aa25ac00301a2 0x9fc2ee836d0dc2 0xaec31180e10232 0x1ee452c816502c6) (w 0x219443183c30f26 0x1d8403786f50ece 0x246c4c789bd0b1e 0x18340ac83ab096a))))) (q (q (q (q (w 0xeae3d380d10006 0x12d63a1873d1319 0x4640918b430585 0x288438b4599888a) (w 0x1bd41e1885b0dab 0xac4087873d05c2 0x8fc0ac8a2712f6 0x220a158c2190466)) (q (w 0x31ec1ef8971067a 0x8643748c9708c6 0xa5411e8227047e 0x1bd443287b90572) (w 0x14dc65d446380de 0x343c51e89c511ca 0xeac23182b08ec3 0x1d823d0c00301a2))) (q (q (w 0x34415887a10e7a 0xac61d582330432 0x113a1d5c3d90c39 0x26143b347618832) (w 0x185c14683c30f8e 0x3441a8806f19ea 0x318c43188110f26 0x1bd443287b90e22)) (q (w 0x1a1432447678006 0x33d43748c688f43 0x1bc4318c631022 0x1e9e37a88650f72) (w 0x48c5a1896d096d 0x33c3ab87a70bc2 0xae41468119007e 0x33d428c816302ca)))) (q (q (q (w 0x188c27c876700de 0x296463187110c52 0x218c3c987b91022 0xc1a886f510ca) (w 0x139c2ec40d181a2 0x1abc55e47678aa2 0x1f343e3c6030f4f 0x25ec4c485cd0b76)) (q (w 0xaaa3e5c743096a 0xf7c483814d180e 0xd141c78c6f060a 0x1fac1618c7b0ca2) (w 0x1dec5ef43058dd2 0x16661c783450b32 0xc142cc86e90585 0x1d0c39e806f0f96))) (q (q (w 0x346158800301a2 0x32fa161c6e91a45 0x139c01b459987fa 0x209c3e6805d04fe) (w 0x72c0e782b9056a 0xa5402880a70b3e 0x10fc1ef82150422 0xec44778c650296)) (q (w 0x72e374895c806f 0x289c1138219006e 0x1ee411e823f110a 0xb6a01bc6f510ca) (w 0xcec19a83df9752 0xac400180368ef7 0x1cf4161403781a2 0x344113823f006e)))))) (q (q (q (q (q (w 0xdc23180d0806f 0x1cf418242b18006 0x344113823f0562 0x73c0634037806e) (w 0x443028523041e 0x31a068c1490146 0xe32158c0a70a46 0x185a161c119052a)) (q (w 0x219430e83c300de 0x1d0c001823f0dea 0x11a2001c0371302 0x10cc1238c310672) (w 0x2d0c3748968860b 0x21943c98b410232 0x2e64f580b90dea 0x118e24b88071031))) (q (q (w 0x22441f8833d1951 0x89c11e88d911f6 0xc05c82190466 0xe33b803713d6) (w 0x187467185ab0e2d 0x1d5c1e1884f096e 0x9fc1448cc3010a 0x13dc28c86490c9a)) (q (w 0x11f425584af0082 0x264c48f83510aaa 0x216c510883d139a 0x1d0c37a88631022) (w 0x33c070867312fa 0x1bc0b18165136a 0x1e4c30681590b1a 0x25f43a186f510ca)))) (q (q (q (w 0xde00189c90ce6 0x4b205cc6b11589 0x296431183250652 0x19cc3a186f510c6) (w 0xc245598cc2892f 0xf5c46a812d021e 0x187422783ab0786 0xca43e1412d892e)) (q (w 0xa943304309864a 0x56409643ab8d5a 0x1ee43fd891f06a2 0x218c52c862310ca) (w 0x19cc4be87430dea 0x122c3578c16825b 0x1784255800b11ee 0x1544162847d090e))) (q (q (w 0x59407080cf01d2 0x1634037851902c6 0x247c4e7860d02b2 0x13e42ee89cd1326) (w 0x21fc28d888d0a2a 0x17442e685bb11aa 0x273c4e8812d13aa 0x204443287931242)) (q (w 0x169c31185dd0c52 0x1bd44318a59006e 0x2724339897d0e86 0xde00189b50006) (w 0x2d0c096c6e912c9 0x1e4c03781630232 0x272433986f510ca 0xce461842c58e7a))))) (q (q (q (q (w 0x20ba24bc42d19f6 0x273c00a800b0022 0x185e2138c3089ef 0x1f2e4e789211581) (w 0x166c27b86af0e69 0x298421384ed0f96 0xfcc52387010b32 0x273c4e882c513aa)) (q (w 0xde00180371242 0x22341f8833d1999 0x8f446a897d11ee 0xdc119823f044e) (w 0x184a001c00313a2 0x6ec661865304fe 0x202c41e835102b2 0x1e4c0b18165019e))) (q (q (w 0x13d425140379026 0xe3441582a3054a 0xfa4226843d03e2 0x4642b880370786) (w 0x204c3fd879302c6 0x1d042ee860f095e 0x16a42d685b1068a 0x2cc06242c580de)) (q (w 0x1f2e006807709eb 0x12f444c8245036a 0xb2416682eb0972 0xa4424385150a36) (w 0x30fc01a84af03ca 0x5641708cc3006e 0xd144f689ad1272 0x1bc3d2847d12e6)))) (q (q (q (w 0x169c2d888e3021e 0xde00189c313a6 0x1f863138ab5095d 0x58c15782c3056d) (w 0xb043fa878d0f66 0x52c1228bfe855f 0x1e6c15789050c0e 0x24e419683291132)) (q (w 0x27fc25b843d05fe 0x1ecc3d642af935a 0xb0e22887f50f1a 0xb1415785170fc1) (w 0x28044ff89391276 0xd144c58741135a 0x11f42d485ad12e6 0x43c29b806f0f4a))) (q (q (w 0x274c2d385b111c6 0xf0c1f482c31386 0x16c4471806f006e 0x26b4500893b06a2) (w 0xc4c5874113da 0x33b406780f0806f 0x1bc585816302ca 0x20e43c98351036e)) (q (w 0x288467883090f02 0x27fc3a086291062 0xf6438b42af9272 0x288415788e3058b) (w 0xabe3a086291062 0x20ac678886b0581 0x307458f42ff8f36 0xbf23d6cc3f0196)))))))) (q (q (q (q (q (q (q (w 0xb6c4a3808b0d3a 0x68405280a70f5a 0x914108838d042a 0x1784482814b087e) (w 0x56428c82ff0b22 0x28044ff89391276 0x274c3a08a07135a 0xc9419185dd068a)) (q (w 0xc19688990652 0xc223d6c4f90a2a 0x7b41d785e91036 0x1fec3ce844d037e) (w 0x1a4426a871d10e6 0xebe1ec84f90966 0x33c07481bb18cd 0x21cc3c9816302ca))) (q (q (w 0xbfc2f0871700de 0x1eb447183d9075e 0xc9419482af09f2 0x27b44d689ff1272) (w 0xc4b983450e82 0x1c441ec83628377 0x1e4c3dc836388a2 0xd4431488390ff6)) (q (w 0x10821d7c741135a 0xcec65b44218fda 0x251c16d80870d3a 0x29405381a1135e) (w 0x164410a82110146 0x31940a5843f048a 0x27fc49d89051056 0x17744e989ad1402)))) (q (q (q (w 0x1e6c3fa87608967 0xb0c1e483d71912 0x26b44ff893906a2 0x1d040db84b30bc2) (w 0x25cc1d784f9068a 0x114464487f48967 0x226425988e307b2 0xebc03785190a36)) (q (w 0x1d0450389ed0376 0x6ee0018973068a 0x30421d7c2af075d 0x1bc2259c3e9048a) (w 0x20c25187650ca2 0x238c2ec81bf0972 0x14dc25885710966 0x104255847d1386))) (q (q (w 0xadc1448c670072 0x58c0b28295019e 0x1e74406838d06ca 0x10fc52b87930f72) (w 0x2414439886f0296 0x16442f085970e2e 0x2264037851905fe 0x183419683250652)) (q (w 0x28044ff89391276 0x274c3a0870b135a 0xf0c2ee8973068a 0x1fca0dfc3af09f2) (w 0x6fc1d7c4510daa 0xc4f681bb0786 0x1d0457441bb8e82 0x3c41448612837f))))) (q (q (q (q (w 0x1bc0b18165019e 0xc243c081bf07b2 0x1e4c4ff893906a2 0x2884678883d1072) (w 0x27b40dd86231062 0x1ee41b187410006 0x188c41c87fb0f26 0x27b44d683510376)) (q (w 0xae20ddc0030e82 0x6ea0dfc44f155e 0xde001898b006e 0xa2466f83ad056d) (w 0x16bc0b18165010a 0x1fec3c987b9107a 0x1bc25788131016 0x270c47187a508fa))) (q (q (w 0xd442d385b10c1e 0x6ee3a089ad1272 0x2bea1b1c3d91445 0x4741b987bf0f0a) (w 0x11342d781630822 0x21cc3fd87930f72 0x2c7c06543738e2e 0x330c2e780d1187e)) (q (w 0xb86122810f05c2 0xf0c1ec88e31386 0x16442f0890506e6 0x145427c851905fe) (w 0xca444c806f055e 0x24e4191832d064a 0x281c4d68a0113fe 0xdc0dd81590e82)))) (q (q (q (w 0xc4f689d31316 0x1ee43a5828c86e7 0x2c2c41c84810f26 0x6fa146c06f0c52) (w 0xb821d6c297082a 0x178448289c30ef6 0x238c1d682ff0b22 0x22641e183d907ae)) (q (w 0x13e428c851b075e 0xdcc037828d0a2a 0x24e449d83510376 0x274c4d68a0113fe) (w 0x262c3a089ed140e 0x56401b8371074e 0x4740ce41bb8006 0x1de43c681630246))) (q (q (w 0x104422687f10fea 0xf5c3e1419d8792 0x67418483ad0586 0x145c3e084b70f2e) (w 0x12c423e806f0fc2 0x16a44e188e3021e 0xd442d385b10b5a 0x1d044d689ff1272)) (q (w 0x4740cd87de833b 0x145c0b187c10246 0xd8c3be879500de 0x27fc49c82af0612) (w 0x33c441c8793135a 0x1d0431188311442 0x326c227419b833a 0x188c41c87fb0336)))))) (q (q (q (q (q (w 0x274c4f681bb033a 0xdc001898b0e82 0xde00189ed0cea 0x1c042cc8a870e6d) (w 0x67629b85708337 0x2a1c59a80b91905 0x282c500893b0b32 0x6ee56283de8173)) (q (w 0x1a6436884e10e45 0x17f4301830f128e 0x6ec3588abd0e6a 0x280449d87010b32) (w 0x1fd422642af9416 0xe9c15742c38f1a 0x217c0b240b98172 0x56401b80b8855f))) (q (q (w 0xde0018a0713a6 0xa9405cc67f16ed 0x1cb45d68b1108c2 0x17f43018c01128e) (w 0x125c5fc8bdf029a 0xd141c7842d1686 0x2c8a170ca011276 0x241417fc4af0246)) (q (w 0xfc43d28ccd08fa 0x169c2d8860f11c6 0x146c28c865a86c7 0x20cc02286970c52) (w 0x1e243c68a210fb6 0x17842f381630f16 0x1bb44fb43738246 0x1ce41d7c6a9075b)))) (q (q (q (w 0x12ce48283df8866 0x11144d689ff06e6 0xdce2ee8a0700de 0xaa41ba866717e9) (w 0x1ccc39c86d7081e 0x12b42458571075e 0x1e243c787db101e 0x19d4503812302c6)) (q (w 0x185425985dd00de 0x19d429b836306e6 0xb844b9806f13da 0x270c19185dd140e) (w 0x1a3c68089f68553 0x18a4389829d0a2a 0x28843a388330572 0x58c3c5878f0f1a))) (q (q (w 0xa6c23f846286c7 0xae425784ad053a 0x58c3c78747101e 0x19d409185e10bce) (w 0x183c1b1437380de 0x241409183730c2a 0xaa41d787390866 0x27b433a89ad13fe)) (q (w 0xce4170897300de 0x28044e985dd0c2e 0xc50380371276 0xaa42cc8a0a8553) (w 0x280449d85dd0c2e 0xaa60018a07006e 0x146c3c7880f095d 0x974091889902c6))))) (q (q (q (q (w 0x333465d847d120a 0x238c29b83f10f4a 0xd8e2d385b11386 0xfc412e85cf1975) (w 0xb8c16f864a86e7 0x6643de42df907a 0xcbc20d87c903ea 0x145c28c82df19ba)) (q (w 0x20cc06986210a36 0x1e2c3c4878d0f3e 0xf7a069c12302c6 0xd8c06989050c0e) (w 0x26b44ff89390646 0x1bc4f68675088a 0x34e50382e112e6 0xce419984271835))) (q (q (w 0x251c24c86668333 0x1ccc34e86d70e0e 0xcbe500893b0c2e 0x157436c854d1385) (w 0x13b4213873517de 0x180c4a3869d09d2 0x27dc368832f0bfa 0x188414a829d0a2a)) (q (w 0x1e343a388330572 0x19d41d781990f1e 0x1ce2197c93b1402 0x48c48286070866) (w 0x6641b1832f02c6 0x280449d80d3075e 0x25cc03789ed0cea 0x320a069ca0705c2)))) (q (q (q (w 0x282c1f98599084e 0x280449d82a901a6 0xdc0018a0713a6 0x34e24084aa806f) (w 0xaa61f8810f19cd 0x32f2170c00d0165 0xfc429b8cbb06e6 0x130404380c6865f)) (q (w 0x16f406880a70a46 0x14dc65d832f06e6 0x31941f88a011276 0x241444c89c3067a) (w 0x89c11e88e31316 0xdc10c8233047e 0xe00189d3140e 0x30c201bc39318ad))) (q (q (w 0x3461f483fb087a 0x1544197c4e7090d 0x1c07e83638a9e 0x176412280c286e7) (w 0xebe26180a70a46 0xe14358814d0555 0xf7e1a28739142a 0x184220dcbbb02c9)) (q (w 0x20943c68b1d0fea 0x4640a6814502c6 0x34465982b688c7 0x143c781150e8e) (w 0xa541558165001a 0x118c590838901c2 0x103c21e8a870e82 0x5640cd83df138a))))))) (q (q (q (q (w 0x315c48e89bf068a 0x3465b786790726 0xe4c5848b1d0521 0x34633a80d087bf) (w 0x34606880371371 0x2b14231c69b0e49 0x15c0a744b385b6 0xdcc26ac56b0ad2)) (q (w 0x258c2cbc5370aea 0xc03780d102b2 0x154423e84aa8bd3 0x11dc3c78111101e) (w 0x4640a4848b02c6 0x15d41b9856b0ad2 0x17a44b186118a6e 0x3444b4890f0cea))) (q (q (w 0x2b22068c00300de 0x25ea2f4c74719b6 0xc068895d006e 0x1d3439786e281a3) (w 0x19e42ad855f0c8a 0xe4c1a28b6f0df6 0x184e01b855b937e 0x1c044198ae112e9)) (q (w 0xd7c0b286e30f1a 0x15342a885a701c2 0x289400881f68c2b 0x2ba232dc10f06da) (w 0x196c4658c2f0b62 0x25bc3718709036a 0x121a32dc7410e16 0x29844ba46978016)))) (q (q (w 0x153c1af83650cb6 0x185434b84e909ce 0x315c57886790c8a 0x25bc2ee85fd0c06) (w 0x257429b857506e6 0x1544273869686bf 0x181c1af46158a9e 0xc068861312c6)) (q (w 0x24b430840d180de 0x1ce42078375053a 0x19a433c84a30d5e 0x165c0a4856915e2) (w 0x1e243ed815906e2 0x15d42b5811902c6 0x1b5c330435f8a6e 0x196e33c86a90e66)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1116992219900461081),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(27,1121514519010926773),(29,9150670557827942711472),(30,1477237857751449625),(34,14020102025497213804589),(66,163423802475829896913564516356),(74,544755581855044992760196268165),(78,1603340298196131876),(88,113260906021007),(92,9150670558927454314672),(104,4888593086732062785442823906000921),(105,12101532542244747280389),(113,1085495069048881318),(150,117659958976598),(169,64684320494382596098285716),(174,12654610563498200170504),(202,17613853160286055090968586459025743899),(203,154489974628456),(204,8892402628895131967650),(205,76473450475233194181828770),(206,999917329072046230),(210,9224371956933029240979),(221,76473191995613640287158434),(223,316944084526723309882686308360),(225,837758051981418645),(229,105565331071040),(249,1135012121739755550),(251,108312969494662),(259,552184128157874140629813043340),(326,95790654912241611397813879774004495516898918888898585),(328,11544076420),(329,12080947332),(332,2150190453584585897408795909439492),(336,10847144912193109417990),(340,959372835784401053),(341,126455515504774),(342,126456052375686),(343,1445673074249859080),(344,72845418376549429549342860),(350,14020102025497817784365),(352,96718788498638895130607647),(353,10367646665915360575520),(354,14020102025497213935645),(355,14794766160564486242338),(367,1878058225996537901),(368,927837191354343567),(383,257515709196756299360782983176),(386,72845971855448227865419933),(387,12101532540045589880840),(388,14905446628855839596578),(407,14832672900),(411,153941761589273),(417,72544367589844177684529296),(423,837769598330101906),(431,41377109979230351661344451583677767688),(433,972894631594459268),(441,972894631594729619),(469,8892375605650314944687),(470,136354877866039),(471,41875570482603268438297033363745243272),(472,1004420927289032734),(486,162734700519449),(495,1121499673590669484),(496,1333122667527831577),(500,8633927506343123763357),(515,1135012671898681500),(517,1135011022027219100),(518,100067236438150),(525,1607802660835196936),(527,10920940886889431367685),(528,14757679017633627095070),(530,8633945526239057166495),(531,1053948428495978658),(554,76473192036150985406824608),(561,1139548160852983981),(567,80273342496835),(570,887298196832829572),(571,896305396087570564),(572,950348591616016516),(573,124804368744580),(577,1459221259950268420),(579,13691822212),(580,14228693124),(587,8892330548760434614434),(592,117661570228358),(593,126457663250566),(594,126458200121478),(600,990910129817288852),(601,626473226634512921529914081442),(602,1135012667871666273),(603,15053020595190753755202),(605,923326993851793540),(608,932334193106534532),(611,986377388634980484),(613,119860593524899),(618,549710667370013839713662861458),(634,4219251282054889266484086431613062),(635,981902380337037398),(639,132506655113406),(672,7969862734086948462728),(685,75264524606075122761523381),(714,1004420926617862174),(715,616561242880167307302403293336),(716,139104395632813),(727,1261038134381191175),(729,12101532540046328512520),(756,1052324295777167808211471089672),(776,338958127891383222976709701565099526004744),(777,9187564038827529396405),(778,70730204200766575679750292),(779,8892384607899552678050),(781,176480207183976),(782,36573843402994766131363872),(802,15705358563),(809,163423802475829895813851561988),(813,1121528813870366886),(824,98964167532596),(841,8523251546600273993878),(842,1639370194458083372),(843,1053962173398220997),(848,138554573168844),(849,138554573168812),(850,131957301805228),(851,138554371571884),(860,1080995317645164718),(871,8191322758108935544991),(874,1878071421747036220),(894,1121523865061073049),(911,162734700519432),(930,14351864145614343290884),(931,3481897),(932,14499438098204019703812),(934,1121500773102297238),(935,14352044302795457003554),(936,1053962173398220900),(937,14942159955973048942596),(938,71946574805881154386999395776796360708),(939,15089733908562725355524),(940,7748447747163028619411),(941,229252201357332),(942,3514653),(943,3547445),(945,28412966809682178847457288),(947,5111721884059016084216892993274004),(948,12987084341976450588704),(949,31433842359558615108583432),(950,9998612718994336612418),(951,1914087019458641928),(952,84122639171612),(953,3481873),(954,3514641),(955,3547409),(959,1337626270712234020),(960,3318037),(961,999917328870326343),(963,139104060145843),(966,3449113),(968,3514649),(969,3547417),(972,3088713),(973,2150158270771006118241827568320546),(974,3547421),(975,3383583),(976,1603340298196131908),(977,65893578449967793822720146),(978,8117535783463230546077),(979,139104395968719),(981,3252519),(985,3449129),(986,2433305),(988,3547433),(989,14352044320389790793794),(991,14610298719827390726178),(992,14942340130748496445506),(993,14905446625006743552034),(994,15089914065743839068194),(995,139104395911375),(997,34564106502593652871069165094060523652),(998,981897982156210240),(999,1711438235534450780),(1000,154485410668564),(1001,3449141),(1004,16980361406),(1005,3383607),(1006,3547447),(1008,316944085707459063382372777992),(1015,129202415255684),(1021,3547457),(1023,3252549),(1024,3318085),(1030,3449161),(1031,3481929),(1032,3514697),(1034,3318097),(1036,14610298737421724516418),(1038,80273342496803),(1039,80273342496875),(1040,3383639),(1041,80273342496868),(1042,116558031536260),(1043,864771401797632064),(1044,1134987379439861884),(1045,262472003637517751443241058334),(1046,131951194325124),(1047,963850593599782998),(1050,38689205310385337116393489),(1051,819735405523927094),(1054,3416421),(1055,3481957),(1060,1035908187637710950),(1064,684627416702812184),(1065,1008886589873487968),(1066,810728206269186100),(1067,657604719426961424),(1075,70730683699002957085638806),(1076,120960977666261),(1078,169331569106964),(1082,76473450434697501013721236),(1092,13134568226422339960885),(1110,169331569164341),(1128,1134992872366907445),(1145,711649014467035166),(1162,828761849185075337),(1164,229254952878133),(1187,1117012568181407864),(1200,1878060425221546020),(1212,7268841412844082880644),(1224,1053966022829768839),(1226,1139548160584810669),(1228,1139548160786137292),(1230,9335133486168378351764),(1232,9335133488917157421204),(1234,76171587766038935874273428),(1235,70728949673531531723030678),(1237,13909421528067594485792),(1239,1116972980930379896),(1241,9335052405979909374110),(1286,96718788228420168440864797),(1287,2892057),(1288,316941969976585239748640145416),(1289,828761848849604741),(1290,855785096552554646),(1291,6383316631413488566420),(1292,3579060201952221798408),(1293,12618009843414641926169),(1294,972895731106570438),(1295,2547993),(1296,3416445),(1299,864776896871931929),(1300,15973728467),(1301,14228070505),(1302,544759509646406076895413289100),(1303,67103020796438582157107354),(1304,1130524467246309524),(1305,9335115471769868869780),(1306,16980476124),(1307,972895731106177177),(1308,56826191963905616159858828),(1309,1387141674135953433),(1310,16980345020),(1311,8117540287063797440665),(1312,9150310206077084893214),(1313,38690238328053464985731104),(1314,53199193175658590463164552),(1315,139102986444981),(1316,139102986346669),(1317,7969804170244596858910),(1319,137455128600766),(1320,1139543212379611319),(1322,828762947891486870),(1323,828762948696793238),(1324,3514721),(1325,2892097),(1326,2629941),(1327,58035228545009892223819799),(1328,16980476092),(1330,1085498914319466658),(1331,959370087072440467),(1332,869295894964723865),(1333,990910679707459732),(1334,1139548159443640477),(1336,76473192157747075364536482),(1337,11806776465076047446048),(1338,86321931657268),(1339,846777897297813652),(1340,316941969976531214697536815136),(1341,1053947328648847525),(1342,3416373),(1343,1139543210634739869),(1344,3468379737510031597590),(1345,139102516584605),(1346,9334881264245931221140),(1347,1053947328447479970),(1348,38688024574642833754193952),(1350,950360688727212182),(1351,9335052421375286984858),(1352,9335065933273479381197),(1353,139103322153148),(1354,1013428677374107801),(1355,1139548159779184797),(1356,70730462455180858096132256),(1357,703187724824897537175839735820),(1358,101166009729078),(1359,8892402627794479456421),(1360,9334921797191997825177),(1361,4722929486152937480217),(1362,9224389965831699079317),(1363,1121498015665127448),(1364,2531625),(1365,7969822186296669437973),(1366,116557896753201),(1367,2629929),(1368,5829855727766254919704),(1371,316944085707459063382506995720),(1372,136904701436071),(1373,1445725857519599676),(1374,16980492510),(1375,83572547584009),(1377,1711498159119638620),(1378,9335106447525834768546),(1379,38690238350586307737518112),(1380,1121496924677243028),(1381,1139531116677685405),(1382,62871706505693199774892168),(1383,9335106447525364908189),(1384,1603338648727093301),(1385,1126024165750956215),(1386,10920940921526195453990),(1387,810733703222796349),(1388,195719848296501),(1389,596757828217272723707608170653),(1390,13023977812529536008224),(1391,316941969976585257893065359392),(1393,38688024583653881635176480),(1394,38688024583653881635143700),(1395,72846562326915467196104877),(1396,38690238350587408054452256),(1397,1085498367650955437),(1398,1121523865531113671),(1399,138000387637410),(1400,136904768676053),(1401,76171219038350535755956428),(1402,368944820912362729297838022664),(1403,70729281719427357939589277),(1404,1261090910939324424),(1405,14647012050793696116740),(1406,1873515038850056200),(1407,869298094524981415),(1408,76171219038350535755694252),(1409,1477236207812902937),(1410,67102393593621030745907350),(1411,1261025489527685137),(1412,846777897297813668),(1413,316944085707450056183118037000),(1414,1477237857080344601),(1415,1966185),(1416,8633945525140149616802),(1418,75566055071195379098968221),(1419,990912328638914717),(1420,2531609),(1421,2924873),(1422,1121499673590669445),(1424,828761849185280148),(1425,1481701871268839432),(1426,1121499673590669476),(1427,316941969902744220258273493000),(1428,137454926962871),(1429,1540314091997552710),(1430,130856582103199),(1432,9224227824150620070042),(1433,1261089811427696662),(1434,16980492478),(1435,9187442420738211446838),(1436,6715326459403781218327),(1437,154484940767252),(1438,1080949676032860181),(1439,972894631594008597),(1440,153933775577110),(1441,106115154485398),(1442,10330415389651463372805),(1443,1333121018595950600),(1444,66497856775239681491239059),(1445,62870636653085369849487502),(1446,84930433299070833855250452),(1447,72845455256526777146785932),(1448,990909030104334357),(1449,1333121018595950617),(1450,153933775577108),(1451,64383048328718116948459667),(1452,235299515310100),(1453,1121515616307716148),(1454,7674552683927042113669),(1455,1121523864859771033),(1456,9335025395928627650708),(1457,66499000599473590939918484),(1458,999917878962200726),(1459,9298023808193998979227),(1460,11806492703664571154449),(1461,623979815286658158755778363540),(1462,136904768659609),(1463,136904768413877),(1464,972895731307806868),(1465,9187334333253817720985),(1466,1121523864859844761),(1467,1085498367650930864),(1468,113260906135695),(1469,31433842368565814363324424),(1470,1333122667527847961),(1471,1121520014622883892),(1472,963859941059395735),(1473,579414276066945884368210755729),(1474,70729281737446154495590545),(1475,136904298913976),(1476,76473192036147686670614688),(1477,62870636662092569238446216),(1478,136904298897592),(1479,136905372786872),(1480,963857191877664901),(1481,66497856833787026402869393),(1482,8818597636552047034530),(1483,8302007728900404797638),(1484,1013428127954141332),(1485,1013430327178879174),(1486,972895730301067411),(1487,58337607600939421320609940),(1488,1126023616330735799),(1490,8633945525139679756445),(1491,137454054523039),(1492,103366643876021),(1493,896317493198864519),(1495,569517707998579925213238411417),(1496,995397782700515474),(1497,65288783413198209519108231),(1498,65288783476258500376731781),(1499,8892199942722040488096),(1500,579414275845580449135289696413),(1502,596757828217290738655873466527),(1503,8892344075504450134176),(1504,8302007728900270194847),(1505,968375087236669593),(1506,8892344072205848141984),(1507,69520245219352135872159897),(1508,75566460949090301214384306),(1509,136904835915988),(1510,4726373431238916359465472586301593),(1511,1121528813870317752),(1512,7121271975400583848096),(1513,589330187981560440958701789329),(1514,70729281737446154495582353),(1515,596757828217290738657282769056),(1516,8523251547150365376687),(1517,579414275993158909172884177041),(1518,75564874335441879479607453),(1519,869295895434641574),(1520,1013431976379195542),(1521,846777897163235461),(1522,66497856896837421320347796),(1523,1117016417209884792),(1525,7969952822025031950489),(1526,15973769406),(1527,1071983718196297894),(1528,968391031027835033),(1529,8744770121815262077088),(1531,1013428677844189334),(1532,596757828217272723708883255456),(1533,8523224525002509566087),(1534,579414275845580451885008306336),(1535,67102393539577835217404049),(1536,619042864433913429815664590982),(1537,9298023808193663434908),(1538,8818399452329718202543),(1539,1139511873076871343),(1540,828762948898250902),(1541,1013428677844287638),(1542,963870386419851397),(1543,131951059542065),(1545,70728949673533180990472342),(1546,100617461948569),(1548,76473192018133288295506082),(1550,6494006103054195196039),(1551,579423947584183263095757750431),(1552,7010591510958326341767),(1553,9335065929974743187604),(1554,9335106449725394895010),(1555,8892344075504718643407),(1556,15973466291),(1557,7969952822021810364549),(1558,13909421528067594387488),(1559,9297978754048064987190),(1560,1085489568739066018),(1561,9298194926832661831741),(1562,16779034687),(1563,1135039056150732865),(1564,1085491220020134095),(1565,8892199939423304261792),(1566,8634076121282402074783),(1567,1351821),(1568,9335133488917157421266),(1569,1139540462392541341),(1570,869295894964854944),(1571,7121271975400449630368),(1572,626468389160121850305187152017),(1574,3732416506929978754610264835981447),(1575,972895731106496535),(1576,6936804533563976491141),(1577,66497856883338167377436820),(1578,131957301944485),(1579,136903627808952),(1580,1139531664621764789),(1581,119988322814686348131360772),(1582,10330320812410021150725),(1583,106390194929469984516341791),(1584,1072087508416986776078519574536),(1585,162734700625955),(1586,968373436358566035),(1587,1744450650320982405170890815881220),(1590,7121271975400583717014),(1591,968380035039142047),(1592,3088681),(1593,163286067650664),(1597,106115690315806),(1600,9150589481488167305336),(1603,139102986404027),(1605,139102650900639),(1607,887303695062114436),(1608,13691822245),(1612,15906414757),(1614,8117540287063797440669),(1615,1139548160584687804),(1616,8117540287063797440645),(1617,1002751380351690879196421210116),(1622,1711506405456699452),(1626,7932964743439010234398),(1628,1613965),(1629,66498779337639292866658461),(1631,139104395690157),(1636,139103120580767),(1642,1139516820879220900),(1646,262462633281657466569179283472),(1650,954849986112331799),(1652,139104396042462),(1655,153941627371545),(1656,14020102025497213935675),(1672,1139516820879220884),(1677,238046415101974),(1680,3088665),(1682,139104396042430),(1683,1135029716073283614),(1685,1085495069048963248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733668,get4 s2733668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197a378c6ed1375 0x1aa455c87330dae 0x290a32dc6790cb6 0x1c463a085b107b2) (w 0x11323a5c65b0de1 0x287c1ba47619576 0xd7c3a5477982c6 0xd7e068806f0006)) (q (w 0x1c7a3a5caaf0891 0x1de23bdc2730efe 0x169c57a477d8246 0x14dc2ba854d0aa2) (w 0x1e1630388f48eff 0x1dfc070844716f5 0x1e1429b85750aa2 0x29823cac5dd082e))) (q (q (w 0x128c00887978d0e 0x349c1b286790b9a 0x1d042838c5715e2 0x15443bf856d0b36) (w 0x1e1429b85750a9a 0x1e543bc81190246 0x1e5633a847d0bba 0x349c51085b10589)) (q (w 0x5944618a3d0f16 0xd94070810f0a96 0x180c62b89010c2a 0x15d429b86070bfa) (w 0x1e14162c5dd0efe 0x153a3bfc4170a97 0x152a3d6c5370aea 0xc3bf87790246)))) (q (q (q (w 0x58c2458c4e8a97 0x1edc40987911606 0x14dc2ba82b918c2 0x105c22387850cea) (w 0x154419787ac8eff 0x1e4c0b280e1065f 0x128c0028b031026 0x15b433c848b0a0e)) (q (w 0x1e1429b857515e2 0x1dfc3bc81190246 0x152e00187950a96 0x105c3bfc60711f5) (w 0x1de4091877e8f2b 0x23f22a5c54b0f2a 0x1e1457886790c0e 0x2bb4071477f882e))) (q (q (w 0x2bc23cac9bb0cf2 0x6e446d47bd8cf2 0x43c0fa844d0c46 0x18543cf87f51066) (w 0x58c4f987890f1a 0xb1457881230cf2 0x14dc2ee85fd0c06 0xa543ca877f0aea)) (q (w 0xb16001854b053a 0x19143808aa50c29 0x27cc4fc85fd0c06 0x15d462b8af10cf2) (w 0xb143a087950a6e 0xc2a58295053a 0x152e3768982858b 0xb144bd8af10cf2))))) (q (q (q (q (w 0xd7c068806f0006 0xb1620b877c81a3 0xd7e2ff86050f99 0x295a3bec79102b5) (w 0x1844481477f8296 0xdc2cb4611926e 0x1ed40b1459782b2 0x165a3e4c2b90f2b)) (q (w 0x2c3c4e0861103d2 0x165e00180d100de 0xc4e0803712e1 0x6e4311403781a2) (w 0x1fd441981f5089a 0x23843c4878d0f3e 0x105c091810f02c6 0x17f430189030c2a))) (q (q (w 0x14dc4fe85dd0c0e 0x6e600189c10aea 0x20b439385cd0021 0x180c30a811106ca) (w 0x315c50487010bfa 0x15d41b981b90e82 0x27f400189c10a6e 0x7d62d386228373)) (q (w 0xdc03781b91311 0x14b201bc59701a2 0xc7458840d18a02 0x9445ea8bd31706) (w 0x258c48e84968373 0x165e2d886228a5b 0x184619c833305b5 0x14b61ce8c570a59)))) (q (q (q (w 0x103c2198ce50ef1 0xa741f7833908ca 0x24744df89bb0c2e 0x1f8e34687328fbf) (w 0x1f9613d827706cd 0x1f7a3f1c6890fc5 0x315c37c867900de 0xc01b852d073a)) (q (w 0x315c2ad89628a5b 0x1664213455b873a 0x1f9e36d836a8fbf 0x19e462b86f10ab5) (w 0xc01b839d0df2 0x75c08a452d8a5a 0x156e308846483af 0x27023c1c1190f05))) (q (q (w 0xdc1ce87e998ae 0x189a01bc52d0006 0x30a296c165141e 0x21c01580a70a02) (w 0xd7c24387cd0ad2 0x15443d684e70b7a 0xd7e29b8575021e 0x1fae0878111002d)) (q (w 0x289c477835f1109 0x8fc10c8c57073a 0x25ea1afc23d044e 0x222a3f6c35f047e) (w 0x24744df88f50372 0x8f41af87ed073a 0xde0018037044e 0x6e61b68c3f03b9)))))) (q (q (q (q (q (w 0x27f400a80111059 0x1fb607e847686bf 0x132a3f5c0fd0fd5 0x1fc600b84770b7a) (w 0xda2322c68b0c89 0x1d0450447fd98a2 0xc7435c48039312 0x201e3ec8abd100b)) (q (w 0x11e2404cc9f14c1 0x1db405048138a7e 0x146c28b85190b22 0x122c28384ad0c16) (w 0x1aa42ee866503f2 0x1e7c40789cb0cb6 0xa5414e82970536 0x58c3bc87890f1e))) (q (q (w 0x183447b8123082e 0x1bc11f89cd1326 0xb6c21c87348143 0x164619d833515de) (w 0x120441c85b10ea9 0x1d043f08627051a 0xa3633a806f047e 0x166459a8441067d)) (q (w 0x223428d828d13aa 0x13dc5bb83230b22 0x1aa42ee86090c02 0x24844e783510cb6) (w 0x259405089cd1326 0x2864be867516de 0x79a146c6af15e5 0x1ac439a4591811a)))) (q (q (q (w 0x1db637689648eab 0x1f8601b800316de 0x205e34c85cd1469 0x272405087e11395) (w 0xdc4e880370006 0x7b43ce81bc8143 0x2ba438880e110e6 0xf643a089a50e2e)) (q (w 0x54c4d341ed8b62 0xe4c1a28ac91642 0x23540f686e28f3b 0x23dc3ce810f0a8a) (w 0x27544be8921139e 0x17a20f6c393068a 0x58c417878f0222 0x4640a38141052a))) (q (q (w 0x7b421f8a57070a 0xd141c986fb0b12 0x1bc11f860d02b2 0xdc4e4897d0cea) (w 0x110439a41ed8006 0x1bb44e545458d62 0x19140f6876c8bd3 0x28400186791396)) (q (w 0x30641ef41ed806e 0x1aec39a43df8726 0x12cc562843914c2 0xa7416288f70a8a) (w 0x1c042cc83df12ca 0x273c33c89cb03da 0x284037823f1242 0x2744001803712fa))))) (q (q (q (q (w 0xfa41b440a1806e 0xbd459241ed821e 0x1c0460c83df0e4a 0x1b841b643df8726) (w 0xe7437c47e1987e 0x211600180a11037 0x1543ce80fd02a1 0x125c5a18bdf03fe)) (q (w 0xd145fc86fb0b12 0x24844e7860d02b2 0xdc00180a1073a 0x1e7609188f68143) (w 0x1db22adcba90ab5 0x211433c89cb0142 0x156a001c003006e 0x2742050c3f30fbe))) (q (q (w 0x1cea001c0370006 0x1ac183455b8886 0x12a427e8626860f 0x1a4432448458a2e) (w 0x122c2b4469188fe 0x217627484869097 0x7e2400c8011099 0x31a42fc123082e)) (q (w 0x189a430c0c9004a 0x17f42b4486b8bce 0x48c20b837490ff 0x197c55c8660934b) (w 0x287e1e98714941f 0x195c511c5090945 0x3540058476944b 0x15342a885c10b6a)))) (q (q (q (w 0x159c2504a4380ae 0x6d2526c0570a0e 0x15f437d4a5381b6 0x29be52c886294c7) (w 0x2a2e11e851b0c4d 0x31c06480250131 0x143c02780b2804b 0x109c1f78b9e8133)) (q (w 0x2ace3178726954b 0x155255ac5850df5 0x10b422a4ab98b86 0x30943088c4688ab) (w 0x66255dcbd707ce 0x28943994ac18d52 0x2bb602684a295c3 0x2ba2579c13f0ad5))) (q (q (w 0x298257ac5b107ba 0x1ac461284650d7e 0x197415546bf966a 0x632589c0590632) (w 0x2a342b64b1f80e6 0x141c2514a8d827e 0x62a5bdc56b165f 0x2e7e038824b026a)) (q (w 0x2e8e61d842708cd 0x6325d6c0350521 0xa425ddc1870092 0x2f561b58bd39642) (w 0x189a5ebc08b0195 0x3025f4c22d0bca 0x30125fac0a5061a 0x14dc2b64c05863a))))))) (q (q (q (q (q (q (w 0xd14610874c9823 0x1c0460c8726982f 0x54402480c49837 0x7fc2af826d0132) (w 0x311e28a86d08133 0xa9435a8c2917bd 0x313e02a82aa9897 0x28f2628c2950715)) (q (w 0x1192630c3f90ba2 0x2f8c0624c6985de 0xaaa18dc31b0522 0x2c845d64c6b8cb2) (w 0x30146358bde975b 0x1be439b87390db6 0x31d62b98a6a98d7 0x1caa63bc30d0555))) (q (q (w 0x9a46244c798b86 0x31f60a68c109893 0x8160ff820503bd 0x1161eb804508a1) (w 0x153a63fc575131d 0x7da641c54d0066 0x32161b783690692 0x57a644c0eb02bd)) (q (w 0x1ac439c4c8d847e 0x32562c0898e9927 0x28fa64bc6e91359 0x1b9c4c94a3f8b02) (w 0x327e295863e9937 0x1cca652c6730c99 0xef439b4ca78d52 0x15dc51b43bd877e)))) (q (q (q (w 0x24c5164a378a6e 0x32ae33b84aa9953 0x1abc657c5f70e71 0x54005846e9963) (w 0x11c42398caa9967 0x11c41438ca49957 0x32de1fc872a994b 0x199a126c24d030d)) (q (w 0xfe43934cbd8d66 0x330e3cc86f49983 0x32ae03786771956 0x1ce2662c5fb0e71) (w 0x1ca2663c6af0c12 0xfdc3924ccb8ba2 0x2a5e3808a96999b 0x1512667c47115a1))) (q (q (w 0x14843204cd18e02 0x335e3af884299a7 0x33662b585070ad9 0x15d42b54cdb8aea) (w 0x33862768a6099bf 0xda2671c39f06d1 0x17343d64ce5873a 0x33ae1d08a6299cf)) (q (w 0x308a676c7b10575 0x139c2a84cf38afe 0x1d9c2a74cf58a9e 0x33de2c186fa8ecf) (w 0xd5267cc3a10df5 0xd441d14cfb99ae 0x33fe24c8a1c99fb 0x34063a0822d0c45))))) (q (q (q (q (w 0x1bfa681c32d089d 0x1bda37fc5850742 0x14dc4c74d058cf2 0x15a402b856a9a0f) (w 0x342e29b85751a13 0x1bda63fcc7f0ded 0x1542b64d0d8af2 0x344e377895e9a1f)) (q (w 0x121a68ac2490c79 0x201439b4d178d32 0xf441ab48058e66 0x15dc0818b609a33) (w 0x1abc39c4d1d8a6e 0x32ae65588aa9a3f 0x1caa691c6d91a11 0x99c31e4d2997e6))) (q (q (w 0x14dc2b98c0a9a5b 0x105c112844c9a5f 0x34ce2fd863e9a63 0x3d41a4853f01bd) (w 0x17cc31c4d358266 0x34e629d854e9a6f 0x32ce4d180111965 0x2a3a69dc30f0da1)) (q (w 0x17dc6594a8f8bd6 0x17b438385a49a7b 0x140c28287389a7f 0x126429b8b969a83) (w 0x153436c87229a87 0x19026a2c4df09c6 0xe7c37d4d4784ce 0x352e1ce86fa9a93)))) (q (q (q (w 0x353633c86ed133d 0x342269ec5ed1a79 0x3dc2374d4f8a7a 0x354e40687f49aa3) (w 0x35426aac3d306a9 0x40c3d64d51820e 0x31fe63f89929aaf 0x14a46acc08d0195)) (q (w 0x35346898c7e9ab7 0x257c64b89a912be 0x31fe33b86f492bf 0x15a264bc2390899) (w 0x19dc4d64d138946 0x1d5621887549a9b 0x29ae084857714d5 0x15aa6aec40f0719))) (q (q (w 0x1c045d04d5f8a7a 0x330e66184aa9743 0x35864cb85e511e1 0x2b04308834b178d) (w 0x268c48b842d08d6 0x92c6b04d6392be 0x358c4d44d6184ca 0x358e4af8267072a)) (q (w 0x1b9c4d68cf7131d 0xe6437389ac9acb 0x1bd26b2c95f1aca 0x35a641e8d6790b6) (w 0x1d0c652c673194a 0xe644bb8945135a 0x35ae4af83950722 0x35944c9857716e1)))))) (q (q (q (q (q (w 0x26c41e98ae89adb 0x10b42e68977096a 0x8642d3859b1966 0x1341c5818b0a9a) (w 0x141c6b68d5100b2 0x15ac2b689450bba 0x4fc2bb853717e2 0x35944c98d6b12be)) (q (w 0x10b41c54d6d9336 0x35b66b6898e9adf 0x26b44cd8d6b18ad 0x263c6b289931ada) (w 0x359455a89969acb 0x266a6b5c95f0732 0x302a6b6c669199e 0x1b9c4c9813f1a0e))) (q (q (w 0x26b46b2899712be 0x32544cb4d079ad6 0x153264acd071aca 0x170c51a4d078b86) (w 0x35ae084836a9acb 0x35c601580330311 0x2a36025804d1519 0x359a6b9c39916bd)) (q (w 0xf4c6b3c6731232 0x25dc4a289ad0e7e 0x257c1ca83910732 0x174555835c9aeb) (w 0x210c40584ab0ebe 0x2d7c3348d6d1232 0xa1c65289ad0b06 0x2aae6ba847108e6)))) (q (q (q (w 0xd140848bad1ad5 0x32544af8aab128a 0x15dc64d4aab9aea 0x2a341318074975b) (w 0x35b66b88189030e 0x35b40848ca51289 0x35d45d6895f192a 0x25143b88a769ae3)) (q (w 0xf0c4af83d307b2 0x1b9c6b8899294ef 0x29dc4bb8cf7135a 0x265a53bcd751556) (w 0x33dc4d6873d1ac6 0x1cfc67b89ac9557 0x35d453b8aab12ee 0x2a1c6184a779336))) (q (q (w 0x3544274869b1322 0x1c042e188750e46 0x245c3a189971352 0x2aae64a895f1346) (w 0x28d439b84e91a79 0xbe454385c30e02 0x245c2e18a3d146a 0x26c464a895f1346)) (q (w 0x17f464d4d3d94ee 0x1c8c28684e91966 0x1c0464a87d90e6a 0x266a659ca771362) (w 0xf0c394868f0c92 0x10fc478822d089a 0x257c2388cb3081e 0x216c41e88650ff6))))) (q (q (q (q (w 0x2aac37a8d3d132e 0x29dc4d88701175a 0x17742b58c9a8c93 0x174446782390c46) (w 0x325432485a70a8e 0x34f44cb886314b2 0x26c45d68aab0dea 0x31a4530454794ee)) (q (w 0xd2c18c8c2505b6 0x10b459a83870716 0x245c2a38977072a 0x29dc4d8895f1346) (w 0x19261cc8cf68a8f 0x151e4af8547135a 0x151c3348b5f1a99 0x1ca41cc8d4c8e53))) (q (q (w 0x32922a3c95f0a8e 0x25144d689b11556 0xe640bb8d7512ee 0x151c4cd83950722) (w 0x4fc64d417792be 0x221a394c95f0a8e 0x15642558d6100da 0x20ec42088211022)) (q (w 0x6344a28669199e 0x26b42c18ac916be 0xac4cd81770e52 0x25e44c981f71aa2) (w 0x46409f813b0262 0x11c448b84730a8e 0x5de4c78c9512be 0xa82239c5f70f4d)))) (q (q (q (w 0x10fc1c645478f56 0x1e9e0bb8caa8e53 0xa323d5c3d30899 0x2092146c4b90a3e) (w 0x26fc008800b002a 0x210621c8bdc9077 0xcd416d8aef07d2 0x41441248878676)) (q (w 0x127c40948cf81ea 0x2092409c56f0ad6 0x77a478c0f301fe 0x1bda48bc5c9011a) (w 0x43c1b549b18afe 0x21ea53bc3450726 0x2ac2555c241045a 0x544284ab1847e))) (q (q (w 0x2eb645d800b0022 0x2a3e2db853d151d 0xb6a5eeca871669 0x1c9c39182f90766) (w 0x2b3c59e895698d3 0x32564fe8937158a 0x3ac47085d11381 0x27f4005835e9937)) (q (w 0x32963a1862286bf 0xd7a644c21b1911 0x21fa655c5cf0b7a 0x8ac313487f8a7a) (w 0x4145904cb38a36 0x34f6172871c999f 0x353618f85110d71 0x29f41ed8d3d06a9)))))))) (q (q (q (q (q (q (q (w 0xb4c2024d3d9442 0x9cc6aa44058592 0x16c41ec8ae89aa3 0xda406a881c9aab) (w 0x24bc1ef4d61963a 0xb0c0af4d6384e2 0x35c61c986fa8587 0x35d640e81111235)) (q (w 0x35de1c98b8d1235 0x249a6bcc6791269 0x1d1c15b8d7b8cea 0x9d403781630f1e) (w 0x35dc491823f04e6 0x7fc5fe4d778232 0xe0c1c9815318d6 0x24bc588830d00aa))) (q (q (w 0x1c7a0a9cac904e2 0x124450c43838f6a 0x15d448d471f80de 0x5641c986fb02a6) (w 0x35d20a9cd771222 0x358402a815301aa 0x2f7c1c9834500aa 0x35dc4888393068a)) (q (w 0x1bc1c1816482a7 0xe0e07086f90cd2 0x24444628b6b0462 0x24bc1388b1107d2) (w 0xe4c1a28c091ac6 0x30725fec1530e9a 0xb6c53d881d05e6 0x231443e843501f2)))) (q (q (q (w 0x894118823b11ce 0xe0c49782710432 0xda458e83670712 0xe4c604834517fa) (w 0x2442179c1530e9a 0x54e0a982f31686 0x22841c98cf71235 0x160c5f5415382a6)) (q (w 0xe0e09f856c85e7 0xb0a5d7cbcd175d 0x239c39f83d9043e 0x4640a3840f1222) (w 0x2f361c4838517be 0xa9c5f5c6e51255 0x43c45088c5179a 0x24e41a280e10212))) (q (q (w 0x2a1c6104bcd82a6 0x9c45e68b211826 0x2f525e6c345125e 0x2f3440e8bfd81fa) (w 0x31cc1e64bcd868a 0x2444450873f1843 0x2f34635c38f0722 0x246c0a989390cd2)) (q (w 0xa945778c00979b 0x2a1c340867f070a 0xd1449782711642 0x2f34088800502a6) (w 0x24e43348c6b1236 0x16640dd4bcd82a6 0xd144978271180e 0xe24153867a8377))))) (q (q (q (q (w 0xda407a881d0276 0x6ec0a983450ffa 0x30065e6893d0722 0x2a1c1c282a50cf5) (w 0x6ec60083fd158a 0x24bc13888a10722 0x2f3449e8153068a 0x24f40dd89348cf7)) (q (w 0x3082600cbcd0377 0x30041c789110e86 0x54c49c867b0cd2 0x28d435d8bdc8cf7) (w 0x9c42e189351492 0x248c5e6893d125e 0x24f233dc91b0cf6 0x87c2264a498e7e))) (q (q (w 0x4fc373891e979b 0x54c49c8c091142 0x11f45cc891a9803 0x19cc491806f0ef6) (w 0x300448f89270006 0x24e437381531272 0x19cc4934b9982a6 0xe141518d749803)) (q (w 0x302406a8345087a 0x1b9c49c4b999732 0x10f439b4c6b82a6 0xc36b89230be6) (w 0xe44450867b0cc2 0x1ad448f82a51732 0x358661088a098e7 0x54c49c866d0722)))) (q (q (q (w 0x24f43588bdc8cdb 0x24ac49a866d0e7e 0x24bc1388c6b18e6 0x244416481531272) (w 0x24e2336cb99071e 0x246a5ccc1531802 0xf0c1b44c018212 0x8641318911089a)) (q (w 0x31cc036887c98e7 0x28542078c010306 0xadc02e87fb068a 0x24e437a88650f72) (w 0x2e64139827502a6 0x1aa436642758722 0xc8c49a86eb1256 0x249c48f864b0d1e))) (q (q (w 0x19ec1398275027e 0x1ee4631885b107a 0x54c49c86f510ca 0x54c49c8d611732) (w 0x292448842759732 0x24bc1388b11158a 0x9d433681531272 0x54005881c8cdb)) (q (w 0x171c2db85f71322 0x24f449a8a3d0336 0x9c43a1873f1246 0x9d40a98939125e) (w 0x17cc24b466d8cda 0x9c439e8923126a 0x247c13a81531272 0x6ec336891118d6)))))) (q (q (q (q (q (w 0x54e3368911071e 0xdaa0ddc5f30fb1 0x5440e42758dc2 0x2432336c00b0022) (w 0x1ba449c467b8dd2 0x29261cf8a6290fb 0x247c52480371141 0xde0a9890d0dde)) (q (w 0x248c2bc8d790ded 0x1bb448f892b006e 0xde0a9890d0dde 0x21f25ccc39f19ed) (w 0xde0a9890d006e 0x5920a9c51b0c51 0x109c5db4c01845e 0x2e8e5d18c3b1622))) (q (q (w 0x2ede33085090941 0x318e01b8d511211 0x283a5afc67916bd 0xd2c1c24c6b8d52) (w 0x1d0c528891098e7 0x13c417d86a494a3 0x358e1cc8ab49ac3 0xf4439385d11189)) (q (w 0x1b642a94d758786 0xdc6ba89089aef 0x35e63588c249aeb 0x244421383950d7d) (w 0x1c045308d750d36 0x246c1e1892f04e2 0x35f628186429aeb 0x2cd2696c2671a5a)))) (q (q (q (w 0xbbc3524d7f885a 0x360e5c789349b03 0x24ac377890d072e 0x361637389390dd6) (w 0x24e43758d831255 0x122c5404d838dce 0x239c0718125044a 0x1ccc21f837b0bba)) (q (w 0x1aa450786d70e6a 0x1bac49589350cf2 0xe644508d851222 0x243437389391b06) (w 0x19e46354d838dde 0xe64376890c98d7 0x1f543a383cd1142 0x3845b088c4879b))) (q (q (w 0xd541ac893d07a2 0x19e449583cd1aa2 0x9cc62b8af10cd2 0x15d429b80371212) (w 0x2d866c1891f1236 0xd6423e80e10aa1 0x24ac03783cd0ef6 0x19a433c88a1124e)) (q (w 0x15d462b8af119d6 0x2d84488891b0a6e 0x247c01b890904e6 0xe2a1e6c9351b06) (w 0x24bc336477b8852 0x21f61e6887c8cdb 0x180c63484e10cd9 0x1ccc2fe8aeb087a))))) (q (q (q (q (w 0x1c043548d2517ba 0x24bc13886e51256 0x360c48f83cd1272 0x19b649a887d121a) (w 0x24d434d86a917b9 0x1744391892f04e2 0x1b9449586e9121a 0x246c1e689390e02)) (q (w 0x2d8634d872a924f 0x24d45f5c6a917d5 0xf3449c85f30e66 0x33ae3808d83123e) (w 0x1f5c3c8823316a9 0x2314075827306b2 0x248c01b8909124e 0x171c694403799d6))) (q (q (w 0x1b94674892a84e7 0x231649a83cd1272 0x994484c52b0c81 0x14dc2b98c22924f) (w 0x1fec6ba844c99d7 0x244411686f510ca 0x239c207842d14a2 0x17cc3038d251246)) (q (w 0x1ba4372890d1256 0xf3449c8d83123e 0x231449a866d0cd2 0xde49e80371142) (w 0x1bd2336c3f914fd 0x216c1e689391af6 0x24e4631873f14fa 0x1552462c037079a)))) (q (q (q (w 0x1842473c1e71972 0x4fc23583870696 0x21f44868395085a 0x2314488892f04e2) (w 0x1d9a138cd83123e 0x17f402c881d020e 0xe1c2b5856d069a 0xe54216813f0716)) (q (w 0x360c48f85770a6e 0x99c12c891b0cf6 0x1c2c1e6893904e2 0x9c64628911006e) (w 0xf3449c842d0cf5 0x17cc5f587388cf7 0xf3449c8d83123e 0x19ee46289110cf6))) (q (q (w 0xf3449c86771841 0x228433d89230e7a 0xdc1e6893904e2 0x5dc4554037926a) (w 0x9c61c98c1682ef 0x233a1e6c53719bd 0x14dc66d467b8212 0x21f62708d44903b)) (q (w 0x21a2450c25f122d 0x89442f48698b76 0x2026380880890bf 0x2fe2146c4c50519) (w 0x8e438848ab871e 0x23161c98c1a8e23 0x2bd21d7c4b9075d 0xe546b648cf8e7a))))))) (q (q (q (q (q (q (w 0x2663198098921b 0x1e603c800500f5 0x1ee29a84b90a65 0x312a1b9c53b06e5) (w 0x1cf45744533887a 0x243609f890c8a6b 0x78a04cc1710131 0x75a488c4e709d6)) (q (w 0x328a0ebc005001a 0x2afa48bc03701d2 0x32d44ae491b80de 0x248e27886a4923f) (w 0x24ae3958d6103cd 0xada145c28b06b1 0x1caa14fc29f00be 0xd94243892f89d2))) (q (q (w 0x33cc68385c30222 0x15d4454800312fe 0x25f4524853718ae 0x19e44c1897b0dd6) (w 0x2bc4377897c926b 0x25ec49a8b6f12ba 0xd6466b864c926b 0x24f62c5863c9273)) (q (w 0x1b9c528c6eb13ed 0x1d464f48750957f 0x1caa57ac7010dc5 0x249a5f5c69b07fa) (w 0x1fb25fcc5f30af6 0x14f42b847ed8222 0x2c7e0828b1e982f 0x306e09980f5030d)))) (q (q (q (w 0x2f4e0848bd31ad5 0x30862c082670319 0x4b2625c5b10a69 0x1ad439d4c638dce) (w 0x32d637789d29947 0x336e6318cb992e6 0x275266fc73d1411 0x230a625c8d51896)) (q (w 0x21e2694c87b046e 0x34a669482210456 0x2e5633386891729 0x44005801510ad) (w 0x35f431e4d45912a 0x35b62f985709aa3 0x35d629285c90c7d 0x28ba6bdc5731a0d))) (q (q (w 0x1342b74a2f8882 0x14840054d7d8092 0x8940b14d838a4e 0x13443114d85824a) (w 0xdc0ca44d18c4e 0xa6601b8298832b 0x1d223a2c0370e89 0xdc3ab4749806e)) (q (w 0x2bee01b8afa8eaf 0x1f0a3a9c0370ea5 0xdc3e247c3806e 0x1efe01b87be8f8b) (w 0xb1a3a7c0370e9d 0xdc63342c7806e 0x1e6e01b879a98cf 0x3372184c0370611))))) (q (q (q (q (w 0xdc3294cdd806e 0x21601b80848ca7 0x182a01bc03718b5 0x145c3cd4c5b8b36) (w 0x22fc2bb89d29b0f 0x15d42c188b09b13 0x15f44574d899b12 0x160c4e04d8b936a)) (q (w 0x3fc4d74d8d917a 0x1d4c3e14d8f81e6 0x1bcc6c48d8a9b23 0x364e14389c89b17) (w 0x7926cac51b1135 0x1c018802d036a 0x2c00888529b2f 0x12da6ccc9dd002a))) (q (q (w 0x10441844d9b8eae 0x165a6cec44d08a2 0x14345d645978472 0x13b430b8b350b36) (w 0x1f7c1f98a61148e 0x1f7e2cc88bb1146 0x22726cfc25d08d1 0x17dc5d64da198c2)) (q (w 0x1f7e3ef88bc9b47 0x369621686ef114d 0x369e29f81450ad5 0x1bd2497c4e7125d) (w 0x35e459a4da98e86 0x36ae07588d29af3 0x2d92604c3911811 0x1aa42984b65827e)))) (q (q (q (w 0x100a6d6c5010946 0x20626d7c2c905a6 0x1cea6d8c5e30bbe 0x1f8c0054db3950e) (w 0x36de08885529b6b 0x116437c867913f9 0x36ee20686669b73 0x10b46dec6e912dd)) (q (w 0x36e66dc8a011b7f 0xaea6e0c6e7139d 0x37163dc8dc3850e 0x1a2433080590cbd) (w 0x1ba45004dc78d16 0x372e37589ce9b93 0x27ca6e6c7971409 0x37466dc8dcf8dca))) (q (q (w 0x37445008cf7137d 0x1bb44b7445988b2 0xdd26e9c42d1ba3 0x1de21bac29d0246) (w 0x25bc1118123053a 0x103c219842d1202 0x27f419e8d4500d2 0x13142648459175a)) (q (w 0x11666dc89f3097e 0x344a6a2c22302c5 0x1fba6dccd0b0a6e 0x116439a4dd581ee) (w 0xe1a22cc68d0d12 0x2a02627c385189e 0x1e446444a818922 0x14dc3714c898fae)))))) (q (q (q (q (q (w 0x375e1a2868b0d1a 0xaec6eccaa906a9 0x122c5954ddb850e 0x1c8a595c667071a) (w 0x10326eec6870d1a 0x1545d94ddf80aa 0x4cc07b81889767 0x378e29586ca9bc3)) (q (w 0x37963458689141d 0x378e34386891bc5 0xb54167833f0682 0x8b44804de788b2) (w 0x103c21f87fb089e 0x157437a873b10ca 0x1a2434684a10cee 0x261c3a18323098a))) (q (q (w 0x19846e3840d08b2 0x3794500868b0d12 0x37a66f389dd05aa 0x37ae34586890cbd) (w 0x371c26285570941 0x3fc07984769bdb 0x2812079c257030a 0x11442078d2507b2)) (q (w 0x3cc46f8239089e 0x17403788bb027e 0x21943fd87b90572 0x37b44e786770dea) (w 0x19846e38295081a 0x27743a18deb1bd2 0x1a246f28a011bce 0x261c191868b1266)))) (q (q (q (w 0x11641678341067e 0x30b437a4dc785aa 0x277420787430472 0x1a243468bf90e6a) (w 0x2804334833f0646 0xb3c1a08dc70cf2 0x379622c898705aa 0x277415d8c711b51)) (q (w 0xe444aa8bf9050e 0x11dc29f834d175e 0x237c079805d00e6 0xc8c499813f1bca) (w 0x28044f48669067e 0xb5416783410cf2 0x127c6e38459130e 0x25546e2886491bf))) (q (q (w 0xc8c3a180030dea 0x24ce4f48459130e 0x27745d7c5f30fc5 0x22ec037893318e3) (w 0x19e4500866911be 0x116416783411b8e 0x24ca46fc55705aa 0x15743f1493380de)) (q (w 0x35ac4df455d91be 0xa1c4aa83450722 0x21943dc82b504fe 0x1d0c49986f51176) (w 0x27a422c89870646 0x199c14a8c710aae 0x19a434586890aba 0xd046e386791402))))) (q (q (q (q (w 0xad616a8459059e 0x15761e183d31b99 0x19e450082b51b81 0x116416783411b8e) (w 0x19e45008dbd05aa 0x116416783411b8e 0x171431f42b585aa 0x237e6168da88d17)) (q (w 0x320a499c5371af5 0x3752616c5c30a6e 0x181c39d4c71820e 0x103c20b89011af7) (w 0x112a6e0c6890d1a 0x1bc0df444b94ba 0x34246894dc5847e 0x37561eb879a9b8f))) (q (q (w 0x27ca6e7c2b51b9d 0x26fa6f2c2b51ba2 0x296c3104de796da 0x37741e185a70892) (w 0x261c191868714c2 0x177439a840f08b2 0x37a6344868d0e66 0x37a4502874114f1)) (q (w 0x14546f388bb047e 0x1ccc365840f0bba 0x27746e78a010e6a 0xb3c19f83411bc6) (w 0x1a1c16a86890d1a 0x1b2e22c89870646 0xe6421f8a630c15 0x1ccc39a84c9098a)))) (q (q (q (w 0x18346f286890d1a 0xa1c309895494f3 0x1ecc21f82bb0c16 0x132426287f51bca) (w 0xb3c1a0860d0646 0x1bc22c89e905aa 0x1d045308a048c27 0x184c224844f0786)) (q (w 0x261c1918687047e 0x22ea309c40f08b2 0x1cd4399861314f2 0x1b2c33486890d1a) (w 0x1b2e11f844e8c27 0x27cc30986e51401 0x103c39a4613856a 0x26fa3d9c6890d1a))) (q (q (w 0x4943b149e9971a 0x1bc6f1c22514f3 0x12444f483991176 0x17742fd89010886) (w 0x373c50087350e66 0x184c4ee8baf139e 0xb6416a86890d1a 0xad44f98459130e)) (q (w 0xb5609f838a856b 0x11662b68aed0309 0x128a309c0591a1d 0xd4c22849e980b2) (w 0x1a342fd873286a7 0x1b344fe4aed8d12 0x343e15a86870d12 0x373e3eb879116a9))))))))) (q (q (q (q (q (q (q (q (w 0x372c4f94de586ae 0x372e68789fd0cf2 0x372e6e58c57137d 0x379e20185d1137d) (w 0x27f433c8dd313e5 0x15742264dd39a1e 0x20e400187fb12aa 0x8fc55b86270922)) (q (w 0x103c3f185dd0cd2 0x1b4428a867913e6 0x374c4c382b50d0e 0x1bc344868d0e6a) (w 0x29e26f4cd0f13fa 0x273c480823b0922 0x14ac5d78aed112a 0x17740378de913ba))) (q (q (w 0xad434386d10fc6 0x261c4fe867913e6 0x1a3468787351ba6 0xe646e84a798d12) (w 0x27cc53c8dd19176 0x343c6e589fd0cf2 0x1e5c6f3872294f3 0x1a1c16c868d059e)) (q (w 0x2abc15d42cf8006 0x14c25142d988a2 0x1a346e9873480a7 0x203401e47978d12) (w 0xb3c31084911066 0x169c31689dd047e 0x27cc334868d0e46 0x1a2436885150cf2)))) (q (q (q (w 0x1e5c4c382b50d0e 0xb3e2ee8d0f13fa 0x273c48084911bc5 0x1d044ee8baf15da) (w 0x1f8c2ee82cf140a 0x261c33c89f314f2 0x343c4fe806f0f2e 0x27f433c89f31ba2)) (q (w 0x1cd2167cd0f1b96 0xb3c500868d1b7e 0x1a34594462d8d12 0x3946cd47978d12) (w 0x18b631689868fc7 0x211a406c2bd1b21 0x1d4c184474f8e9e 0x29e6184845093e7))) (q (q (w 0xa0e14183290575 0x14ec1a6814116ad 0x27742958894955f 0x113a576c23f0476) (w 0x14ac44a832d0f66 0x2bb41678a010e7e 0xad434386890da2 0x206244ac8650ff6)) (q (w 0x189c2d485ad09fa 0x2bec44a89dd0c52 0x59402080cf0042 0xf403784af02c6) (w 0x218c3c9881114b2 0x268c34186f510ca 0x19a41678a010e7e 0x1b4457685150d9a))))) (q (q (q (q (w 0x27f415a86870d12 0x18a2020c8bb0c5a 0x135e28c84af09ae 0x1045028d65137d) (w 0x169c6ee44fd8d0e 0x1bd44318a590c52 0x2bb427e89dd0e86 0x1b3436886690a2a)) (q (w 0x27f415a86870d12 0xb3c50088bb0c5a 0x12ba020c041140a 0xa6c57d42b580de) (w 0x164c38944fd8f7e 0x47c09487568c5b 0x1a1e1e587148d07 0x2bea389c23f0f55))) (q (q (w 0x103c22647ab8926 0xb3c3738a00912b 0x268e29586d09177 0x277445d8baf139d) (w 0xb3c33b8a0093bb 0x28162d48d8693fb 0x2bb62d685190c51 0x26fa4d5c9ab0de9)) (q (w 0x1a346bd4b299bae 0x240445d89cf0d12 0x27743a189ab045a 0x261c1678a010f66) (w 0x26ac1168901087e 0x28044c389dd0e86 0x26fa344c7b3059e 0x26ac1168901146e)))) (q (q (q (w 0x37044ee87430082 0x1a244b788bb139e 0x1a264c382cf1402 0x36f2346c5670ccd) (w 0xb3c50086890f2e 0x273c5948dbc8d13 0xb3c50089551176 0x157634489870aba)) (q (w 0x1043cbc3951add 0x240663880408f67 0x243410c81f50aa9 0x1ecc3098901030e) (w 0x15dc29b89dd072a 0xb3c6e441f58082 0x218c52c81f512de 0xb3c500855d0dea))) (q (q (w 0x7d645d89cf137e 0x28040fa873d1b99 0x1a241e189dd059e 0x7d409f8dbc83eb) (w 0x280445d89cf0082 0x90468141f5859e 0x15760268570859f 0x26fc29b85770ad5)) (q (w 0x177445d89cf0082 0x36d43f7468983ea 0x1774344813d0266 0x12fc45d89cf03ea) (w 0x27f402084c9098a 0x17c09481608083 0x12fe2fd8cc883eb 0x144262c3170555)))))) (q (q (q (q (q (w 0x1ca421f84c9842a 0x1ca446146898492 0x17ec34447b39196 0x1fbe2fd8c9e8d13) (w 0x17ec45dc43f0e71 0xc0415049018d52 0x452150c2b70576 0x4566888cd50062)) (q (w 0x30c2486c3f318b1 0x2302182c30507ea 0x2294459889d152e 0x25be60a88f892ab) (w 0x261e08083911509 0xe224b7c96f12cd 0xf2438a49bf8722 0x151e2a387be939f))) (q (q (w 0x1f7e45287df1181 0xe544eec42d070d 0x10a413c82da93fb 0x1041c383890846) (w 0x7600e841e9403 0x107e460839112e9 0xa824dfc345137d 0xc9c3df4a858f52)) (q (w 0x2a5e2158466864f 0x1042168913150d 0xc9a5abc38d1653 0xf2c1aa43278656) (w 0x104c20c87be8657 0x147640a851c975f 0xaaa40ac39b06dd 0x10b43ec4c7180a2)))) (q (q (q (w 0x9ec13c83849a1f 0x35ee21687369adf 0x22ca6c3c39517bd 0x1ad455e496f92de) (w 0x109e02084269b37 0x2a6216dc04105b5 0x1042124a998082 0x219e0208866884b)) (q (w 0x2c0257bc04115ed 0x1045674b018082 0xfa602083e8959f 0x2e92588c0411621) (w 0x1045dc4ba58082 0x2ef60208bbc9773 0x29ea455c0411155 0x1045434a7b8082))) (q (q (w 0x307e0208c1e950f 0x2b12612c0411849 0x10461e4ac58082 0x30660208c18987b) (w 0x2e0a609c0411825 0x1044d34b838082 0x2e020800a934f 0x2f6a5c4c0411711)) (q (w 0x1045c24bdb8082 0x29c60208a70970b 0x52008c0410021 0x1044c840158082) (w 0x66e020819a9323 0x12ca0ccc0410331 0x10430a44b38082 0x185e02086168c2b))))) (q (q (q (q (w 0x7b234bc0410d2d 0x10455241ed8082 0x28602080a0954b 0x184235fc0410d7d) (w 0x10452146118082 0xf7e02083de9487 0x2e8a462c0411189 0x1045604ba38082)) (q (w 0x2aee0208aba9583 0x2b6a22ac04108a9 0x1046244adb8082 0x31a60208c689893) (w 0x221a5eec04117b9 0x1046c148878082 0x36ce0208db29b07 0x1f3a020c0411af1))) (q (q (w 0x20a26bcca030e7a 0x314415b4db5825e 0x25be4b7894c98a3 0x230a6dec00b10a9) (w 0x1f0a6dfc8cb182a 0x361c41b4dc1882a 0x228c24b88a69b93 0x2c00a88369b97)) (q (w 0x374600a88289b9b 0x2c00a80111091 0x262412388e09ba7 0x242613489089baf) (w 0x36f26eec3ef084d 0x37226f1c0150022 0x9ec004800f04f2 0x2ca46184dc98026)))) (q (q (q (w 0x379e2a28c3c9653 0x2b146f4c4411925 0x37b622082da9bd7 0x1cac55e86bd1255) (w 0x299439d4def8c7e 0x3742532c6db068e 0x2b126e8c00b0022 0x8ec43c4df18d62)) (q (w 0x9ec13b836a9be7 0x37de22087d89beb 0x328a6fcc4410e71 0x92c43c4ca38882) (w 0x95c43d4dfb8486 0x28f26fdcdfb1186 0x2e041c44deb9bd6 0x8a443b4dfd84f2))) (q (q (w 0x37be5678dee9bff 0x1152700c4130f35 0x10d416d44559b92 0x14343054e038876) (w 0x1b42702c7d9166a 0x4400b4e078d62 0x2142704c00b002a 0x382e44e80f90216)) (q (w 0x3662706c32314e5 0xe1a707c6010c12 0x49408c8a5f18f6 0x172c6cd8dee94bf) (w 0x37360088dcc9b37 0x24fa6f7c42305b5 0x37ba66ac27719aa 0x51c4294def8852))))))) (q (q (q (q (q (q (w 0x147c31f4e118282 0x380c58282da9c27 0x2a5e1fc8a969c2b 0x24ea70bc61108d1) (w 0x386613b890b1592 0x386e0a38141135d 0x31a2331cbb70cc5 0x35341094bb7887a)) (q (w 0x387604881dc9a9b 0x387e2908527128d 0x210616d8aef1081 0x190a0a9c24102a5) (w 0x17e44a34e218a56 0x389630089469c47 0x37de1b78df71589 0x40608083e906dd))) (q (q (w 0x26ca6d8cafb1b61 0xfac1f98df51bee 0x1a945304df786de 0x172400a4e279012) (w 0x295c4814e298b72 0x2af2715c119024a 0x17dc4a34e2d8d66 0x18247124e2f8bda)) (q (w 0x38c62cd85d69c4b 0x2c02719cab513bd 0x38d65d283f50d62 0x36d2097c12f1059) (w 0x1a0c25b4135826a 0x38de12d88e09b6b 0x11da71ccb1902bd 0x1d3c34a4bab9756)))) (q (q (q (w 0x2c1621c8b048e9f 0xe325d7cafb175d 0x1494321443b8876 0xabe157844c9c77) (w 0x25aa71ec22502bd 0x345271fc6eb0dde 0x68c0ef4d158bf6 0x2dce21f8b729c83)) (q (w 0x11b2721cb8f12d5 0x251a722c259174a 0x3642723c5b70b8e 0x199a6c8c411082a) (w 0x10446e04e498942 0x1ad42208b348823 0x25ac6b189d89b83 0x39362c286409c97))) (q (q (w 0x373271ec1251c79 0x1c9a6e6c6010c12 0xc3c5384e4f959e 0x394633c89e494e3) (w 0x28f255dcabb0cf9 0x1b0c0cc4e5387f2 0x1cd428687d88333 0xeec3714e558e02)) (q (w 0x2e2431b8c588777 0x375c54b463787e6 0x313a54bc90311c2 0xe2a57fc38515fe) (w 0xe5c4a04dd78632 0x1afc33e4e57873a 0x396e3af835c9cb3 0x298423382ef084d))))) (q (q (q (q (w 0x2a861fc82591542 0x109a72ec58519f1 0x1a6c5434e5f8d36 0x2c640b04e619a4a) (w 0x119434d84249cc7 0x397c5304e658e4a 0x251a734cd251ccf 0x397c3664e6b8b36)) (q (w 0x397e56086a91a4a 0x24a2736c67313ad 0x1ad459a4e6f8ce6 0x39ce33988b49ce3) (w 0x39c273ac1251209 0x39c661283f7084e 0x35ba73bc28713d9 0x2c641ae4e798856))) (q (q (w 0x39f62df87269cf7 0x1ab435584cb05b5 0x1b5c3818705141e 0xb6a73fc6990d36) (w 0x10e416d4e818d36 0x1a6c17686cc9d07 0x2e2e19a8b8a8d9b 0x1004742c6b117b9)) (q (w 0x19ac3254e87959e 0x1cda745c83f1d13 0x2f7454386af1cd6 0x2984393869b0d32) (w 0x3322735c7011276 0x1aec5ee4e8d9c4a 0x3a4611888d69d1f 0x1be437b83990b11)))) (q (q (q (w 0x3a3e34d8e8e9d27 0x19926f6c4391bd9 0x392c45b4e95852a 0x3a5e70182149c97) (w 0x2b3a74cc3990df5 0x396a74dcbdd0d6a 0xdec3324e5b8786 0x3a7e35a8bdc9d3b)) (q (w 0x100449b8e9b12e1 0x10062008e9a9d43 0x266274dc6b91669 0x18e25f9c72317e6) (w 0x380c4334ea38bf2 0x1a411d876a90cf 0x383e7078cc89d4b 0x266202fc05f02c5))) (q (q (w 0x97c06444e389c6 0x3a6e72a8e9a9d4f 0x1c8a754c3b30805 0xa9421d44e389c6) (w 0x3aae14083548877 0x6d2756c6b31451 0x1c44d745a18b42 0x2ac18f8e489d5f)) (q (w 0xbc6474e49815a 0x23c608188f0991f 0x2d9260bc5fd182d 0x15cc6164b658aee) (w 0x2b463358ad0985b 0x3782517c609145d 0x94c3f74de18aee 0x36e62ba8db88fdf)))))) (q (q (q (q (q (w 0x37f22cbc7410b2d 0xfa44204dfd84f6 0x2b6e1308ada9083 0x39fa22ac37108a9) (w 0x12fc7074e7f8cf2 0x383e18b8e48897f 0x297a182c4330609 0x320c2434a5f86e2)) (q (w 0x1152724c54d09d2 0x1d043894455872a 0x299613d8a648e27 0x37f271ac3f91c69) (w 0xdc470c8a9d02d6 0x301c627843f07be 0xd141c983510df6 0x2a766e68de682d7))) (q (q (w 0x3162603c4390965 0x3a021ffc3ff0b96 0x379e393872b0e0a 0x3a2c3ea4e19959e) (w 0x1c946c0846c9d03 0x3a2e36d838c9b03 0x3862711c5ef1c45 0x2ffc70a4eb19bd2)) (q (w 0x37c45ee4bff9c06 0x37c62cc893b1cd6 0x1c046e08c071a49 0x380e0d18210980f) (w 0x2272759c28506b1 0x23ca75ac239047e 0x2c00a8011187a 0x2af435786b10996)))) (q (q (q (w 0x3ae614e88b69d6f 0xdba5d4c3eb1751 0x1cc0c24ebb85ea 0x3afe124863e9d7b) (w 0x18c4634830f0da5 0x1aa433c8d050c56 0x18c63808ca71a4a 0x18fa760c9150311)) (q (w 0x36f2761c2491c46 0x17dc2f68991002a 0x16645438d249b7b 0x1a6c36687249d8b) (w 0x1c0469286a9150e 0x16dc2f7863c8d9b 0x243c60388ec9d8f 0x2b1464382da980f))) (q (q (w 0x3b2600a88f2990f 0x9e413e86a90cc1 0x368e2f68da29d97 0x189a766c6d70e4d) (w 0x2cec0b24ecf894e 0x2cee143806f047e 0x3862768ca7d10d9 0x46447188670592)) (q (w 0x38f40b08231120a 0x170c768878b16aa 0x27b40378b3b13c2 0x19e41d489c312b2) (w 0x2492433c4450d9a 0x209433c89b11676 0x3c49d89291216 0x219e43380130012))))) (q (q (q (q (w 0x228c5aac6790d99 0x2e3a433c867117e 0x219c4b98e198746 0x38e41ac4867888a) (w 0x2cec4f54e39823e 0x3b4e4338b3b92ae 0x281c4e089b113bd 0xd7a769c8671da6)) (q (w 0x3b1c3218d5110fa 0x38f40b289030432 0x15fc2e18ed10f16 0x27044f589df00de) (w 0x3b4c4ab8b3b0d02 0x1a0643388bd10ce 0x1be2433cd051179 0x2cee4b1897b072e))) (q (q (w 0x262448986cd12b9 0x25c44878e5e9c7b 0x38f671e86f9072e 0x594763ced10f15) (w 0x2a5a76ac06f1da7 0xe5c76a82270466 0x2a5e4b889eb1312 0x255a76bc42d1ca9)) (q (w 0x1a0471e8679152e 0x259c1cb897e952f 0x2cee59d86f91362 0x262471ec3971719) (w 0x3b664ef89c112e2 0x1d2428a84810569 0x86408f87a90c86 0x7d40b281610542)))) (q (q (q (w 0x3b443c587b11016 0x15fc2e1806f050e 0x25ec4bb897f1302 0x250c71e894c83eb) (w 0x3b6215ac9491282 0x1a0454b8b3b0cf2 0x2cee2e88cb6952f 0x28f276cc25d1771)) (q (w 0x2e3c45e4edb9ce2 0x2a5c45388a9072e 0xc42aa4a978d02 0x256476a89ec9dbb) (w 0x1ab470783209dbf 0xe3423486df184a 0xa5419189050856 0x2d1c15d8119024a))) (q (q (w 0x3b443c587b102c2 0x27b4143806f0cea 0x281c4ac893b0aae 0x25cc4c58edf0432) (w 0x1a063408a97117e 0x19dc0cbc19702c9 0x265451a4a9780de 0xf0c1ab49958e02)) (q (w 0x231c2e888249dbf 0x3b860098009001e 0x2382771c3c50611 0x17345d64ee58466) (w 0x4340f34ee78b76 0x360c0614ee9810e 0x852775c1a30402 0x3bbe2fc8eed814e)))))))) (q (q (q (q (q (q (q (w 0x3bc62db85c71075 0x11b2779c2a51d15 0x1a02538c46714e2 0xb1c21046818dce) (w 0x16ec2e68946858f 0x3bd618782da8843 0x2d1273fce7f0e4d 0x2a4c4e14ef78f26)) (q (w 0x16ec2e68e089df3 0x3baa77ec5d11df7 0x1f0a775c0870492 0x121a1e3c3c707aa) (w 0x39e46fe47c389be 0x1f642e68dcc9bfb 0x23b44878c7b1db6 0x3bfe07d88549cf3))) (q (q (w 0x1a025a4c0fb1691 0x1d7c43646818dde 0x170c76d83a29e03 0x22bc4518371171a) (w 0x1acc7738c689e07 0x1f6455e889f0882 0x22bc45185dd0bca 0x17447274ee78e02)) (q (w 0x327e12f8c9e9c9f 0x154a782c32d0575 0x2c34b801508f2 0x26aa783c4cb0022) (w 0x124c3b14f09847e 0x9845384f0b80c2 0x2a163a48a8494e3 0x17a786c21902c5)))) (q (q (q (w 0x4a4785405f8252 0x3c3e11388ea9e17 0x2682538c3f914e1 0xd4c15d4f118afe) (w 0xfe473f8b3a86a7 0x39f441d4e7f8ba2 0x15fc6828f109cfb 0x1c046e08e4e9e27)) (q (w 0x265474f8e4e9e2b 0x278274fc7010ba2 0x3a1c53f4f178dce 0x3c6637389c294ff) (w 0x336a78dc6e7140d 0x4ac59c4f1d8aae 0x3c7e37789729673 0x1b9c49d88e31d3e))) (q (q (w 0x3c8678c868101d6 0xd4e3fd87b906a5 0x3c8e3138d1b1071 0x39fe5c78e7f0745) (w 0x3c9659e89371d3d 0x3c9433c8ecb0d99 0x3c9e3048abc9e4b 0x24dc78a4f298d66)) (q (w 0x3c5477d4b3d967a 0x19e46928ecb18d2 0x3ac6e08f29167a 0x1bbc4654b3d8e02) (w 0x3cae37789669df7 0x3cb625c84bd0c15 0x26cc7968e7f1331 0x1744630872707da))))) (q (q (q (q (w 0x1c047928b3d1df6 0x3ac07085571e26 0x39f21f6cf210d02 0x37047948acf1012) (w 0x2702567c701123a 0x2cf648e89b70c62 0x2a1c6e0c69b1381 0x298439385bf1c0a)) (q (w 0x155c59e860d0802 0x234c5678701123a 0xfb4790868101d6 0x2b3e37789628803) (w 0x378a1f6c3ed0802 0x1b9c4ac44018b9a 0x100273ec3ed167b 0x1bbc4a044018b76))) (q (q (w 0x255c33c86cd1df7 0x39f61f6890b1cfa 0x3c86017802b0185 0x22fa792ce7d1179) (w 0x22f2797ce7d0dce 0x31a2798c8a316aa 0x2b7c2d387271b5e 0x227445483d10472)) (q (w 0x349473f8e5f081e 0x1c044518f250cf2 0x3c4c4598ee71e62 0x22bc797868101c2) (w 0x30a340ce7d114a 0xf0c48c4e5f8146 0x11e423a8d069cfb 0x4400580150996)))) (q (q (q (w 0x190c6a888690a4a 0x192a73fc5810b86 0x121c6834ee7850e 0x2aa6554835c9e4b) (w 0x22b2225c44b1159 0xa441b64e819d02 0xe841cf89429e5f 0x38142dd89989e63)) (q (w 0x1d0c5034f339e5a 0x3cde07b882c9e6b 0x10279cc6ef12e1 0x3cee49d8e6b085a) (w 0x2afc734ce711cd1 0x1b42738c93b1e36 0x10843578abd0a06 0x2a1c634869b05da))) (q (q (w 0x3cf6735893b0e02 0x1bbc4b98f3f887a 0x1f440af4f419a4a 0x2eb42dd8a3c9e87) (w 0x228c35886af184a 0xfdc21380409e8b 0x3d1e37289828083 0x9f433385070941)) (q (w 0x224a250c00f04f2 0x12846534f498a36 0x3d2e3808e690d52 0xd7a7a6c6e912e1) (w 0x3d462dd8f4f8b9a 0x2bd27a9c6e71ce1 0x19142018f55876a 0x3d5e2dd8539132a)))))) (q (q (q (q (q (w 0x26543228f5505b5 0x3cf470285bb0a72 0x1bbc4b98e871b5e 0x3d0449d83510aae) (w 0x3cf47358f1e9e7b 0x31a43ec4e6b8c1a 0x3c7279ec93b0e02 0x3cd473588171d1a)) (q (w 0x39ae7a986e71316 0x3c7a746c439198d 0x226279ac9591be2 0x39ac79a4f5380d6) (w 0x39ae3738a070dce 0x37a42108e8d05b5 0x205c2cc8e251bd6 0x160c67c4e8d9276))) (q (q (w 0x132c29c86e29e6b 0x30c27aac27b04fa 0x1a6c2dd84270c16 0x3d540208a61147a) (w 0x399a7acc8170e02 0x3b5c71f4e678082 0x18342ab8f4b1eb2 0x26cc23c83ba9eb7)) (q (w 0x182c00a800b0022 0xeee70287011eaa 0x160c6828e991c7d 0x3d7e42e85529ebb) (w 0xd3c201800701f6 0x265451a86e3076a 0x19141dd85bb0a72 0x205c38083a3171e)))) (q (q (q (w 0x3d861a58af48777 0x3d5e6928f571c09 0x196c7b1c6eb1091 0x182c00a800b0022) (w 0x36bc7ab8c690b76 0x18342ab83bb1d0e 0x1c0440b8f551eba 0x182e1da86e28777)) (q (w 0x20da7b2c00710b9 0x2c0088a870dde 0x1a6c2dd8e05002a 0x3d541dd8a610e4e) (w 0x205c380860d0aae 0x1a6c17686d08777 0x2ac40928a809ecf 0x390c4ae88ed114e))) (q (q (w 0x3d8a540c3a30dde 0x4c004800f0942 0x100c5408e871ed3 0x3d742ab83b31ece) (w 0x2af428185dd1caa 0x232a7b5c3bb0d5e 0x2a027b6c95d07a2 0xeec3578abd0bba)) (q (w 0x2a067ad8e6b1eba 0x155c5408f69150d 0xeec3578abd1caa 0x3d6c7b58a610d36) (w 0x393c7ab4a819cd6 0x2cd42dd86b10e4e 0x3d9a727c7011c0a 0x1f627abcabd0a06))))) (q (q (q (q (w 0x1c0430685571e66 0x3ccc2168f389e67 0x3cce5408f329eb7 0xecc4d98f2d1331) (w 0x110a7b3c7010e4e 0x389a7b4c2c9059a 0x17447b48f6f9d52 0x155c2c18e991ece)) (q (w 0x2a047358f5b0c1a 0xdc47504f679e66 0x12e479689b3100a 0x26641d987010c1a) (w 0x3ccc4ca87271d52 0x1c0454085571eb6 0x326c1e88f429367 0x26cc2e8898911c2))) (q (q (w 0x3d9c45e8227024a 0x255c5408f5b1206 0x1bac6e949b39502 0xb6c23c860a9503) (w 0x132c00a800b0022 0x349466386010c8a 0x182e66887010fb2 0x3d5426186091d6d)) (q (w 0x2654393860b18d2 0x334440b81e90e02 0x34946638a808c17 0x2a0630585bb102e) (w 0xd3a668c6af1e4d 0x1b8c5408439087e 0x4423d84cb08f2 0x334400a87010016)))) (q (q (q (w 0x10e640b860b0b76 0x1bbc73c447b9366 0x3b6c33e4a819c7e 0x2a041cb86f91ade) (w 0x154c06c834e9503 0x7a454040d98dc6 0x180472a8f4f0866 0x3ce21a7c4330fb2)) (q (w 0x39ac23d85831d32 0x373e6e7835c9503 0xf0c6d78a27192a 0x27ac14387010e4e) (w 0x11ec73589b3069e 0x3c5474089f4992b 0x2a0445e8287192a 0x1c0439383c30d1e))) (q (q (w 0x26cc51a893713d6 0x2a0623d895708f6 0x3ca464ac6ed13e9 0xd7c3048cc912e2) (w 0x26cc54085bb0b9a 0x3924391447b88f6 0x2a0676381629367 0x332603780eb0466)) (q (w 0x23b2724c06f1431 0xc0466e4e798e3e 0x39ee73d81649d03 0x3ade1e88ea181d6) (w 0x12b2660c5d11981 0x147974b239646 0x2b14643840d0a92 0xf7c453440d862a))))))) (q (q (q (q (q (q (w 0x3b1e5cc88a30dde 0x3c9e13e8c6b1259 0x5ac4878a9d1cf1 0x1c0437985570ca2) (w 0x1034071416b8b32 0x301c50c86df0916 0x19e46358d051a4a 0x3c9c1ef896b00de)) (q (w 0x205c2cc86ef02d6 0x111c3b7416b9d8e 0x10360b187790f1e 0x111e735816b08f5) (w 0x3aea3b7c4e90aa9 0x1bec5308e270a92 0x2a761ce83f3148e 0x24dc37783df12e1))) (q (q (w 0x111c23d8e6b180f 0x1b1418d826c888f 0x1c9473284b30d36 0x33941b786db187e) (w 0x206c308854908ca 0x2a0c5c48ba918b2 0xe743f28d4b1732 0x2afa18dc93507e6)) (q (w 0x44a23dc5571e96 0x10451e44b3802a 0x2ea61338e7e8e4b 0x1a3c2a9847d1111) (w 0xf0c63c87270db2 0x170c76880e11232 0x2c2594889907a 0x354443485251e0e)))) (q (q (q (w 0x170c1fc845f0c86 0x1b642a644b39752 0x335e66b835c98b3 0x249425f8a871c9d) (w 0x155c4ca8f2b102e 0x1abc7ab8bdc897f 0x389e2238f169a97 0x25ca727c5ed194d)) (q (w 0x27dc6d786ed1d0e 0x251c2f68ca71e7a 0x170c380881708e6 0x389c23d86e71276) (w 0x39960378d8488f7 0x389c2e1847b1479 0x39ae3048de888f7 0x11ec71385c3148d))) (q (q (w 0x1c07e8f5e9cf3 0x3a146434ebb835a 0x154c64c8df69d0b 0x11cc78385390bda) (w 0xe9c6b288170b86 0x11cc7aa8e849933 0x205c38085c317d6 0x4242c088749bef)) (q (w 0x6b469f48759276 0x32644a380fd0a72 0x205c7468df708e6 0x24ec64382d31506) (w 0x1932643c5c317d6 0xa2633a82890902 0x39e43738875190d 0x379a23dc47b1c4e))))) (q (q (q (q (w 0x10cc6634c87984a 0x16ec2e68d989933 0x389e2188cae9bcf 0x3c1a583c22f160d) (w 0x39e64348a330d32 0x3a162e18c831e49 0x190a763c6e513e9 0x34b2792c58104ce)) (q (w 0x1adc7134d2d8b02 0x3cbe06a81129c4f 0x3c6a799c38f1219 0x1e8c0f2447b88f6) (w 0x3ce637589d88f47 0x3cf622389251db6 0x11ec2c18d051e71 0xa744ec4f4f888e))) (q (q (w 0x3d9e38089989eaf 0x12fe49288c5097d 0x11ec7b386ef12ce 0x277c40b84471e7a) (w 0x2e3c79c48c5888e 0x25fc3778967072e 0x2af279ec44708f6 0x19e435586650a0e)) (q (w 0x103414a829d13b2 0x22cc095847b00de 0x22cc11884471e9e 0x174446b8de71e9e) (w 0xa1c75b429d888e 0x1c84371440d8462 0x15242a1864506d2 0x35c41c983450cf2)))) (q (q (q (w 0x1bc206894d16de 0xa744b386491166 0x235c4eb847b1e7a 0x23144ef84470ba2) (w 0x3ca47b4429d888e 0x19245b68f6f0cfa 0x1bea283ce551732 0x19d414e4543872e)) (q (w 0x260a14ec44713ae 0x229a355c8b71752 0x2572390ce5d0a86 0x15fc39088a90c92) (w 0x341437586aa8e43 0x1c045f946ab8afe 0x26845c685c302f2 0xe7478148c58afe))) (q (q (w 0x1aac33e88c51152 0x15fc5c686f70e42 0x1c8636c8e848d57 0x12cc63c87270d32) (w 0x117c32144b38b86 0x379e39384e317e7 0x153443e8bf3125d 0x12cc6f386d91d0a)) (q (w 0x1bac4c144b38b86 0x11ec14e857f1a0a 0x194407081f497e7 0xdc45f9867d1342) (w 0x111c25989430746 0x5642bf8b8d0dee 0x7d623d829d0d56 0x1c9c42e86d91a0d)))))) (q (q (q (q (q (w 0xd9408886ab98f2 0xe7449a89a117e7 0x2e342bf85c303ea 0x39e20fac47b053a) (w 0xe8c73f817908e6 0x11145c685c306e2 0x3a3c6b249358afe 0x11f441f8ad09a0f)) (q (w 0x392a6f3c54d0faa 0x111c68289350dd6 0x7d423d829d0afe 0x111c46288bc888f) (w 0x33ea223c47b053a 0x1a3c3938e890786 0x170c6798a330db2 0x2aca679c2870afe))) (q (q (w 0x190c42186d91cb6 0x1b147448e850c72 0xa1c2e1868f0d32 0x1b646f3835c9567) (w 0x2acc63c87230786 0x1bdc1438cf301c2 0x224a559c57f0b86 0x23f419682491c42)) (q (w 0x1ec446d8d850576 0xa1c444840d0f16 0x34142e18ab300de 0x242c6834ab38afe) (w 0xe8c2bf86f71566 0x7d4222844702b2 0x33ce23d829d171a 0x246e607891b0575)))) (q (q (q (w 0x13d267dc57f1881 0x44c1a08005004e 0x190c129825f1b5e 0x138c17c84f10972) (w 0x14ec39387231332 0x26842e18cfb0db2 0x1ec448d44f58afe 0x255c0ac82871da2)) (q (w 0x33cc4d080e109ea 0xa742bf844702b2 0x111e0fa844508f6 0x31227ac51f1d45) (w 0x18e4135802b0a1e 0x13d4363885d191e 0x28cc55c851f1aa2 0x2fca48dc5c31cf2))) (q (q (w 0x2fac48d4bf38b86 0x2a0c5cc8bf31342 0x1bdc0fa8445088e 0xa742bf8b8d0b86) (w 0x1bac72841f588f6 0x7d44f5857f0dee 0x1c820fac47b053a 0x111e2e184e310fa)) (q (w 0x26c243ec4cb08f1 0x11ec14e81f50cd2 0x143c062826a83eb 0x11ee37589ba853b) (w 0x3a4c567491b83ea 0x155c4e0891b0cf2 0x246e0fa86e71386 0x38b2567c1f51e31))))) (q (q (w 0x149441d4beb8bee 0x2474318847a99e7 0x246c56789c103ea 0xccc61241f583ea) (w 0x246e5758a868c63 0x2b3e6638e6b1d05 0x1a6c2e88bdd1ed9 0x1c041e18a610e4e)) (w 0x379e3e0830899f7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,99512312578073),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,1333122666856620037),(18,515044718053547161499015979150),(27,14647012062339038109700),(29,9150670557827942711472),(30,1477237857751449625),(32,1139543209829441698),(34,940931148645387662662274752544),(41,126457663250575),(47,1261055726567235591),(60,10201727113),(61,131956429430928),(66,19949194611138482535448580),(74,544755581855044992760196268165),(76,37056632180424777868648959363538632844),(78,1603340298196131876),(80,9335137974922451001506),(88,113260906021007),(92,9150670558927454314672),(104,1080987069898653895),(105,12101532542244747280389),(108,5071162016309453935514758474547380),(113,1085495069048881318),(121,4381493223491685054086858595696774),(128,55617266207344130883035289),(138,626461740068109465145184551058),(150,117659958976598),(151,8855153311844110745732),(154,9297875169613139968124),(169,12987084341976316256273),(174,12654610563498200170504),(181,76473745654658622989017175),(187,548888),(202,2150128559605231334346751075393563),(203,38690090808125926412550152),(204,1085495616254386338),(205,9335137990865302495394),(206,999917329072046230),(210,9224371956933029240979),(220,56826192044970959208398996),(221,139103322169534),(223,316944084526723309882686308360),(225,837758051981418645),(229,105565331071040),(235,8154415732221512163463),(246,64382089111547529435299997),(249,1135012121739755550),(250,16979599447),(251,108312969494662),(258,67405731727066671241920652),(259,552184128157874140629813043340),(294,65289115531152180200521876),(312,1121500773102297223),(313,9335065929974206136480),(314,950360688592978068),(321,10920940921527000735752),(324,23891582981),(325,1387164214124249093),(326,1135039612819611855),(328,11544076420),(329,12080947332),(332,262474420603587145679784525828),(334,303566435420301727351683638885278209376392),(335,10920940922624566042631),(336,732949363142068962167430905862),(340,959372835784401053),(341,126455515504774),(342,126456052375686),(343,316932297389292586809755336712),(344,72845418376549429549342860),(346,9187289249421136937012),(350,14020102025497817784365),(352,96718788498638895130607647),(353,316932297389292586809755353108),(354,19647073881740212246355976),(355,32038858770779428822024222),(359,11806492721257092988945),(362,7932955736791659626649),(364,316944084526714302683297349640),(365,102266259734690),(367,1878058225996537901),(368,927837191354343567),(377,9187437930889862357145),(383,257515709196756299360782983176),(386,8892330548759025148061),(387,12101532540045589946385),(388,1819512527936503857),(397,76473745654664672451141696),(403,1783483730447704081),(405,1387177408666705956),(407,75263602232841540618846340),(411,153941761589273),(417,72544367589844177684529296),(423,76473745650155024167460951),(425,8782600302465699976346645444075528),(431,131956026753228),(433,972894631594459268),(441,118761551470739),(442,11437445230550092865561),(449,7969961829224420925593),(469,8892375605650314944687),(470,136354877866039),(471,5111763974927156791759565879345288),(472,1004420927289032734),(477,42041886283440755582889581115307991127),(478,14899699867),(483,14905446628856040898589),(486,1121518367436087446),(495,1139547607204798626),(496,1333122667527831577),(500,851279847053607069),(502,76473081297118850762317849),(511,1139534413132374173),(512,9335047913926496256052),(514,1135012671898681519),(515,1135012671898681500),(517,1135011022027219100),(518,3726535066004113006600),(520,14905446628856175190060),(525,1607802660835196936),(527,9297992278594801811480),(528,9335169515514951745656),(530,869299742987010207),(531,106115691282594),(540,9335137985917298663511),(541,8523220018653901873302),(547,9335133488917157421265),(549,38689352762739087586533424),(554,1139516820879048857),(556,4665489063924366846413394807013524),(561,1139548160852983981),(567,80273342496835),(569,139104395993295),(570,887298196832829572),(571,896305396087570564),(572,950348591616016516),(573,15436775511),(577,1459221259950268420),(579,13691822212),(580,14228693124),(587,8892330548760434614434),(592,1071983719874216099),(593,126457663250566),(594,126458200121478),(600,990910129817288852),(601,76472860098353095052304564),(602,1135012667871666273),(603,15053020595190753755202),(605,923326993851793540),(607,42041886283444080645496937600328138839),(608,932334193106534532),(610,126455045546118),(611,986377388634980484),(612,69521425837985653746557078),(613,119860593524899),(616,12987084341976450572320),(618,549710667370013839713662861458),(619,871608924296951023683682697224),(625,1139548160786137297),(634,8892344074404938506399),(635,981902380337037398),(638,2150098843603716468584701136879620),(639,132506655113406),(643,626472924366069965678636662937),(654,14942295089804420415504),(662,316941969976531196553111699464),(665,1040437629144195247),(666,37783396411923846497009696),(672,7969862734086948462728),(673,136903694753975),(674,137455128141983),(675,262474118076966323544475885574),(677,126456722620471),(685,619041958920176370007749804190),(686,8191322758105713942663),(712,66498484090639526938181777),(714,1004420926617862174),(715,12987070831177568362525),(716,139104395632813),(720,1004404982089474194),(727,1261038134381191175),(729,12101532540046328512520),(756,126458199195703),(773,1139543211641577631),(776,1085473625552068770),(777,972895731106242695),(778,8043753310768959438996),(779,1085489568940392610),(781,176480207183976),(782,36573843402994766131363872),(790,14020102025498287923291),(792,9335137974922786513058),(795,76472860102845698959384738),(802,1884387),(804,136903493345433),(809,19949194611137382822494212),(813,136905372786910),(817,8560329705974331129990),(822,1139543210634780829),(824,98964167532596),(829,99516071190662),(832,9335092931777203798103),(833,15089828501747556081668),(835,14020102025498287628341),(836,69521536486930945859100822),(837,8302034749398522790045),(838,71939609680768615469858967),(840,1603350193800781901),(841,8523251546600273993878),(842,1639370194458083372),(843,119860593524933),(848,138554573168844),(849,138554573168812),(850,131957301805228),(851,138554371571884),(853,76472860116369144171430020),(860,1080995317645164718),(863,9335137974922853679266),(869,96718788372538105765691417),(870,9335137996366081876130),(871,8191322758108935544991),(874,1878071421747036220),(888,15436775479),(894,1121523865061073049),(895,1121523865665151129),(904,563003284097843229),(905,96718677692073663508422681),(911,463924093771833369),(912,9335183028513058496716),(914,1139543211641413794),(916,824256599485046934),(930,1751936540138848260),(931,3481897),(932,1769950938648330244),(933,10957658747848140128288),(934,1121500773102297238),(935,32947139744644019507281964),(936,119860593524836),(937,1823994134176776196),(938,137455128289455),(939,1842008532686258180),(940,7748447747163028619411),(941,229252201357332),(942,3514653),(943,3547445),(944,38690238400111059023659040),(945,28412966809682178847457288),(947,623989487689483388551901184148),(948,12987084341976450588704),(949,31433842359558615108583432),(950,117659958829142),(951,8744747601617900642452),(952,84122639171612),(953,3481873),(954,3514641),(955,3547409),(956,18740379517029239962648584),(957,7121271975400382447766),(958,15827450544176243048456),(959,968375087236792479),(960,3318037),(961,999917328869679127),(962,122609976639518),(963,139104060145843),(966,3449113),(968,3514649),(969,3547417),(970,1337586683192983560),(971,869295344537772182),(972,3088713),(973,262470492037476332793191841836),(974,7895918079571503816727),(975,3383583),(976,1603340298196131908),(977,36558191927280464109599749622318907532),(978,8117535783463230546077),(979,8590925891),(981,14647106646730057334788),(982,1121517267924459668),(985,53803323994527478711566364),(986,2433305),(988,3547433),(989,14352044320389790793794),(990,1121528813870309589),(991,1783483730447679532),(992,14942340130748496445506),(993,14027366532),(994,1842030525603495980),(995,139104395911375),(996,31433842368565814363340808),(997,34564106502593652871069165094060523652),(998,981897982156210240),(999,1711438235534450780),(1000,154485410668564),(1001,3449141),(1004,16980361406),(1005,3383607),(1006,3547447),(1007,869278299288141848),(1008,950362887616102541),(1009,17614096554156082120614521895129235460),(1010,103366442524835),(1011,1130504673687797908),(1012,136905305546936),(1013,959366236432547868),(1014,7859209291242790887558),(1015,1085491220019667089),(1016,4482939947130961613721524744781852),(1021,3547457),(1022,846777897163571333),(1023,3252549),(1024,2990405),(1025,1135039060378656865),(1026,1126031863674814670),(1027,1139542662556926158),(1028,16980222140),(1030,4237315833064019537026214662502588610007580676),(1031,3481929),(1032,3514697),(1033,69823657410009289765077124),(1034,7121289988698641997972),(1035,139104395894989),(1036,14610298737421724516418),(1037,136904768495797),(1038,1121514519011123350),(1039,80273342496875),(1040,3383639),(1041,80273342496868),(1042,116558031536260),(1043,864771401797632064),(1044,1134987379439861884),(1045,262472003637517751443241058334),(1046,131951194325124),(1047,963850593599782998),(1050,38689205310385337116393489),(1051,819735405523927094),(1053,119860996194508),(1054,3416421),(1055,3481957),(1056,6678505075586893078685),(1058,871608924296951023683817209888),(1060,1035908187637710950),(1061,999917878962176071),(1064,684627416702812184),(1065,1008886589873487968),(1066,810728206269186100),(1067,657604719426961424),(1070,15906414724),(1071,86441664383096057816621070),(1072,7674638256168252850309),(1075,1121523315305021464),(1076,139102919524565),(1077,106390194929463386641268767),(1078,169331569106964),(1082,626472622171562596662087196792),(1086,65894242622850078675615876),(1087,120411020517574),(1091,72844459150362295791755409),(1092,126039851760753409623105589),(1098,11806776465076047544352),(1104,8301958157414907936913),(1109,8892199938873548357792),(1110,169331569164341),(1117,130856783372447),(1122,9335174029560744943769),(1127,37783396411923843879534621),(1128,1134992872366907445),(1135,316949223900460345140441382944),(1139,66498890031614532596768916),(1144,86321931657350),(1145,711649014467035166),(1152,1085494518890291359),(1156,8892344075504450019473),(1158,1139531664957309109),(1160,7564052382712339865754),(1162,828761849185075337),(1163,14942159953224739758086),(1164,229254952878133),(1165,72846562326909969101152418),(1167,7932964725840985636894),(1169,131957301543053),(1171,8892344075504449691793),(1173,76473413518675958738165908),(1175,139101979844796),(1177,1139534415213011140),(1178,626472924403017500319313043511),(1180,3837377668280903565332),(1182,614086269754247217548077826200),(1187,1117012568181407864),(1194,5608368697541545656344),(1199,1491011),(1200,1878060425221546020),(1207,8264573720276410548248),(1212,7268841412844082880644),(1219,1139511323186667673),(1224,123710025072775),(1226,16980345005),(1228,1139548160786137292),(1230,9335133486168378351764),(1232,9335133488917157421204),(1233,8892402629996791070865),(1234,11437274089914821238809),(1235,6789226075725002719382),(1237,38690090808144070837764128),(1239,1116972980930379896),(1240,136904768757973),(1241,9335178522164652056786),(1247,824258248752439446),(1255,14020102025498287677499),(1262,869295895434641558),(1268,126457663250599),(1273,262463238002862224959869075460),(1278,869295345343078550),(1280,7121271975400583823510),(1282,20771337609745775726571586984662646828),(1286,96718788228420168440864797),(1287,1121527164670107874),(1288,316941969976585239748640145416),(1289,828761848849604741),(1290,855785096552554646),(1291,6383316631413488566420),(1292,3579060201952221798408),(1293,12618009843414641926169),(1294,972895731106570438),(1295,14020102025498287677493),(1296,3416445),(1297,131407076188294),(1298,131407277514886),(1299,864776896871931929),(1300,15973728467),(1301,14228070505),(1302,544759509646406076895413289100),(1303,932341340871843994),(1304,1130524467246309524),(1305,9335115471769868869780),(1306,16980476124),(1307,118211795476633),(1308,56826191963905616159858828),(1309,1387141674135953433),(1310,16980345020),(1311,8302025742199402438809),(1312,9150310206077084893214),(1313,4564077015301645584507787325751447),(1314,53199193175658590463164552),(1315,139102986444981),(1316,136903627546777),(1317,7969804170244596858910),(1318,14966907031),(1319,137455128600766),(1320,136354877866071),(1321,981886983952621719),(1322,828762947891486870),(1323,828762948696793238),(1324,3514721),(1325,2892097),(1326,2629941),(1327,55617340012292486455304215),(1328,16980476092),(1329,136903627571353),(1330,8892330547111032938668),(1331,959370087072440467),(1332,869295894964723865),(1333,990910129817165977),(1334,1139548159443640477),(1335,3088737),(1336,76472860116356497841340573),(1337,11806776465076047446048),(1338,86321931657268),(1339,9187437916045448609949),(1340,1000352270531000332620770263072),(1341,105015844151461),(1342,3416373),(1343,9335137981519453503645),(1344,30527332444270133321564168),(1345,139102516584605),(1346,49183545467200384353816668648668971012),(1347,105015642783906),(1348,38688024574642833754193952),(1349,12987084341976450146321),(1350,65289927187904617560219783),(1351,1139534415481462938),(1352,9335065933273479381197),(1353,139103322153148),(1354,1013428677374107801),(1355,576527274904592404),(1356,8302007725051375820960),(1357,703187724824897537175839735820),(1358,9335174029559939473589),(1359,8892402627794479456421),(1360,9334921797191058301081),(1361,4722929486152937480217),(1362,58337718281403862839722132),(1363,1121498015665127448),(1364,1337602078234935316),(1365,711647912471830561),(1366,116557896753201),(1367,959367336615452819),(1368,711652310518341665),(1369,344407132433976382408347499168423444127769),(1370,136904298659993),(1371,316944085707459063382506995720),(1372,9335065929974743072916),(1373,626468088293766541050211745952),(1374,16980492510),(1375,16644882519),(1376,1085494516742758562),(1377,1711498159119638620),(1378,1139514621721690274),(1379,38690238350586307737518112),(1380,1121496924677243028),(1381,1139531116677685405),(1382,62871706505693199774892168),(1383,1085481321193816223),(1384,1603338098971279413),(1385,1126024165750956215),(1386,10920940921526195453990),(1387,810733703222796349),(1388,195719848296501),(1389,72846082535910472508784797),(1390,13023977812529536008224),(1391,316941969976585257893065359392),(1392,1126028014847058054),(1393,38688024583653881635176480),(1394,38688024583653881635143700),(1395,72846562326915467196104877),(1396,38690238350587408054452256),(1397,1085498367650955437),(1398,12987084357369814687776),(1399,138000387637410),(1400,136904768676053),(1401,8191327264458147291289),(1402,139103389237426),(1403,7121271971551219277981),(1404,1261090910939324424),(1405,1787965337157812228),(1406,1873515038850056200),(1407,69520355926840925075464370),(1408,9298244511517264707756),(1409,1477236207812902937),(1410,8191196629828961018006),(1411,1261023840260243473),(1412,846777897297813668),(1413,316944085707450056183118037000),(1414,1477237857080344601),(1415,1966185),(1416,869298644079460514),(1417,16040648871),(1418,75566055071195379098968221),(1419,990912328638914717),(1420,2531609),(1421,2924873),(1422,1121499673590669445),(1423,65288783476248604302254213),(1424,828761849185280148),(1425,31435023104301719850500104),(1426,1121499673590669476),(1427,316941969902744220258273493000),(1428,8892330543262138122304),(1429,56829324605287432133439569433671221335),(1430,130856582103199),(1431,126458804101254),(1432,9224227824150620070042),(1433,1261089811427696662),(1434,16980492478),(1435,9187442420738211446838),(1436,819741999438700567),(1437,1139540462392582301),(1438,136351522152500),(1439,972894631594008597),(1440,153933775577110),(1441,106115154485398),(1442,10330415389651463372805),(1443,1333121018595950600),(1444,66498779238544706425299091),(1445,62870636653085369849487502),(1446,84930433299070833855250452),(1447,72845455256526777146785932),(1448,990909030104334357),(1449,1333121018595950617),(1450,9335174030110903165090),(1451,6752310066280509128768),(1452,235299515310100),(1453,1121515616307716148),(1454,7674552683927042113669),(1455,9187564043225441697945),(1456,1139543211641372845),(1457,66499000599473590939918484),(1458,999917329071923353),(1459,9298023808193998979227),(1460,11806492703664571154449),(1461,623979815286658158755778363540),(1462,136904768659609),(1463,136904768413877),(1464,972895731307806868),(1465,1121496924475875481),(1466,1121523864859844761),(1467,1085498367650930864),(1468,113260906135695),(1469,69521204589670402033369222),(1470,1333122667527847961),(1471,1121520014622883892),(1472,963859941059395735),(1473,58337681387915715420618897),(1474,7121289990347775279249),(1475,136904298913976),(1476,9334921797192333410464),(1477,72845455265533977341075592),(1478,136904298897592),(1479,136905372786872),(1480,963857191877664901),(1481,66497856833787026402869393),(1482,69823804902881143901438114),(1483,8302007728900404797638),(1484,136903493329049),(1485,1013430327178879174),(1486,972895730301067411),(1487,7969822189595405721735),(1488,1139534415212847287),(1489,8892199939423304171680),(1490,869298643609600157),(1491,137454054523039),(1492,9335137992516583301273),(1493,60150848751903525773131908),(1494,981897982155882520),(1495,2150098845719631791801134055735300),(1496,995397782700515474),(1497,7969822193993922060423),(1498,65288783476258500376731781),(1499,9335178522162974089378),(1500,58337460022480482499559581),(1501,7969822190145161560199),(1502,72844901921771755551326367),(1503,8892344075504450134176),(1504,8302007728900270194847),(1505,968375087236669593),(1506,8892344072205848141984),(1507,69520245219352135872159897),(1508,75566460949090301214384306),(1509,136904835915988),(1510,96718788228421268288036893),(1511,1121528813870317752),(1512,7121271975400583848096),(1513,7859141737249454104708),(1514,828761849185075332),(1515,62870636653085369849487496),(1516,8523251547150365376687),(1517,58337607600940520094040209),(1518,1139541559890772130),(1519,869295895434641574),(1520,1013431976379195542),(1521,846777897163235461),(1522,66497856896837421320347796),(1523,1117016417209884792),(1524,106390194929467234999345183),(1525,139103724904655),(1526,15973769406),(1527,1071983718196297894),(1528,968391031027835033),(1529,76472860098353094515400853),(1530,52896666541324006669254792),(1531,1013428677844189334),(1532,1085491219684073617),(1533,8523224525002509566087),(1534,7859141737249454055556),(1535,4503148070054836992469201363058833),(1536,10330307299411780313096),(1537,9298023808193663434908),(1538,1076461478293684399),(1539,1139547611030003799),(1540,824258249356419222),(1541,1013428677844287638),(1542,963870386419851397),(1543,131951059542065),(1544,972895731307823254),(1545,6789226077374270161046),(1546,100617461948569),(1547,120410953269398),(1548,9334903782793958301858),(1549,65289927187903518518485139),(1550,6494006103054195196039),(1551,68009198625294442967613599),(1552,68009936535594184767340680),(1553,9335065929974743187604),(1554,1139516821281816738),(1555,8892344075504718643407),(1556,15973466291),(1557,7969952822021810364549),(1558,1139534415213011077),(1559,9297978754048064987190),(1560,1085489568739066018),(1561,9298194926832661831741),(1562,16779034687),(1563,1135039056150732865),(1564,1085491220020134095),(1565,8892199939423304261792),(1566,999894786331918495),(1567,1351821),(1568,9335133488917157421266),(1569,1139540462392541341),(1570,869295894964854944),(1571,1085498367919128657),(1572,76472859994754360032903313),(1573,5111697105609606603529586347573280),(1574,3732416506929978754610264835981447),(1575,8486358059002946273454),(1576,732917934022602877953355579400),(1577,66497856883338167377436820),(1578,131957301944485),(1579,136903627808952),(1580,1130524467246309572),(1581,8265145769249180598430),(1582,10330320812410021150725),(1583,106390194929469984516341791),(1584,139102516682909),(1585,14362787961),(1586,968373436358566035),(1587,212945636025492529259076435972),(1588,9335178522162974015650),(1589,136905372786914),(1590,7121271975400583717014),(1591,968380035039142047),(1592,126455515504783),(1593,855786745887121574),(1594,1013430876867567764),(1595,126455716831366),(1596,1139540463198052540),(1597,106115690315806),(1598,7969961830873688367239),(1599,25233981561),(1600,9150589481488167305336),(1601,990910679573217413),(1602,7268863942938726662278),(1603,9335137989766461898914),(1604,11400326545377130127382),(1605,139102650900639),(1606,10330613566177009647636),(1607,108313439338637),(1608,13691822245),(1609,132506050871471),(1610,16108011575),(1611,96718788372538105765789725),(1612,132505044263071),(1613,9335133486707193880597),(1614,8117540287063797440669),(1615,8892344075504718160017),(1616,8117540287063797440645),(1617,1126026915335233695),(1618,106389936675054052161626144),(1619,137455128600798),(1620,4462669916623847844076646281920645),(1621,1080985420899664029),(1622,1711506405456699452),(1623,130856984895678),(1624,132506252337342),(1625,12987084341976450195473),(1626,136353804124215),(1627,1139540462862344349),(1628,136353804632184),(1629,66498779337639292866658461),(1630,1040455772629680294),(1631,139104395690157),(1632,1139548158973976733),(1633,4722911475603859865608),(1634,130856984756383),(1635,132505044238495),(1636,3726679181192188862486),(1637,9335178530960543547549),(1638,1139548160517480621),(1639,6789217068525815013509),(1640,139104395845791),(1641,8302034751047723122833),(1642,869295345544487036),(1643,1607818055877165076),(1644,972895731106570390),(1645,16644751542),(1646,32038895664264827462058000),(1647,1135039056150732897),(1648,139103053652156),(1649,9187325324955051303060),(1650,9187347846801680384148),(1651,9335174015816044224660),(1652,139104396042462),(1653,1139534415213011092),(1654,1873554622812291080),(1655,153941627371545),(1656,14020102025497213935675),(1657,8892344073305158459598),(1658,972894631594926228),(1659,136903493353625),(1660,136903694753945),(1661,5132046388761753615377185108312117),(1662,864792845495762997),(1663,1040450275608510671),(1664,106390084249006641838039071),(1665,11806492703664705372177),(1666,136905372786904),(1667,76473450470731245835182242),(1668,999917878962176135),(1669,1121518367436087431),(1670,136904768757975),(1671,139103120662711),(1672,1139516820879220884),(1673,69521425955105635693084806),(1674,1013430876934234269),(1675,1139543212782297220),(1676,1387144422915022868),(1677,238046415101974),(1678,1139528917520195737),(1679,132506051010750),(1680,3088665),(1681,1130525566757953671),(1682,139104396042430),(1683,1135029716073283614),(1684,711654512695975969),(1685,1085495069048963248),(1686,8302025742199201210521),(1687,123709488275606),(1688,96718788228420168440864793),(1689,1013430876397371551),(1690,968373436022988947),(1691,1013430876934693072),(1692,990910679572709523),(1693,8892402629995650343087),(1694,15385161086951720656941),(1695,1013430877135978650),(1696,14027448510),(1697,8523409190731657158863),(1698,10330316306611169271816),(1699,8302034751047790502041),(1700,136903694655641),(1701,9335137982619367956642),(1702,594283460661206683532781674650),(1703,999919528296767623),(1704,1013430876934627488),(1705,2695489),(1706,38690238350587406242283549),(1707,9187469458837173674137),(1708,62871706577752443885592712),(1709,72845344589573134576918664),(1710,824256599484973119),(1711,999919528296767638),(1712,16108069005),(1713,136904298651801),(1714,139104060448981),(1715,576527279535390773),(1716,196271416483944),(1717,7859141737249454194841),(1718,1013428127752831126),(1719,104465954168995),(1720,136903694672053),(1721,1121523864859762841),(1722,8892344075503711551645),(1723,1130524467044843668),(1724,14020660469652991516764),(1725,137453853221047),(1726,999917878961578119),(1727,139104194404535),(1728,626473226597484329242434404512),(1729,1013429776952729733),(1730,10330568530181138620424),(1731,869295345343185049),(1732,977398225181523992),(1733,136903760986136),(1734,136905305563160),(1735,9150292209824074612856),(1736,2150098845719631841347876782391300),(1737,117653515968549),(1738,1134986279256858705),(1739,544759510679549850211432243333),(1740,1008926177124515936),(1741,626467483646519885291551170708),(1742,1000352270531000332620770238496),(1743,7121298999746992775313),(1744,9335011874130735890456),(1745,1013432525396312088),(1746,869299741644218392),(1747,999917878961954963),(1748,1693419987324903489),(1749,954848886466486293),(1750,8818485031718827982982),(1751,864795044384989340),(1752,2150175607069896720337864199553028),(1753,9224444015624163000482),(1754,2150158273491163044391430960373764),(1755,8117526774614708363397),(1756,9187514498681872752846),(1757,71939609680754869359984774),(1758,1013432525396541492),(1759,6678424000340991131676),(1760,139104127451309),(1761,10920940921526195453960),(1762,316944085707328449096232255513),(1763,8486502191785355919566),(1764,106113812078646),(1765,72845971855444378902773784),(1766,1004414879304769590),(1767,2213847999418753818644),(1768,1135026966690889852),(1769,1035947774888738918),(1770,20771337592410081520240230993746149422),(1771,8818399452329718177942),(1772,163281503690788),(1773,3837377663882857152520),(1774,869299744128016546),(1775,100067236438167),(1776,7933059319581075726472),(1777,981897982156111924),(1778,270245116848054292),(1779,262470492037476332793661702193),(1780,132506050748575),(1781,76473450421188899007381663),(1782,105014904504479),(1783,869299743725289634),(1784,9335169526508054552696),(1785,5756032705080064180249),(1786,101167217795220),(1787,9335137992516583219381),(1788,130856783306911),(1789,725163654659670032),(1790,7896075759443122610328),(1791,5608458752490387791896),(1792,17614096554156082120668585983056642079),(1793,67103463518288104782012566),(1794,9335061427474694389918),(1795,1085497266528452783),(1796,981897982155915292),(1797,6678405983748827086872),(1798,11806776492018310324256),(1799,8523413693229088104591),(1800,8264965591174996852832),(1801,8892344075504718569632),(1802,4503148070659668846165739286274198),(1803,72844901930781155439952032),(1804,75264524642091273383477400),(1805,9150409306713055330424),(1806,56825896815999337094086789),(1807,9150598490336890331256),(1808,8892344074404938121361),(1809,9150598493085333971064),(1810,1117015316825890936),(1811,123708951240879),(1812,1013431426018943123),(1813,72542338402953469779714071),(1815,1117016417612955768),(1816,8265145769249046364316),(1817,1121528260959871072),(1818,72846340790330252751814813),(1819,1080987616432824348),(1820,26296092093637178211598355),(1821,8892344074404938490016),(1822,1121520016569147575),(1823,15436529751),(1824,66499000473372251483439244),(1825,9187564017384837398582),(1826,58337459990954185596313753),(1827,9335169517714511872120),(1828,436896997308620825),(1829,9187514432703187828760),(1830,9187491980683265704089),(1831,1126032413497762011),(1832,1121528814003601508),(1833,139102986444957),(1834,16980238526),(1835,1121502422502916148),(1836,76473155309297673870704802),(1839,62870046294216368882516103),(1840,9335137999114860945570),(1841,1391626030229389320),(1842,1261055728781877273),(1843,1139543209829458082),(1844,1139543212379611298),(1846,123153423343712),(1847,10939736169),(1848,1139547058119573591),(1849,83571004743704),(1850,9150296695277598482455),(1851,136347495342117),(1853,18135842811238431282331656),(1854,229260858794037),(1855,9335137992516583030937),(1856,32038895664264827327799312),(1858,9335065929974743187660),(1859,9335137972723360481437),(1860,1603340847884836900),(1861,1130507972356915350),(1862,76473708761170475570421880),(1863,9335137999114995163298),(1864,8264843959344669401113),(1865,9187523506980572004535),(1866,1071984270166769703),(1867,549700692145365843807275499662),(1868,136903694672025),(1869,1139542662556663982),(1870,71939646596761015520010423),(1871,9335092949921226309789),(1872,18135842811238431550808072),(1874,31434469602902515785039889),(1875,68009751991577410062631048),(1876,7084410015749225414812),(1877,169328817643565),(1878,127008492904655),(1879,74959046177398833338679416),(1880,76473450421188897732288669),(1881,169328347611141),(1882,702645111263600673),(1883,19647000085756718019190792),(1884,1035911480870232088),(1885,4807475834065779822555462831931547),(1886,65287897906426778783719557),(1887,8302034753246813479069),(1888,65288783476258499906945172),(1889,614086269680406192556596240504),(1890,9335137995813104820386),(1891,16108011641),(1892,65894058146376852752597022),(1893,132506722295971),(1894,139103456428220),(1895,106390194929471082685792265),(1896,229254952820756),(1897,3726481011263443992584),(1898,454892701570244628),(1899,139102114029751),(1900,58337460022480482499534993),(1901,1139537714083274914),(1902,8117540287062857785477),(1903,169337474686996),(1904,139103053307932),(1905,14905446628856040955953),(1906,1080949678985715737),(1907,1603340847951945781),(1908,66498779238544706290983045),(1909,557121078272726585324201902213),(1910,67103020796430335752716433),(1911,68009715161141307633746065),(1912,1139534415615656142),(1913,9261305960982004490390),(1914,860289795288826018),(1915,15975119076206586167301),(1916,1139547060267614328),(1917,100067638435892),(1918,1139532216055480348),(1919,64381941429492603098791988),(1920,238051045842964),(1922,10920940901733845049352),(1923,8117549294262783934612),(1924,316949223900460345140441481241),(1925,423386195876323335),(1926,1261096408027676680),(1927,6641539488606366998553),(1928,9335174029560744943764),(1929,9335174024612942618772),(1930,9335092949919816999069),(1931,136354475016279),(1933,16644964439),(1934,16644489303),(1935,136351656640599),(1936,7674732831760427630725),(1937,38689205319400780829237270),(1938,8302025742199268319385),(1939,136905372229734),(1941,123157516910679),(1942,1008928926440464542),(1943,6641530511650326749316),(1944,1121498022309003316),(1945,1139531664957300917),(1946,136903493427353),(1947,8855396506223854534788),(1948,126458870366295),(1949,9335169526508725657720),(1951,76473708761170476241707128),(1952,76473708761180373322235991),(1953,2213847997219260776468),(1954,626470506477537246623667781656),(1955,126456723087424),(1956,1035907085978312785),(1957,1139543212379783361),(1958,16107618425),(1960,1139542661952872654),(1961,1116971880478351369),(1962,1126017018657079459),(1963,1035951066040426535),(1964,626470505924139432960683679902),(1965,76473413487153509990932567),(1966,1121528812661842007),(1967,8744747599968431407236),(1968,1139534964633067703),(1969,1035908187637710935),(1970,15906414739),(1972,864796144030818462),(1973,42041886283440755066367236252558434391),(1975,76473413392576819781533852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38b646d8233116d 0x113a1e3c3c71b39 0xf1e1e38415064a 0x9fc20ac06d1e09) (w 0x31c17b80249b3b 0x396e19186d0804b 0x2a5a19ac33505b5 0x29c1094e5d81c2)) (q (w 0x39e617683409cd7 0x3a0e131839508d5 0x242a62ccc590e4d 0x1adc6fc47e58fca) (w 0x32ec3f081e69bf3 0x32ee03286828fc3 0x2d1262ec06518b9 0xca42284ea380ca))) (q (q (w 0x16ac65243d587aa 0x41c79b45df8bbe 0x29be53786f49e07 0x1d5a782cc611185) (w 0x378a78cc0ed01ca 0x12445864f298b76 0x3cde129863e961b 0xe3258bc539162d)) (q (w 0xf445e64f3d828e 0x3d3e0888850979b 0x3d5638088171ea9 0x12aa069c06701a5) (w 0x86c0b14f678042 0x2cc62118b309edb 0x3cf27b8c2d70805 0x2db455f4f3d854e)))) (q (q (q (w 0x19fc7ae867c9ee7 0x3cec5034f5d9ee6 0x3cee373898b12e6 0x228c7a28e671669) (w 0xe5c6e64f45902e 0x39547aa8f590d7e 0x3d1438f8c7b0e6e 0x373640b87010aae)) (q (w 0x22a421c871f11dd 0xd3c7ad4dcd9b9a 0x3cec6e68989069f 0x1be26e6c6ef1eba) (w 0x259c21683971cb2 0x396649289e112fe 0xd3c21683970d7d 0x27dc496898312d6))) (q (q (w 0x1bbc3738e591b9a 0xf447708cfa869f 0x2af42d385dd15be 0x39543578a3d081e) (w 0x10e41dd8f6b1562 0xeee22281f5157e 0xeec21cc6eb13e9 0xeee3778f5d069e)) (q (w 0x235c2e884bf13bd 0x259c459806f081a 0x1b9c1dd89d713c2 0x1bbc1a784451eba) (w 0x182c6688f28869f 0x229438f88eb102e 0xd3c4a8894d12ae 0x1b4676434f9eba))))) (q (q (q (q (w 0x22641438889065a 0x2acc72543bb93da 0x26c44c1867d126a 0x15fc5c686750966) (w 0x1b9c37589f713ca 0x250225fc34f0c1a 0x250c33e89351a0e 0x15fc5c684b31362)) (q (w 0xd3c25f89591216 0x37c44b9434f8dce 0x1bbc1ef896a897f 0xd3c37389f7125a) (w 0x1b9c7a0434f8dd6 0x182e3738a07069e 0x7d43408b6f1e55 0x2db4340816b0cf2))) (q (q (w 0xd3c30581f50cf2 0x7d4603868082d7 0x22261a7816b0c16 0x21e249ac16b13bd) (w 0x1fca559c2390482 0x11444f589571da2 0x397c55981f5181e 0x5f423c8f6f1c0a)) (q (w 0x3dc083810302f2 0x248c25e83c301c2 0x138c393899d1366 0x155c51a89951332) (w 0x160c5cc816b088a 0x24d4380860b19ee 0x1734283835e9247 0x141e22285d10b76)))) (q (q (q (w 0x267449181031ee1 0x1c0428389950e4e 0x160c5cc816b088a 0x2974456416b8c16) (w 0x2222491c4510a0f 0x1cc097416b82d6 0x2e7c781818d030e 0x2a744c448898496)) (q (w 0x182c0b581f50d02 0x3cd44c44935869e 0x24d60b5860b126a 0xc6c33c8b6d0d01) (w 0x182c0b5893503ea 0x2314340416b869e 0x2e347898d0517e6 0x5ac1a781f50afe))) (q (q (w 0x182e3738a070637 0x99443a83bb12b1 0x19d45d48e7f1316 0x12fa1ddc6e713da) (w 0x1fe477c83c31a62 0x12fe0fa8e650f22 0xeec34086e71d19 0x262c25f890503ea)) (q (w 0x7d41dd8681117e 0x5ac373831b069e 0x155c3058f4b0c16 0xa546ae416b869e) (w 0x197428486b88777 0x1b6474585710632 0xb6a25fc7370e72 0x1c241d5865f15ce)))))) (q (q (q (q (q (w 0x2b0439a86d70e0e 0x280a305c42d0d52 0x21d639f89fb19d2 0x1e8423e87a51379) (w 0x254c2d388dd13ce 0x32b450f87cf07b2 0x1a143548abd1406 0x28844fd85f313e2)) (q (w 0x21d437a885b107a 0x2c4423247a18be6 0x27ec1c78ac10a66 0x25b44f88931085a) (w 0x1e863d089f090eb 0x169c45c8a6b1379 0x27ec7628d790006 0x1d0c37a885b1442))) (q (q (w 0x2d0c4c287a113b6 0x23164e689f11262 0x216c41e8ee713cd 0x26143d089db1b52) (w 0x27246ec9cd0d0a 0x276c143873d1ad2 0x1ce450185f313ce 0x10b44fd86a91a4a)) (q (w 0x25b44e689f111ba 0x24c62ba89bc91bb 0x2c00880150fe1 0x153c67a85fd0ada) (w 0xf3440e85370aea 0x1fc607080eb137a 0x16f449accff0d2d 0x29762a8854f19ea)))) (q (q (q (w 0x27344988d0513f5 0x24c446e89fe9263 0x19cc4ff48dd93e2 0x2a764f389f11262) (w 0x22e43d0800313b5 0x21d44628985027e 0x27fc54e88dd12a6 0x27c44e6896d1262)) (q (w 0x20fc4388a1e8f43 0x21d63428287013a 0x34241be8a230e71 0x23162f98c0b0ad2) (w 0x26f246ec6e50f41 0x3a3c352493198ae 0x2c94530880905ea 0x27fa54ecb6f1832))) (q (q (w 0x23764e688dd1262 0xde442187f11e01 0x19141438af5013a 0x2761c9895313ce) (w 0x274501874110e9 0x14dc578866913ce 0xe5c4a98985137a 0x1b944ff409d8726)) (q (w 0x194446e809d06f3 0x22e43d0896d139a 0x17cc5f089bc813b 0x159446247f193b6) (w 0x15a22b2c6510ac2 0x26f443ac5370ae6 0x1fc44b685f30aca 0x273446e809d13b6))))) (q (q (q (q (w 0xe641bc409d8f42 0x298c1bc456592da 0x27343d0809d0aca 0x254c50f8984813b) (w 0x15961cb8c6c86f3 0x287a14bc29709f9 0x137404144fd8d1e 0x137609f838c8107)) (q (w 0x189a26cc4d90d29 0x181425147a18482 0x18423f8c56b0ada 0x30ec5de8c1f07c6) (w 0xedc0e281ac918b 0x270a46ec1fb01b6 0x1b1437b493190d2 0x1c8c25e84c30a62))) (q (q (w 0x18e449887030b6e 0x24c62db863d04a6 0x26d454781fb1abd 0x18f449886e710d2) (w 0x9e416d49318b6e 0x53c25186610756 0x1af46af85691a12 0x3b34395869b0d8a)) (q (w 0x14f454781a7038a 0x24c431c863d0986 0xeae2db8703034a 0x1af4232837f0cc1) (w 0x1cac21186c90d8a 0x23740a781ad1d9a 0x371c6af8d0901b6 0x18e4261853d151e)))) (q (q (q (w 0x16dc31e82611262 0xb34352852b04d6 0x36c46e81ad0e56 0x18e431e84bd1abe) (w 0xdfe54789310b6e 0xdfc12f83ab0a61 0x18e431e84bd0986 0x329c298437f8b6e)) (q (w 0x14f41bf82651b8e 0x18e438184bd0986 0x26d21bfc5b70c7a 0xdfc43483ab8dce) (w 0x16941db81c286ff 0x16dc38185391846 0x1bdc36284e28387 0x70c4e187230c72))) (q (q (w 0x18f4381837f0e4e 0x14c20e1c9310b6e 0x12b21bfc4bd0986 0x1e4c40881630f06) (w 0x26ea211c86510c6 0xdfc298c6e5194e 0x10f43ec437f8e06 0x1d5a35ec6e912c6)) (q (w 0x1b2625b811b0242 0x370448e86bd05b5 0xdfc31f81c50e56 0x26aa1bfc1a70b6e) (w 0xf0c1fc897b186a 0x2a3c4da81f50e4e 0x88c38185b706fe 0x201a1bfc8af1116))))))) (q (q (q (q (q (q (w 0x1af648e81c91b36 0x1401380b30181 0xb2417782fb022e 0x1af439586a51256) (w 0x97c49e8c9f151e 0x12f426188f506fe 0x16dc53681a50de6 0x2b2c49e41178e06)) (q (w 0x16dc37981170492 0x6960fa8680822f 0x272a08bca2b022d 0x7246cd82ef8dca) (w 0x248439385a5038a 0x45c37385390ae6 0x45e0e185b70e06 0x6b400380d71ebd))) (q (q (w 0x35e39383b70e46 0x100c06b842f174d 0x16941db82f905b6 0x26d429c87270e46) (w 0x45c2db87031242 0x37a44e840d78dce 0x16dc3938921158a 0x14e42d28ebb0e06)) (q (w 0x1c8c1f586e7136a 0x16dc38180d70e4e 0x1b944dd40d7822e 0x71629889c0822f) (w 0x7120e4c6e912c5 0x70c38180d70ae6 0x15ec2c083aa81af 0x1b8a06bc1c301ae)))) (q (q (q (w 0x21ea0e2c27b04fa 0x221217dc23b044a 0xdfe17d88ef0446 0xb6a1f5c0590719) (w 0x1caa217cdef0d26 0x35ea352c69b07ee 0x1c0e38186bd8bda 0x2cf2403c38f1711)) (q (w 0x2aec37c42b5856a 0x26ec37289c3072e 0xd3c40381f50d02 0xd3e0fa88070d02) (w 0x24743738e3d1275 0x7d43408a5091bb 0x170c7998e3d0dce 0x45406a8b428d03))) (q (q (w 0x23741a782611a22 0x1a454049318d02 0x494134888b0432 0x3ac4dc825511ea) (w 0x11141b88931056a 0xd3c13088d30c1a 0xad634088af11ba 0x18bc4da8da70229)) (q (w 0xffc48686370b86 0x1c2c66a838f100e 0x5144ee4115856a 0x1dec643434f869a) (w 0xadc08c89d1052a 0x3b443c587b102b6 0xffe33980eb045e 0x1a453889d311aa))))) (q (q (q (q (w 0x27246c985c31c7a 0x252c4da88b1111a 0x312408a82b5069e 0x18de5d089b4869f) (w 0x44c6114673856a 0x1a0629b8573185a 0x23546c9806907fd 0x22c444689c913a6)) (q (w 0x38f453886811296 0x31241a786730b86 0x132a1a7c115056a 0xfe4130892f1aa2) (w 0x15cc49986810b86 0xffe0098921123a 0x272a339c5730965 0x19cc4e986e51db6))) (q (q (w 0xaea339c3970b86 0xa1c0378b470602 0xd3c33986368603 0x1c0c15a811507fe) (w 0xad622f872a822b 0x35121a7c6550c89 0x99c22a43ff80d2 0x442514115822a)) (q (w 0x17c466946378a02 0x19ce2f581c28cab 0x2c5a381c005029d 0x1584252477b8b7a) (w 0x1acc24c865e8ac3 0x201e1ee8a3a8cbf 0xca41eb874105b1 0x33c43df42d9847e)))) (q (q (q (w 0x3cc44ac48dd808a 0xfde1fb8424921b 0x3aaa212c39515b5 0x1b8467a493187b6) (w 0x25b60878c74927b 0x15a24c2c6e10ad1 0xda24eec47708f2 0xd441e183d90ee2)) (q (w 0xe0432c873493cf 0xed45e443818db6 0x119c17682db15de 0x28ae216853308d6) (w 0xe6451dcb8f1381 0x29c62d88ade94db 0xcb4036874b0575 0x11ee536847a8e97))) (q (q (w 0x298a536c34b0c21 0x11ec4da8a818732 0x2a3e35489c088f7 0x10fc2fd8ab38e72) (w 0x1b5c63589c09577 0x2b9c547873495cf 0x14ac19d86d2951f 0x270444586790d52)) (q (w 0x25ec1e982250e96 0x2474207842d150e 0xa1c33a847b115e 0x27145478abb11ea) (w 0x1d2e23d8351034a 0x28ea547c0d502a1 0x26ec3a589490726 0x3a4a3a5c9b90dd6)))))) (q (q (q (q (q (w 0x1bac4dd85571796 0x17f46f1474b8e96 0x1b9c4a54a3b8c06 0x9f413c86669577) (w 0x2bd667b891c95cf 0x20da58bcf27126d 0x2bd41cc8b898dda 0x3c9c0098009001e)) (q (w 0x228c57ac9371276 0x71629b81c49743 0x24da5d4c57b0c81 0x3b2c49b4bcb8d52) (w 0x198a603c92d17e7 0x9f613e8279001e 0xf64485877106d9 0x9dc13d83c307a6))) (q (q (w 0x307e37389208cc7 0x2d920e2c7010389 0x1c4441b89250be6 0x33d408180170dd2) (w 0x2400987070996 0x132e2bb8537001e 0x156a624c22d1355 0x312449285f316ca)) (q (w 0x24fc39f86630996 0xb4451b88f3038a 0x24412882705ae 0x23a2265c00f0026) (w 0x137441b8417146e 0x9ec41284cb081e 0x24009882704f2 0xf644d544cb801e)))) (q (q (q (w 0x126426544dd8e7e 0x19a44968c1f15ce 0x132e4968bcb180e 0x156e5d088a30dca) (w 0x4fc5b28b2f0ad9 0x121a331c5770a6e 0x105c5724ae799ea 0x2e862518874965f)) (q (w 0x15c2425c5dd1095 0x1b643578bcb8946 0x128a603c7370e72 0x1bb46e44c1f8a02) (w 0x1f92636c55b1146 0x187a63ac90b07e6 0x17cc5d4461f8bce 0x2f0e1ca8bc29753))) (q (q (w 0x1fae48587eb06d9 0x31d6485839b18e9 0x1552643c40f0e25 0x9545e04cd18b8a) (w 0x15a40a78c1f19a7 0x138431e4cd58ad6 0xdac087840899d3 0x9dc13d82cb0fca)) (q (w 0x1faa3f2c90b05ae 0x9ec1e183d307b2 0x1aaa3f5c277001e 0x111c089864303aa) (w 0x18f2223c5c31342 0x26862f586ab8b6a 0x2e8626185eb1741 0x9dc13d839b1ad5))))) (q (q (q (q (w 0x33b611288f284ef 0x11324b6c5c512d9 0x4c207843f19da 0x1ce2676c00f0012) (w 0x128c66a8509085a 0x15cc2234cd58be6 0x33ee0a58bfe888f 0x1542688c5790ad1)) (q (w 0x2c446724d318aea 0x17cc6884ce5868a 0x351604581dc9a23 0x33426aec5c50a99) (w 0x17ac6844cd18b02 0xb2421884089ad3 0x1545ef4d9b8766 0x369e1a2838f1686))) (q (q (w 0x1d226e0c10906d1 0x32442a8474981ca 0x371e1b78c9199ea 0x11425b4c24116d1) (w 0xbca6e4c32d0452 0xaea179c58315ce 0x8c475b4ae78f2a 0x37a601a8edc9b9b)) (q (w 0x37c611f83d31cf5 0xa4a198c3311749 0x17fc6af4e0586a2 0x2b8e1e98ae28bff) (w 0x34c2725c5371a61 0xc629b80350062 0x3ac1ac81231911 0x16d42e0863686b3)))) (q (q (q (w 0x58a644c63d0c82 0x108a698c061007e 0x1e545a34e5980de 0x16f4005479580de) (w 0x12645cb4e8d8b9e 0x3a3e243854c972f 0x77271dc5c11c75 0xd72749c0d501b6)) (q (w 0x6d2755c0eb07ba 0xf2c14b41b58b3e 0x3aee33b83e09d6f 0x2d9e0ef8b6703cd) (w 0x24e2267c4cf0905 0xbb43e54939850e 0x100c3408daf04d6 0x1cac54c870503aa))) (q (q (w 0x217461185c30e46 0x13ac26f84b9185a 0x17d42b689331d0a 0x75629b84b30ad6) (w 0x1bf22f5c5eb1abd 0x16f42a746818afa 0x1f2e0818cd08e0b 0x2a6629d80fd0a9d)) (q (w 0x2fda611c2291a05 0x1cdc399837d0cae 0xdf439c46578be6 0x302c6888a2519a3) (w 0x195c681c6d91a46 0x195e5c385f30af2 0x2e1c2f985791a05 0xdf41e689489a07)))))))) (q (q (q (q (q (q (q (w 0x17cc5c38d030e6e 0x130c2ec4d039a1a 0x13846f14ecb8972 0x153a766c59b0a06) (w 0x3b462d385b10ee2 0x32a625e85c91951 0x2ca76ec5850ded 0x1bb44a8431f863e)) (q (w 0x3b9e37589509dc3 0x3b8477cc67912ad 0x3c4e375894a9e03 0x3b740ac8f01154d) (w 0xd0c39a4aa796fe 0x2dfe1328e208687 0x388609e813310a9 0x2d725b6cef916d9))) (q (q (w 0x243437d4b5d8a16 0x378a486c5830de6 0x1aec2dd8abd0c06 0x3dbc4048a610e4e) (w 0x28dc68e8f691d52 0x315c57887010732 0xe8c62b4edd92b6 0xd3c2b64edd9dba)) (q (w 0xd3e1bb837d0dc6 0x378c50e84990cf9 0x114c4ca88090b76 0xd3c76e8e67084e) (w 0x315c57887011216 0xd3e29b857512b6 0x378c1bbc5cd1365 0xd3c3ec8e550bfa)))) (q (q (q (w 0x256c38085750a6e 0xd3c18d894a869f 0x277218dc94912b6 0xd3e40981490286) (w 0xd8a229c0050225 0x14946f149b39e5e 0x3ec79749dd8a3e 0x30b40ea8f11088e)) (q (w 0xe8a0eacb870af2 0x2522223caa71a06 0x34147704aa78b6a 0x3442223c4471cae) (w 0x15e436c8d23144a 0x116c3204d038be6 0x334e2958cd29dbb 0x31277cc14b17c1))) (q (q (w 0xe2c1558b790096 0x143436082f70132 0x1cd437d86f905b6 0x1b6c1a5834d0e6e) (w 0x11942058251189e 0x2e3c19e8ed908d6 0x157c4a54099885a 0x1bec36d8a010dd6)) (q (w 0xfd43588b290e6a 0x2544222890b174a 0x3c4a128c42d171e 0x313c36d87370c0e) (w 0x1194128840b04da 0x10b45c7895108d6 0x242c18d870b0132 0x9462ee8ae88133))))) (q (q (q (q (w 0x11a217bcbed141d 0x3504320440b974a 0x395c377894a9403 0x2ca63778e56941f) (w 0x28ea5f6c6070609 0x196c560867916ee 0x3b66770890b0d52 0x3912536ca6d08c9)) (q (w 0x2522622c259188a 0x255a722c95918ae 0x25647228e571db2 0x395e2ba89489c8b) (w 0x283e4ac8e45141d 0x66437780991281 0x24344ab8a0f0df2 0x111448589490afe))) (q (q (w 0x266722894b12b2 0x256404c8b290df5 0x2e9204cce451296 0x2bdc1238bbd0666) (w 0x2ee41988bda921b 0x127c710856c8663 0x15aa507c8550226 0x353c2514af79476)) (q (w 0x144418f4b2990fe 0x19c0308afa863f 0x1446537862880c3 0x2ee62828ecd1579) (w 0x2f6e29b85770ad1 0x2ee65dc84011291 0x16d4722c9dd12ad 0x8fc2884ed99292)))) (q (q (q (w 0x16746534ee19286 0x229411e85109e03 0x14042918bdb1102 0x19dc76685a70a2a) (w 0x256c76c894d0e7a 0x2ee64ab89491772 0x3b345dc8f011bc5 0x2ee655d895709c2)) (q (w 0x25426a6cd4d0e75 0x2ee65dc8ed98dca 0x2532780ca291439 0x10fc4a04aa7954e) (w 0x3c46092812b11d6 0x2a9e4a68aa71c89 0x141628285011e01 0x1ccc37b86c112ad))) (q (q (w 0x16747668bb912b2 0x2b5c56e86288d83 0x169c2c185bd1d6a 0x250c28a89490e82) (w 0x1cdc207831b0132 0x2ee44ac8aa70b3a 0x255a360c6c11d9a 0x13843608de30a46)) (q (w 0x350420782ce95bb 0x250c3a088390ff6 0x2a9c3608de30132 0x2ee44ac831b09c2) (w 0x169c28a82410c52 0x2a9c04c89430e82 0x1b065dc89590636 0x1b063608add1101)))))) (q (q (q (q (q (w 0x2a9e2ba85370ad1 0x367a56eca3b194d 0x180c55e4bb9867a 0x39160388e5e9b3f) (w 0x2522766c9dd0c71 0x28ec5944f27902e 0x2aec7938de315ba 0x1c04385831b12b2)) (q (w 0x3c9c2bb89489e4f 0x1c2c18d89591576 0x33ee1228cfa9e4f 0x1b0632086c10c79) (w 0xe22794c49f0ad9 0x30aa795c34d028a 0x5b43604c2b820e 0x15dc29b8c0b0be6))) (q (q (w 0x14dc6158e209e63 0x1ba44a04e218aee 0x8b456b85349e67 0x256c4fe85cf1286) (w 0x17742cd84011bc6 0x2d941a68b9d0932 0x15dc2d38f330cc6 0x14dc42a80f70a9e)) (q (w 0x1342b645358aee 0x2b5e2bb86638a6e 0x14dc56b8c2b0a69 0x3cc44a645358aee) (w 0x15dc2ab8a4b0a6a 0x215407b832e8a6b 0x2564615856d009a 0x38842bb85370a6a)))) (q (q (q (w 0x14d63768940865f 0x25645b68951027e 0x2db62f986c095af 0x2b5a5cec5e10f35) (w 0x255a56bc13f1e66 0x3c9c4ab4e218f8e 0x88431185b112b6 0x32cc44080f31192)) (q (w 0x242c3728951093e 0x15b42ab8a4b065e 0x1774605894d19b2 0x2b5c29b85770ad6) (w 0x1bd2079c86314b2 0x2532079c0f30ce2 0x14dc2bb8ad71816 0x256c40b8af6865f))) (q (q (w 0x3cc4ab832f0e7a 0x3ce56b85770a6e 0x283c4a886490a69 0x33d407b8103020e) (w 0x256429b8ad715ee 0x3bfa079c57701e6 0x35423b432f821a 0x14d65538d0b079a)) (q (w 0x2c52507c5c11bc5 0x342294a4b8b7a 0x2b5e2de8e4088a7 0x2bde4858bed12ad) (w 0x23aa58ac57316d9 0x2c544a6822715ee 0x232407988a50432 0x86458a894d0466))))) (q (q (q (q (w 0x255a57bc0f3114a 0x16c44ad8a3d0082 0x2c5646485a71216 0x122c452806b1645) (w 0x20125b6c8810a2a 0x9a45b64e418e0e 0x21d436081190c72 0x14dc2b98c0b0be6)) (q (w 0x2bdc04c867101e6 0x10cc216814e96db 0x2646bd8f329dff 0x3bfc68f89569e4f) (w 0x3c9c3838de301e6 0x3bfc0a28f329dff 0x329c4ab4eff8132 0x3c9e26187070946))) (q (q (w 0x3c9c6f184991db1 0x26429b8eff0ae2 0x3c9e0a68f329dff 0x127c76c4f318132) (w 0x3cc67988571093f 0x3bfe04c85371dfe 0x3cc604c85371e61 0x250421684ff12ad)) (q (w 0x12e404c84a30dd2 0x97403d84f29e6b 0x121404a8a2d0d46 0x51427f88550126) (w 0x12f4630842d0d9e 0x15c45b68f31065e 0x3cd404c8f330a6e 0x26476c8eff1e62)))) (q (q (q (w 0x2560038a2c80f7 0xfd40a2834d085d 0x2340f38a2d07ca 0x29bc545442f84ba) (w 0x2294485842f1102 0x2544630895b0e7a 0x181c51d85fd0dca 0x19c45b6894d0bba)) (q (w 0x2bdc72e809901e6 0x256c39e80f3114a 0x2db44a6809918c2 0x253458a807b1e66) (w 0x1ee2d3809916da 0x189c18584fb0f35 0x1f6c41c885f134a 0xf243c487930f3e))) (q (q (w 0x3841618c8d07ae 0xc6c3d685a90e82 0x254c4a286e912b2 0x28ec26685dd0b4e) (w 0x48c2f9894d047e 0x250420b80f3114a 0x1ec4a1860711d6 0x1e3c4078b028617)) (q (w 0x31f44a7848b19de 0x1eb42a6832f08fa 0x169c185823f0aea 0x250c29b80f3114a) (w 0x25342d888c900f6 0x10646ea430b8be6 0x8fc16086cb08a2 0x1f04184842f8e82))))))) (q (q (q (q (q (q (w 0x218c52c86270a2e 0x16a44a284cd0bba 0x21943fd82c112a6 0x23ac3388a3b0dea) (w 0x25343a0823f0c0e 0xc2c4ac89430be6 0xc2e07988a500f6 0x13ee4ad881712ad)) (q (w 0x2af2185ca3b0616 0x1c0439b8c69063a 0x320c29a87ac8d47 0x3b32365c5370aea) (w 0x1f6e18585a70ae6 0x1f6c4a6823f1cb9 0x1cfc07988a5097a 0x256403d894309f6))) (q (q (w 0x242c2d3830b0d96 0x26962458b0290bf 0x2694581cf270ae1 0x256407988a50a6e) (w 0x242c2d3830b0d96 0x58c3c184aa962b 0x2c5442a80cd00c2 0x1214422894f1032)) (q (w 0x296442f84b108fa 0x219443187931022 0x253411f85a90dea 0x254c4a289570fb6) (w 0x3cc45286710a6e 0x256439f84bd099a 0x242c2d3830b0d96 0x33603d894309f6)))) (q (q (q (w 0x255a255c25f0c75 0x127c4ac44fb8fb6 0x242c2d3830b0d96 0x1b2c4ac85371606) (w 0x127e48585a70616 0x21943c9823f066d 0x21aa3c1c7430dea 0x1e0c45248558a2e)) (q (w 0x1e0c4d285708f07 0x204429b84b108fa 0x250c3a186f510c6 0x19c407988a500f6) (w 0x169c18586cb12b2 0x253424f832f1216 0x2b745d0432f929e 0x15cc3ed8d090e0e))) (q (q (w 0xc2c0668537065e 0x1a8c4ad40cd92ae 0x169c185894d0b62 0xcbe06688c91216) (w 0x70c4ad8c3509b9 0x1b2c4ac86710e0e 0x2324118890b0b4e 0x250c07988a5019a)) (q (w 0xc2c197857300f6 0x283a066c32f09f6 0xdf41d1430b8b6a 0x2bc437d8a250e72) (w 0x15d45538d0b079a 0xcbe07989590132 0x25040908a5511d5 0x4644a2803715f6))))) (q (q (q (q (w 0x127e6c4854e806f 0x18e431e825f1b59 0x3b43a444fb8e62 0x4ec09888248e93) (w 0xecc1768ef48f07 0xe34058820c8fb7 0x2352058c34b0342 0x252c42fc8b101d6)) (q (w 0x136440084ce90d7 0x8e01182e50c8e 0x3742172c2391aa9 0x22427944cf8bde) (w 0x4845d74089890a 0x58c19484d98236 0x21943fd879308a2 0x19dc1128c7f1356))) (q (q (w 0x46c0908afa8c8f 0x25ec1ec88d29003 0x1bc33b8cc29193 0x26962938ea6929f) (w 0x274226ec23109b9 0x8944614a0f9cca 0x2c0e09d8bfa95bb 0x2c565038c371311)) (q (w 0x2db61a28b21134d 0x3e607c810b1059 0x2e86447822911f1 0x1276153849d1979) (w 0x3d3a316c62d0f35 0x134c3cd4baf81fa 0x1144226871d0606 0x1952269c04519e2)))) (q (q (q (w 0x3ac600465584d2 0x109c374890e8e3b 0x1fac7844bfb885a 0x71448e4c018e7e) (w 0x4c3738c35905e 0x1a2a61bc00f0012 0x17ec00b88570a56 0x864118823b0886)) (q (w 0x30042268ced124a 0x21943fd891d0fd6 0x24fc39f8e6f0dea 0x24dc2ad8913186e) (w 0x2400782d105ae 0x23aa168c40f0026 0x189a16bc8f512da 0x28162688623140a))) (q (q (w 0x23da600c5570005 0x30064758c010dce 0x251a61bc4a30ad9 0x2bd2634c5b50b82) (w 0x170c77844cb8996 0x20e174808295eb 0x2e1a174c0570ac1 0x17d477c4561873a)) (q (w 0x32f62f681c2991b 0x3bba5d7c109175d 0x99c5d4425384a6 0x1af638386bc9753) (w 0x3572661c53d1ad1 0x17dc7564ced8afe 0x1416301850499df 0x1bea525c5391495)))))) (q (q (q (q (q (w 0x1c6544d55872a 0x2c363378b0c9953 0x2ffa6aec6031e01 0x4241794bff848a) (w 0x35a6335893885e7 0x2db2172c74105c9 0xcb47524b6d9bea 0x37560728e389b5b)) (q (w 0x312246fc74311bd 0x336422c4c498e86 0x1f8608787e088b3 0x237241ac2411069) (w 0x335425248dd8f9e 0x191e0378646894b 0x2ca269c7cf09a5 0xc4606580c30622))) (q (q (w 0x393a1bcc68506f1 0x17bc75f47cf8e0e 0x2a1c6184cd58b72 0x31ce5438c729beb) (w 0xb465fd82d1150d 0x1b5c577830d0cc1 0x1986005882c861b 0x20da601c2c91805)) (q (w 0xe0e23b84790706 0x13ca2c9c5930e2d 0x5145e544f38d3a 0x41440a4bcb801a) (w 0x17142bf8d149c73 0x393e2f98d089a2b 0x2f0269cc0fb1a71 0x26ea2fac5f519d2)))) (q (q (q (w 0x344a5e0c9cb02d6 0x397636c84b91a46 0x27d2752c5f31781 0x172c75286390a4a) (w 0x17c428286389d4b 0x172c3398ea51ba6 0x15cc4dd45cb9782 0x380a2e5cbc10b96)) (q (w 0x27125e0c6010486 0x16d44e24dd38b02 0x3a9e6a4831a9d4b 0x2822355c5ef0d55) (w 0x13842da8dd10a3e 0x3afe2928a089d5b 0x18f46a885ed1ba1 0x1bbc4ea4ecd8b0a))) (q (q (w 0x5bc31a83cd1ddf 0x25d47568ebf1d9a 0x2e1a756cab50c92 0x5641a883710746) (w 0x3ab47264ecd888a 0x17cc1e68c5702de 0x1f5a756c8c1138a 0x141476e477d8efa)) (q (w 0x16d45128dd10e72 0x342c4d88c570b82 0x26344e286cb154e 0x17cc2bc893f1d9a) (w 0x7f47b484089d9b 0x1b6c384864106da 0x1ccc39c8c910a0a 0x16d451287ed1ba2))))) (q (q (q (q (w 0xf34685896d0b82 0x24fc29b86cb154e 0xc6c2b085f30af2 0xdc44e28c919a1a) (w 0x36c27d81ac9dbb 0x1ccc39b81fb077a 0x14f46a787071a7e 0x14146e88d5f1736)) (q (w 0x6b62bc85f30c72 0x17cc2bc86391d7e 0xc6c148836d03ae 0x110c76680050766) (w 0x116c4ba814f1ed2 0x230418e81fd06fa 0x14fc514816f0e6e 0x34444c28b870db2))) (q (q (w 0x17cc2bc8aa70ade 0x289468589c483af 0x75c2f987331a1a 0x3ab47668edc83f7) (w 0x3434251865712ea 0x12e40eb81fb1a46 0x27120ebc5f30af2 0x17ac2ed41fb8b8a)) (q (w 0x1ce21d9c579079a 0xdf4221c7371a06 0x13ee2f98d0d170e 0x3ab42ed8ecd1921) (w 0x7ec1d984fb12ea 0x18f20fdcea50be6 0x17cc2bc81fb035a 0x18f42708640835b)))) (q (q (q (w 0x17cc0d681d703f7 0x19d46e141ad8af2 0x2f441558bde83af 0x25d21d9c13b1456) (w 0x6b44ea86490dde 0x6b477744fb938a 0x14f62bf89c4835b 0x11f456c8b1b1619)) (q (w 0x17143d6855513aa 0x27e44ad80eb11ca 0x23045048d051ae2 0x14f40d6897509f6) (w 0x176e07089c513de 0x133a512c5431319 0x18f46a889070a4e 0x89444d85c50c86))) (q (q (w 0x1dac6d688e50432 0x35c44ad8287081a 0x19d427d88c100de 0x14f44e28a2513de) (w 0x133e2ed81ad12ea 0x97c29585c50c85 0xcb4206889b11ca 0x28246b884cf12b6)) (q (w 0x27bc27d88c100de 0x25d429e89c5144a 0x16e42d241ad835a 0x93c0c644cf8346) (w 0x68c6a644fb9ba6 0xcb40df453d8e0e 0x16961a88ea6837f 0xbda1d9c1710765))))))))) (q (q (q (q (q (q (q (q (w 0x180439b45db8d52 0x300c16d476b8e0e 0x1d645338b21076e 0x282a1a4c53b0692) (w 0xede4e286e71732 0x1d6661586e11769 0x1c44144135826a 0x4cc4144a2580e6)) (q (w 0x1b845e94ad9827a 0x147c6e842f385e6 0x374c71d86ab152a 0x28fa54aca09049e) (w 0x275251fc5390b6a 0x17045358bb58dce 0xcfa5e8c1ad1416 0x3da435386d1061e))) (q (q (w 0x17dc35789270e72 0x1a9e35386d0867f 0x282428f8581067d 0xe441cd8a95067f) (w 0x278c51f8bd11ba2 0x37441b8833e952b 0xcfe0f48a3f17a2 0xcfc4ba8b651769)) (q (w 0x37442fb81ad1416 0xcfe4f18a3f17a2 0x93c27d8135030d 0x2a544f185810212) (w 0x99c5528a00826b 0x42449f85f7067e 0x28fc5e88dd10b02 0x4d44838a9513c6)))) (q (q (q (w 0xcfe1db89d4826b 0x61c0c6875915b2 0x1ba420f44fb8212 0x13ec1cf8a0b02b2) (w 0x188c2ee856a89f7 0x29ac29b8a590b4e 0x1bbc63f89d510c6 0xe7c4c68a0b0e86)) (q (w 0x13ec10c81350736 0x299c0ec83489403 0x7646e343499532 0x1bbc4ea8a6b0a6e) (w 0x11141a48a2504de 0x13ec09a860d127e 0xd260848a010312 0x1d9c03a859b1af9))) (q (q (w 0x29ac5f885370056 0x98c12c83b713aa 0x62427d81350c1a 0xd244c64a258212) (w 0x3b021a4ca01144a 0xd244ba841f068a 0xcfa1a4c10902b2 0xcfe1a48975027e)) (q (w 0x26140628b5f01a1 0x2cc2cd82ed1b72 0x300c76587670812 0xdac0ec834704de) (w 0x139c01a802f190a 0x2fc429b813d15b2 0x4d4306810914d6 0x13ec1a4816d02de))))) (q (q (q (q (w 0x31460682f2818b 0xd240b786e91416 0x31619f837109f6 0x16742cd84570e6d) (w 0x14dc09e8767190a 0xedc4ea8a6b17e2 0x183408480c50a82 0xd240b6816f026a)) (q (w 0xa413a40c589f6 0x282a068c1091856 0x25d209ac6e90b4a 0x3160628135182a) (w 0x160c2bb8bb51415 0xd141c440c5818a 0x4cc29f8c0a826b 0x3144e241d98af6))) (q (q (w 0x150c1d986f8818b 0xa5c5be426f93fa 0xf2431642f38612 0x2af4011895b0e32) (w 0x135c15b8329064a 0x2c4c4a7806f16fa 0x177427c85710916 0x14dc0668ee10c46)) (q (w 0x25144a982951292 0x216c51088650f72 0x1bd44318a591022 0x1d0c11f84450ce2) (w 0x178440c433f92b2 0xcfc52a80371802 0x5641d4894512a6 0x135c2228ee109f2)))) (q (q (q (w 0x253c010881100de 0x33c29b85710916 0x296431185dd152e 0x33433886f510c6) (w 0x8fc4ac89490232 0x1d4c17940378e82 0x33c01b8941024e 0x122c4a78a970042)) (q (w 0x33c431185dd0ae2 0x1ee45108a59008a 0x219442d88630ff6 0x254c4ac86710dea) (w 0x4643a0823f128a 0x864a480cd0a6e 0x38401bc06f1421 0x15d42ee8a3b19ea))) (q (q (w 0x14dc0668021079a 0x4643a0823f1292 0x57c65d81648043 0xbce5378098808b) (w 0x17743038f0f0c45 0x2642168f32867f 0xece34e803a8693 0x1ce438386af1bc6)) (q (w 0x1bcc1a484ff0e6e 0x255c30b833d0132 0xcfc28d88811216 0x18a428a80f3114a) (w 0x26403d873d15ee 0x264338873d05e6 0x255c200872480f7 0x242c03d895b1c42)))))) (q (q (q (q (q (w 0x38ec6de86c080f7 0xd2623e894e85e7 0x1cd21dbc0cd1291 0x1f3c36b89dd1236) (w 0x10064858c6b0d52 0x302c17981191e19 0x16ca179c5370ae6 0x12142aa441f891a)) (q (w 0x16766028c4e89f7 0x100219ac33b0669 0x3bec77389570cf2 0x15e42238b868803) (w 0x10064ab84011296 0x130c68284a310fd 0x14dc29a8362888f 0x229407989488b4b))) (q (q (w 0x255c682895106ea 0xc6c68088390fba 0x105c200894d076e 0x23ac37980991286) (w 0x33d21bac5dd0c0e 0x252401085371666 0x20e43c9822d114a 0x10044a68a3b1a02)) (q (w 0xedc30388eb0bba 0xc6c37980991286 0xdd61ba89411d32 0xdd4379832f1291) (w 0x12e426185d4865f 0x255c33c8ee686eb 0xcbe197894b0dee 0xcba1dbc51515d5)))) (q (q (q (w 0x123455b45b396b6 0xedc79145d58a2e 0x176c2ee8f11150e 0x1d04485865b0d52) (w 0x2534452823f0636 0x1bcc04c89430802 0x3bec4a589570cf2 0x16cc1978e571296)) (q (w 0xc6e72b832e8133 0x184785860f1645 0x3c4a197c6830eae 0x26604c89510636) (w 0x2d3a18dc6770079 0x26459e43b78116 0x2bbc56944019296 0x845a045b385b6))) (q (q (w 0x253403d8943047e 0x3cc452806f05e6 0x17cc39e894c8043 0x1ee04c89590e72) (w 0x25640108d2118fd 0x256c03d80218132 0x1ee4ab86a91a4a 0xbce2b8865d0e75)) (q (w 0x1ee200807b1291 0xcfc55e802112b5 0x1d0c37a886314b2 0x3cc45280cd0ce2) (w 0x2644ac89570d52 0x18e424c830a8043 0x17cc4ee88750ae6 0x255c010894d0f9e))))) (q (q (q (q (w 0x2644ac89491576 0x8603d842d1286 0x3b6203dc0ff1d79 0x8604c89590042) (w 0x31a066c4d30c51 0x1ba44ac40f3811a 0x8601089410132 0x390204cc5c50955)) (q (w 0x142c02940ff8986 0x13dc64c89d080a7 0x17dc5df430b8b82 0x10061cd8ba2867f) (w 0x12ae27b88171369 0x35a285c5f71c25 0x142c25580d78bda 0x12ac2e189b48957))) (q (q (w 0x1cac3ed86d08957 0x12ac4e8460f8d32 0x100620080208957 0xa941c68a4d0ccd) (w 0x1b5c36d8aef19b6 0x1b4434e84270e6a 0x1bcc49086a91582 0x25f417785250c7e)) (q (w 0x274425589d50e7e 0x13dc35e8c628c5b 0x25f44e8862d0a16 0x18b625589d50e7e) (w 0x138427b85b51369 0xd644b246718a3e 0x1ce42c0842d1162 0x23dc2fb86af0c82)))) (q (q (q (w 0x171418584f711aa 0x364c4da85c10b6a 0x1cfc4be862d0ce2 0xc2e4e884ab13aa) (w 0xc2c01088ab0259 0x275439f897d1242 0x82096c9d10956 0x3094231430b9622)) (q (w 0x1c044908431084e 0xd6469282ee86b3 0x1d0c39e897d13aa 0x4b64e8812d138e) (w 0x17a21acc9210e49 0x26d2231c9211cd2 0x343c2cd84f70b9a 0xd6423189651dae))) (q (q (w 0x10b4631435993a2 0x13a42a689b488c7 0x17dc36c86d109ee 0x1cd431a862f0c66) (w 0x1f3c3548ac109fe 0x274423186e51396 0xd644ea873d138e 0x183a231c12d1242)) (q (w 0x329c27b86350c5e 0x34943e786a917d6 0x4b417787011242 0x1cfc4ea8743138e) (w 0x4b623189d112fa 0x13da255c3f30041 0x13da307c5ed0bee 0x18f432085b50a3e))))))) (q (q (q (q (q (q (w 0x163467a462d9c76 0x19c600e86528c6b 0x1cda360c5731341 0x179479147198e0e) (w 0x1aa445d4725844e 0x1f761c88b6c8eaf 0x208c29c83b501bd 0x294051875105b6)) (q (w 0x37e494820d014e 0x292c1dac3b905b5 0x29c10480a50ea2 0x826046808b1252) (w 0x1d421dcc4870aa5 0x22063bd887f8c12 0x37c10488a58426 0x914045808703b6))) (q (q (w 0x24a46f6808d039a 0x2f428940df8116 0x73c5178750817b 0x2fc28941cd8b7a) (w 0x15c02a86b70642 0x2d2441180110406 0x37c12280a5039a 0x73e0d1808d010e)) (q (w 0x322026c04d0179 0xc3c026805b0a02 0x73c10a8315063a 0x78441181a30022) (w 0x23412281cd1692 0x13605280df010e 0x13205ec5bd16c5 0x84a026c08d1102)))) (q (q (q (w 0xb6c0d08ded0c12 0x29c0458929009a 0x91406f80bd0ea2 0x914452404d811a) (w 0x208c05181c7011a 0x37b4043804d01f6 0x1364dc808b1252 0x26e205ec0fb1371)) (q (w 0x1dec4dc40df8b9e 0x77c06f81c78ea2 0x13412280a7017a 0x140c3a841cd833e) (w 0x1f6c2cd80c709c2 0x2f449481dd03be 0x13412281cd041e 0x1bbc4e441cd833e))) (q (q (w 0x7340a0814312d2 0x7362cd887e8287 0x73410980a7038d 0x3540ef80df048a) (w 0x50c0cf804d048a 0x166c06f8750838f 0x67c10680a70422 0x2f40ef40df848a)) (q (w 0x13412281c701be 0x3202026c143033e 0x3ca441640bd8c06 0x50e2e084fa81bf) (w 0x1d620e3c13d1e51 0x35aa0bac17502da 0xbf20e6c3450722 0x1a8419183f503a6))))) (q (q (q (q (w 0x2b9c47082930772 0x2e4462d8f2d0b12 0x69403782871992 0x8640ff86fb0042) (w 0xd141a582db13d6 0x2e3c2998a2b0dc2 0x14342168d6f1792 0x183437c86690e5a)) (q (w 0x73e08c81590aae 0x11946648ba511b5 0x184472886b10042 0x16744fa83450696) (w 0x10b46b78119039e 0xf0c6ec41cf8df2 0x1bc2328287168e 0xb6c35c83391ca2))) (q (q (w 0xa5418c86590696 0x28541c583870042 0x14342168d6f039e 0x20b20e7c6eb0df2) (w 0x240a0e9cbd501ea 0x76e08c81250aca 0xa62104c5fd01fd 0x2c6438e420f81ca)) (q (w 0x1bbc4da4293900e 0x2e445fe81508533 0xc3e1a28b431b4e 0x18f218ec5ef099d) (w 0x2dc21a5c2610b8a 0x2bbc1e0438b990a 0xdba1dcc2db17f6 0xfcc5308a4718aa)))) (q (q (q (w 0x844287820c87e7 0xe3e1c78020841b 0x133e0a681451059 0x2bfa286c5f31be9) (w 0x36ac010450f94da 0x162637382ee8acb 0x822cec8ab0041 0x28ac3054497892e)) (q (w 0x1a8633f8b008bdf 0x1e8a154c2a90041 0x168c1df85531eca 0x2f920f2c1e50db2) (w 0x91c1998611174a 0xefe39e8aa28667 0x38e23a8c0c51181 0x16c44694759851e))) (q (q (w 0x11945608c768f47 0xd660fa835890ff 0x1f8a440c6e7138d 0x35cc4e247e381da) (w 0x22ae23d88ae914b 0x380a452c8a51181 0x15e433948bb8c02 0x23ae0d689e28ce7)) (q (w 0xcba38cc5ed0e31 0xcbe07680e50f56 0x35723d5c28712c1 0x190a485c6b30932) (w 0x524794491b8a4e 0xe641cb88a89253 0xf5e1eb87c49283 0x15fc6b88d6303a9)))))) (q (q (q (q (q (w 0x358c0d289d11382 0x18341cc8e3283ab 0x238468a89028f8b 0x1bdc32b840d141e) (w 0x1bc71e89890afe 0x27043e288bd0f16 0xf4c48c89eb0042 0x6b44e08e3d1312)) (q (w 0x6b64f5802103aa 0x27040d683931719 0xb9447041ad92e2 0x2a1c4c48bd907d2) (w 0x17941ef80c504de 0x4fc09b89d11206 0x74c58e8ccf1826 0x277c49b88bd1606))) (q (q (w 0x2a3a0e9c3450726 0x1964672873903fe 0x10b42998bdf1456 0xe4c5a1881b1b4e) (w 0x10f45ec41d5868a 0x24dc0f689c08a67 0x1c5c68d88728caf 0x195c47085b107b2)) (q (w 0x2624401823f1c56 0x277c49b855703aa 0xd142998a0902b2 0x24dc1ef80030726) (w 0x2f620e9c1d313be 0x5ac4e041d58852 0x1fe4643838487bf 0x2d043ca8791052a)))) (q (q (q (w 0x28244f5823f1c56 0x28ac10c87948853 0x76c5ef86f9052a 0x277c49b84291312) (w 0x25c40d681d30042 0x9ba0edc3df13d6 0x2812137c8bd126e 0xb042288329064a)) (q (w 0x24643f988310853 0x2dcc48185e5045a 0x9bc4c4880307a6 0x277c4f581db117a) (w 0x74c01089fb1352 0xf7c5048971035a 0x1794116842883b7 0x10a62c1888884df))) (q (q (w 0x206425b832f0089 0x189c26885a90a2e 0x135c5a28db10c46 0x8fc6ea832f80be) (w 0x240c21488bd00de 0x1fcc5b4889704de 0x29f4407879114b2 0xf4c1aa87d50fae)) (q (w 0x27ec4d489891006 0x73c39b44299412 0x35520e7c42d0e6a 0x10a40e788bd1b1a) (w 0xf7c4f58287161e 0x277c0ed89c10db6 0x25c40d681d30042 0x37e26780de839f))))) (q (q (q (q (w 0x73e0e787e913a1 0x246466c878b066d 0x17447468a0907a6 0x320c037840d11c2) (w 0x15d44c4823f13d6 0x103447041db8a6e 0x37c1b1806f01f6 0x27ac2ba853703b6)) (q (w 0x20c419740df9312 0x1bc48c878b1016 0x76e1438dd50cea 0xb1a17bce9d05ed) (w 0x1e343e98a0f0656 0x2d146da432f93f6 0x203c3c8841f1682 0x1f543eb85a90b5a))) (q (q (w 0x9bc163832b19e2 0xc94197886f1066 0xb6428384510e26 0x200c1e98b0f00de) (w 0x37c4e883ed1412 0x22f44c4823f1382 0xa1c0e78399072e 0x26a44fd81d30042)) (q (w 0x6b44b889eb13be 0x122c2ee8ab681bf 0x2c8a0d6c56d0ad6 0x6b408c8f231096) (w 0xc01041ad80de 0x74e0928724839f 0x2cec4958d6103c9 0x21ac1fc85d11982)))) (q (q (q (w 0x3844be89b513aa 0xcde0da81dc865f 0x2e3a1efcaf1136d 0x894591441f872e) (w 0x1bc2458515024a 0x38c57588f90cea 0x22cc1bd8a87087e 0x2e3c36b83990e6a)) (q (w 0x249433c8c6b0d52 0x38c1ef89c681c7 0x37c33c841f12fe 0x812071c9d712ce) (w 0x2c6ba85c90126 0x26d2049c31d0492 0x16e4005431d8e96 0x26c418e437b8b92))) (q (q (w 0x343406f867901c6 0xf7e06f867901c6 0x258a20fc3e903cd 0x19e407189b107be) (w 0xc45340e381be 0x1e521efc9650d02 0x2864092848b1d2a 0xe8c0378c7b044e)) (q (w 0x1aa42ed8583114e 0x19e43288e431a0a 0x38c1a8896901be 0x1ef44b2442992c6) (w 0x10a64b180df0852 0x21021efc3df0041 0x23b428a854515d6 0x13464878a19156e)))))))) (q (q (q (q (q (q (q (w 0xc8c1b68a9f1601 0xa5418a8dc507d2 0x43c268848b0cca 0x1bc4b48675121e) (w 0x134620786a9047e 0x13444658c2f14e1 0x177439786df081e 0x8fc32d8c6b0bb6)) (q (w 0xf7c3858b99114e 0x206c4ae874112c6 0x37c33c84290042 0x5ac4b143df81c6) (w 0x258a1efc3df12ea 0x34141ef89650aea 0x174c41d43df81be 0x247436644298b7e))) (q (q (w 0xf7c6828575138a 0x37a268c0df0cf2 0x241a2a2c3df16aa 0xbdc21f848b1432) (w 0x275403786a90bb6 0x134413e8545114a 0x37c5c7867901c6 0x24643c5427d87be)) (q (w 0x34c454244d187a6 0x15160378675168e 0x114418184d9058d 0x29f43fb832b0e26) (w 0x2d042a287b10e8e 0x39ec07280ed09a2 0x151633a806f05b2 0x2cdc3a083d3047e)))) (q (q (q (w 0x19444e489931b26 0x8413e8b8f01c6 0x37c33c83df16de 0xa1c2a245d3813a) (w 0xf4c11f89b9131e 0x174c2ba897b0e82 0xe5c68280e30ca2 0x2dbc010827d171e)) (q (w 0x27406f867907be 0x151606f8d051b16 0x25042e9c3d31159 0x9f433c8b6f0042) (w 0xf7c5c78399116a 0x10fc2ed465781be 0xf7c06f86790cb3 0x1fcc137889f0ccb))) (q (q (w 0x195c3eb8a7d14b2 0xe6445c81770a8a 0x25041e980e30e82 0xf7c5b78021171e) (w 0x195e13e80df0cf2 0x37c33c865911dd 0x19d455b465987be 0x23ec245851500de)) (q (w 0x19942ee82f715d6 0x196c35485db150e 0x2fcc32c8741047e 0x2e3c1cb80e30cf2) (w 0x195c13e83df01be 0xbdc2458e4884fb 0x2e3c07186790d52 0x195c2a283df01be))))) (q (q (q (q (w 0x3a3464140df84fa 0x14dc2ba854c81c7 0xbde071836284fb 0xf7e0058e8d09f5) (w 0xd3a097c12f030d 0x4f4416434f8c0e 0x1bfc4d888ae89f7 0x22cc5ba89b68a8b)) (q (w 0x363467c45458a8a 0x15162a28679117a 0x22cc457857f10cd 0x16146748e4c8caf) (w 0x19963598cae8cb3 0x1a062c28d051311 0x240a366c16b11e9 0x19641af46ff8bf6))) (q (q (w 0x105c37f8903049e 0x1c6468286650d02 0x93e20780df0b0a 0x26da37fcd0513bd) (w 0x93c392c6ff0b06 0x195a127c5450cae 0x38dc13947258e4a 0x1122139c3c307a2)) (q (w 0x1cbe10c8265181e 0x138c53e86430fe6 0xa1c2e3827306aa 0x1c0465e89eb06be) (w 0x1c2c6828ea717d6 0x1bbc4e842738b0a 0xd7c36089c089c7 0x17cc72686590a0a)))) (q (q (q (w 0x1cbc2c286ef13a2 0x27ac4568a7d0fe6 0x9cc4758d0507a6 0x1c942c280df049e) (w 0x13ec409424f8cae 0xe7c6828e3284e7 0x1c942c2824f0042 0x195c39286810cae)) (q (w 0x71c23a424f8a8a 0x1eb413e8c8301ee 0xe2c01044fb8a6e 0x257c1ed8eb68717) (w 0x4cc409454586e2 0x160c682427384e6 0x2e3a32bc98912f6 0x37745c146598742))) (q (q (w 0x196632c8d8c8d03 0x195a340c6811709 0x33dc4e046598cb2 0x195c32c83a1179e) (w 0x22a46d285da8caf 0x196632b88bd0cae 0x195c32c86791179 0x12643028aa68cb3)) (q (w 0x1cbe32b88bc8e4b 0x1cbc33c8af1115d 0x195e32b86591162 0x37a32cc5390e09) (w 0x1cbe45887058dde 0x27aa3a5c24b1c89 0x26e42c187bd9a0a 0x338c01047c58e5e)))))) (q (q (q (q (q (w 0x1fa6300865a8fa7 0x19e4409cd8b0df9 0x20ce1438ae29037 0x8b44e8881b0042) (w 0x1cbc1278741082e 0x206e06f86570f8a 0x2ddc369850309ed 0xc8c32d87e90d52)) (q (w 0x1f1412787410896 0xf4c33c881b11ee 0x103c2ed45038cae 0x204c010465b8cf2) (w 0x1cbc33c865b0a06 0x2c7c097450393a2 0x140a097c24b173e 0x2702281c0df0dde))) (q (q (w 0x22f44818503146e 0x8452485028cb7 0x8b445e89eb1066 0x1d0406f865b082e) (w 0x3412127c657049e 0x93c28185571b16 0x140e6828a08849f 0x34144e0465b849e)) (q (w 0x339c2dd89348e5f 0x1cbc29b8b7109f6 0x196c32b84450ab6 0x14dc0e38f0289f7) (w 0x13ee27d8d051382 0x34144e0816b13a1 0x362a27dc4fb0cb6 0x22bc27dc4fb0e0a)))) (q (q (q (w 0x1bcc6c488668caf 0x93c460865702d6 0x1104109424f89f6 0xfa46a24441814a) (w 0x1c1c0d18ca31082 0x77404588408347 0x4ac3ce44fb8882 0x196e005887c8caf)) (q (w 0x271a1e3c917078d 0x1bbc001479d8dde 0x93c06f89df0007 0x1fa637b86790f8b) (w 0xe127800301bd 0x12e46778c831d1d 0x17cc2d248138fd2 0x1fa4682893713a2))) (q (q (w 0x1a5a2d2c0df0dde 0x44429c85550286 0x1fa440985a51942 0x37a413a45a58042) (w 0x37a3f4cca10222 0x1982271cd0509c6 0x350c27146618022 0x16d468283730cc2)) (q (w 0x169468287c50b82 0x1982271c9c10042 0x16962e48e290b72 0x138a330c25f1235) (w 0x15e414c44e39a0a 0x1f1627180df136e 0x1e72409c6b31b3d 0x138c3e2857f0aea))))) (q (q (q (q (w 0x146c44b44e381be 0x196e008865a8f8b 0xe27180030041 0x3b4a271c7fb1129) (w 0x271c43588d50466 0x26d42e185d100de 0xfb44e489211db6 0x93c0ac800306a2)) (q (w 0x23541e88de49037 0x15fc4e3823f10d6 0xd441f6881b12fa 0x212e12781590006) (w 0x1a8c7968e191331 0x15fc4258f150ba2 0xfb449080df06e2 0x93c0ac800306a2))) (q (q (w 0xfb44da881b0e02 0x93c0ac800306a2 0x2d1458c828a9037 0x8cc76a406780ce) (w 0xd44214856511a6 0x15e44db8813049e 0xc40d85751372 0x20ec34c89c08517)) (q (w 0xa2c51a86a30bfa 0x206c2ba8b171026 0x3b4033428b8ca2 0x49c14d879480cf) (w 0x10a6731886c8537 0x1bea2b2c28b0e5d 0x56406f83710746 0xa2c0018351049e)))) (q (q (q (w 0x3164086885c9037 0x34141fc899d1676 0x159440d85d10516 0x3414772824e9097) (w 0xc1c44b48678516 0xd5c06587d5101e 0x13ac1e1845f08ba 0x217403b84870e56)) (q (w 0x320c070847d0f86 0x1c947a887ad04fa 0x341412781591252 0x1bdc33486fb0006) (w 0x332222fc5370516 0x93c47089030246 0x3b6a435c0df0006 0x117c435486d9ea2))) (q (q (w 0x3b5222fc28b1a0a 0x1c2c222845f065e 0x564001835107da 0x219c1458d05049e) (w 0x34144e0881b1096 0x12cc4ef432f8516 0x341400183510df6 0xcbc2b2881b0516)) (q (w 0xcbc14587bc865f 0x341440189de8517 0x194214432f8516 0x1ac04143ed81da) (w 0x6c3a287650e36 0x57c54d811d024e 0x1e443ae887302ca 0xf742d887d70ebe))))))) (q (q (w 0x37c1b8895f100e 0x93c119800301d6 0x20e14589c50037 0x17ac2fa86551075) (w 0x26d447a888b0af2 0x864118897b136e 0x5840b281190246 0x1f5c3c880eb0526)) (w 0xa2c04188eb100e 0x1bc12780df0006 0x83849e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16711999540),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1121523309197664285),(14,1333122666856620037),(16,1474612),(17,59928820097061),(18,515044718533180521813973803150),(24,1121514519010779269),(27,38689205319407377899003924),(29,9150670557827942711472),(30,1477237857751449625),(32,1139543209829441698),(34,123622995624126564075249684),(38,716158662280880228),(41,15436669071),(47,1261055726567235591),(48,1787965337627672585),(51,454892701570244613),(60,10201727113),(61,65287897924442826694860933),(65,1121523315036045341),(66,19949194611138482535448580),(68,71334740884036637108084869),(73,41543263486129594965541750688483278981),(74,544759509646406076895413239941),(76,68010268680586249578455185),(78,7181353014),(80,9335137974922451001506),(88,4178646852091206847815849136537744),(92,9150670558927454314672),(94,1117015317564457080),(98,138550613057660),(102,34714589253346585539285605583208449407616006193184),(104,65289853400927223210385541),(105,12101532542244747419653),(107,139103322202233),(108,5071162016309453935514758474547380),(111,16711999542),(113,7969952822025702842501),(121,62871706577752443885592718),(124,1080963426908545158),(127,131956832190683),(128,55617266207344130883035289),(138,139103321989303),(139,15436775545),(150,117656402206806),(151,594276507640458780006126092433),(154,828762948898177174),(161,8302007727800557142149),(169,12987084341976316256273),(174,12654610563498200170504),(181,16980287575),(186,64382089111533783996244101),(187,548888),(202,2150128559605231334346751075393563),(203,38690090808125926412550152),(204,1085495616254386338),(205,9335137990865302495394),(206,999917329072046230),(209,38385961615493903578731410775338025105),(210,1139537711398584407),(214,4381532852078981889769407147933721),(218,995397782834733202),(220,56826192044970959208398996),(221,139103322169534),(223,316944084526723304384725393416),(225,1139534415682822360),(226,139102651064483),(227,8523368657784918974599),(228,14228570233),(229,105565331071040),(230,959367338091905177),(231,53332085735449),(233,4722803379867624923161),(234,8523265057949247488175),(235,1333121018596032520),(236,123709487784083),(237,174245343201140143798435789138467724984345),(242,41709335843585800664999199677074276492),(246,64382089111547529435299997),(249,1135012121739755550),(250,16979599447),(251,108312969494662),(253,1013431976446238880),(258,67405731727066671241920652),(259,552184128157874140629813043340),(260,131956832166103),(262,7637807818416556556438),(263,17614360195764928003636770164286070788),(294,65289115531152180200521876),(295,16711999512),(296,67402337373001732044849184),(297,8301967182756440096913),(311,479170744340970699508696038867742411423775),(312,1121500773102297223),(313,594281042514392541241344729220),(314,950360688592978068),(315,959372835650035865),(318,1121517267924459716),(321,10920940921527000735752),(324,23891582981),(325,16980582631),(326,1135039612819611855),(328,11544076420),(331,262463237744594294381683556356),(332,14363033655),(333,3726490030008040628231),(334,303566435420301727351683638885278209376392),(335,10920940922624566042631),(336,732949363142068962167430905862),(340,959372835784204340),(341,126455515504774),(342,126456052375686),(343,316932297389292586809755336712),(344,72845418376549429549342860),(346,9335115471768325136545),(350,14020102025497817784365),(352,96718788498638895130607647),(353,316932297389292586809755353108),(354,19647073881740212246355976),(355,32038858770779428822024222),(359,11806492721257092988945),(360,105015642783865),(362,7932955736791659626649),(363,8302003193961137995806),(364,309516445471616158100183261192),(365,102266259734690),(367,1878058225996537901),(368,927837191354343567),(370,563003286044024861),(372,126458401448087),(375,126458199482454),(377,619039843300095640392799936662),(379,7969952822025702842516),(381,711647910324084761),(383,257515709196756299360782983176),(384,10920940921526195445785),(386,8892330548759025148061),(387,12101532540045589946385),(388,1819512527936503857),(389,869298643609600052),(390,75868876875959185482023074),(391,529902719235309212061163307160),(392,515045321926098099812703469702),(397,1477247203600285721),(398,136903560691895),(399,131402243891334),(403,1783483730447704081),(405,1387177408666705956),(407,9187519003381078687873),(408,58337460022472785783922833),(409,596753596976872535763031662740),(410,1085469776657268881),(411,4482878044082744748514611005898892),(415,1085491219751624864),(417,75566719032368898040397968),(420,887279503456911385),(421,8302034751048126046365),(423,8523368657781697798276),(425,8782600302465699976346645444075528),(428,139102583791745),(431,131956026753228),(433,972894631594459268),(441,118761551470739),(442,1135030266232471759),(443,9335178519965427450061),(444,14020390286112351821931),(445,1013431426018943109),(447,864777999537676313),(448,1049465719052722343),(449,534855082711522775972787028022),(453,534855084593248318369779728436),(455,106115288719412),(469,14363033721),(470,136354877866039),(471,5111763974927156791759565879345288),(472,1004420927289032734),(473,74962293182692814098923693),(474,1130507421997170850),(475,72845455256526777952116878),(476,477901681245503284826908868729),(477,824256598410518567),(478,14899699867),(479,4612231007312170688537),(483,435582699456832637606422548277287928897542),(486,1121518367436087446),(490,11806492703663564521501),(491,123617277219031559224901678),(495,65894427121817113412665477),(496,1333122667527831577),(500,851279847053607069),(501,7342659925882862485639),(502,454892701100457989),(505,9335133471322823630996),(507,9334921801041160978591),(511,1261024939771871249),(512,8892199927327266906164),(514,1135012671898681519),(515,1135012671898681500),(517,58337681351883070110957725),(518,3726535066004113006600),(520,14905446628856175190060),(522,1333122668668682257),(525,1607802660835196936),(527,544748327599101491687795622028),(528,9335169515514951745656),(529,7647018130941633363885788957450248),(530,72846082535909921343643801),(531,106115691282594),(532,3726481007414951968776),(535,3568289390562598732611920067987327424508715033),(540,16108011607),(541,8523220018653901873302),(544,8191142586633432547473),(545,9187528011130492084414),(547,9187564036628573511814),(549,38689352762739087586533424),(553,810733705035423879),(554,1139516820879048857),(556,569517707998579912017085382804),(561,963876431787401302),(567,80273342496835),(569,139104395993295),(570,887298196832829572),(571,896305396087570564),(572,950348591616016516),(573,136903426236569),(577,1459221259950268420),(579,13691822212),(580,14228693124),(587,8892330548760434458676),(590,1040455772629557383),(591,66498779337617298539855896),(592,1071983719874216099),(593,126457663250566),(594,4665511347147305406654944768049286),(597,139101174472756),(600,990910129817288852),(601,76472860098353095052304564),(602,1135012667871666273),(603,15053020595190753755202),(605,923326993851793540),(607,8855437072708113195158),(608,932334193106534532),(610,126455045546118),(611,986377388634980484),(612,69521425837985653746557078),(613,105564056264806),(615,1080982120351064196),(616,1265580221546373173),(617,4237577170420660659692301064739764458341498912),(618,549710667370013839713662861458),(619,871608924296951023683682697224),(620,2150098845719631791801134525636612),(622,37783396443433098956480537),(625,15975740625734406209568),(633,72845898136035275568423052),(634,8892344074404938506399),(635,981902380337037398),(637,36889890424220163607796662250887086225),(638,14020592919508079353909),(639,132506655113406),(641,1135044010798940284),(642,118761685917903),(643,176478394744885),(645,1085491220020060320),(646,8892344071653944557730),(647,596756619291480133426453340322),(648,38690090808161665037238304),(654,14942295089804420415504),(662,316941969976531196553111699464),(664,1126032412893675641),(665,1040432681274720431),(666,75263823593770421912248452),(670,594280740282951134638903648413),(672,7969862734086948462728),(673,136903694753975),(674,309517048606315360509656973316),(675,262474118076966323544475885574),(677,126456722620471),(685,12886237208),(686,8191322758105713942663),(688,1121520016703365301),(708,15436791929),(712,66498484090639526938181777),(713,14020102025497415475260),(714,1004420926617862174),(715,12987070831177568362525),(716,139104395632813),(718,8892199938872273272884),(720,1004404982089474194),(722,1080987620459790493),(727,1261038134381191175),(729,8338874177855457427618),(741,1139537164662710374),(745,1387177411485376565),(746,316944085707459067231401672712),(749,1121528813937549502),(751,871546361242029281760380190749),(756,126458199195703),(759,72846303896839357023404192),(762,8302007728900068868255),(767,986407080079646870),(773,8892375605648100352162),(775,1013432526067826774),(776,1085473625552068770),(777,972895731106242695),(778,8043753310768959438996),(779,1085489568940392610),(781,176480207183976),(782,36573843402994766131363872),(783,106390194929469983778529311),(790,596755109204233879301047713878),(792,9335137974922786513058),(794,614085967227612881314546647188),(795,1035947775090065607),(802,1884387),(803,2596448042795890359064139751694340),(804,136903493345433),(809,19949194611137382822494212),(810,8302007728900203356305),(811,963857185367072791),(812,986407079945412756),(813,981900731069595794),(815,1044962122311327951),(816,8302025743848334139537),(817,7969961830870466764935),(818,127008694198462),(822,1139543210634780829),(824,6003850754158260460762792986820614),(825,1139547610023682263),(829,99516071190662),(832,7121271974299998355601),(833,15089828501747556081668),(835,14020102025498287628341),(836,69521536486930945859100822),(837,8302034749398522790045),(838,71939609680768615469858967),(840,1603350193800781901),(841,8523251546600273993878),(842,1639370194458083372),(843,119860593524933),(848,76171477306280565460566188),(849,139103120883874),(850,1139543211641413805),(851,76171219038336240225484972),(853,8302021240249243664543),(860,1080995317645164718),(862,123709756547255),(863,9335137974922853679266),(864,1013430327111753888),(868,2150158270771006118226982751887364),(869,9187478468785342161058),(870,139098824826910),(871,8191322758108935544991),(874,1878071421747036220),(888,15436775479),(894,1121523865061073049),(895,1121523315842416736),(897,6715326495144419672197),(898,16711999575),(904,563003284097843229),(905,96718677692073663508422681),(908,15101288638),(910,10330415388002196004872),(911,463924093771833369),(912,9335183028513058496716),(914,9187518998433075159199),(916,824256599485046934),(919,136904701575380),(931,3481897),(932,14499438108649850052614),(933,7674561691126296838279),(934,1121500773102297238),(935,32947139744644019507281964),(936,138550612819992),(937,1823994134176776196),(938,137455128289455),(939,1085494518688964767),(940,7121289988699245977733),(941,229252201357332),(942,3514653),(943,3547445),(944,38690238400111059023659040),(945,28412966809682178847457288),(947,623989487689483388551901184148),(948,12987084341976450588704),(949,14698397855),(950,117659958829142),(951,8744747601617900642452),(952,84122639171612),(953,3481873),(954,3514641),(955,3547409),(956,18740379517029239962648584),(957,120410818732189),(958,11400231966485950660616),(959,968375087236792479),(960,3318037),(961,954863736585379972),(962,122609976639518),(963,139104060145843),(966,3449113),(968,3514649),(969,3547417),(970,3726481014562448678934),(971,869295344537772182),(972,3088713),(973,262470492037476332793191841836),(974,123159664394295),(975,3383583),(976,106390194929471083290042385),(977,954848891298914397),(978,8117535783463230546077),(979,8590925891),(981,1878060425221546037),(982,1121517267924459668),(985,53803323994527478711566364),(986,2433305),(988,3547433),(989,14352044320389790793794),(991,1783483730447679532),(992,14942340130748496445506),(993,14027366532),(994,131951059804241),(995,139104395911375),(996,31433842368565814363340808),(997,1013427027301343385),(998,981897982156210240),(999,132506655138011),(1000,154485410668564),(1001,9187325323304106098740),(1004,16980361406),(1005,105016045478050),(1006,824258247879999636),(1007,869278299288141848),(1008,8117526762519073652893),(1009,2150158270771006118239077379776518),(1010,9298118385435709562932),(1011,1130504673687797908),(1012,8117540287062052610181),(1013,959356339216719933),(1014,7859209291242790887558),(1015,1085491220019667089),(1016,69521204589670399349014662),(1021,3547457),(1022,846777897163571333),(1023,3252549),(1024,14647012049144898576388),(1026,1126031863674814670),(1027,1387177408263856153),(1028,16980222140),(1030,4237315833064019537026214662502588610007580676),(1031,3481929),(1032,3514697),(1033,139103724822735),(1034,7121289988698641997972),(1035,139104395894989),(1036,14610298737421724516418),(1038,1121514519011123350),(1039,80273342496875),(1040,3383639),(1041,80273342496868),(1042,116558031536260),(1043,864771401797632064),(1044,1134987379439861884),(1045,262472003637517751443241058334),(1046,131951194325124),(1047,963850593599782998),(1049,38690238368585861632008224),(1050,4722803382615397597201),(1051,819735405523927094),(1053,119860996194508),(1054,3416421),(1055,3481957),(1056,6678505075586893078685),(1058,871608924296951023683817209888),(1060,1035908187637710950),(1064,684627416702812184),(1065,1008886589873487968),(1066,12987084341975443570719),(1067,657604719426961424),(1070,15906414724),(1071,7895909108658213396501),(1072,7674638256168252850309),(1076,139102919524565),(1078,76473413568229301621891234),(1082,1013431976379195590),(1087,596745436616959224264910979206),(1088,123159664599136),(1091,72844459150362295791755409),(1104,8301958157414907936913),(1109,136903426236440),(1110,169331569164341),(1117,8080529676185585819798),(1122,596755108134178589692453453983),(1124,954868684588818493),(1127,37783396411923843879534621),(1128,1134992872366907445),(1134,8032775134194706875545773784023072),(1135,36573843402994766265581600),(1139,66498890031614532596768916),(1141,138555176222816),(1144,86321931657350),(1145,711649014467035166),(1152,1085494518890291359),(1156,8892344075504450019473),(1157,127008090284239),(1158,8892199939422029078685),(1160,7564052382712339865754),(1162,828761849185075337),(1164,229254952878133),(1167,7932964725840985636894),(1169,38689352762737987605102624),(1171,8892344075504449691793),(1172,8523368657784919023751),(1175,139101979844796),(1176,169333179719725),(1177,1139534415213011140),(1180,468429891147571220),(1182,972894631259168916),(1187,1117012568181407864),(1191,576527277455081497),(1194,5608368697541545656344),(1199,1491011),(1206,1013428127954018461),(1207,8264573720276410548248),(1212,7268841412844082880644),(1219,1139511323186667673),(1224,123710025072775),(1226,16980345005),(1228,1139548160786137292),(1233,8892402629996791070865),(1234,68009641311112967805321352),(1235,6789226075725002719382),(1237,38690090808144070837764128),(1239,1116972980930379896),(1240,136904768757973),(1241,534854480019622002423021887620),(1247,824258248752439446),(1255,14020102025498287677499),(1267,55617266225352479594782781),(1268,126457663250599),(1273,262463238002862224959869075460),(1278,869295345343078550),(1282,479138842808177588275104622598658365685792),(1286,96718788228420168440864797),(1289,828761848849604741),(1291,6383316631413488566420),(1292,3579060201952221798408),(1293,12618009843414641926169),(1294,972895731106570438),(1295,14020102025498287677493),(1296,3416445),(1297,131407076188294),(1299,864776896871931929),(1300,15973728467),(1302,544759509646406076895413289100),(1304,1130524467246309524),(1305,9335115471769868869780),(1306,16980476124),(1307,118211795476633),(1308,56826191963905616159858828),(1310,16980345020),(1311,1013430326977274009),(1312,9150310206077084893214),(1313,4564077015301645584507787325751447),(1314,53199193175658590463164552),(1315,139102986444981),(1316,136903627546777),(1318,14966907031),(1319,137455128600766),(1320,136354877866071),(1321,981886983952621719),(1322,828762947891486870),(1323,828762948696793238),(1324,3514721),(1325,2892097),(1326,69823436044575709332742292),(1327,55617340012292486455304215),(1328,16980476092),(1329,136903627571353),(1330,8892330547111032938668),(1331,959370087072440467),(1332,869295894964723865),(1333,990910129817165977),(1337,11806776465076047446048),(1338,86321931657268),(1339,9187437916045448609949),(1340,1000352270531000332620770263072),(1341,105015844151461),(1342,3416373),(1343,9335137981519453503645),(1344,136903627563161),(1345,139102516584605),(1346,49183545467200384353816668648668971012),(1347,105015642783906),(1348,38688024574642833754193952),(1349,12987084341976450146321),(1350,65289927187904617560219783),(1351,7895918115861831000198),(1352,9335065933273479381197),(1353,139103322153148),(1355,576527274904592404),(1357,703187724824897537175839735820),(1358,9335173998771600531618),(1360,9334921797191058301081),(1362,58337718281403862839722132),(1363,1121518367436087494),(1364,1337602078234935316),(1365,711647912471830561),(1366,116557896753201),(1367,959367336615452819),(1368,711652310518341665),(1369,127008492912830),(1370,136904298659993),(1371,316944085707459063382506995720),(1372,9335065929974743072916),(1374,16980492510),(1375,16644882519),(1376,1085494516742758562),(1377,1711498159119638620),(1378,1139514621721690274),(1379,38690238350586307737518112),(1380,1121496924677243028),(1381,1139531116677685405),(1382,62871706505693199774892168),(1383,1085481321193816223),(1384,1603338098971279413),(1385,1126024165750956215),(1386,10920940921526195453990),(1387,66196547657539709675143308),(1389,72846082535910472508784797),(1390,5829873724570430832665),(1391,316941969976585257893065359392),(1392,1126028014847058054),(1394,38688024583653881635143700),(1396,38690238350587408054452256),(1397,1085498367650955437),(1398,12987084357369814687776),(1399,138000387637410),(1400,136904768676053),(1401,8191327264458147291289),(1402,139103322218702),(1404,1261090910939324424),(1405,1787965337157812228),(1406,1873515038850056200),(1409,8523224525002509590663),(1410,8191196629828961018006),(1411,1261023840260243473),(1412,846777897297813668),(1413,316944085707450056183118037000),(1414,1477237308465381401),(1418,1135043461646909569),(1419,16711442534),(1421,2924873),(1423,65288783476248604302254213),(1424,828761849185280148),(1425,31435023104301719850500104),(1426,1121499673590669476),(1427,316941969902744220258273493000),(1428,8486502193434690511054),(1429,56829324605287432133439569433671221335),(1430,130856582103199),(1431,316932297315483104062122221588),(1432,9224241334949502181530),(1434,16980492478),(1435,9187442420738211446838),(1436,819741999438700567),(1439,972894631594008597),(1440,153933775577110),(1441,106115154485398),(1442,10330415389651463372805),(1443,1333121018595950600),(1445,62870636653085369849487502),(1446,84930433299070833855250452),(1448,990909030104334357),(1449,1333121018595950617),(1451,6752310066280509128768),(1452,235299515310100),(1454,62871780468309880617443461),(1456,1139543211641372845),(1458,999917329071923353),(1459,5111711971772587458231506138464396),(1460,11806492721257092972561),(1461,623979815286658158755778363540),(1462,828762948898046100),(1464,972895731307806868),(1467,1085498367650930864),(1468,113260906135695),(1469,69521204589670402033369222),(1470,1333122667527847961),(1471,8892344074404938064017),(1472,963859941059395735),(1475,136904298913976),(1476,819735405523927143),(1477,72845455265533977341075592),(1478,136904298897592),(1479,136905372786872),(1480,963857191877664901),(1481,66497856833787026402869393),(1482,69823804902881143901438114),(1483,8523409190731657134287),(1484,136903493329049),(1485,1013430327178879174),(1486,17614238573113873849913672600012554271),(1488,8264852992934283845665),(1489,8892199939423304171680),(1490,869298643609600157),(1491,137454054523039),(1492,1013428127618572441),(1493,60150848751903525773131908),(1494,981897982155882520),(1495,959366236432547864),(1496,995397782700515474),(1497,7969822193993922060423),(1499,9335178522162974089378),(1500,8892199942722308776081),(1501,7969822190145161560199),(1502,72844901921771755551326367),(1504,8080529675635695755414),(1505,968380035038994585),(1506,8892344072205848141984),(1507,69520245219352135872159897),(1509,69521425950599287018021011),(1510,96718788228421267818274845),(1515,62870636653085369849487496),(1517,999917329072046233),(1518,1139541559890772130),(1519,869295895434641574),(1520,1013431976379195542),(1521,846777897163235461),(1523,1117016417209884792),(1524,106390194929467234999345183),(1526,8892299023561633554589),(1527,1071983718196297894),(1528,968391031027835033),(1530,52896666541324006669254792),(1531,1013428677844189334),(1532,1085491219684073617),(1533,106115691282553),(1535,549700692145365843257385468049),(1537,1135012671898640540),(1539,72846267133972641697939590),(1540,824258249356419222),(1541,1013428677844287638),(1544,972895731307823254),(1545,6789226077374270161046),(1546,100617461948569),(1547,120410953269398),(1548,9334903782793958301858),(1549,65289927187903518518485139),(1550,6494006103054195196039),(1551,126457864577158),(1552,68009936535594184767340680),(1553,11806492703664705363985),(1554,1139516821281816738),(1555,8892344075504718643407),(1556,15973466291),(1557,7969952822022145908869),(1558,1139534415213011077),(1560,1085489568739066018),(1561,9298194926832661831741),(1562,9334786668309637005398),(1563,69521204589670402503131270),(1564,1085491220020134095),(1565,8892199939423304261792),(1566,999894786331918495),(1567,1351821),(1568,9335133488917157421266),(1569,1139540462392541341),(1570,7121271971551219261593),(1571,1085498367919128657),(1572,36573843402994766265679903),(1573,5111697105609606603529586347573280),(1574,3732416506929978754610264835981447),(1575,8486358059002946273454),(1576,732917934022602877953355579400),(1577,66497856883338167377436820),(1579,136903627808952),(1580,9335043411976606220476),(1581,8265145769249180598430),(1582,1261025489796145157),(1583,106390194929469984516341791),(1584,139102516682909),(1585,14362787961),(1586,968373436358566035),(1587,212945636025492529259076435972),(1588,9150598491986426708088),(1590,10939588632),(1591,968380035039142047),(1592,126455515504783),(1593,6899911046515666501794),(1594,1139516819536814132),(1595,126455716831366),(1596,1139540463198052540),(1598,7969961830873688367239),(1599,25233981561),(1601,990910679573217413),(1602,7268863942938726662278),(1604,69521536662592225671700640),(1605,139102650900639),(1606,1013428127954034847),(1607,108313439338637),(1609,132506050871471),(1610,16108011575),(1611,96718788372538105765789725),(1612,132505044263071),(1613,9335133486707193880597),(1614,8117540287063797440669),(1615,8892344075504718160017),(1617,1126026915335233695),(1618,106389936675054052161626144),(1619,137455128600798),(1620,68009641239055924328562821),(1621,1080985420899664029),(1622,1711506405456699452),(1624,132506252337342),(1625,12987084341976450195473),(1626,136353804124215),(1627,1139540462862344349),(1628,136353804632184),(1631,139104395690157),(1632,1139548158973976733),(1633,1013430327178879111),(1634,130856984756383),(1635,132505044238495),(1637,9335178530960543547549),(1638,1139548160517480621),(1640,1071978769521500311),(1641,72846082639510307039600785),(1642,1013430326641549469),(1643,1607818055877165076),(1644,972895731106570390),(1645,16644751542),(1646,32038895664264827462058000),(1647,1135039056150732897),(1648,139103053652156),(1653,1139534415213011092),(1654,9187491975735597891741),(1657,8892344073305158459598),(1658,972894631594926228),(1659,136903493353625),(1661,549710363957796167558068674705),(1662,864792845495762997),(1663,1040450275608510671),(1666,136905372786904),(1667,76473450470731245835182242),(1668,999917878962176135),(1670,136904768757975),(1671,139103120662711),(1673,69521425955105635693084806),(1675,1139543212782297220),(1676,1387144422915022868),(1678,1139528917520195737),(1679,132506051010750),(1681,1130525566757953671),(1682,139104396042430),(1683,1135029716073283614),(1684,711654512695975969),(1685,1085495069048963248),(1686,8302025742199201210521),(1687,123709488275606),(1689,1013430876397371551),(1690,968373436022988947),(1691,1013430876934693072),(1692,990910679572783251),(1693,8892402629995650343087),(1694,15385161086951720656941),(1695,1013430877135978650),(1696,14027448510),(1699,8302034751047790502041),(1700,136903694655641),(1701,9335137982619367956642),(1704,1013430876934627488),(1705,2695489),(1707,9187469458837173674137),(1708,62871706577752443885592712),(1709,72845344589573134576918664),(1714,139104060448981),(1715,576527279535390773),(1716,463926291520200724),(1718,1013428127752831126),(1719,104465954168995),(1720,136903694672053),(1722,8892344075503711551645),(1723,1130524467044843668),(1724,14020660469652991516764),(1725,137453853221047),(1726,999917878961578119),(1727,139104194404535),(1728,626473226597484329242434404512),(1729,1013429776952729733),(1730,10330568530181138620424),(1731,869295345343185049),(1732,977398225181523992),(1733,136903760986136),(1735,9150292209824074612856),(1736,2150098845719631841347876782391300),(1737,117653515968549),(1738,1134986279256858705),(1739,544759510679549850211432243333),(1740,1008926177124515936),(1741,1135012122142826652),(1742,1333156206390812689),(1744,9335011874130735890456),(1745,1013432525396312088),(1747,106115154485383),(1748,1693419987324903489),(1749,954848886466486293),(1751,864795044384989340),(1752,2150175607069896720337864199553028),(1753,9224444015624163000482),(1755,8117526774614708363397),(1756,9187514498681872752846),(1757,71939609680754869359984774),(1759,6678424000340991131676),(1760,7859159753297432559769),(1764,11806492703664571146257),(1765,72845971855444378902773784),(1766,2398315440155648008200),(1767,2213847999418753818644),(1768,1135026966690889852),(1770,3209972179399069605907),(1771,8818399452329718177942),(1773,3837377663882857152520),(1775,100067236438167),(1776,7933059319581075726472),(1779,262470492037476332793661702193),(1780,990910679572848773),(1781,76473450421188899007381663),(1782,105014904504479),(1783,869299743725289634),(1784,309514328670786163637647212552),(1785,5756032705080064180249),(1786,1085489568269303970),(1787,9335137992516583219381),(1788,122059683651743),(1789,725163654659670032),(1790,7896075759443122610328),(1791,5608458752490387791896),(1792,17614096554156082120668585983056642079),(1794,11074043957),(1795,1085497266528452783),(1796,981897982155915292),(1797,6678405983748827086872),(1798,11806776492018310324256),(1799,8523413693229088104591),(1800,8264965591174996852832),(1802,4503148070659668846165739286274198),(1803,72844901930781155439952032),(1805,9150409306713055330424),(1806,56825896815999337094086789),(1807,9150598490336890331256),(1809,9150598493085333971064),(1810,1117015316825890936),(1811,123708951240879),(1814,8486204919017993150497),(1815,1117016417612955768),(1816,8265145769249046364316),(1818,72846340790330252751814813),(1821,8892344072205713907872),(1822,1121520016569147575),(1823,15436529751),(1827,9335169517714511872120),(1829,1121514519011033236),(1831,1013428677844287623),(1833,139102986444957),(1834,16980238526),(1836,933473892937211103989964472345),(1837,1085498367919390769),(1838,9261301474976778084557),(1839,62870046294216368882516103),(1840,9335137999114860945570),(1841,1391626030229389320),(1842,1261055728781877273),(1843,1139543209829458082),(1845,67103020796430335752749201),(1846,123153423343712),(1847,10939736169),(1848,1139547058119573591),(1849,83571004743704),(1850,9150296695277598482455),(1851,136347495342117),(1852,1080969476370210990),(1853,18135842811238431282331656),(1854,229260858794037),(1855,9335137992516583030937),(1856,32038895664264827327799312),(1857,7121298996998213673105),(1858,9335065929974743187660),(1859,9335137972723360481437),(1860,1603340847884836900),(1861,1130507972356915350),(1862,995412629462950021),(1864,8264843959344669401113),(1865,6936696433976968110220),(1867,549700692145365843807275499662),(1869,1139542662556663982),(1871,9335092949921226309789),(1872,18135842811238431550808072),(1873,1261037034869563397),(1876,7084410015749225414812),(1877,11363757328497979400217),(1879,74959046177398833338679416),(1880,76473450421188897732288669),(1881,169328347611141),(1882,702645111263600673),(1884,1035911480870232088),(1885,1333132013376667673),(1889,614086269680406192556596240504),(1890,9335137995813104820386),(1891,16108011641),(1892,65894058146376852752597022),(1893,1135030266232430748),(1895,106390194929471082685792265),(1896,534854480019500388186961190964),(1898,454892701570244628),(1903,169337474686996),(1905,14905446628856040955953),(1908,66498779238544706290983045),(1909,557121078272726585324201902213),(1910,67103020796430335752716433),(1913,9261305960982004490390),(1915,15975119076206586167301),(1918,1139532216055480348),(1922,9335011874131138560028),(1923,8117549294262783934612),(1925,423386195876323335),(1931,136354475016279),(1932,15089733919008555704326),(1933,16644964439),(1934,16644489303),(1935,136351656640599),(1936,7674732831760427630725),(1937,38689205319400780829237270),(1938,8302025742199268319385),(1940,8523368657784918950023),(1941,968375087236694163),(1942,1008928926440464542),(1943,6641530511650326749316),(1947,8302034753246813479057),(1948,126458870366295),(1950,8523251546600273862791),(1951,76473708761170476241707128),(1953,2213847997219260776468),(1955,126456723087424),(1956,1035907085978312785),(1958,16107618425),(1960,1139542661952872654),(1961,1116971880478351369),(1963,1035951066040426535),(1967,8744747599968431407236),(1968,1139534964633067703),(1969,1035908187637710935),(1971,12101532525199028715525),(1974,10330316308810393894920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290c2da85c10d2d 0x24dc43a8be10d96 0x17cc29b8b971a0a 0x20c68289d1024f) (w 0x15d44e342938dfe 0xa4e04182930afe 0xa4c145801b13a9 0x15d400d850288bf)) (q (w 0xa2c041829308be 0x3364392814e8037 0xdc4003800501c6 0x15d4127815901be) (w 0x89c76a40838a6e 0x20a449489070527 0x27bc1b180e101f6 0x15d4127828b0006))) (q (q (w 0x23944e280830a6e 0xa4c477445f8516 0x38407d88271252 0x14dc001898106c6) (w 0x23342ba824f0106 0xb646c8450392f6 0xa1c419829b01ca 0x257c03786751daa)) (q (w 0x8fc033874106e2 0x1d7c4398a1e8537 0x1821aac3d306aa 0x26e22b2c16301ca) (w 0x37c4de85eb8536 0xd3a34bc003049e 0x2c5c47089030106 0x105c2ba8d050ca2)))) (q (q (q (w 0x111c470471b81be 0xd8c00280830ece 0x14dc38d8ae501c2 0x8fc1e986970aea) (w 0xa2c12785030e82 0xc00d845f0c1a 0x20b408c8f28888f 0xd8c07080fb0852)) (q (w 0x23844f5808300de 0x341429b824f0006 0x1bc21440fb8aea 0x1e5407285448853) (w 0x246409182270852 0x3ec4dc45038f16 0xfb42818b408a8b 0x2aca1f6c123044e))) (q (q (w 0xfb447a87850866 0x37c0018545137a 0x111c12780fb08be 0x15d437f40fb8036) (w 0x1f0c3214447936e 0x14dc2e28ced0106 0x15e4397445f8af2 0x117e130845f0a07)) (q (w 0x15e422f8d0511c1 0x49c2814447888e 0x89459741278af2 0xd8c1a780e111f2) (w 0x15d429b8083065e 0x235c4bf83d3136e 0x93c06f8127124a 0x111c001828b11d6))))) (q (q (q (q (w 0x274200dc01b01f6 0x26d400d857f1a0a 0xfb447b40838036 0xa2c4ea800301be) (w 0x271c4e4824f139a 0xe8a041c01b0106 0x2e3c2ed80830866 0x93c0ac80df06e2)) (q (w 0xe33c800306a2 0x2742041c06102c5 0x201a001c01b0006 0xa00dc0eb1cc6) (w 0x17cc22140038e0a 0x3ee2e28d3881bf 0x1982093c2311be5 0x16940f3424f8b92))) (q (q (w 0x32c05280a71cf2 0x914019802b1e42 0xcd44304033810e 0xcbe1f880208517) (w 0x821a7c39d1745 0x15fc25943a3873a 0x3224553439d873a 0x3fa1f8c5790006)) (q (w 0x82221c0030bda 0x1c1c3b344479732 0x4e4126445f8db2 0x93656186d08273) (w 0x140e12e833d1ab1 0x3bb22a2c7fd0041 0x1b642a845db8c12 0x11ac31884668cc3)))) (q (q (q (w 0x121456b8f0688cf 0x91474680870962 0x134e2c984d28c63 0x8233cc96d0041) (w 0x17c46134697821e 0x1c162928a908dff 0x1c6e3588d3b0e69 0x1da2030c0611689)) (q (w 0xf4c3e847258bc6 0x1d163a680208e5f 0x1d3626185fd1651 0x107a3b2c5a915d1) (w 0x41c0a1410f821e 0x10fc3b541438b02 0xe6e1cd8020883f 0x2ea23b4cd751075))) (q (q (w 0xfec01047bd8a0a 0xa3e147802087f7 0x821cfc39f0041 0xdac010436786ce) (w 0x1f46509802086d7 0x821b4c3690041 0xf8c01043938726 0xfbe1f7802087c7)) (q (w 0x82084c1090041 0xdbc010436d86da 0x1ff651c802086df 0x82089c3510225) (w 0x3d4010410b8216 0x3f607e802081eb 0x82082c1050041 0x444010436586ca)))))) (q (q (q (q (q (w 0xe461c880208223 0x100a1a2c3450041 0xd84010440386a2 0xd1e1a3802086c3) (w 0xe921d4c3510751 0xd4420343a586a2 0xff61fe8020880f 0x822a0c5410041)) (q (w 0x2c9401048039612 0xfa61f48020900f 0x8240dcac90041 0x30ec01046fd8dfa) (w 0x21865a180209097 0x82433cbe30041 0x2fc4010486b982a 0x21ce590802090df))) (q (q (w 0x8243ecb6b0041 0x30640104889958a 0x22966098020912b 0x8248bcc650041) (w 0x66c0104915922a 0x16662cc80208337 0x823d2c7a50041 0x31bc010437386e6)) (q (w 0x24a652380209237 0x820f6c1ed0041 0x284010492b954a 0x9c613880208143) (w 0x8249acc530041 0x321401041b98372 0x250e69a80209283 0x824a2ca490041)))) (q (q (q (w 0xd44202467b8cf6 0x25265358020880b 0x824a5ca770041 0x306c0104887910e) (w 0x254658f8020929b 0x824a9ca830041 0x36dc01047ed8fda 0x2566604802092af)) (q (w 0x824adc3511b5d 0x26fc0104961930e 0x2616532802092db 0x824c3cdcb0041) (w 0x382c010499d9bd6 0x210642080209343 0x824d4cdbf0041 0x37dc01041018202))) (q (q (w 0x27767628020937f 0x3aa206cc35101b1 0xd442594a0186a2 0x1f863f080208967) (w 0x824f3c9e70041 0x2a7401048c5918a 0x28466b88020941f 0x69213bc2770041)) (q (w 0xd4479741a586a2 0x205640a80209427 0x2d9a50acdc10041 0x15840104a2586a2) (w 0x28ae53380208ac3 0x824d9c3511365 0xd441bc4a2f9b4e 0x28e65b6802086f3))))) (q (q (q (q (w 0x8251dcbaf0041 0xd4422940f981f2 0x114e51f802086a3 0x8209ac1350041) (w 0x1f9c01040c5818a 0x9d613a80208fcf 0x82068c0d10041 0x1d4401041cd839a)) (q (w 0x1f763ee80208ea3 0x823acc7590041 0xc3c010417582ea 0xfce1f98020861f) (w 0x8251fcd490041 0x4bc01046818d02 0x68e0d18020825f 0x8227dc4fb0041))) (q (q (w 0x327401047e98fd2 0xd3e1a780209487 0x26ea010c10f0041 0x291e4e1810f8006) (w 0x88c4468edf1771 0x381a524c463152e 0xf8222ecba508ba 0x117423483231b26)) (q (w 0x3d7a1f0c92109e2 0x79c516845d0a76 0x29240708ca907c2 0x35d429285fb11ee) (w 0x10b435e850b09ee 0x109445889b50b8a 0x21943af87b904c2 0x118c4908adb0dea)))) (q (q (q (w 0x1ac38e43e193a2 0x1604307862c88bb 0x1d6a278c9b504ce 0x23541ee84f110be) (w 0x1bd442d811513aa 0x86c54b44f188c6 0x22341348d3311ee 0x118c458885f08ba)) (q (w 0x160471d462d91aa 0x1704292862d04ce 0x1bd4432879309e2 0x26d44e8846307c2) (w 0x46462843e18cee 0xdac5838def04fe 0x3843c987b910e6 0xd1463f8a9710ca))) (q (q (w 0x22c4446806b071e 0x235410c826704d2 0x19dc1f082a90b3a 0x27444da892108c6) (w 0xf862e889b480d7 0x272c22286ed166d 0xc2f444638006 0x17a60768eb289e3)) (q (w 0x22aa316c06b138d 0x56431689d31c7a 0x2c764462d938e 0x1bb4453471d8022) (w 0xfa45c988409493 0x167e2cf81b09497 0x10246cd84610641 0xf241eb440985a6))))))) (q (q (q (q (q (q (w 0x13ec22083e887af 0x17b42dc8c9e88c3 0x16e61248d7489f7 0x1da666a85fb0ed1) (w 0x1cca532c2630801 0x258a533c7070bfa 0x26ec18e8a6b8dda 0xc3784a6d8006)) (q (w 0x30b468b893294df 0x32344ba4a7198f2 0x27144f1890713aa 0x17042da87cc94ef) (w 0x1a061cd86809507 0x79a548c7b91509 0xb341fa8337866e 0x2a6609686f4952b))) (q (q (w 0x287c26dc4db0d29 0x2ef234ac3d30e2e 0x1db21fbc46707ee 0x33dc4da43998732) (w 0x274c00189cb0732 0xe7e1cf8ab48733 0x274a233c53b06c5 0x136a3b6c96509e2)) (q (w 0xafc1958687050e 0x216c51088650ebe 0x11941e18c4a857f 0x34942ee821904b2) (w 0x248427f85ef1582 0xe54216862d0732 0x25f41cc89d10b12 0x136c631839889b7)))) (q (q (q (w 0x27541df88d489b7 0x18b64908c25174a 0x2a2a343c6a90b11 0x2ee4431888d14b2) (w 0xefc33488d51532 0xbbc0e7860b0c5a 0x1ce459a85dd13aa 0x10b409689210d0e)) (q (w 0x3a2a177c9c71162 0x272c1528667149a 0x324c39a86d70dca 0x136c4e882ef0d62) (w 0x318c4be842d00d6 0x2e9442f8ed480d7 0x22c449086b10616 0x7fc3ca830e85df))) (q (q (w 0x2f7c1c382950232 0xbbc39a87390db6 0x10b4232846b0432 0x26d437c81991392) (w 0xbbe49084631162 0x274c17784f112c9 0x27444be84db00d6 0xbbe12a88c480d7)) (q (w 0x2592187c3dd0eb5 0x196a26dcb390cae 0x3d0a278c53b0a72 0x15c1f545398256) (w 0x14ee543873487d7 0x8cc1ee80eb0a71 0x11402f8f188a73 0x18b63808bb6808b))))) (q (q (q (q (w 0x1a5a32bc393141d 0x1b6c31a8a570752 0xa3c1b646358db2 0x196e28d87a0851f) (w 0x1a1e44380870561 0xf4c22882e3143d 0x1e862e7859085c7 0x1e6637a8799060d)) (q (w 0x79a462c52b1e6d 0x2bca507c0870216 0x330c2514a1f8af6 0x18da54ec5791736) (w 0x1b642b486391cba 0xc2618a9c8c6f 0x13e41e984d2953b 0x2a7e222806a89a7))) (q (q (w 0x3d0a381c0070e05 0xdc426d82190786 0x284c2b74aa384aa 0x14dc55187268adf) (w 0x12e40708e850db2 0x3952551c5c31aa2 0x153c36c872708ae 0x2a8e2e18d511546)) (q (w 0x15cc1b8857f19b5 0x15fc2594aa39546 0x14042b744b3971a 0x15cc1a586390a9e) (w 0x22c42f88c2d0a6e 0x2a8c25988bf0dce 0x291a259c5c31a5a 0x1ba425985018dda)))) (q (q (q (w 0x15be377806a8967 0x39fc4e145f1888a 0x17cc21387d89547 0x24ec2598e470d4a) (w 0x12cc41d4aa58be2 0x1a6415a86429567 0xe746798ab30b8e 0x2a942bc8b870ce6)) (q (w 0x22ba15ac4b30be2 0x1ba415a439d9b56 0x274c2318b8c856b 0x3102231c6e90dde) (w 0xad423185370ae6 0x12ce33e86f688c7 0xad623182b51381 0xa642b086e91385))) (q (q (w 0x12ac5494463856a 0x1c8215ac463056a 0x170c62c8727125e 0x18e427a829c88c7) (w 0x1b1427b802b0c86 0x323c274885d0d8e 0xd944348ab91466 0x33f433e895307fa)) (q (w 0x2e342bf86f708c6 0x170c0b589d30006 0xa6615a83710532 0xa6614c86ef0731) (w 0x25e43ee429d8dd2 0x7340848de90aaa 0x3a6c4ad872687fb 0x43431844638e02)))))) (q (q (q (q (q (w 0xf6410f876089eb 0x169c12645f18e7e 0x281442a8b9c849b 0x22da339c6910c63) (w 0xc9433946918dca 0x1fec41e8a59089e 0x1bd4432885b10c6 0x1cfc624822d0792)) (q (w 0x19ce33c88ae8793 0x5dc44e83c91166 0x10b4454840f1172 0x2a1c16e843f113e) (w 0x1b9c45888b51ce6 0x268c45943c99146 0xf242f887110d1e 0x10b4454840f066a))) (q (q (w 0x10fc44f88a3086e 0xf2645e86910d52 0x308a0dfc06d037d 0xf2443b873f0c36) (w 0x227c21688a9081e 0x22d21e4ce73087e 0xd52225c32d0896 0x1b4434788b5050e)) (q (w 0x112c43b83350a56 0xf241e98c491166 0x22f473986910d52 0x1cfc21f8437113e) (w 0x10b4454840f1146 0xf263d189c486ab 0x26d214cc6f30531 0x341c4da444b9362)))) (q (q (q (w 0x248414c89650896 0x5941078b468533 0x192c42187930f72 0x26d40378c430d1e) (w 0xe644588993139a 0xc4e5866b0de6 0xa644e3823f050e 0xf0c37983991162)) (q (w 0xf4446a83cf078a 0x271c11f89c900ce 0x1bcc1cc88b10532 0x3b40328e7a80cf) (w 0x271c11f8dce80cb 0x1bcc1cc88b10532 0x83e6c9806780ce 0xe6410783e110bd))) (q (q (w 0x2592107ca3d0de6 0x248442f86ed1d0e 0x1bcc1cc80031396 0x73c6c98067041e) (w 0x271c37983991162 0x130c2eb40678532 0x19c035420f8972 0x352c27b406793a2)) (q (w 0x248406b8a3d102e 0xa744b283990b86 0x1fec06640d7936a 0x296442d8a2110ca) (w 0x37e452540cd90c6 0x17642cd87368533 0x15043f384ab08ae 0xd44a0818d1842))))) (q (q (q (q (w 0xe6c1b180051856 0x139c29b85770212 0xf3e54f894910de 0xcbc1f1859f1285) (w 0x252413b894108ea 0xe6c2bb813910de 0x198c0c441398212 0x15dc084839b027a)) (q (w 0xfce05083f287c3 0x1cda225c3cf136d 0xa43f385f31256 0x112c133857b031a) (w 0x2a7c1cd8009020a 0x13fc63688488987 0x5642f9840117f6 0x20b44258561135e))) (q (q (w 0x15ec1cd8267129a 0x130c54f83cf136e 0x12ac6708928879f 0x62c2f98d7c8987) (w 0xe6c133857b027a 0x62e54f83cf0896 0x20521e7cc6d1259 0x258a225ca75065e)) (q (w 0x8dc563459f8272 0x220c3d188cb0a36 0x1cc22583c310de 0xe6c01488670056) (w 0x2182015c59f0e7a 0xae0158237827e 0xf84025813512c5 0x1ba41cd802b027a)))) (q (q (q (w 0x1d62015c18b153e 0x10044e0413587de 0x167e43089628897 0x42433d813d0dd2) (w 0xf842cf45c3953e 0x8dc4b1459f827a 0x115c3f387368baf 0x167c1c58139006a)) (q (w 0x166c2bb886f0736 0x14dc2a0818d0ece 0xe6c2eb89490aee 0x170c374870b0c1a) (w 0xae0c58a9f0056 0x4242bb83e10715 0x5ec13940358736 0x2fec1f98d81026a))) (q (q (w 0xd7c71882090fb2 0x1c042618aa1041e 0x31d401a80a11252 0xe6c01580c50956) (w 0xae0c5860d153e 0x2562050c3e10271 0x4f44d740c5827e 0xd1c1e041358266)) (q (w 0xfbc30b8a068273 0x270a0bdc9451276 0x30da050c9450142 0x140c4802904ea) (w 0x10041a14189820a 0xa4039816d0fce 0x4141f784270736 0x1cd43588a0682db)))))))) (q (q (q (q (q (q (q (w 0x1cb420442098fce 0xd8415686450dc6 0x63413180af0412 0x4140c4856302da) (w 0x181c30180a1000a 0xc2c11b839b02f6 0xfbc213832f0956 0x270a050c9451276)) (q (w 0x109c306873508be 0x1ad4255832f07de 0x251449d830b0142 0x1b6439a40af820a) (w 0x2bc09a84bb1e52 0x17f405e81b11286 0x109c1f1832f0c0e 0xc2c05086b507de))) (q (q (w 0x1ad439c89451276 0xfbc213830b0142 0x270a050c9451276 0x62c05080af8aee) (w 0x2860158a9f128a 0x251405080351385 0x2102015ca9f0056 0xd65c5888717ae)) (q (w 0xaa050c6db06d1 0x28544e1416d8dce 0xaa0bdc39b0fa6 0x5ee0bd83451e3a) (w 0x5ec37d858314d9 0x5ee1cd802b0aae 0x6264b386ed13b1 0x20b20bdc16d02f5)))) (q (q (q (w 0x62e5dd818d0052 0x155c0ab80130d01 0xe6c0c38bbb0056 0x82c235415784ce) (w 0x55c0978909067a 0x4be133839b030e 0x4bc2c0891d0d01 0x2474225412f84ce)) (q (w 0x2eec03a415784ce 0xe6c610858101a2 0x1d6097815704ce 0x1a9c7968d410a5d) (w 0x29943588c931e5a 0xac2ab830b084e 0x1d40bd84ab07de 0x247203ac39b14d2))) (q (q (w 0x184403a40d184ee 0x1d6068817b07c6 0x27042238a071e9a 0x874447407580ea) (w 0x34669488f911ae 0x564097c8ab1385 0x111c0abc16d00ea 0x184435886a0830f)) (q (w 0xf8c1f784ab140e 0x9dc18581d5030e 0xd141cd817b02ae 0xaa03ac16d00ea) (w 0x1b9c52341578dd6 0x1d408481570056 0x1d653789628057 0x2cfc1ad415788f6))))) (q (q (q (q (w 0x1bb44b3416d8e2e 0xa1c55481d682f7 0xe8467b8156830f 0x25cc372896a82af) (w 0x4f40ab86130f2e 0x37840ac83cf0706 0x20dc5e183828363 0x8240e381b08413)) (q (w 0x1ba41d641b19bc2 0x6c60e381b102ae 0x82e2e685bb0021 0x329a107c4e10da1) (w 0x876301865f0dae 0x1b5c2b88ddf0ccd 0x329c5148431085a 0x1aa4301849909fe))) (q (q (w 0x9d63748966846f 0x278427f8277885a 0x9d44f042ad8006 0x75418543438006) (w 0x9b20eac38f08ca 0xd1e2358387027e 0xd1c1ca8ea11165 0xf0c1fa88d701a2)) (q (w 0x38146cb826c81a3 0x11a423282fd072a 0x14a4447806d01a2 0x1a7436884e109ca) (w 0xe32068c9d7050e 0x3442d982a50d1a 0x1b6436d870903aa 0x2b0439a83430dae)))) (q (q (q (w 0x1aa453382371b32 0x9dc1568607124a 0x3c5a068c00313c2 0x34606889c70006) (w 0x22920eac39505a9 0xbf211bc13f0722 0x109c234426d8672 0xab62bd87bc84ef)) (q (w 0xb6a16ac69b1999 0x1ac432284f11ec2 0x13da1a1cd250d32 0x272a1a3c59b0b9a) (w 0xdc43768cdb0006 0x22dc43588fc86b7 0x21c03980c086c3 0x4ec098831711e6))) (q (q (w 0x22941c5cbc7070a 0xd141fd83e905a2 0x23d21cdc39110d6 0xe441a2839b142a) (w 0xe2a1cdc86b10f6 0x21cc51c83e9150e 0x29d41cd89050fa6 0x21ac1c889a910f6)) (q (w 0xe2e2ad834506e2 0x2104043802917e9 0x50440d887310a2 0x9c43a283851342) (w 0xe6e21f83450726 0x85416480a30555 0xe8621f860719f6 0x18d401083190e69)))))) (q (q (q (q (q (w 0xe8445783c18b9e 0x22ec2ed8bad011a 0x10fc2ad8345071a 0xf862c683de879f) (w 0x8163048e8d0409 0x35041b680290185 0x8041f0829903a2 0x22bc3bd820508c2)) (q (w 0x5044d08851010e 0xe6c1e7814b028e 0x2ac443b8eb5087e 0x8e411682410716) (w 0x156c10c83450c1a 0xe4c5c64029888a 0x52c37588b08533 0x13241c6438b916e))) (q (q (w 0xd142fd843f0716 0xe2e01488b30432 0x2eb4079c52701e5 0xc5c39c85ed0bee) (w 0xe3463b82ab0632 0xe4c1c4439b868a 0x10f41aa82ab117e 0xe2644e83450736)) (q (w 0x201c1c982eb1899 0xd541fd808b117e 0x1cea175c345150e 0x444c881e30b46) (w 0x148429385a50d72 0x22c60e80c30676 0x420f1c0510096 0xe6e658852b159a)))) (q (q (q (w 0x269406485210021 0x4e40d3839b0682 0xfa40f18aef05b6 0xe3402580510546) (w 0x156c1a2838905d6 0x4209cc89d088a 0x2644290852b01fe 0x36ca064c9a50192)) (q (w 0x264416483130b46 0x149c01081df145a 0x1a5c2e2800d017e 0x36cc3838010817f) (w 0x327c1a083130a26 0x30c045808d1322 0x2fe2e280c9017e 0x13c02b8049115e))) (q (q (w 0x4e444e84450ab6 0x87c4aa822910ee 0xa4459838b113e 0x3a4c19b40c98432) (w 0x3fe16683fb0116 0x2eb438385ed1b65 0x30c18985210a4e 0x14ac1a041a78182)) (q (w 0x156c06080c3034e 0x17dc35b8512834f 0xfa45d682e90a42 0x171407d81e11a7e) (w 0x214406d80dd115e 0x156c0d3808d010e 0x1dc3398b9081f7 0x3ee07f88b301f6))))) (q (q (q (q (w 0x1c1c57780a91759 0x32a42f98db3034f 0x368c6d941e39722 0x214406d88a1034e) (w 0x3fc07d831f03c6 0x86409c80c91342 0x255445984450ab6 0x21dc10f889d0052)) (q (w 0x3261c5889f0452 0x2ecc07dc58111e9 0x21ac4ac896d0556 0x3ec4a841398722) (w 0x4ec09888f301f7 0x87c47c887b0272 0x21ac0148219046a 0x23da0d3c0c90722))) (q (q (w 0xd8409c813f0dd6 0x1e0a09cc86b11f2 0x4ec00b89790f96 0x5d444541e38262) (w 0x1dc40c681e312a2 0x160408b418d8722 0x6342c085851386 0x4e411484450ab6)) (q (w 0x32410c8029034e 0xe145228c4e83c7 0x3fc0398a87178e 0x223c4298a75010e) (w 0x4ec09881e311ae 0x21ac222855b068a 0x69c09c82290722 0xa610c80290192)))) (q (q (q (w 0xaac02587710305 0x69c014895912da 0xa610c80c90722 0x10fc10a80a518e1) (w 0x49c46187b30bf6 0x89410c834506e2 0x1c72064c0290462 0x1ce42f685f701e6)) (q (w 0x31dc21e83170632 0x3ce1a286890556 0x172409cc02111e9 0x8642f685f70e3a) (w 0x23a4543808b087a 0x3e209dc2fb044a 0x23d20c1c1e7193e 0x4ec0c181a78b8a))) (q (q (w 0xe3454383fb0116 0x23a417d821901e6 0x8941a280c90d12 0x69c09c40f38052) (w 0x23a4543843d0116 0x23d209cc3450d12 0x12c02880bf817e 0x3cc09c838d07d6)) (q (w 0xd1434482fb11d2 0xa41128219088a 0xf044db404b8192 0x176c1d08d99011a) (w 0x10fc39488bb0e8a 0x235c492888f11f2 0x86422283450096 0x89411f823b02b2))))))) (q (q (q (q (q (q (w 0x271a025c0290462 0xa3a028c14b1e72 0x23e2064c84107d2 0x17143b4405180a2) (w 0x20b465887ef0a56 0x2a079c43f10ae 0x17ec65885b90ed6 0x137c4ab858a8273)) (q (w 0x2c1bd81fb0c7e 0x60c35b80c88307 0x17ec5d38cc50db2 0x144a064c10b0012) (w 0x14f4064418385d2 0x8640ac85fb0272 0x50407983450726 0x12c028814b028e))) (q (q (w 0xa411d823f044a 0x225a064c43f0432 0xc5c10989151dd6 0x4e40648385189e) (w 0x51c0a080f30216 0x1441a285fb087e 0x8ec11f82250096 0x18ea064c2190052)) (q (w 0x148405486b70306 0x34fc38e83e90bee 0x36c06e88a103c2 0x2e4447488f3151e) (w 0x15c02480be8153 0x69c47480a9009e 0x32417d82d7088a 0x8fc112804b00a2)))) (q (q (q (w 0x13e10c802902b2 0x2a62fd88c71879 0x16d470481b31cd5 0x2fe16688d30b82) (w 0x3261698bb10881 0x17ec06480bf0151 0x1fbc47040a9887e 0x49c46181410152)) (q (w 0x8c40258051009e 0x864014823f044a 0x1d5c11888e08053 0x1d5c45e80290bf6) (w 0x13e014804b8bf6 0x17140108d771945 0x21c6c180331382 0x24dc2fd88970346))) (q (q (w 0x10fc1a28f3d01f2 0x8ec22285fb0eae 0x1d5c416804f117a 0x17ec21f8f3d0282) (w 0xa410c8345026e 0x8411289028043 0x18ac1de4033917a 0xb449a81dd05b6)) (q (w 0x4041f487d10316 0x2c0c53a8533105a 0xd1449b80330722 0x14ea019c0290432) (w 0x7740508a53059a 0x14cc08083e9187e 0xd141c884cb14ea 0x1494279404f8ca2))))) (q (q (q (q (w 0x264448885c9012e 0x10dc39983fb14a6 0x199c5f786d7150e 0x2e040a8805500ae) (w 0xcc35487cf009e 0x840148219088a 0xfa450b836e8067 0x13e1be843d150e)) (q (w 0x22841bf8dff113d 0x1ce42f685f7002a 0x13c0dc83e90d6a 0x4c06a813101b6) (w 0x86422283450066 0x227a019c0210052 0x2272027c231043e 0x632028c04f15ba))) (q (q (w 0x87c11488d30b02 0x8401980510432 0x8d407d887a80af 0x14410c89a911e6) (w 0x2a426580568153 0x1441c88b030262 0x11141a283710066 0xce01080290ca2)) (q (w 0x6d435987090e75 0x21c50781dd06f6 0xfa435a873880af 0x21dc1aa805780ae) (w 0x22fc42889551342 0x111411282290ab6 0x183401480030432 0x13c0a681450be6)))) (q (q (q (w 0x84019813f00a2 0x3fc5438056809f 0x23a447982fb0216 0x534028804f113e) (w 0xcc09f85f3028a 0x8601482190042 0x2ac447c82251165 0x13e09f814b0067)) (q (w 0x1a1c14585291b31 0x11844ef87090402 0x26dc3bd82050e6e 0x249470880870216) (w 0x86411d823f111e 0x15e0108033087e 0x1dec45e868707c1 0x25bc1208877115e))) (q (q (w 0x15c2ad88511342 0x7a421f8f3d0282 0x11141a283710066 0x13c01480030432) (w 0x6d202bc1b70042 0x316c0ee8737086e 0x28449a8375187e 0x14cc1f481ed0202)) (q (w 0x132c098896114ea 0xd1402b886b0722 0xa43288219088a 0x230a027c021009e) (w 0x235a02bc239045a 0x21ac02b896f043e 0x13c010837102b2 0x3ad474888b28153)))))) (q (q (q (q (q (w 0x8402780a9017f 0x14402580be8043 0xa3c416404b8052 0x38541f480f9033e) (w 0x17ec13c87570422 0x10fc79e843b0e52 0x84481804f868a 0x14601482250432)) (q (w 0x1f8409d869307d1 0x14ac47a85c50d16 0x89417d88e900a2 0xa4010804f068a) (w 0x17143f0404f8432 0xe3415283e9115e 0x156c45f895506aa 0x11141a2860d009e))) (q (q (w 0xa401080030432 0x22ba027c04b036e 0x176c5258bad0b9e 0x22cc4d0824110ee) (w 0xcc10c88bb036e 0x42c3d089b680a3 0x22c6cc87fd10a6 0x8ec11f888f0bb6)) (q (w 0x9e442083e900a2 0x3cf421d87291176 0x12c0278033087e 0xa40108219068a) (w 0xe4453a8a388097 0x5c10f88f2809f 0x13c51c810501ea 0x12c43583911606)))) (q (q (q (w 0x861a280290042 0x22fa014caab1741 0x397a025c905044a 0x8c445f404f811a) (w 0xbd4401405191c6 0x6ec168889514c2 0x23dc5c388f88153 0x3261c986cd039e)) (q (w 0x1b9c47b88e90151 0x2a648380c9120a 0x1b9c05481cf11f1 0x2a648380c9120a) (w 0x33aa06ac6e7039d 0x23e447a8a7106ca 0x1b9c47b80a901aa 0x241c48180c9120a))) (q (q (w 0x2a5c07486468153 0x17f4301835e8193 0x15dc374838281ab 0x376373882f104a) (w 0x20da074c6ef105d 0x34da079c115056a 0x121c3e185730b82 0x246440540f58912)) (q (w 0x156c14c8b17161a 0x26ba07cc9130fd6 0x11f407c80fb8dce 0x11d4411816b1052) (w 0x20da07cc0f5105e 0x3e607a80f901d2 0x34ca074c0f501d1 0x243c5ab8b8104aa))))) (q (q (q (q (w 0x3e42228f2501d2 0x9ec16584e709be 0x121c07a847504f2 0x30d449f40e9904a) (w 0xb9c66e40f588ea 0x193c19583010ba6 0x1d7c41e89191d76 0x219442d82870f72)) (q (w 0x207c63f81cf0f32 0x3d439e882308fa 0x11d473780e910a6 0x3e62c9876481eb) (w 0x244c3a087eb02d9 0x20fc2a1875f10e2 0x2b44143890f1086 0x214c23e81cf0dda))) (q (q (w 0x21242ba882301d2 0x24ec41285370006 0x3a623a882f01ea 0x11d407481c5127d) (w 0x26ba074c82f104a 0x8240ab80f58dd2 0x3a4451855b0aee 0x3a64128475105e)) (q (w 0x228c074815701f5 0x1f9207fc4750ab6 0x20f456883931bfa 0x2c34377880b121e) (w 0x11d423e80031092 0x3a42ab88251046 0x5ac07d80ff02b2 0x20ba074c0e9104a)))) (q (q (q (w 0x20940e280ff82d6 0x3ac76a41019052 0x1afc1d18823020b 0x20b438082d5084e) (w 0x3cc42982330202 0x1ba441b40f39052 0x10459a8a610686 0x5c21380f3135e)) (q (w 0x13043808c6105aa 0x3ce414882d0202 0x55c4d7810101b9 0x131c26080f3175a) (w 0x15b206ec1010976 0x2dc407a8a6302d2 0x11dc07485770706 0x20a407f810108f2))) (q (q (w 0x3d60b5882881e7 0x15442a685d10225 0x214207fc575039e 0x214c0798127839e) (w 0x20bc41480e91266 0x3bf42a9413181ea 0x2a5a09cc0e101d6 0x3fc4d78743047e)) (q (w 0x3d4417893310a6 0x4c409c80dd104e 0x11e426080f310a2 0x20ec07488290202) (w 0x40426084bb098e 0x3ce377835a81bb 0x1f7a07ac0130201 0x17cc30740ff8056))))))))) (q (q (q (q (q (q (q (q (w 0x4c60018db88203 0xf7a03dc25700f5 0x5cc0ba413b821a 0x51e29485028283) (w 0x261a0a6c0031009 0x19d418041698056 0x5b612e833082d7 0x9ca0b9c53f1795)) (q (w 0x1a143a74175926e 0x62e1e989e68307 0x8120c6c5e30ba9 0x10d405841a3821a) (w 0x69e00486868163 0x79a0dac27910fd 0xed405041b983ca 0x9ba050c6db10e6))) (q (q (w 0x16a462f41bb8e82 0x10b46148d86838b 0x1ba41c1882e83bb 0x1ba410441e18dce) (w 0x7820f1c82f0aee 0x20bc2bb81e30ab6 0x27ca0f0c6e702b2 0xe4450a406380c6)) (q (w 0x1b9c41741e3868a 0x7860f0882483cb 0x21245c486491049 0x7860f089af0006) (w 0x37c441385431711 0x214c411828700de 0x2124070811319da 0x37400185751c96)))) (q (q (q (w 0x14dc0f0885101d2 0xfc4064113904a 0x2d4c0b581d70656 0x208c100c06f050e) (w 0x11bc54b8b4101ca 0x28843af87b9103e 0x21943c98ea310b6 0x37439e86770dea)) (q (w 0x7844288113135e 0xadc15e8e80840b 0x2884195806f0576 0x219442d87b90ebe) (w 0x207c33b82870dea 0x44c4d780dd0e7a 0x7844288205047a 0x8fc10242099046))) (q (q (w 0x8160f088510412 0x1cfc1e98d671045 0x82608989af01ba 0x329c1a58a130cc1) (w 0x78407485f31816 0x209c41285730a6e 0x20b410288530412 0x17cc252887481d3)) (q (w 0x209c07485730a6e 0x209410288530412 0xc7b140e983c2 0x3ec074882f040b) (w 0x26ba074c0e9105e 0xafc46e40fb840a 0x3943a98afb0612 0x17c751884f06ae))))) (q (q (q (q (w 0x1e4c3fd83d3008a 0x216c51088650ebe 0x5460ff8150808b 0xe4c5c381cf10a5) (w 0x3a44d781e110a2 0x53a102c0fb105e 0x302c06f83f103fa 0x34342bc85370be6)) (q (w 0x214410281cf10a6 0x26bc07d882f03c2 0x1ba406fc82501d2 0x53e63f80de81f7) (w 0xe3c24b842d1add 0x53c39f8827040b 0x3a441680dd0be6 0x2f8441240dd81be))) (q (q (w 0x1e4c0b181190be6 0x3ec41b80dd10ca 0x214206ec1e110a2 0x37606e81e100de) (w 0x209c4798cd310ad 0x5c118821b045e 0x37441285730cf2 0x3a40f08851105a)) (q (w 0x155c0f08126802f 0x376074801710a6 0x216c51085930199 0x218c52c862909f2) (w 0x37c06e81e4819b 0x3ee1198a9681bb 0x236447d804d1121 0x114415986f4809b)))) (q (q (q (w 0x1e443f9885b02ca 0x8c468c87d714fa 0x1cda093c0eb07a2 0x1ce20a7c43f1d16) (w 0x1cdc36c86cf0cba 0x36ea0a7c43f029e 0x79665386a90dae 0x37b410183fb1c39)) (q (w 0x260a085c10b03fa 0x80e00188b702ae 0x19d45a3806315a9 0x1214086855280c7) (w 0x2c06f42098a6e 0x2f1454e80150022 0x7ee2bc86f303f6 0x1d8a109c5790dfd))) (q (q (w 0x87e2ee85fb1cea 0x8c60658047018d 0x1da11ac10d1c35 0x24454a4027804e) (w 0x11f46b489d68123 0x38434b823b8a9a 0x20746cc8cf50b9e 0x14dc001874d13b2)) (q (w 0x173c070823a84df 0x27643018d9919ea 0x14d211dc5370006 0x334437d4273821a) (w 0x4c428483630e06 0x5ea13ccaa70a6e 0x8ec13982790296 0xc3a689d9124a)))))) (q (q (q (q (q (w 0x331c4ef417b84de 0x24941b187030216 0x173c6cc869704de 0x1d3429b817b1486) (w 0x42e4f083710006 0x7de0a281f71295 0x126c0fb810b12cd 0x173c5b88d99143a)) (q (w 0x1d340bd8a430d2e 0x278413785370006 0x27f40b387668217 0x59e36c86db0e0e) (w 0x1bea0bdcb7b1821 0x2a340d841f78746 0x6c629b8395000a 0x8ee5d58c7d01bd))) (q (q (w 0xc608880311035 0x5ea027c529009d 0x198c3f8417b8a6e 0x198a137c0030a6e) (w 0xc5415540498092 0xd340a28f2b070e 0x259c32489b6828b 0x3c5c00189d90dda)) (q (w 0x9e637289d884e7 0x59e0b3817113f9 0x120a0b8c3cb06ad 0x398c1ae427b8ffe) (w 0x34606882788517 0xd1451781b50709 0x143a0dac42d071e 0x3444ef428f885a)))) (q (q (q (w 0x366440b89b68547 0x2224270871a8567 0x1c0434c88090e46 0x17f465382788577) (w 0x1f1c15987011102 0x1cfc13cc9e31102 0xace4ef82a312fe 0x3d6004800f01e9)) (q (w 0x128c2c78133182d 0x16ec4bd42bd8e9a 0xb562fe82d38d46 0x1f3416bc81712f5) (w 0xb5607a87c705aa 0x36c1558b570391 0x9b45fd83b91a4a 0x1cac3c384ef1c0a))) (q (q (w 0x37440b86990986 0x1c043aa80f50082 0x16ec15e40db85aa 0x17f465386170d4a) (w 0x37416a80db002a 0x3d43e387010de6 0xaf640b896281b7 0x2c2fe8cbf0c2d)) (q (w 0x1ba44ae8041057a 0x4b406d80f50f8e 0xacc3a1873d03ea 0x17f46bd82d2857b) (w 0xb5c00542d38e02 0xb5607a87c705a6 0x2cc427086110075 0x322c02081af0e56))))) (q (q (q (q (w 0x2c34c8a7f05aa 0x1c0437982bd05a6 0x36c00380f50f8e 0x1d0c39e81f5025a) (w 0x83c395403b8566 0x1a6416b80411582 0x1aa4533800b041f 0x4b43e380db0076)) (q (w 0x1d0c39e80f503ea 0x83c008403b8566 0x36e3e386a914ce 0xee4107ce0504d9) (w 0x1cac3c381af09de 0x12f434c82bb0cda 0x10438087551916 0x16ec3788962835f))) (q (q (w 0x17f46bd86170d4a 0x1f1c38081af0022 0xec06d8005001a 0x1cf407a81f5025a) (w 0x4206dc2b30e86 0x205c10586a30bfa 0xec06d897b0f8e 0x3d43a181f5025a)) (q (w 0x25d201dc2b30e7a 0x1b9c03540db8dd2 0x82e37289f8835f 0xaee1598743035d) (w 0xaf62fe855f0ecd 0x59427084df16a1 0x1edc34e87910da2 0x1bc11382b715de)))) (q (q (q (w 0xa1c4608295054a 0x19dc43089fd1d16 0x1b6c07a89ef1582 0xb4e354842d0e6a) (w 0x89c16ac2950f29 0x159c4608bef039e 0x37441698119027e 0x13fc4f786031a4e)) (q (w 0x299c29b8557085a 0x271410580db0d52 0x12d439e82bb05a7 0xaaa01dc2b30076) (w 0x1b6c3aa87350d52 0x10b40ea813f13fa 0x1abc28286d283ab 0x6e601781b88577))) (q (q (w 0x1c9c27483e701b1 0x1c044948999146a 0xb5e409886c81b3 0x337c1ac89c11d8e) (w 0x1cf407a803b1312 0x5a01dc2b30e86 0x16dc0058011002a 0x1c0429840178b8e)) (q (w 0x7d4096803b0be6 0x2d846fa40f59382 0x30b442e8d648567 0x4b407a82e79266) (w 0x344a07ac03b03ea 0x25ea175c5f31c9e 0xbee07a89c50e7e 0x3d1a180c0f50415))))))) (q (q (q (q (q (q (w 0x2712180c3010e7e 0x4b2189c0f50e7e 0x18e42b9812d8dce 0x37442e083158a4a) (w 0xc0439f83130f9e 0x3d401d86f3162a 0xc7e2b9890a8633 0xc4c18c8331825a)) (q (w 0x4b2189c03b0602 0xec18983198be6 0x2a0c18a87cc8627 0xbec3798b150f9e) (w 0xc4c01d80f50602 0x34ac575830c81eb 0xcc407a430d8d52 0xc6417d83010076))) (q (q (w 0x1bb44ba40f58076 0x28439942fb93f2 0x393c28487ed1c4e 0x14dc2b9887505d6) (w 0x142417540a18be6 0x14dc2b988750e72 0x1c641af43018be6 0x320c26743138cca)) (q (w 0x4b429b85731a5e 0x3b1c21683130b82 0xec07a89c11e9a 0x5400880e8825b) (w 0x19fc36943138016 0x28218ac51f0d5e 0x116c16587031366 0x32245fd8433055a)))) (q (q (q (w 0x21d418082eb0696 0x17cc29b85731a5e 0x2860e480f50076 0x1622156c2610815) (w 0x17b431f40a18142 0x2c06e42cb8b6a 0x147c005c0150022 0x199c02a8d6c802b)) (q (w 0x1b5c3548a2903ca 0x1b420f2c5f3194e 0x2c180c5250d3a 0xd920f2c1e50932) (w 0x18cc2358469074a 0x1b4427485530a9a 0x18442e085251e4a 0x1b64384800b0942))) (q (q (w 0x13fc52786650be6 0x351a198c6a90f9e 0xc7c66d43378b02 0x2840e487cf0626) (w 0xc4e09686f30076 0x116c32085490a15 0xbd436d836706da 0x17dc1f786d1194e)) (q (w 0xc0400583130a3e 0x7241988bfb0672 0x1bcc05087cf0d52 0x28609680f50076) (w 0xc4e004800f01d1 0x5cc18983b30a19 0x32c400585250be6 0x1bcc2c486bd085a))))) (q (q (q (q (w 0x4b401d80f50142 0x14340b983128663 0xcc419c85890be6 0x3d4050842d1962) (w 0x2e20b9c03b025a 0xf8c18586110d62 0x10b41c781b51ade 0x6d600983128173)) (q (w 0x2c37981730171 0x28435e842d1962 0x2e6096803b01ea 0x10b405c831909fd) (w 0x4b407a803b0142 0x28671d800a8077 0x18f428f85b50015 0x160413383371c76))) (q (q (w 0x1aac5e2800a8173 0x3d62b982550bea 0x15cc5e286c10141 0xe3408680928143) (w 0x1b5c36f86dd01d2 0xc8470780ad0156 0x2abc15686ad054a 0x271a049c42b036a)) (q (w 0x52c25f40ab84e6 0x15a2096c607087e 0x1ce436c8d231446 0xde450141738e6e) (w 0x23240668622836b 0x218c52c898f0f46 0xc2e20382fc84ab 0x2392189c5170c3d)))) (q (q (q (w 0x49e01d88c1024e 0x5a18cc7050015 0x2a00bc6a308e6 0x1dac00543318d32) (w 0x17cc00b43379962 0x10cc3038172802f 0x17f42df82b28683 0x1f1c53f8e870016)) (q (w 0x2f042ed800a8567 0x8e412a43438496 0x177a12ac97b11a6 0x9544e2434b8472) (w 0x89c46042558076 0x17f4005434d920e 0x1b94374896a86b3 0xd7e292800a86b7))) (q (q (w 0x329c36b830d0cbe 0x2a186c7cf0be6 0x8763548a67043a 0xb2421e8dd71b65) (w 0x237c77189aa86c3 0x95c2c843658076 0xdbe131845486cf 0x1b6c52a86e105e5)) (q (w 0xe1a179c77f0296 0xe44010813f14e6 0x89c4544375868a 0x1dc188437b8762) (w 0x1c1c5cb800a8623 0x2bb4318437f8db2 0xe1e2168e828707 0xf4413c82390c39)))))) (q (q (q (q (q (w 0x257401588a68713 0x165418288ca8717 0x22da182c95d11da 0x25d21cdc96b143e) (w 0x70c18c41f383e6 0x2a0e1c5f308e6 0x17cc65887370e0e 0x1b64354839a8633)) (q (w 0xe6e2f987370e72 0x23621d0c3cb0e2d 0x2e4a1d1c9ef0566 0x8dc53a825707d2) (w 0x1f3c0f240c5818a 0x4020f2c2c90d52 0x93e12f8641049e 0x1ce421681e50c2d))) (q (q (w 0xe0a0f2c5f30d52 0x104c30e82e30606 0xe0a181c22d1892 0x1cc07443b38582) (w 0xcd4051819f0196 0x2ffc10880970a52 0x4dc1a18b05042a 0x4dc1a1419f848a)) (q (w 0x2fa419a8c468687 0xb3c34d88f51116 0x10dc3988a87087e 0x234a167c91d081e) (w 0x23d44da8bcd0566 0x2af4207843f059e 0x1aa448e89dd1a4a 0xed62098630859f)))) (q (q (q (w 0x23d4179819f0751 0xc9438b85ad076a 0xb8c4d5861d081e 0x263c4de891d0de6) (w 0x111412a885b1442 0x27141e98b691116 0x45c4318a59059e 0x21943fd89b71382)) (q (w 0x67a1dcc03b0dea 0x8fc47a88af087e 0x2da444583b9045a 0x9544e2891d07a6) (w 0x1fec4318a59059e 0x1bd44e0811710ca 0x67e22289b70076 0xb7447a83250765))) (q (q (w 0x22bc11b886b06ea 0x26d40cf81cf0042 0x27144c789bd123a 0x1fec4318a59059e) (w 0x26dc08b86f510ca 0x67e373803b1382 0x263c4de83030f09 0x218c52c885b1442)) (q (w 0x21943fd89b707a6 0x6ea16ec03b0dea 0x81c0ef430387a6 0xd0c0b8808d01c2) (w 0x95c18188f5058e 0xc8c1928045115e 0x18742d38515081e 0xb8c31186271356))))) (q (q (q (q (w 0x1d7c4b1898f137a 0x218c52c885b1442 0xf4c5b4888b0bba 0xec37a88650ff6) (w 0x26e402e81d6808b 0x13202ec587030a 0x356c03980e91232 0x1d2c478805d0646)) (q (w 0x4dc1a18529011a 0x8fc47a88af087e 0x26d40228219045a 0xf4c5b4888b05ba) (w 0x27143dc885b0de6 0x29641678255036e 0x45c43287fb10c6 0x26dc01d86f51382))) (q (q (w 0x1164b1819f088a 0x22bc1ba80c51559 0x247401d89b5039e 0x8431185a70dce) (w 0x9540cf85dd008a 0x218c3fd8a59059e 0x111401d86f510ca 0x258c4e08117136e)) (q (w 0x1f6c39540458dd2 0x2f7457a800b0602 0x1aa42398d251cc2 0x13f4368404d8f9e) (w 0x1763548df50676 0x174062c5f30755 0xf4c6e4888b0a56 0x216c51088650ff6)))) (q (q (q (w 0x240447a803b0dea 0x258c08b804d138a 0x17648e89c1008a 0xc8c295824d193d) (w 0x26ac227888b1192 0x111439c840f1846 0x216c51088650ff6 0x23d4354803b0dea)) (q (w 0x45c02689c51202 0x8448e89c1008a 0x114062896300ba 0x1b22022c6770dd2) (w 0x1e4c5a0885515da 0x296411381c510ca 0xa9c0ea405d90c6 0x1144bd81c903ba))) (q (q (w 0x3164e081170d52 0x21940378ef700b9 0x1e1437a8171844e 0x73c27f8669138a) (w 0x724216860b1afe 0xec2ab80c5115e 0x25ec4c789bd123a 0x45c35489b7008a)) (q (w 0xeaa062c3ab1382 0x270408b8ac103ca 0x1144bd891d018a 0x129c57c819c808b) (w 0x16ec00540c58916 0x205c3e386a3022f 0x165c2d880cc833b 0x3364318a5907b2)))))))) (q (q (q (q (q (q (w 0x1564f480550ae1 0x108c04280c51ecd 0x14dc01d8163032e 0x20444328793008a) (w 0x3c06e408590c6 0x1a42004c0130012 0x320a007c04516ca 0x15dc0ba8cff1ea2)) (q (w 0x8e406640138a6e 0x5d600482d6819b 0xe0a0cfc4851aed 0xec06641c985c6) (w 0x85c00681b283cb 0x81e02982e90946 0x1fec5108a590391 0x216c43184130832))) (q (q (w 0x8b46d48c4910ca 0x2744ae88ed07a6 0x26ca0e4c95f0076 0x1ba40e4424d8e06) (w 0x3141a484b08393 0x2a5c72c80e11936 0x22f46878989047e 0x21943c985371412)) (q (w 0xec0228b650dea 0x2a5a12acf4d0cee 0xa9e037803b06a6 0x240a12ac25513bd) (w 0x1e9c45e8171025a 0x2d9401d86770dea 0x3d341b8809d008a 0x4b64ef82550aae)))) (q (q (q (w 0x4743a9841106c9 0xa9c5a085af0652 0x17a43c98677047e 0xec63f88650ebe) (w 0x4b40ce80da823b 0x72206dc009008a 0x28dc33b80db0aae 0x19fc15d41c9808a)) (q (w 0x299c30a42558946 0xce412a86a919fe 0x78408381c90c2e 0x2f6c2b58d090266) (w 0x11429b86f30aee 0x229a083c009025a 0x41e08381c98dd2 0x253c40c820104f5))) (q (q (w 0x2bb407c80e50a2e 0x2a5c7518e59018a 0x14dc1e9823f1682 0x1ee43c98677008a) (w 0x216c51088650ebe 0xec63f886314b2 0x28841bc81cb01f3 0x257c01d8c7f10b6)) (q (w 0x5c437483048397 0xec63f83bf12be 0x1ba404e41e18012 0x72c222855703c2) (w 0x36e09680db020e 0x191c40083c50f7d 0xe426241078076 0x29541228215029e))))) (q (q (q (q (w 0x41c48381f318ce 0x3946ca83250652 0x3a8c72c82a70232 0x49c11f8b41152e) (w 0x14dc379898d0752 0x1e9c2ab8371013a 0x21943c986771182 0x1145b2803b18fe)) (q (w 0x36c096819d05a6 0xaaa083c009008a 0x295436d805906c2 0x23bc48f86cf0efe) (w 0x14dc34880f902e2 0x1e9c2ab8371013a 0x31fc37983a9020e 0x11406d8b650076))) (q (q (w 0x379c30e41278012 0x21540e282c115da 0xbcc1e9889f0066 0xdc404e83551152) (w 0xea408387a70aae 0x21943fd86770de6 0xec63f886314b2 0x49c02280db16ca)) (q (w 0x23bc21f82f2829f 0x49c0a780f902e2 0x155c1b8809d18fe 0xea4083803b0f4e) (w 0x1bcc02280db16ca 0x49e37288fc81f3 0xb343678bed040d 0x5cc6bd87070c2e)))) (q (q (q (w 0x10b439c86af09fe 0x5c4093414f8012 0x19dc37a87a70d22 0x10b427f814f0076) (w 0x4b429b810701f2 0xdc404e804516ca 0x191a06dc55701b6 0x276c47c80331d46)) (q (w 0x31fc4328793132e 0xaaa07cc8b30076 0x1b6c02c836105e6 0x52c367877f14aa) (w 0xea407c8059887e 0xf4c374896716ca 0x14dc37980d112fe 0x4b40ce80db13c6))) (q (q (w 0x25c2068c009008a 0x4c45e40db992a 0x4e02280d10ea2 0x2a5c2d783c70109) (w 0x1e4c3fd8677047e 0x1bc01d8c7f10ca 0x4c4b8898901f3 0x257c06889fb01b6)) (q (w 0x263407c89748027 0x4c0ce87511406 0x244af80d1008a 0x36e0e788bc8027) (w 0x3e60228b650aae 0x3e40ce81cf0ea1 0x4c00480450aae 0x73c07f401381a2)))))) (q (q (q (q (q (w 0x4e06885570026 0x220c071851516b9 0x232c09980dd0952 0x3424245847d02a6) (w 0x21bc76880cd0ad6 0x229c1c5857717b6 0x2964408895f0a6e 0x11f442240e390c6)) (q (w 0x169c2d487a51056 0x1142ab85110c4e 0x218c52c8aed1022 0x13d207cc03b0dea) (w 0x157207fc245034e 0xd407f80dd0292 0x145428d8877048a 0xd600489170a6e))) (q (q (w 0xec37a86e901c5 0x19dc00980d1008a 0x38e0688557039e 0x1874227841907ad) (w 0x215425b87c10612 0x1fec33b81c50582 0x218c52c8aed10ca 0x3e207fc03b18fe)) (q (w 0x22f407f889f006a 0x31fc01080cd113a 0xdc404e803b1152 0x2d940bb86770aae) (w 0x4c02280d101c6 0x4c0b488bc8027 0x3440718b6506e2 0x3442ab81cf008a)))) (q (q (q (w 0x277a01ac2750027 0x273a071c0090336 0xadc3c083090046 0xfc078894f16fa) (w 0x21406780c50002 0x8454b8e5902c6 0x14dc46b82a912fe 0x1ee43c9899713b6)) (q (w 0x1bd442d8a2110ca 0x278c037803b1cda 0x1145b288b301c6 0x600980d1006a) (w 0xfc38a8023056d 0x33c0628c67129e 0x39640b18c5d0192 0x14dc01083d9152e))) (q (q (w 0x1e4c1b8899713b6 0x216c51088650f72 0x1bc01d8e6d0dea 0x2d9445980e313c6) (w 0x155c0688035008a 0x3db2011c0010026 0x246c43088f90232 0x1bc000802312fe)) (q (w 0x22cc37a88650f26 0xd4736804516ca 0x6009803b01a2 0x2e5c00587cf12e1) (w 0x764074814306b6 0x15cc29b8e4f114e 0x4e37480450002 0xc6c10c85150c81))))) (q (w 0x218c3c9881102c6 0x8e0378c7f10ca 0x4642b9803b0026 0x443a848b1a5e) (w 0x13808a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123160202240121),(1,2040039),(4,163),(5,14631420108),(7,8486502191233451892760),(8,119860593524871),(9,999917326991040565),(10,1085491219885859020),(11,1139543211977138338),(13,4611924725152235044872),(14,1333122666856620037),(16,100609676443681),(17,557140121030979702743783120918),(18,515044718533180521813973803150),(19,83572884054150),(20,1008893187613794337),(21,12953264180),(24,9187446939737511731252),(25,1008893188150665249),(27,38689205319407377899003924),(29,1056889),(30,1477237857751449625),(32,1139543209829441698),(34,1736825),(36,972895731307323527),(37,9150296712871999447073),(38,9335137995815923409058),(39,596749062287482804495784673415),(40,9150287705672744706081),(41,15436669071),(42,69521425950599287017889927),(43,711654509541597217),(44,67103316034420703403196575),(46,7646785371009579816764725864374276),(47,1261055726567235591),(48,983009018435173888415909429253),(49,49183586029543711984514224050252431364),(50,2213847999418753818629),(51,139104932773974),(53,14362001472),(58,16711844022),(60,10201727113),(61,7969700589106730508421),(65,119996218070688392208891922),(68,71334740884036637108084869),(72,477897147109524877472645136517),(73,328070587734235031765384369085833458982965),(74,544759509646406076895413239941),(76,68010268680586249578455185),(78,7181353014),(80,1085491219684565152),(84,6752219967892031258649),(85,123159664861280),(87,1117012019029155960),(88,510087820219872651512143593616),(92,8892344075504248692889),(94,1117015317564457080),(95,1008892088639037473),(100,21270102366583933821453433396038705177),(102,113945981428164953526247453),(105,12101532542244747419653),(106,131956362371276),(107,9335137992516650082390),(108,626470203766498527196260868278),(109,1080947479962894388),(110,9798992004),(111,80273342496888),(121,1753143),(122,8892344071655957995679),(125,4722911471752817352724),(126,117107988783156),(127,309521583738535040335841853471),(128,123710025072726),(130,454892701570277401),(132,117108257234996),(133,554662427527168857867843207264),(135,16711843942),(136,117107988668468),(137,9187446902900583858229),(138,139103321989303),(139,1139532216055480524),(142,299613529620247437811596566553),(151,116560514449432),(152,1121518367436087502),(154,9150553418602596302968),(156,626462042926857258339456458773),(157,8043753310768690602117),(160,7859002109165579575348),(162,8486470648993630281862),(163,8892253987565024190600),(166,1126036812148228302),(168,67405510375142237202956422),(169,12987084341976316256273),(171,16711688345),(174,12654610563498200170504),(179,41875773306696886586758644368300802201),(181,1333121018596024345),(182,7121271975399509958801),(184,7646785371009579816764727340818457),(185,1035949974583173310),(186,9335133492215625195713),(187,548888),(189,8486475169637701173382),(193,4021840609816753848364),(195,3726512548007251181576),(196,126458871070816),(197,6789203543979815608381),(198,38689463587332463089942536),(202,2150128559605231334346751075393563),(203,38690090808125926412550152),(204,1085495616254386338),(206,9335137990867450241186),(207,9261256434031963308165),(209,67405473472649639308132485),(210,1139537709519003701),(214,4381532852078981889769407147933721),(215,14362288192),(216,65289927318514506325500039),(218,14020660508687063670837),(220,41709335843585800812595685108294516869),(221,58492522495126516876928229926137987103),(223,38689463443203528367276049),(225,1139543211977146583),(226,106390195055573522861785119),(227,8523368657784918974599),(228,100065759666200),(230,959367336950964276),(231,53332085735449),(233,4722803379867624923161),(234,8892299023563042791558),(235,1333121018596032520),(237,174245343201140143798435789138467724984345),(238,1071962826468540569),(241,959370087005102132),(242,113945870729686112759455773),(246,64382089098034530724585524),(250,16979599447),(251,136903694753844),(253,9187564039927511048352),(256,34714098604285110641188684944827163480005403623428),(257,136896043286552),(258,1085489568940482612),(260,8117535783463834329221),(261,138553901154425),(262,7637807818416556556438),(263,596758432680200539921670242357),(265,9187564039927376830671),(270,1085495069049020620),(271,5030594722125334740207542342983688),(280,7674638256168252833927),(282,614082641537667584993763958904),(283,7932924204995788873780),(285,35893517131675587753128270117267865720),(294,4381527900320817239835088486850613),(295,8302007725048556822614),(296,67402337373001732044849184),(297,8301967182756440096913),(310,72846488364282292471103628),(311,75263602232841537196310665),(312,1121500773101920308),(313,123155570753623),(315,7121289985950399873184),(316,1085490663821090912),(318,1121517267924459716),(321,10920940921527000735752),(324,23891582981),(325,18135842811234582790307848),(326,1135039612819611855),(327,72846267003353408694837410),(328,11544076420),(329,3726679181192323080212),(331,262463237744594294381683556356),(332,1121520016569065524),(333,309517050082244044188914458649),(334,139103322161207),(335,10920940922624566042631),(336,732949363142068962167430905862),(337,123158255312992),(340,959372835784204340),(341,126455515504774),(342,68009198652316040866054301),(343,316932297389292586809755336712),(344,72845418376549429549342860),(345,9335137987017011642525),(346,139103321989175),(350,5111721884663368300047313549844628),(351,113954688304893938291400757),(352,96718788498638895130607647),(353,316932297389292586809755353108),(354,19647073881740212246355976),(357,1013430326977495200),(360,105015642783865),(361,76171218934745197089595489),(362,6161667413320560484374),(364,309516445471616158100183261192),(365,102266259734690),(367,1878058225996537901),(368,927837191354343567),(369,940931148645387647818062471200),(370,563003286044024861),(371,139103322169557),(373,8486515702584238031054),(375,72846082535910471099473972),(379,7969952822025702842516),(381,138553901629564),(383,257515709196756299360782983176),(384,8892402623948134940845),(387,12101532540045589946385),(388,1819512527936503857),(389,5111751585853697020953511817478197),(390,8892375605650248097954),(391,1878069767647240212),(392,4219251277218595665193613262897284),(393,12987084341976316370975),(394,9150670554529072275632),(396,1085491219684491454),(397,1477247203600285721),(398,136903560691895),(399,1040455223410860239),(403,1783483730447704081),(405,1387177408666705956),(407,106115556941876),(408,1139543212782469326),(409,596753596976872535763031662740),(410,1085469776657268881),(411,1085491218946179231),(415,1085491219751624864),(416,1035946675981000863),(417,61662227387340251060183185),(418,12282388532),(419,76472786333895349449113686),(421,106389936675052402558640157),(422,9297870665461944557601),(423,9187564022331298021428),(424,702645114753835061),(425,8782600302465699976346645444075528),(426,7047480478460130828312),(428,122609976590540),(429,15436529785),(431,1085491219885859022),(433,972894631594459268),(435,66498484090637877402304657),(436,846777896961998900),(437,828760198978109492),(438,846774597487591476),(439,1139516820878991505),(441,118761551192116),(443,9335178519965427450061),(445,67405547408241969445994529),(447,9261305980225672896716),(448,1049465719052722343),(449,479138842808177588274071568895136407748639),(451,869295345208860817),(452,4888615349098817411063883426562077),(455,106115288719412),(456,101717107744820),(457,136901614297140),(460,117658012811350),(461,72846082634992957409116184),(462,954848893110493205),(463,136904298405940),(464,14020102025497213886517),(465,72845713555980903456210972),(466,1116994424628510773),(468,1116998273120534581),(470,136354877866039),(471,5111763974927156791759565879345288),(472,1004420927289032734),(474,32154463439131367859357424862588748134699629805599),(475,72845455256526777952116878),(477,824256598410518567),(484,1135023664799686749),(486,1121518367436087446),(490,11806492703663564521501),(500,851275997957562420),(502,309517050082244038691221921817),(507,76473450290564717329252511),(509,103915459944500),(510,66498890031611783951884340),(511,1261024939771871249),(513,7084401006900166230069),(514,1135012671898640437),(515,1135012671898484789),(518,3726535066004113006600),(522,1333122668668682257),(525,1607802660835196936),(527,14698340511),(528,9335169515514951745656),(530,72846082535909921343643801),(531,106115691282594),(532,454892701100458004),(535,3568289390562598732611920067987327424508715033),(540,16108011607),(541,8523220018653901873302),(545,136905305628891),(553,1013430326977044532),(556,569517707998579912017085382804),(558,1261037034668236817),(561,626470203914072468239722709045),(563,972894627433701508),(573,136903426236569),(579,13691822212),(590,1040455772629557383),(591,66498779337617298539855896),(600,990910129817288852),(601,136905305669848),(603,15053020595190753755202),(616,1265580221546373173),(617,517282369436115804091863496497535360868384),(618,549710667370013839713662861458),(619,871608924296951023683682697224),(620,2150098845719631791801134525636612),(621,963870386418819095),(622,37783396443433098956480537),(625,15975740625734406209568),(632,117112150016204),(637,1085491219952541841),(639,132506655113406),(640,14228062263),(642,118761685917903),(643,176478394744885),(645,1085491220020060320),(646,8892344071653944557730),(654,14942295089804420415504),(662,316941969976531196553111699464),(665,1040432681274720431),(668,37782510923150869070585881),(673,136903694753975),(674,846777896961876020),(675,262474118076966323544475885574),(677,126456722620471),(688,1121520016703365172),(690,983009018435173888415909462037),(695,14361821239),(708,15436791929),(714,1004420926617862174),(716,139104395567156),(718,8892199938872273272884),(720,1004404982089474194),(729,8338874177855457427618),(732,8892344075503711543453),(741,1139537164662710374),(749,7637807818416556523665),(757,524924359500010822247037444121),(759,72846303896839357023404192),(767,986407080079646870),(773,8892375605648100352162),(776,1085473625552068770),(778,8043753310768959438996),(779,1085489568940392610),(782,36573843402994766131363872),(790,1139531664823083170),(792,3925105400284590803144216902139943500411830303),(795,621515421257923492424391000279),(802,1884387),(803,2596448042795890359064139751694340),(804,136903493345433),(809,19949194611137382822494212),(810,8302007728900203356305),(811,1139547607204642868),(812,986407079945412756),(813,12987084341976450474001),(822,1139543210634780829),(824,6003850754158260460762792986820614),(828,1013428127953821748),(833,15089828501747556081668),(842,940944446829403427981243097132),(843,117108525670452),(849,139103120883874),(864,1013430327111753888),(869,9187478468785342161058),(874,1878071421747036220),(894,1121523865060843572),(897,819742003801809029),(904,563003284097843229),(905,96718677692073663508422681),(911,463924093771833369),(914,12987084341975980826656),(916,824256599485046934),(919,1265580219130355732),(931,3481897),(932,14499438108649850052614),(933,7674561691126296838279),(934,126458535805143),(936,138546787024920),(937,1823994134176776196),(938,137455128289455),(941,229252201357332),(942,3514653),(943,3547445),(945,28412966809682178847457288),(946,38690238350587407987343392),(947,623989487689483388551901184148),(949,14698397855),(950,117659958968406),(951,8744747601617900642452),(953,3481873),(954,3514641),(955,3547409),(956,18740379517029239962648584),(957,120410818732189),(958,11400231966485950660616),(962,122609976639518),(966,3449113),(968,3514649),(969,3547417),(970,3726481014562448678934),(973,262470492037476332793191841836),(974,123159664394295),(975,3383583),(976,64382863906313925882445969),(978,8117535783463230349364),(979,8590925891),(981,1878060425221546037),(982,1121517267924459668),(986,2433305),(988,3547433),(989,14352044320389790793794),(991,1783483730447679532),(992,14942340130748496445506),(993,14027366532),(994,131951059804241),(995,139104395911375),(996,31433842368565814363340808),(999,132506655138011),(1000,828757449729155124),(1004,16980361406),(1005,105016045478050),(1009,2150158270771006118239077379776518),(1012,8117540287062052216884),(1014,7859209280796557885492),(1016,69521204589670399349014662),(1021,3547457),(1024,14647012049144898576388),(1025,846777897297674292),(1028,16980222140),(1031,3481929),(1032,3514697),(1035,139104395894989),(1036,14610298737421724516418),(1038,1121514519011123350),(1040,3383639),(1047,963850593599782998),(1049,38690238368585861632008224),(1050,4722803382615397597201),(1054,3416421),(1056,6420241645857945133108),(1066,12987084341975443570719),(1070,15906414724),(1072,106115154231348),(1077,100615985504308),(1079,968391031027605556),(1081,828760199582089268),(1082,1013431976379195590),(1086,623979815286658157105034461236),(1088,123159664599136),(1098,9334903782793958146100),(1110,169331569164341),(1122,8892344075504718176401),(1127,37783396411923843879534621),(1128,1134992872366907445),(1139,66498890031614532596768916),(1141,138555176222816),(1152,1085494518890291359),(1158,8892199939422029078685),(1164,229254952878133),(1167,7932964725840985636894),(1169,38689352762737987605102624),(1171,8892344075504449691793),(1176,169333179719725),(1180,468429891147571220),(1182,972894631259168916),(1187,1117012568181407864),(1189,9187437916044307701812),(1193,139102516387892),(1199,1491011),(1218,8892330547110898663476),(1226,16980345005),(1230,76473450421188897732288564),(1235,6789226075725002719382),(1237,38690090808144070837764128),(1240,136904768757973),(1247,9335137992516583219252),(1280,7084410015748688412725),(1286,96718788228420168440864797),(1288,136903694671924),(1289,5756068781163868618805),(1292,3579060201952221798408),(1293,12618009843414641926169),(1294,972895731106570438),(1296,3416445),(1298,5111711971772292256281481385705525),(1299,864776896871931929),(1300,15973728467),(1301,959370087072161844),(1302,544759509646406076895413289100),(1303,106115154108468),(1304,1130524467246309524),(1306,16980476124),(1307,118211795476633),(1308,828762946817654836),(1309,959348643239198744),(1310,16980345020),(1311,136903694426164),(1312,9150310206077084893214),(1313,8117540287063797243956),(1315,14228062310),(1316,100065759518744),(1318,14966907031),(1319,137455128600766),(1320,136354877866071),(1323,828762948696793238),(1324,3514721),(1325,2892097),(1326,69823436044575709332742292),(1327,55617340012292486455304215),(1331,15973703895),(1333,14228570215),(1338,86321931657268),(1339,9297717512285737893918),(1340,1000352270531000332620770263072),(1341,105015844151461),(1342,3416373),(1344,136903627563161),(1346,49183545467200384353816668648668971012),(1347,105015642783906),(1348,38688024574642833754193952),(1349,12987084341976450146321),(1352,71946574895017068677294364555969871876),(1355,576527274904592404),(1356,1693471115756503126),(1357,703187724824897537175839735820),(1358,136904298946775),(1359,14362878038),(1361,76473708761177071230853240),(1367,959367336615452819),(1371,316944085707459063382506995720),(1375,16644882519),(1376,1085494516742758562),(1381,1139531116677685405),(1383,1085481321193816223),(1384,1603338098971279413),(1385,1126024165750956215),(1387,66196547657539709675143308),(1391,316941969976585257893065359392),(1392,1126028014847058054),(1396,38690238350587408054452256),(1398,12987084357369814687776),(1400,136904768676053),(1405,1787965337157812228),(1406,1873515038850056200),(1413,316944085707450056183118037000),(1414,1477237308465381401),(1421,2924873),(1425,31435023104301719850500104),(1427,316941969902744220258273493000),(1429,56829324605287432133439569433671221335),(1430,130856582103199),(1434,16980492478),(1440,153933775577110),(1443,1333121018595950600),(1445,62870636653085369849487502),(1446,84930433299070833855250452),(1449,1333121018595950617),(1451,6752310066280509128768),(1452,235299515310100),(1458,999917329071923353),(1460,11806492721257092972561),(1467,1085498367650930864),(1468,113260906135695),(1471,8892344074404938064017),(1475,136904298913976),(1478,136904298897592),(1480,963857191877664901),(1482,69823804902881143901438114),(1483,8523409190731657134287),(1490,869298643609600157),(1500,8892199942722308776081),(1510,96718788228421267818274845),(1523,1117016417209884792),(1526,8892299023561633554589),(1527,1071983718196297894),(1531,1013428677844189334),(1532,1085491219684073617),(1537,1135012671898640540),(1539,72846267133972641697939590),(1541,1013428677844287638),(1551,126457864577158),(1553,11806492703664705363985),(1555,8892344075504718643407),(1557,7969952822022145908869),(1560,1085489568739066018),(1561,9298194926832661831741),(1564,1085491220020134095),(1570,7121271971551219261593),(1572,36573843402994766265679903),(1579,136903627808952),(1584,139102516682909),(1585,14362787961),(1587,212945636025492529259076435972),(1588,9150598491986426708088),(1593,6899911046515666501794),(1599,25233981561),(1601,990910679573217413),(1606,1013428127954034847),(1609,132506050871471),(1611,96718788372538105765789725),(1612,132505044263071),(1615,8892344075504718160017),(1618,106389936675054052161626144),(1619,137455128600798),(1621,1080985420899664029),(1622,1711506405456699452),(1624,132506252337342),(1625,12987084341976450195473),(1626,136353804124215),(1627,1139540462862344349),(1628,136353804632184),(1631,139104395690157),(1632,1139548158973976733),(1635,132505044238495),(1637,9335178530960543547549),(1643,1607818055877165076),(1644,972895731106570390),(1645,16644751542),(1646,32038895664264827462058000),(1658,972894631594926228),(1662,864792845495762997),(1663,1040450275608510671),(1670,136904768757975),(1676,1387144422915022868),(1678,1139528917520195737),(1679,132506051010750),(1682,139104396042430),(1683,1135029716073283614),(1684,711654512695975969),(1687,123709488275606),(1691,1013430876934693072),(1692,990910679572783251),(1694,15385161086951720656941),(1705,2695489),(1707,9187469458837173674137),(1709,72845344589573134576918664),(1716,463926291520200724),(1722,8892344075503711551645),(1723,1130524467044843668),(1724,14020660469652991516764),(1725,137453853221047),(1730,10330568530181138620424),(1732,977398225181523992),(1733,136903760986136),(1735,9150292209824074612856),(1742,1333156206390812689),(1744,9335011874130735890456),(1748,1693419987324903489),(1749,954848886466486293),(1752,2150175607069896720337864199553028),(1766,2398315440155648008200),(1770,3209972179399069605907),(1773,3837377663882857152520),(1782,105014904504479),(1786,1085489568269303970),(1789,725163654659670032),(1792,17614096554156082120668585983056642079),(1794,11074043957),(1798,11806776492018310324256),(1799,8523413693229088104591),(1803,72844901930781155439952032),(1807,9150598490336890331256),(1809,9150598493085333971064),(1810,1117015316825890936),(1814,8486204919017993150497),(1815,1117016417612955768),(1818,72846340790330252751814813),(1821,8892344072205713907872),(1822,1121520016569147575),(1823,15436529751),(1831,1013428677844287623),(1833,139102986444957),(1834,16980238526),(1837,1085498367919390769),(1842,1261055728781877273),(1843,1139543209829458082),(1848,1139547058119573591),(1851,136347495342117),(1853,18135842811238431282331656),(1854,229260858794037),(1859,9335137972723360481437),(1860,1603340847884836900),(1861,1130507972356915350),(1867,549700692145365843807275499662),(1871,9335092949921226309789),(1873,1261037034869563397),(1877,11363757328497979400217),(1879,74959046177398833338679416),(1880,76473450421188897732288669),(1884,1035911480870232088),(1889,614086269680406192556596240504),(1893,1135030266232430748),(1895,106390194929471082685792265),(1896,534854480019500388186961190964),(1898,454892701570244628),(1908,66498779238544706290983045),(1913,9261305960982004490390),(1922,9335011874131138560028),(1925,423386195876323335),(1933,16644964439),(1934,16644489303),(1935,136351656640599),(1937,38689205319400780829237270),(1950,8523251546600273862791),(1951,76473708761170476241707128),(1956,1035907085978312785),(1961,1116971880478351369),(1963,1035951066040426535),(1968,1139534964633067703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733668 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d40058b9706b5 0x4c3f6854f19ea 0x21d42b985371c9e 0x4e00480450002) (w 0x86c28a809911c9 0xffc0b1831b1136 0x219443187931022 0x230453b806f18fe)) (q (w 0x22f201ac60d0076 0xfe5b283710736 0x401f8651001d 0x1140098b6506aa) (w 0x155c01d80350046 0x122c69781190ae6 0x2d941b882e710ea 0x600080450026))) (q (q (w 0xd9a007c2211b41 0x1c041bb40138206 0x191406c40238a6e 0x14dc40b85cd02ea) (w 0x29641718630806b 0x106420987fb1442 0x3124432885b10c6 0xfe1e9803b1b52)) (q (w 0xfe01f88cf1199 0x14dc2bb810919e9 0x23840708d18810b 0x26242d38d1d0a9e) (w 0x177429b86231412 0x2964432875f0002 0xec33b86f510c6 0x233204cc0450aee)))) (q (q (q (w 0x8b4110898d1a3a 0x349c68e8056818b 0x11404c80c50762 0x262204cc0010c0e) (w 0x27ec3d3890301fe 0x8b44c440c58076 0x181c04c80c51206 0x13a466540998002)) (q (w 0x238438081390786 0x282448189890c8e 0x11454b8ea301d6 0x27ec43287930f4e) (w 0x34601d86770dea 0x34206cc23f06f5 0x26445e80d9018a 0x2c30380450a6e))) (q (q (w 0x26600086030bfa 0x155c04c808501b5 0x180c2fe800b008a 0xdbc01a40998002) (w 0x189c50488bd0f8a 0x17f400585dd008a 0x296404c80010c06 0xec33b86f510c6)) (q (w 0xf0c48c89ee806b 0x239465580c58026 0x349c65982211136 0x2c2ee85770046) (w 0x227a011c6030bfa 0xd401188c1001e 0x2640008607008a 0x1bd44318a5910b6))))) (q (q (q (q (w 0x27aa007c03b0cee 0x4c011c3c31232 0x22f43e285a711c2 0x1143138623119e) (w 0x180c2fe800b0bba 0x218c52c885b0002 0x3c01d86770dea 0x40c01188e6801f)) (q (w 0x216c00086031956 0x86401d86770dea 0x8e0228577001e 0x238201ac2211205) (w 0x181c00780350046 0x2382007c8bd0002 0x2a5c0758a0918c2 0xd32011c0450076))) (q (q (w 0x8c11982271e0a 0x240a011c159008a 0x27ec007802302e2 0x181c01d86f50f4e) (w 0x3e04c86770002 0x28bc2af8a3b19e9 0x17f4005853710c2 0xcbc3d040238c06)) (q (w 0x21dc44e80358d2e 0x3c04288bc8133 0x430185fd0016 0x155c00781cf008a) (w 0x316062800a801f 0x2f341ea83251c01 0x1bd443287fb0712 0xb4c4c640d18076)))) (q (q (q (w 0x180c2fe800b102e 0x34206dc0450002 0x169c06288e50b56 0x36c116862310aa) (w 0x349c5018cb31136 0x13342f985dd1182 0x17f4005800f102e 0x5dc02280010c06)) (q (w 0x1bd44318a5910b6 0x2602062c03b0cee 0x221400983c31232 0x146c26680ff007e) (w 0x296431185a70c4e 0x28840da85dd10c6 0x205c33b86f510b6 0x180c2fe800b001e))) (q (q (w 0x4e022803b0002 0xfe1e983090c39 0xfc47780131151 0x1eec3e08847057e) (w 0x205c2668607036a 0x180c2fe800b001e 0x216c5108177008a 0x188c2d486270a2e)) (q (w 0x19dc37a886314b2 0x31400085dd0076 0xfe0818cf48027 0xcf41c386e91195) (w 0x14dc2bb803f10f2 0x180c2fe800b008a 0x2964313851b119e 0xec33b86f510c6)))))) (q (q (q (q (q (w 0x34600780010bba 0x1dc013819f0ea9 0x38e06382310166 0xcf40a3825d011a) (w 0x4c068889d10ee 0x233c28a851b0b4e 0x177402286270c46 0x180c2fe800b0c0e)) (q (w 0x218c52c800f0002 0x31401d86770dea 0xb2417083b68027 0x173c0818a25145a) (w 0x22144668529011a 0x2c6598221045a 0x246447d40d18432 0x177406883b107a6))) (q (q (w 0x34401988a881a3 0x236434787aa81a3 0x1bb446d86a90da2 0x1bd442d82211196) (w 0x1652074c03b0cee 0xcf41c380e90dd2 0x15dc01f8d290a52 0x2c30380450a6e)) (q (w 0x3c00086030bfa 0x2342e780e281d3 0x2274294833d028e 0x227c659822110ee) (w 0x4c10c80d101d2 0x216c4318a59018a 0x17cc2ee803b0dea 0x3c40b86770c0e)))) (q (q (q (w 0x430185fd0016 0x3fc4544013808a 0x722062c8b902ee 0x21444f80c50046) (w 0x205c00987510c0e 0x180c2fe800b001e 0x22a2011c0450002 0xcc11582210132)) (q (w 0x21444f80230432 0x181c2f980450026 0x430185fd0016 0xa1c3288a848027) (w 0x1ba44f7820b0242 0x1ee43d3806f1a4e 0x21943c98ea31682 0x4c37a8a9701ca))) (q (q (w 0x2c00788170cee 0x11400086030bfa 0x80447d40238076 0x6d4011805d0133) (w 0x2c00788170c0e 0x28843af87b90f4e 0x1e4c7518b4110b6 0x1bd454b80e510ca)) (q (w 0x17f401d86770026 0x8e02280010c06 0x1760b881230139 0x36c02e88ff0131) (w 0x3a8c0728023088a 0x181c2ab8a971682 0x1e4c3d3800f0002 0x2884432875f0f72))))) (q (q (q (q (w 0x19dc00986f510b6 0x9c04a40238076 0x2342e782310622 0x230c294833d028e) (w 0x8cc11380d910f6 0x9e0ac800b0432 0x2a2c0138023039d 0x4c37a886314b2)) (q (w 0x1142ab803b001e 0x181c2fe86030bba 0x235a007c6770002 0xf4c1e889e31a3a) (w 0x4c48c89d68027 0x21437a885b12fe 0x11430185fd0016 0x17cc007803b0cee))) (q (q (w 0x3c15140238002 0x22cc01180010be6 0x8e00085f3001e 0x275c14386e50541) (w 0x48c09087490f52 0x23e44cb8a9702c6 0x1ee43c9806f0c0e 0x19dc01186f510ca)) (q (w 0x42f9800f0076 0x894151897e804f 0x8c30388f9004e 0x9e00085f3001e) (w 0x11f400f864d13ad 0x6dc2e787a50ca6 0x32200fc9970016 0x9e400f88d707b2)))) (q (q (q (w 0x259c430897f13be 0x46406781230242 0x180c0228a9702c6 0x23e44cb89db0bfa) (w 0x21943c9806f0c0e 0x8c37a885b107a 0x17cc007803b0cee 0x223a00fc0270002)) (q (w 0x88c4bf88d7006a 0x7c10c82250436 0x3c47c8023004e 0x2c30385f3008a) (w 0x600086030bfa 0x15c466822111dd 0xedc3028e96801f 0x9140a58523014e))) (q (q (w 0x684106401f8012 0x2b2c3368e170016 0x8e004824707f2 0x2435188170179) (w 0x354274827c804f 0x2451a86a31382 0x3dc0e380de806b 0x17f419840578a6e)) (q (w 0x243e38a350d46 0x118c34f8a0080bb 0x28d43518a3d01aa 0x21602e80090006) (w 0x256509835102f5 0xb0a04cca5b0e25 0x18440040c58aca 0x215440c80c50236))))))) (q (q (q (q (q (q (w 0x1fd43fc878d14b2 0x8fc1e987410e26 0x3624081854e80c3 0x3a8c26c40c5917e) (w 0x145c2f387931e46 0x1d041da879b1072 0x1842098419047e 0xca41408a888193)) (q (w 0x27fc1e987410192 0x162068c23f135a 0xb6202cc0090c0e 0xa6c4f640d58502) (w 0x241402cc05912e6 0x5641d4853701a2 0x155c06289ff088a 0x3164e188e30a6e))) (q (q (w 0x3461438cd715a1 0x1bc06dc72f02c9 0x37e11f87ad01c2 0x19bc03780d50191) (w 0x291c4de898f11ea 0x15474540e381be 0x331c39b8c070db2 0x156001843f0296)) (q (w 0x1e1402a85eb12c5 0x37c4de89c103d2 0x16a406280e30b4e 0x37e2d385b10b5a) (w 0x38e46d8103116d 0x34445a810311b1 0x1eb423e80e101c6 0x38e00183d304fa)))) (q (q (q (w 0x38c523812f14d5 0x16b42d480c501be 0x281a062c5a70b62 0x31450585a7004e) (w 0x3a620689ec81bf 0x37c4e140f180de 0x37c00189f481bf 0x3142d389f900ba)) (q (w 0x282207bc0df0006 0x37c06285a7006a 0x3e602e89c4806b 0x40c67e8d690745) (w 0x1eb462b847d01c2 0x240db80f904fa 0xd42d380f9888a 0xd606280df01ee))) (q (q (w 0x15d43d68c830129 0x21204ac0030a6e 0x49e4f78107888a 0x1eb423e80e101a1) (w 0x41c4e288d104fa 0x3142d38035024e 0x15201ac0f701be 0x1c2c07c40558c0e)) (q (w 0x37e2e589d8818b 0x2bc2062c003018a 0x270400180f78cfa 0x31601a85a7018a) (w 0x224a07cc5f313ad 0x1d1c334825f082a 0x27643ea8d0d0142 0x3e414380d106ba))))) (q (q (q (q (w 0x9f43d6847d01c2 0x241e980030d96 0x2c2928d3681f3 0x41e2bc8213153a) (w 0xd7a07cc0f9136e 0x3444eb4127953a 0x11f41e980d193b2 0x9f436580030be6)) (q (w 0x23ac00487ad01c2 0x141431b814c825b 0x4be22185f30c72 0x23ac07c812d1381) (w 0x31601a85a7018a 0x36001800d0289 0x3e62bc8003025d 0x2544db81071381))) (q (q (w 0x18e46138126820f 0x3e62bc85f301f2 0x31401a85a7020d 0x4c00180d0818b) (w 0x9f43d680e108fa 0x169c06280f9136e 0xdfc6534013806a 0x30e469b82eb0a4a)) (q (w 0x14dc2d385f3140e 0x2784062c9c30ae6 0x2a009c0350026 0xd6124850b0b72) (w 0x3464e1825b0141 0x149400587cf0e99 0x6b2083cd371872 0x49e45a88910a36)))) (q (q (q (w 0x35a41018f490359 0x291a093c003024e 0x307c061412d94d6 0x2544e0405380a6) (w 0x1744c485a71ca6 0x106a02ec0130b4e 0x3844c08ad100de 0x9f43d680d908fa)) (q (w 0x169c4c1897b0d96 0xbfa06cc0090006 0x49c4b488fb0c32 0x9b413b82191daa) (w 0x66436886b1174a 0x1f0c275814717da 0x1bc334885d090e 0x9f423e8e0515e2))) (q (q (w 0x320c08985430092 0x1eb407080951a72 0x2429b85750b4e 0x269a024c00301ee) (w 0x1d5436d85430abe 0x10b45d283f51862 0xf240018397051e 0x1f8a03ac0750012)) (q (w 0x270207bc48f092a 0x12606c804900ea 0x1bdc33489391169 0x15d43d6847d01c2) (w 0x17402488af04fa 0x252024c0130b4e 0x1244db85750216 0x8cc08240498b4e)))))) (q (q (q (q (q (w 0x169c72988e313da 0x22fc009898b13c2 0x16840ef405d8092 0x974774808707ca) (w 0x39ea03ac10d000e 0x83a06cc52d0e1e 0x251c04b869d0412 0x35ec39c87070d5e)) (q (w 0x27b41f68973085a 0x22fc4ff861707ea 0x25e0048bed120a 0x20e409080f71521) (w 0x1bc3138f23156e 0x43607280ed044e 0x10c07b87471509 0x2d043ca8b230f1e))) (q (q (w 0x394076828700de 0x49e48c87b08227 0x4be14389ad150a 0x3dc7448b1b0079) (w 0x1c3c0898121025e 0x3b4072810d0e1a 0x27b414383ed01b2 0x16a42d689ad13fe)) (q (w 0x2fb4482822700de 0x16c447180131316 0x11c03b403d8012 0x1d40a3808d018e) (w 0x146c44c825d067a 0x177405e803d0a2a 0x4c4c58bed012e 0x16c447188bf140e)))) (q (q (q (w 0x278402e8a0b1386 0xf600480490b4e 0x1aa410e8ac116ed 0xf4334866f13ee) (w 0x4c024898b140e 0x4544b9403d8012 0x31401e4047856a 0x17605089c28093)) (q (w 0x169c01e80f90091 0x11f46b489f6807b 0x320c2a680e100ae 0x270c29b8d89093e) (w 0xf40ac85a70aae 0x2144c6404993da 0x25fc2d388cd0b62 0xf402481570026))) (q (q (w 0x15c6ab897a80af 0xf402481570b4e 0x169c02480f90026 0x173c2de800a8027) (w 0x3d4c28d8b26807b 0xf6c3df40499132 0xac44a340578796 0x1f1c210802680eb)) (q (w 0x188c2ee819c80ef 0x1e4c18788391416 0x21600480130f16 0x18a2013c5d1004d) (w 0x1fe441c862309a6 0x1e2c3c887931442 0x20640f88082812f 0x2bb418981c500c2))))) (q (q (q (q (w 0x18611f80970c46 0x281c037808502c9 0x22fc07589e10466 0x281c5f6808391c6) (w 0x10b41d240858012 0x185c1fa846d1772 0xdc19e825d0bba 0x21448282270092)) (q (w 0x281c4f088bf0026 0x1264c580090106 0x59404b80271415 0x8fc4d6801300de) (w 0x281c4f088bf0092 0x2fb44c540498106 0x6e424340858012 0xfe465b84b11982))) (q (q (w 0x1de2062c66d0ba2 0xe841c18297083a 0x1e4c5108d3d1072 0x3b40918b410f16) (w 0x31e113806f01ca 0x2ec04f80570da9 0x2d041d08801064e 0x20c43c987771442)) (q (w 0x3b428d86291072 0x324a02bc22700de 0x2ee41e18ba504a2 0x25cc21680571132) (w 0x89c0628a0b018e 0x27fc0098085120a 0x244c580e1135a 0x164505405793c2)))) (q (q (q (w 0x16629b89ff004e 0x1fec3a982c114f1 0x1845a088390242 0x9c505809707a6) (w 0x27fc0098059120a 0x11141d4823f135a 0x12407680e500ae 0x281c4f088bf0106)) (q (w 0x7c2ff800a8093 0x10ac0a58022803f 0x2412383f7074a 0x12602489c28047) (w 0x3aaa02bc0771385 0x15c50580599cee 0x1bc0b2878b14fa 0x278450380eb0466))) (q (q (w 0x282a041c8bf11c6 0x2ea042c74100ae 0x56c40081eb064e 0x1a60c9806900fe) (w 0x38404fc29313d9 0x22fc01180c5120a 0x262c0418a0713c2 0x2fb404f89048047)) (q (w 0x278445f8a070106 0x180c68f409f8012 0x2bec02184ac818b 0xb7c66e87bf0a36) (w 0xcac0b581d716a6 0x1e3c53e8747101e 0x19d4143806f0f16 0x2ec0f786208087)))))))) (q (q (q (q (q (q (q (w 0x75c3db877514b2 0x178407b40c78a36 0xc1c256862108fe 0x1d1c4078a59150a) (w 0xc9c19587d50fae 0x89c037851b018e 0xfb433a828701ca 0x31e07688010242)) (q (w 0x38d43aa8ef30cfd 0x226419e8bb9174a 0x10c5a08119018e 0x27b41f68973085a) (w 0x89c04f80ed01ca 0x8c5058bed120a 0x281c4d689ff0026 0x262c45f89e10106))) (q (q (w 0x278404289c30012 0x190a011ca070092 0x19543608c691c3e 0xd5a024c2690ae6) (w 0x20e1ee80eb0efa 0xb6a042c009084d 0x241f4409f8012 0x3de0048ba481b3)) (q (w 0x2a1a086c0090b39 0x2444a41138012 0x48e0048616822b 0x1842097c00903d9) (w 0x2456041398012 0x5160048b948287 0x21020a3c0091339 0x2474341498012)))) (q (q (q (w 0x5360048e668297 0x3a7a020c0090081 0x24212414f8012 0x596004865682b7) (w 0x31120b4c0090c15 0x240b641718012 0x5d6004819882db 0x1a8a0bdc0091bd9)) (q (w 0x243ed41998012 0x6760048df48337 0x16ca0cfc0090d95 0x2419a41a78012) (w 0x6d6004890c835b 0x17ba0dcc0090665 0x2428641c78012 0x72e004834e8393))) (q (q (w 0x18b20ecc00905dd 0x2475841df8012 0x7ae0048ace83c3 0x8da0f6c00907f9) (w 0x2414741ef8012 0x7ce0048bec83e3 0x5a100c0090565 0x2411d40178012)) (q (w 0x82600482ac840f 0x31ca105c0090619 0x24026420f8012 0x70405b80688013) (w 0x1dcc3c8875d037a 0x61c75587d50fae 0xf74075806f050e 0x98444c88e313da))))) (q (q (q (q (w 0x28402489050432 0x26b44ff801301ea 0x281c0238a0b117e 0x1264e180231316) (w 0x8c2b985c5020d 0x1a61738022809b 0x282c69781190105 0x238c02889c300d2)) (q (w 0x22fc03780490046 0x281c02689c28047 0xeb44b940238046 0x13602b8a068093) (w 0x146040807f052d 0x1b440be84ed0edd 0x15e13185290196 0x1460368051168d))) (q (q (w 0x11b436882f90109 0x98c294805708d6 0x6440c980511132 0x27fc54d81bd00fa) (w 0x1d743ea8747135a 0x8841ee88ad0fae 0x144070876680a3 0x33fc53389050016)) (q (w 0x27b43548143146e 0x4c2ab85371b12 0x281c471802302b2 0x1344e18a0b13c2) (w 0x1264c589730092 0x155c6c481b103a9 0x270c0118a0702b2 0x172024c98b0092)))) (q (q (q (w 0x8c4c5804904ce 0x1dc5034049940e 0xf5428b819480a3 0x1fcc20c81bd0c4a) (w 0xc3c388875d14b2 0x1d0411c83d116b2 0x282c3a08a0c80af 0x270c51b8077120a)) (q (w 0x27b44568a7d0fe6 0x238c1e88a070046 0x18a02ec04913c2 0x1134160893d0776) (w 0x1ec407080e701de 0x133448c80570fe6 0x24142ee80bd13da 0x4c51b857716ca))) (q (q (w 0x8e41e889ff135a 0x1744b9813f11c6 0x13450587410046 0x1364e189e10092) (w 0x270c011813f1a5e 0x27b202ec3ad12e6 0x19a4036832d1bb6 0x1745fc820b1132)) (q (w 0x8c02483d1009a 0x8a024ca0711c6 0x244091404d815e 0x116405e8133026a) (w 0x9640818537007e 0x262c02689c303e6 0x282a02ec0490046 0xcb449140638e82)))))) (q (q (q (q (q (w 0x116412b889913da 0x1bb41168973027e 0x282c482874107a6 0x9c0818537146e) (w 0x17402480231386 0x278450389f7009a 0x9c0688a06804f 0x251a013c0230092)) (q (w 0x1aa467f803f14ce 0x12401385370aee 0x8e4e18a070046 0x2c2a013c53714b9) (w 0x15d44e0403f88fa 0xc25940498046 0x1760018340809b 0x126024804d0045))) (q (q (w 0xbea026c47b12c5 0x41446d40698006 0x9341e640779c5a 0x28413080950c5e) (w 0x1f62ba853701ea 0x1fc4137804f003d 0x289c477891f110a 0xc10c8227047a)) (q (w 0x7e1b885750a6e 0x13e3e388170015 0x27944b583ed11f9 0x1c0c40e407f93e2) (w 0x1d3429b83630c2a 0x23b2040c0030aea 0x1fc37689690526 0x22da034c00300d2)))) (q (q (q (w 0x20407080691492 0x1d3402e8543009e 0x8c02480030aea 0x1cdc404835880bb) (w 0x1f1c3808041029a 0x1a602a89628083 0x1fe4dc829311e9 0x89c44580c71681)) (q (w 0x26e447a804302da 0x3b46d580e5131e 0x1a44b1839700fe 0x43c4e286ed013a) (w 0x17445780410aae 0x10601180490026 0x15d42a1807d0311 0x116c5c340438006))) (q (q (w 0x15e42f981fb02e6 0x10c4db405d8006 0x124011804100ba 0x3141be881c8083) (w 0x7c76a404398ae 0xbac30a897f01c2 0x315c3a68cfd0086 0x26044bd85370aea)) (q (w 0x8c00180411152 0x103446d401f8092 0x1852020c9e501be 0x3b544f7405d99b2) (w 0x275a01bc0370e82 0xcc07080371daa 0x4c417586150bba 0x33f402780550086))))) (q (q (q (q (w 0x14dc2ba8c570e9a 0x18201bc4450006 0x1d6c0af88310236 0x8fc3a0809707a6) (w 0xd4c160830880d3 0x48441c87530ff6 0x3b40728b4100c2 0x23d43a08069012e)) (q (w 0x1bc11f898f138a 0x7c01b812c80d3 0x1f601180130092 0x154100839d00fd) (w 0x12400f803700fa 0x1a203ec0130046 0x19bc5358055137a 0xdc001807d1376))) (q (q (w 0x4c0118049003e 0x1724277830a80d3 0x1b0c00280111c0a 0x28a457086bb0d5e) (w 0xdf46058bf70db2 0x1bec0e18cfd0392 0x3e42f98d0d02e6 0x1a44db8579153a)) (q (w 0x11140018013006e 0x460118049003e 0x15c44e85cf01c5 0x177445980e1099a) (w 0x4c417586150016 0x15402188c1113e 0x315c3a68cfd009e 0x111400185370aea)))) (q (q (q (w 0x4445788b902ee 0x1240118013003e 0x5bc0bc805c8023 0x15f454e80a1171a) (w 0xc2a5401f8a6e 0xde540815712ba 0x105c3a0822d1065 0x25ac4fc88fd13ca)) (q (w 0x40c02b88ca8087 0x18542ee84cd01c2 0x103c06281730016 0x8b448c87f3089a) (w 0x23b44b483d30e82 0x10c376809d12ea 0x28dc540804f006e 0x5640bb85570a6e))) (q (q (w 0xde001857d0e9a 0xdc02686ed021e 0xc00f8188806f 0xc4dd801f9502) (w 0x10c376804c8087 0x1240088037003e 0x2a12008c0130046 0x1bc78581630f6a)) (q (w 0x12e428f8ec28027 0x8e0088cb4803f 0xde00886eb13a5 0xe940da404393ee) (w 0x281c4b9853911c6 0x274c0d28a0b117e 0x38421440498022 0x1cd44f686d90c2a))))))) (q (q (q (q (q (q (w 0x10ac64c86a90ed6 0x281c306858d0092 0x10c45f80111316 0x6c0da88e28093) (w 0x22fc503806f074a 0x444e981a51416 0x282c02c88be8037 0x29f400889d3034a)) (q (w 0x8d4058404f8f16 0xcf409c81b9003e 0x7e00880930b8a 0x238c075804f02c1) (w 0x290400d806f003e 0x281c021804913c2 0x270c45f81e91316 0x12673b8e7a8037))) (q (q (w 0x282c07583dd0466 0x1bc00889d3034a 0x1b7c707404f917e 0x1ab4152843b0642) (w 0x91c215846901ee 0x68410680b080af 0x91c215833d0272 0x10c02788e300ae)) (q (w 0x4ac4b98119140e 0x444e988bf0036 0x2d3422e404f9316 0x22640c785a7045e) (w 0x17e4129820d0c7e 0x22fc0758a070a3e 0x2264117804880af 0x1261ee88bf01d6)))) (q (q (q (w 0x1ebc257848d0a39 0x2a14150848101a6 0x3aac3ea8747101e 0x13344f682870cea) (w 0x12405a88c51c46 0x238c1ee805718d2 0x1bc0218651003e 0x278452080471416)) (q (w 0x7a450389ad009e 0x10ac08f81290232 0x22fc00d812b12e6 0x270c4c5801113a6) (w 0x22fc38f89f68037 0x444e9801b120a 0x2fbc16a89ec803f 0x1bbc4b986a9085a))) (q (q (w 0x7c0378a190916 0x89c092898b140e 0x274c00d8905117e 0x4465c401f8022) (w 0xf7473b828a8093 0x6c482812501d6 0x11c505801113a6 0x1bc4c5801f13c2)) (q (w 0x24c42a3401b917e 0x15645a3816b0926 0x29f441087470656 0x1bc3c587890f1e) (w 0x29340a24047850e 0x1c241fa82a516ae 0x11a410486d70db6 0x1aa4216873509fe))))) (q (q (q (q (w 0x9840248043140e 0x27844c5801b11c6 0x281c0218143003e 0x38940f0401b9316) (w 0x52c51e401f902e 0x694021404f8ba2 0x10e00889d31416 0x27fc11f81db13d9)) (q (w 0x10c4e983d30e82 0x22fc00d801113c2 0x1dec01a4057935a 0x15c50389c30b8a) (w 0x10fc2dc8336806b 0x6c07488e280b3 0xd402ec8bf00de 0x3c445f40698bba))) (q (q (w 0x75c4f6407d8036 0x171464f8899065a 0x1d1c03e88e31386 0x1a44828e650f1e) (w 0x281c4e985dd00de 0x6c02b88bf0022 0x15c2fd803480d3 0x11c4f6403580ba)) (q (w 0x399437787630922 0xd4482804b024a 0x4400d89d313fe 0x1bc0348043117e) (w 0x2abc06e401b917e 0x274c7388a0a806b 0x3c7a021c98b0022 0x444e9801b072a)))) (q (q (q (w 0x293c1c08166808f 0x71c0b481dd1386 0x5c40118973085a 0xdc4fb86a90286) (w 0x11c306870b0036 0x8e4c58043140e 0xde32d8a5b16d1 0xf2021c0731d5d)) (q (w 0x356c03a4047875e 0x40c56b8a250676 0x111430680470036 0x138c41c40478046) (w 0x169c2108153198e 0x7d4031404b8332 0x960128cbe80af 0x108456f840f198d))) (q (q (w 0x205c71281990b4e 0x29c19d802480bb 0x108412581eb0a46 0x205c02581991132) (w 0xb9450540259386 0x6ca025ca0700ba 0x1c0ce82cd083e 0x10fc09b824b0422)) (q (w 0x1a7470282fc800f 0x27c0d68947011e 0x1c06e81a90356 0x85410880a50146) (w 0x20d444c824b0bb6 0x9450584070b62 0x8e40db8445140e 0xf440248137087e)))))) (q (q (q (q (q (w 0x274c01180570036 0x177402540078022 0x274c02b89c3000e 0x8c1e882390022) (w 0x962f282e4800f 0x26543228ad3013d 0x2cd421084f10d62 0x205c3808d251caa)) (q (w 0x77c2d38ade8097 0x94505804b081e 0x1bbc4b98a071386 0xf4400389050bca) (w 0x274c01180570472 0x174400f40078022 0x1cc0438046803f 0x90444c82190036))) (q (q (w 0x8c1168905003e 0x7e00388e3140e 0x8543b9809b0175 0xdc5b485dd0fee) (w 0x96036851b065a 0xd0c021808d008d 0x4dc55780251132 0x15c00d8243087e)) (q (w 0x282c1e9801113a6 0x238c5038049009e 0x60a012c023000e 0x22b44988715064a) (w 0x1d7c51082c108a2 0xf4c41c88310ff6 0x22b44988694806f 0x1f0453e8a21109a)))) (q (q (q (w 0xdc0dd87250fe6 0x17943b28ae90b5a 0x282c012890507a6 0x15c4ff89ad009e) (w 0x238c00889d30046 0x270c0248a07000e 0x1d2c00f8034804b 0x10fc1a18529011a)) (q (w 0x238c024822d120a 0x90444c8a07000e 0x270c00d8023004a 0x7e79f804a800f) (w 0x99c71d8e2f0171 0x8c405940238b02 0x1014176808b1696 0x270a012c1e7144a))) (q (q (w 0x2784503801b0046 0x49c0eb4023800e 0x238c1e889ed006b 0x8c4c5832d00da) (w 0x7e00f89c28047 0x160471d8e2f124d 0x8c44c89c304ca 0x281c00389e10036)) (q (w 0xde2fd80588047 0x103c2568d530891 0x27dc39b84910cde 0x14544a387cf0e0e) (w 0x10e285863f1aea 0x38bc2928be70c85 0x1b419682290086 0x2a8c50583d313a6))))) (q (q (q (q (w 0x24140ad898b0022 0x96c5038049006e 0x6c00389e10046 0x6b45bc820e8087) (w 0x5fc11880c30676 0x2340128d8f0302 0x14ac27d8b7f128e 0x56c28580431132)) (q (w 0xdc00d825b1546 0x27840248a070046 0x17144e1401b800e 0x1c4f080230036) (w 0x6e0018e3e800f 0x11ea011c0030871 0x444e840258c92 0x1bc1878afc8087))) (q (q (w 0x1a023c23301d6 0x192021c0430046 0xe644584049850a 0x16633e89b08097) (w 0x16202ec06713a9 0x38f44b540598006 0x22ba031c0031306 0x44035404d809a)) (q (w 0x273414d89c880cb 0x44003806500ba 0x1bc11f80da80d3 0x319c093829e80e7) (w 0x272414384d11682 0x1242d685a90192 0x394034823f07a6 0x3544c989cd00e6)))) (q (q (q (w 0xc4e5866f00de 0x44003805d00ca 0x22434e8a2480eb 0xe4294808d105e) (w 0x914633800b007a 0x107c21f8aaf198e 0x10c033899303d2 0xe60088965000e)) (q (w 0x23dc03084d90131 0x20d45a0888d0072 0x39406a8075012e 0x2354034807301c2) (w 0x19bc0378049008e 0x27344c9823f0e82 0x11144da80031396 0x1c02e806507a6))) (q (q (w 0x14ac12740398022 0xf4c01a832d111a 0x1c2bf804300ba 0x373446a40358022) (w 0x2724143806f006a 0x26d401c89c700ca 0xc71f80358022 0x6d403b4039800e)) (q (w 0xd40ac812511fa 0x10c01c89e5072e 0x48a01ec0070006 0x4c46d85dd07ea) (w 0x86407680eb01ca 0x5d4143846b0516 0x1be44f283c30cd2 0x10b41cb803d03e2))))))))) (q (q (q (q (q (q (q (w 0xd402180031306 0x1bc003803906e2 0x266a009c0350dd6 0xe5c40581f11cfa) (w 0x11c44cf8977161a 0xe401a80430006 0x18c4ec403d800e 0x4c023c6eb0006)) (q (w 0xd4008831d007a 0x4e003803906e2 0xf6003800313c9 0x1ec41848a7d0655) (w 0x17c54284510ea6 0x1d0426880490a0e 0x236c02789f907a6 0xa1c33a840d1baa))) (q (q (w 0x267c4f889bb007a 0xd402180070006 0x8fc037803906e2 0xf601a86eb0026) (w 0x23f448c878b1cc9 0x10341e988db006e 0x276402089e511d6 0xe401a80430006)) (q (w 0xf40378013000e 0x372009c0350dd6 0x9471f403588ce 0x4c0258003116e) (w 0x12a003c0070022 0x1c00880130dd6 0x46377804a800f 0x1c01d80eb01f5)))) (q (q (q (w 0x9637380068027 0xde003800113a2 0x1a01cc00113a1 0xa744ea403d8002) (w 0x10e02280068083 0x272a024c00112c9 0x44ea405d8002 0x4740a7896480c3)) (q (w 0x2734009806b11aa 0x1e9c021803d1102 0x1c030805d0076 0x10400489648027) (w 0x1740308013007a 0x260128037000e 0x1aa009c00111ed 0x271a012c0070002))) (q (q (w 0x24644e440378002 0x216c1e9803d0083 0x24012803b18fe 0x3b3c0b14009800e) (w 0x49450d85e5044e 0x1c3738008804b 0x5629280148013 0x2600386e50011)) (q (w 0x22c2021c5cd022d 0x1c004805d8002 0x2752004c0070dce 0x3d82031c0ab01ae) (w 0x13c44ca84030c8a 0x1f6472a83470e4e 0x23541e88c97081e 0x25f401d8817009e))))) (q (q (q (q (w 0x318a032c701000e 0x2742033c007007a 0x18e01e800900c6 0x103c3fd8d2500c9) (w 0xf4454c89ab10ca 0x2a7c02788d50472 0x1c01d89d100d6 0x2ac4da89d500ce)) (q (w 0x18a004c009007a 0x216a004c0090c1a 0xf40038a990082 0xf4035800907a6) (w 0xf603880dc8013 0xcfc71d82cb0015 0x1c37380088083 0x81a003c0070cee))) (q (q (w 0x1c3384009801a 0x18e11680fe801b 0x19600381f712fd 0x19e00385c51485) (w 0xd1437985750011 0xfea004c0070726 0x1c1b54069800e 0x1ce00387d080e3)) (q (w 0xe3a03ac00706d1 0x1c1b64077800e 0x1fe003869680fb 0x442041c00701f9) (w 0x1c1a24085800e 0x2260038802810f 0x1bf2045c00701b1 0x1c430408d800e)))) (q (q (q (w 0x246003886a811f 0x432049c00710dd 0x1c4394095800e 0x266003887c812f) (w 0x166204ec0070229 0x1c1b9409f800e 0x29600382048147 0x73a053c0070ca5)) (q (w 0x1c09740ab800e 0x2c60038270815f 0x252a059c0070a89 0x1c4a940b5800e) (w 0x2e60038984816f 0x52205dc007028d 0x1c4df40bd800e 0x31600381648187))) (q (q (w 0x2842063c0070cf1 0x1c76840c9800e 0x34600385608197 0x28ba069c0071455) (w 0x1c51c40d5800e 0x36600381cc81af 0x50206dc0070ea1 0x1c15440df800e)) (q (w 0x396003845281c7 0xe4a073c0070721 0x1c1cf40e9800e 0x3b600381ca81d7) (w 0x422077c00714e9 0x1c3f440f1800e 0x3de00381d881eb 0xaa07cc007147d)))))) (q (q (q (q (q (w 0x1c054402b800e 0x8600380208153 0x7b207dc0070531 0x1c0f740fd800e) (w 0x40e00381f681ff 0xc2082c00703c5 0x1ec01e4007800e 0x6fa018c0ef030a)) (q (w 0xcc162403d8452 0x282a03dc15911f2 0x3444e140ef91d6 0x1144e140d192f6) (w 0x9cc01b89e08213 0x300c155410d9166 0x34c05980dc821f 0x20c04280dc8167))) (q (q (w 0x67c76581308107 0x34e04b8290810b 0x57206ec6e106c5 0x28c26a411181c2) (w 0x1dc07b41158a6e 0x1c6069807081ef 0xae4c5802b117d 0x2c41c2810f0165)) (q (w 0x2c607480870006 0x2ea028c0510095 0x7ac021800b0c02 0x2afa021c817013e) (w 0x1b9c055409f8ca2 0xb40d18b908167 0x1c406b843d1926 0x21c05a807f015e)))) (q (q (q (w 0x463140b581d2 0x24c065803e8177 0x1b40258d890a6e 0x160c07c403f8a36) (w 0x27dc04f803e80db 0x4343a088990052 0x27b433a80b701b6 0x3624013402980da)) (q (w 0x25cc01486ef0096 0x3ae2013c07f00da 0x1d0420b803d0006 0x227c45f88770cea) (w 0x9c45a88b3114e 0x14a013c0b701b6 0xbc09e8a1d19fe 0xc41b182f71856))) (q (q (w 0x362429b80930146 0x95c4b986ef0096 0x9e013807f00da 0x229c45f808101e5) (w 0x36a013c07f004e 0x105c37780510e22 0x4344b9890511c6 0x22da013c02700da)) (q (w 0x229c45f80030dda 0x25ca013c0270053 0x460368a370022 0xa2017c6070109) (w 0x4605d80270022 0xc5c43d8dfb0181 0x18741c280630646 0x44c06f802d195a))))) (q (q (q (q (w 0x1c4057818b082a 0x41413f82f101ae 0x21c06c80e70122 0x21943dc86770042) (w 0xec63f885b1442 0x172013c07f036e 0x36c01380298dce 0x1bcc0868177009e)) (q (w 0x2bb41da88c2804f 0x27406d8cad019a 0x18744d58329064a 0x39c04881050786) (w 0x288433b802102ee 0x31fc4318a5910b6 0x43401380290076 0x22c47140278de6))) (q (q (w 0x2ba44fb85b10a66 0x1d0402585e50dd6 0x27408680ff01b6 0x1b417889050786) (w 0x3640738091020a 0x362a016c021010e 0xf606480318dd6 0xb445f8003116e)) (q (w 0x2d02008c011004e 0x1e4c0ac84db0066 0x9e01d8c7f10ca 0x85a016c0dd00e1) (w 0x2f403a80ad03a2 0x554304817b0172 0x1407a813b00e6 0x28c03f8659005a)))) (q (q (q (w 0x329402f8db0800b 0x288405584d71af2 0x218c52c881110b6 0x58c33b8197019e) (w 0xec63f88650f26 0x4ac01b403380de 0x3d42d3803312ce 0x58c070802d0032)) (q (w 0x1402180bf032e 0xe9c4328793004e 0x433b8c7f0b1a 0x56422286f30076) (w 0x2aa00cc95f00de 0x1bbc05540279e3e 0xb4375896a805b 0x9e05580270006))) (q (q (w 0x278403d80031ead 0xb6037802712ce 0x6c2c683a70009 0x56422280ab0aae) (w 0x271c2ba810a800b 0x144b389e10dde 0x4400c8159005a 0x4400c802c800b)) (q (w 0x6c78e80aa805b 0xbc3ce40338156 0x10c019896713c2 0x4400c8005005a) (w 0x23ec14480a6800b 0x1e9c055802500be 0x2164410885b107a 0x58c067886314b2))))))) (q (q (q (q (q (q (w 0x1bc63f88650f26 0x66010803b152e 0x1e4c01b8e6511f1 0xb601d8c7f10ca) (w 0x9405481e50031 0x1e9c002802d0156 0x216441088650f26 0xec63f886314b2)) (q (w 0xd2c25b40198022 0x135c02f8683001a 0x20443d380ab031a 0x58c067886314b2) (w 0x1ee400e806f0f26 0xec54b8c7f10ca 0x1b9c01b400d8cee 0x1f41e18cad001a))) (q (q (w 0x1ca414a82b704fe 0x58c08c80190086 0x3843c987b91442 0x31fc54b886510b6) (w 0x44037803b0cee 0x360028021010e 0x7141c18325085d 0x1fe441c82830582)) (q (w 0x1e443c985190e8e 0x36140e9818d0f1e 0x26b44828a0b0cea 0x1bc4ff89ed00ae) (w 0x1bac61940198156 0x1bc0558021055e 0x2a438f89f8803b 0x264070801d0e82)))) (q (q (q (w 0x3a405a80b1081e 0x56422280190006 0x2ac2ab8021010e 0x76062801e8033) (w 0x276462b86eb138d 0x644f0800301d2 0x331c09d4019803a 0x3cf403f877b006a)) (q (w 0xb9200fc43f010e 0x1d9c36c87370bba 0x7c596808311c6 0x282c55f86a91e7a) (w 0x7404381590b1a 0x2ac2ab8019087e 0x9605a80b0803f 0x11140558557003e))) (q (q (w 0x6421f801d02b2 0x278402a8024803f 0x7400c843f003e 0x440ac8005001a) (w 0xc40814005888a 0xac03682031152 0x6ba006c0050176 0x6c78f40118002)) (q (w 0x6e00880268033 0x278403285750add 0x34008801b12ce 0x14008400d800a) (w 0xac01e82028037 0x6e00680050036 0x35405280830579 0x7e29b80e3011e))))) (q (q (q (q (w 0x7c4c580070011 0x28c0a84007803a 0x23c06a80a5012a 0x26003898b0b1a) (w 0x124404c81111435 0x23bc4c180b1001e 0x3a4001806f010e 0x2e440418070801f)) (q (w 0x564007808f01aa 0x3e04380e914be 0x2c405281ff01d9 0x3a4043843f14ae) (w 0x7c0078046803f 0x1c0358009016a 0x6c0ac8011003a 0x16002800d06e2))) (q (q (w 0x2aa003c0450a01 0x258c026831d0aae 0x1408489b7000e 0x234001867c800b) (w 0x22f401c8d89140e 0x27d40018f1a800f 0x2cc003c0070dd6 0x2600289df1382)) (q (w 0x2ac0048023140d 0x144ef89c1000e 0x1e3748048800b 0xa3438180f90cfd) (w 0xc6400581fd063e 0x17042da8083006a 0x5c08380a11c9e 0x12c6c485371a5e)))) (q (q (q (w 0x3ac4574007800e 0x155c63140098212 0x3ac66d400d800e 0x1bac45b400f8aae) (w 0x3400788bf0006 0xe0028009000e 0x3f40ce862f0081 0x16040738097002a)) (q (w 0x1e04380f101ca 0x3ec0038029117d 0xe00280030012 0x4542e081fd0631) (w 0x15cc2f981070142 0x640ac876d1a5e 0x11409640078176 0x1e0028003000e))) (q (q (w 0x103c03384dd11a9 0x2600087391452 0x13a45278e0d0da1 0x18bc0808a310aaa) (w 0x1aa401d80410012 0x327a004c7cf002a 0x308c46a888d0b8a 0xec39c840f09ba)) (q (w 0x396c15c400d8002 0xe346bb829509d2 0x3e3548087149e 0x113c00bc3230601) (w 0x18ac007840f05a2 0x54004800d0202 0x42c486a90f9e 0x1fec33b819701c2)))))) (q (q (q (q (w 0x1e4c0b181190f72 0x8401d8c7f10ca 0x30c030800300de 0x1622004c005000e) (w 0x400480131202 0x63738005000e 0x31a419d831f0629 0x323408380a104d6)) (q (w 0x3ec06381c90ae6 0x3607d8a508013 0xa943e48017034d 0x1b5c36c8b2b052a) (w 0x1ce4527800b0bba 0x1f3c35480871962 0x1f46ce8898801f 0x1fc2e28069193e))) (q (q (w 0x1f2009c9ed0cea 0xbd417c849d0106 0xc8c18086d10016 0x4c47183d90892) (w 0x840438ca70dae 0x183406180ef01f6 0x2e3e780150d52 0xa541be805b0105)) (q (w 0x1f2403c808900fa 0xc8c0d68a7b0336 0x7e4180848b0136 0x2c2ee8e2f043e) (w 0x3c20784370226 0x1e7c41087470ff2 0x36143c4878f0f22 0x1aa44808905024a)))) (q (q (w 0x19d400489d3001a 0x56407d800113da 0x14222800300de 0x60038021010e) (w 0x42418e80e9170d 0x600280070002 0x20c2f98b9100e1 0x23c06a80a501ee)) (q (w 0x3ec008898b00ee 0xc72004c08702b2 0x24084804501a2 0x140018001000e) (w 0x281c78d80388003 0x1400089c100b2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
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
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,Z4157,Z761,Z761⟩,Z1546,(R u127 Z2424 127)⟩,⟨⟨Z261,Z3901,Z261,Z261⟩,(R u20 Z894 20),(R u36 Z1728 36),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨⟨Z497,Z3976,Z497,Z497⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z607,(R Z4071 u114 114),Z607,Z607⟩,Z1378,Z2262,Z3418⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,Z781,(R Z1579 u63 63),(R Z2457 u44 44)⟩,⟨⟨(R Z323 u5 5),Z3920,(R Z323 u5 5),(R Z323 u5 5)⟩,Z962,(R Z1813 u100 100),(R Z2800 u114 114)⟩,⟨⟨Z517,Z3998,Z517,Z517⟩,Z1180,Z2046,Z3194⟩,⟨⟨Z647,Z4090,Z647,Z647⟩,Z1439,(R u101 Z2317 101),Z3467⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3782,(R u1 Z103 1),(R u1 Z103 1)⟩,Z797,(R u127 Z1599 127),(R Z2486 u128 128)⟩,⟨⟨Z400,Z3938,Z400,Z400⟩,(R u21 Z1048 21),(R u101 Z1894 101),Z2891⟩,⟨⟨Z550,Z4034,Z550,Z550⟩,(R Z1230 u84 84),(R u121 Z2109 121),Z3280⟩,⟨⟨Z697,(R (R Z4120 u42 42) u56 56),Z697,Z697⟩,Z1496,Z2366,Z3522⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3862,(R u36 Z150 36),(R u36 Z150 36)⟩,Z819,Z1646,(R Z2642 u123 123)⟩,⟨⟨Z459,(R Z3957 u56 56),Z459,Z459⟩,(R u21 Z1078 21),(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4052,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1319,Z2205,Z3340⟩,⟨⟨Z720,Z4138,Z720,Z720⟩,Z1525,Z2386,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z768,(R Z4163 u56 56),Z768,Z768⟩,Z1550,(R u127 Z2428 127)⟩,⟨⟨Z286,Z3905,Z286,Z286⟩,(R u20 Z899 20),(R (R Z1762 u100 100) u114 114),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z501,Z3983,Z501,Z501⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z615,(R Z4075 u56 56),Z615,Z615⟩,(R Z1391 u123 123),(R Z2271 u100 100),Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,Z785,Z1584,(R Z2461 u44 44)⟩,⟨⟨Z336,Z3925,Z336,Z336⟩,(R Z983 u84 84),(R (R u36 Z1839 36) u44 44),(R u127 Z2837 127)⟩,⟨⟨Z521,(R Z4002 u114 114),Z521,Z521⟩,(R u20 Z1193 20),Z2053,(R Z3209 u122 122)⟩,⟨⟨Z656,(R Z4095 u56 56),Z656,Z656⟩,(R Z1446 u84 84),Z2332,Z3500⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,Z807,(R Z1627 u28 28),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z404,Z3944,Z404,Z404⟩,(R u85 Z1060 85),(R u101 Z1901 101),Z2901⟩,⟨⟨Z556,(R Z4039 u42 42),Z556,Z556⟩,(R u121 Z1271 121),Z2156,Z3319⟩,⟨⟨Z703,(R Z4125 u114 114),Z703,Z703⟩,Z1504,Z2370,Z3546⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3868,(R u20 Z158 20),(R u20 Z158 20)⟩,Z823,(R Z1656 u128 128),Z2647⟩,⟨⟨Z470,Z3962,Z470,Z470⟩,(R u21 Z1086 21),(R u101 Z1937 101),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z594,(R Z4057 u114 114),Z594,Z594⟩,(R Z1337 u122 122),(R Z2217 u123 123),Z3376⟩,⟨⟨Z724,(R Z4143 u114 114),Z724,Z724⟩,Z1532,(R Z2408 u63 63),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3658,(R u65 Z27 65),(R u65 Z27 65)⟩,Z773,Z1554,Z2438⟩,⟨⟨Z290,(R Z3910 u114 114),Z290,Z290⟩,(R (R Z932 u84 84) u114 114),(R u36 Z1773 36),Z2770⟩,⟨⟨Z505,Z3987,Z505,Z505⟩,(R u85 Z1158 85),(R u101 Z2000 101),Z3178⟩,⟨⟨Z619,(R Z4082 u42 42),Z619,Z619⟩,Z1423,Z2276,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,Z789,(R u127 Z1588 127),Z2466⟩,⟨⟨(R Z349 u69 69),Z3930,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u20 Z1001 20),(R u37 Z1873 37),(R u127 Z2841 127)⟩,⟨⟨Z541,Z4007,Z541,Z541⟩,Z1216,(R Z2060 u100 100),(R u127 Z3257 127)⟩,⟨⟨(R Z668 u69 69),Z4099,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1470 u25 25) u61 61),Z2345,Z3509⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,Z811,(R Z1632 u28 28),Z2594⟩,⟨⟨(R u1 Z411 1),Z3948,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1065 85),(R u37 Z1907 37),(R Z2909 u128 128)⟩,⟨⟨Z560,Z4043,Z560,Z560⟩,Z1288,(R Z2167 u122 122),Z3324⟩,⟨⟨Z707,(R Z4129 u56 56),Z707,Z707⟩,Z1512,Z2374,Z3564⟩⟩,⟨⟨⟨Z172,Z3877,Z172,Z172⟩,Z830,(R u37 (R u1 Z1666 1) 37),(R u36 Z2661 36)⟩,⟨⟨(R Z484 u42 42),Z3967,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R (R u59 Z3024 59) u63 63)⟩,⟨⟨Z598,(R Z4061 u56 56),Z598,Z598⟩,Z1341,(R Z2222 u123 123),Z3386⟩,⟨⟨Z743,Z4148,Z743,Z743⟩,Z1538,Z2413,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,Z777,Z1561,Z2449⟩,⟨⟨(R Z298 u69 69),Z3915,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u20 Z943 20),Z1808,Z2793⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,(R u85 Z1168 85),(R u36 Z2022 36),(R Z3182 u61 61)⟩,⟨⟨Z634,Z4086,Z634,Z634⟩,Z1430,(R (R Z2299 u41 41) u61 61),Z3452⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,Z793,(R u127 Z1595 127),(R Z2482 u128 128)⟩,⟨⟨Z375,Z3934,Z375,Z375⟩,(R (R u20 Z1014 20) u28 28),(R u101 Z1889 101),Z2855⟩,⟨⟨Z545,Z4011,Z545,Z545⟩,Z1223,(R u121 Z2096 121),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z681,(R (R Z4116 u42 42) u114 114),Z681,Z681⟩,(R u85 Z1482 85),Z2359,Z3515⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,Z815,Z1637,Z2627⟩,⟨⟨(R u65 Z440 65),(R Z3953 u114 114),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1073 85),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨Z565,Z4047,Z565,Z565⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2192 u41 41) u44 44),Z3328⟩,⟨⟨Z713,Z4134,Z713,Z713⟩,Z1516,Z2379,Z3570⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3896,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1703 65) 101),Z2678⟩,⟨⟨Z491,Z3972,Z491,Z491⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z603,Z4066,Z603,Z603⟩,Z1370,Z2255,Z3403⟩,⟨⟨Z749,Z4152,Z749,Z749⟩,Z1542,Z2417,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3641,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z762,Z4158,Z762,Z762⟩,Z1547,(R u127 Z2425 127)⟩,⟨⟨(R Z270 u5 5),Z3902,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u20 Z896 20),(R Z1737 u42 42),Z2700⟩,⟨⟨Z498,(R Z3977 u56 56),Z498,Z498⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u121 Z3137 121)⟩,⟨⟨Z612,Z4072,Z612,Z612⟩,Z1384,Z2265,Z3422⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,Z782,Z1580,(R Z2458 u44 44)⟩,⟨⟨Z331,Z3921,Z331,Z331⟩,Z979,(R Z1814 u100 100),(R Z2801 u114 114)⟩,⟨⟨Z518,Z3999,Z518,Z518⟩,Z1182,Z2047,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z648,Z4092,Z648,Z648⟩,(R Z1441 u84 84),(R u101 Z2322 101),Z3488⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3783,(R u1 Z104 1),(R u1 Z104 1)⟩,Z804,Z1600,(R Z2487 u128 128)⟩,⟨⟨Z401,Z3940,Z401,Z401⟩,(R u21 Z1050 21),(R u101 Z1895 101),Z2892⟩,⟨⟨Z551,Z4035,Z551,Z551⟩,(R Z1231 u84 84),Z2144,Z3283⟩,⟨⟨Z698,(R Z4121 u42 42),Z698,Z698⟩,Z1500,Z2367,Z3524⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z3863,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,Z820,Z1653,(R Z2644 u123 123)⟩,⟨⟨Z460,Z3958,Z460,Z460⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4054 u42 42),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1325,Z2209,Z3341⟩,⟨⟨Z721,Z4139,Z721,Z721⟩,Z1527,Z2387,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z769,Z4165,Z769,Z769⟩,Z1551,Z2430⟩,⟨⟨Z287,(R Z3907 u42 42),Z287,Z287⟩,Z903,Z1765,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z502,Z3984,Z502,Z502⟩,(R u21 Z1141 21),(R u101 Z1997 101),Z3158⟩,⟨⟨Z616,Z4076,Z616,Z616⟩,(R Z1392 u123 123),(R Z2273 u100 100),Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,Z786,Z1585,Z2462⟩,⟨⟨Z343,Z3926,Z343,Z343⟩,(R Z985 u84 84),(R (R u36 Z1842 36) u44 44),Z2838⟩,⟨⟨Z522,Z4003,Z522,Z522⟩,(R u20 Z1194 20),Z2057,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z657,(R Z4096 u56 56),Z657,Z657⟩,(R u21 Z1449 21),Z2333,Z3501⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,Z808,(R Z1628 u28 28),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z405,Z3945,Z405,Z405⟩,(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),(R Z2906 u128 128)⟩,⟨⟨Z557,Z4040,Z557,Z557⟩,(R u121 Z1274 121),Z2161,Z3321⟩,⟨⟨Z704,Z4126,Z704,Z704⟩,Z1507,Z2371,Z3547⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3874,(R u36 Z159 36),(R u36 Z159 36)⟩,Z824,(R Z1657 u128 128),(R u20 Z2651 20)⟩,⟨⟨Z471,Z3964,Z471,Z471⟩,(R u85 Z1103 85),(R u101 Z1938 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z595,Z4058,Z595,Z595⟩,(R Z1338 u122 122),(R Z2219 u123 123),Z3382⟩,⟨⟨Z735,(R (R Z4144 u56 56) u114 114),Z735,Z735⟩,Z1533,Z2409,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3660,(R u65 Z31 65),(R u65 Z31 65)⟩,Z774,Z1556,Z2439⟩,⟨⟨Z291,Z3911,Z291,Z291⟩,(R (R Z933 u84 84) u114 114),(R u36 Z1774 36),Z2771⟩,⟨⟨Z506,Z3988,Z506,Z506⟩,(R u85 Z1159 85),Z2009,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z621,Z4083,Z621,Z621⟩,Z1424,(R u37 Z2278 37),Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,Z790,(R u127 Z1589 127),Z2468⟩,⟨⟨(R Z352 u69 69),Z3931,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u20 Z1008 20),(R u37 Z1875 37),(R u127 Z2849 127)⟩,⟨⟨Z542,Z4008,Z542,Z542⟩,Z1217,(R Z2062 u100 100),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4100,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1475 85),(R Z2354 u42 42),Z3510⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,Z812,Z1633,(R Z2617 u49 49)⟩,⟨⟨(R (R Z429 u25 25) u41 41),(R Z3950 u42 42),(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1066 85),(R u37 Z1908 37),(R Z2910 u128 128)⟩,⟨⟨Z561,Z4044,Z561,Z561⟩,Z1305,(R Z2168 u122 122),Z3325⟩,⟨⟨Z708,Z4130,Z708,Z708⟩,Z1513,Z2375,Z3566⟩⟩,⟨⟨⟨Z178,Z3879,Z178,Z178⟩,(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),(R u20 Z2662 20)⟩,⟨⟨Z486,Z3968,Z486,Z486⟩,(R u85 Z1108 85),Z1957,Z3052⟩,⟨⟨Z599,Z4062,Z599,Z599⟩,Z1358,Z2250,Z3395⟩,⟨⟨Z746,Z4149,Z746,Z746⟩,Z1539,(R u127 Z2414 127),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,Z778,Z1565,Z2450⟩,⟨⟨Z300,Z3916,Z300,Z300⟩,(R u20 Z944 20),Z1809,Z2794⟩,⟨⟨Z513,(R Z3995 u42 42),Z513,Z513⟩,(R u85 Z1169 85),(R u36 Z2029 36),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z639 u5 5),(R Z4087 u114 114),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1432,(R u101 Z2304 101),Z3456⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3775,(R u1 Z99 1),(R u1 Z99 1)⟩,Z794,Z1596,Z2483⟩,⟨⟨Z378,Z3935,Z378,Z378⟩,(R (R u20 Z1015 20) u28 28),(R u101 Z1890 101),Z2886⟩,⟨⟨Z546,Z4012,Z546,Z546⟩,Z1224,(R u121 Z2100 121),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z690,(R Z4117 u42 42),Z690,Z690⟩,(R u85 Z1484 85),Z2361,Z3517⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,Z816,Z1638,Z2630⟩,⟨⟨(R u65 Z443 65),Z3954,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨⟨(R Z586 u28 28),Z4048,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1313 u25 25) u58 58),Z2197,Z3331⟩,⟨⟨Z714,Z4135,Z714,Z714⟩,Z1518,Z2380,Z3572⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3897,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1704 65) 101),(R (R Z2695 u84 84) u114 114)⟩,⟨⟨Z492,(R Z3973 u114 114),Z492,Z492⟩,(R u85 Z1112 85),(R u37 Z1962 37),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z604,(R Z4068 u42 42),Z604,Z604⟩,Z1372,Z2256,Z3412⟩,⟨⟨Z751,(R Z4154 u56 56),Z751,Z751⟩,Z1543,(R u127 Z2418 127),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z763,Z4159,Z763,Z763⟩,Z1548,Z2426⟩,⟨⟨(R Z272 u5 5),Z3903,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u20 Z897 20),Z1756,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z499,Z3978,Z499,Z499⟩,(R u21 Z1132 21),(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨Z613,Z4073,Z613,Z613⟩,(R Z1389 u123 123),Z2268,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,Z783,Z1582,Z2459⟩,⟨⟨Z334,Z3923,Z334,Z334⟩,Z980,(R Z1815 u100 100),(R Z2802 u114 114)⟩,⟨⟨Z519,Z4000,Z519,Z519⟩,(R u20 Z1187 20),Z2051,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z651,Z4093,Z651,Z651⟩,(R Z1444 u84 84),Z2325,Z3496⟩⟩,⟨⟨⟨Z113,Z3784,Z113,Z113⟩,Z805,Z1606,(R Z2537 u114 114)⟩,⟨⟨Z402,Z3941,Z402,Z402⟩,(R u21 Z1052 21),(R u101 Z1896 101),Z2897⟩,⟨⟨Z554,Z4036,Z554,Z554⟩,(R u121 Z1265 121),Z2147,Z3317⟩,⟨⟨Z700,(R Z4122 u42 42),Z700,Z700⟩,Z1501,Z2368,Z3525⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3864,(R u20 Z155 20),(R u20 Z155 20)⟩,Z821,(R Z1654 u128 128),(R Z2645 u123 123)⟩,⟨⟨Z462,Z3959,Z462,Z462⟩,(R u21 Z1083 21),(R u101 Z1935 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4055,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1326,Z2211,Z3372⟩,⟨⟨Z722,(R Z4141 u114 114),Z722,Z722⟩,Z1529,Z2389,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R u65 Z25 65),(R u65 Z25 65)⟩,Z771,Z1552,Z2435⟩,⟨⟨Z288,Z3908,Z288,Z288⟩,Z908,(R u36 Z1770 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z503,Z3985,Z503,Z503⟩,(R u85 Z1156 85),(R u101 Z1998 101),Z3172⟩,⟨⟨Z617,Z4077,Z617,Z617⟩,(R Z1393 u123 123),(R Z2274 u100 100),Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3755,(R u65 Z67 65),(R u65 Z67 65)⟩,Z787,(R u127 Z1586 127),Z2463⟩,⟨⟨Z346,Z3927,Z346,Z346⟩,(R Z986 u84 84),(R (R u36 Z1843 36) u44 44),Z2839⟩,⟨⟨Z538,Z4004,Z538,Z538⟩,(R u20 Z1199 20),(R Z2058 u100 100),(R u127 Z3251 127)⟩,⟨⟨(R Z665 u69 69),Z4097,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1455 21),Z2343,Z3503⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,Z809,(R Z1629 u28 28),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z406,Z3946,Z406,Z406⟩,(R u85 Z1062 85),Z1905,(R Z2907 u128 128)⟩,⟨⟨Z558,Z4041,Z558,Z558⟩,(R u121 Z1277 121),(R Z2164 u122 122),Z3322⟩,⟨⟨Z705,Z4127,Z705,Z705⟩,Z1510,Z2372,Z3548⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3875,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,Z825,(R Z1658 u128 128),(R u20 Z2656 20)⟩,⟨⟨Z473,Z3965,Z473,Z473⟩,(R u85 Z1104 85),(R u101 Z1939 101),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z596,Z4059,Z596,Z596⟩,(R Z1339 u122 122),(R Z2220 u123 123),Z3384⟩,⟨⟨Z740,(R Z4145 u114 114),Z740,Z740⟩,Z1536,(R u127 Z2411 127),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,Z775,Z1558,Z2443⟩,⟨⟨Z292,Z3913,Z292,Z292⟩,Z936,(R u36 Z1775 36),(R Z2776 u56 56)⟩,⟨⟨Z507,Z3990,Z507,Z507⟩,(R u85 Z1166 85),Z2011,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z622,Z4084,Z622,Z622⟩,Z1426,(R u37 Z2285 37),Z3447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,Z791,Z1591,Z2470⟩,⟨⟨Z353,(R Z3932 u114 114),Z353,Z353⟩,(R (R u20 Z1011 20) u28 28),(R u37 Z1879 37),(R u127 Z2850 127)⟩,⟨⟨Z543,(R Z4009 u56 56),Z543,Z543⟩,Z1218,(R Z2063 u100 100),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨(R Z670 u69 69),(R Z4114 u42 42),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1478 85),Z2356,Z3512⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3850,(R u65 Z128 65),(R u65 Z128 65)⟩,Z813,Z1634,Z2623⟩,⟨⟨(R u65 Z434 65),Z3951,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1068 85),(R u37 Z1909 37),(R Z2911 u128 128)⟩,⟨⟨Z562,Z4045,Z562,Z562⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2169 u122 122),Z3326⟩,⟨⟨Z709,Z4131,Z709,Z709⟩,Z1514,Z2376,Z3568⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3881,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R u36 (R u20 Z2663 20) 36)⟩,⟨⟨Z488,(R Z3970 u42 42),Z488,Z488⟩,(R u85 Z1109 85),Z1958,(R (R (R Z3078 u28 28) u44 44) u58 58)⟩,⟨⟨Z600,Z4063,Z600,Z600⟩,(R (R Z1362 u25 25) u28 28),Z2252,Z3397⟩,⟨⟨Z747,(R Z4150 u56 56),Z747,Z747⟩,Z1540,Z2415,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,Z779,Z1570,Z2451⟩,⟨⟨Z305,Z3918,Z305,Z305⟩,(R u20 Z945 20),Z1810,Z2795⟩,⟨⟨Z515,(R Z3996 u42 42),Z515,Z515⟩,(R u85 Z1170 85),(R Z2035 u56 56),(R Z3184 u58 58)⟩,⟨⟨(R Z640 u5 5),(R Z4088 u114 114),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1433,(R u101 Z2310 101),Z3458⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3776,(R u1 Z101 1),(R u1 Z101 1)⟩,Z795,(R u127 Z1597 127),(R Z2484 u128 128)⟩,⟨⟨Z392,(R Z3936 u56 56),Z392,Z392⟩,(R u21 Z1044 21),(R u101 Z1891 101),Z2888⟩,⟨⟨Z547,Z4013,Z547,Z547⟩,Z1228,(R u121 Z2102 121),Z3276⟩,⟨⟨Z694,(R Z4118 u42 42),Z694,Z694⟩,(R u85 Z1487 85),Z2362,Z3519⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,Z817,Z1643,Z2639⟩,⟨⟨(R u65 Z447 65),Z3955,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1076,(R u37 Z1915 37),(R u121 Z2942 121)⟩,⟨⟨(R Z587 u44 44),Z4050,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z1314 u28 28) u58 58),Z2201,Z3337⟩,⟨⟨Z718,Z4136,Z718,Z718⟩,Z1519,Z2382,Z3579⟩⟩,⟨⟨⟨Z247,Z3898,Z247,Z247⟩,(R u85 (R u65 Z875 65) 85),Z1712,(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨⟨Z495,Z3974,Z495,Z495⟩,Z1128,(R u37 Z1969 37),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z605,Z4069,Z605,Z605⟩,Z1373,Z2259,Z3413⟩,⟨⟨Z756,(R Z4155 u56 56),Z756,Z756⟩,Z1544,(R u127 Z2420 127),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z765,(R Z4162 u56 56),Z765,Z765⟩,Z1549,(R u127 Z2427 127)⟩,⟨⟨Z284,Z3904,Z284,Z284⟩,(R u20 Z898 20),(R (R Z1761 u100 100) u114 114),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z500,Z3979,Z500,Z500⟩,(R u21 Z1133 21),(R u101 Z1995 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z614,Z4074,Z614,Z614⟩,(R Z1390 u123 123),(R Z2270 u100 100),Z3428⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R u65 Z63 65),(R u65 Z63 65)⟩,Z784,(R u127 Z1583 127),(R Z2460 u44 44)⟩,⟨⟨Z335,Z3924,Z335,Z335⟩,Z982,(R u36 Z1825 36),(R Z2804 u114 114)⟩,⟨⟨Z520,(R Z4001 u114 114),Z520,Z520⟩,(R u20 Z1188 20),Z2052,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z654,Z4094,Z654,Z654⟩,(R Z1445 u84 84),Z2329,Z3498⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,Z806,Z1615,Z2560⟩,⟨⟨Z403,Z3942,Z403,Z403⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),Z2898⟩,⟨⟨Z555,Z4037,Z555,Z555⟩,(R u121 Z1268 121),Z2148,Z3318⟩,⟨⟨Z702,Z4124,Z702,Z702⟩,Z1503,Z2369,Z3545⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3866,(R u36 Z156 36),(R u36 Z156 36)⟩,Z822,(R Z1655 u128 128),(R Z2646 u123 123)⟩,⟨⟨Z465,Z3961,Z465,Z465⟩,(R u21 Z1085 21),(R u101 Z1936 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z592,Z4056,Z592,Z592⟩,(R Z1336 u122 122),Z2214,Z3375⟩,⟨⟨Z723,(R Z4142 u114 114),Z723,Z723⟩,Z1530,Z2391,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,Z772,Z1553,Z2437⟩,⟨⟨Z289,Z3909,Z289,Z289⟩,Z926,(R u36 Z1771 36),Z2753⟩,⟨⟨Z504,Z3986,Z504,Z504⟩,(R u85 Z1157 85),(R u101 Z1999 101),Z3174⟩,⟨⟨Z618,(R Z4081 u42 42),Z618,Z618⟩,Z1421,(R Z2275 u100 100),Z3436⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,Z788,Z1587,Z2465⟩,⟨⟨(R Z348 u69 69),(R Z3929 u42 42),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u20 Z990 20),(R (R u36 Z1844 36) u44 44),(R u127 Z2840 127)⟩,⟨⟨Z539,Z4006,Z539,Z539⟩,(R Z1206 u56 56),(R Z2059 u100 100),(R u127 Z3253 127)⟩,⟨⟨(R Z666 u69 69),Z4098,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1461 21),Z2344,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,Z810,(R Z1631 u28 28),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z408 1),Z3947,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1064 85),(R u37 Z1906 37),Z2908⟩,⟨⟨Z559,(R Z4042 u114 114),Z559,Z559⟩,Z1282,(R Z2166 u122 122),Z3323⟩,⟨⟨Z706,Z4128,Z706,Z706⟩,Z1511,Z2373,Z3551⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3876,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,Z827,Z1659,(R u36 (R u20 Z2657 20) 36)⟩,⟨⟨Z476,Z3966,Z476,Z476⟩,(R u85 Z1106 85),(R u101 Z1940 101),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z597,Z4060,Z597,Z597⟩,(R Z1340 u122 122),(R Z2221 u123 123),Z3385⟩,⟨⟨Z742,(R Z4146 u114 114),Z742,Z742⟩,Z1537,Z2412,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z776,Z1559,Z2444⟩,⟨⟨Z293,(R Z3914 u56 56),Z293,Z293⟩,(R u20 Z941 20),Z1791,(R Z2777 u56 56)⟩,⟨⟨Z509,Z3991,Z509,Z509⟩,(R u85 Z1167 85),(R u36 Z2016 36),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z630,Z4085,Z630,Z630⟩,Z1427,(R u37 Z2291 37),Z3449⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,Z792,(R u127 Z1592 127),Z2474⟩,⟨⟨Z369,Z3933,Z369,Z369⟩,(R (R u20 Z1013 20) u28 28),(R u37 (R Z1888 u5 5) 37),(R u127 Z2852 127)⟩,⟨⟨Z544,(R Z4010 u56 56),Z544,Z544⟩,Z1222,(R u121 Z2093 121),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨Z671,(R Z4115 u42 42),Z671,Z671⟩,(R u85 Z1481 85),Z2358,Z3514⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,Z814,Z1635,Z2626⟩,⟨⟨(R u65 Z437 65),Z3952,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1069 85),(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨Z564,(R Z4046 u56 56),Z564,Z564⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2170,Z3327⟩,⟨⟨Z710,(R Z4133 u114 114),Z710,Z710⟩,Z1515,Z2377,Z3569⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3895,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),(R u36 (R u20 Z2667 20) 36)⟩,⟨⟨Z489,Z3971,Z489,Z489⟩,(R u85 Z1110 85),(R u37 Z1959 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z601,Z4065,Z601,Z601⟩,Z1368,Z2253,Z3399⟩,⟨⟨Z748,Z4151,Z748,Z748⟩,Z1541,(R u127 Z2416 127),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3694,(R u1 Z43 1),(R u1 Z43 1)⟩,Z780,(R Z1575 u63 63),(R Z2456 u44 44)⟩,⟨⟨Z308,Z3919,Z308,Z308⟩,(R u20 Z946 20),Z1811,Z2799⟩,⟨⟨Z516,Z3997,Z516,Z516⟩,(R u85 Z1171 85),Z2045,Z3193⟩,⟨⟨Z645,Z4089,Z645,Z645⟩,Z1436,(R u101 Z2311 101),Z3460⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3780,(R u1 Z102 1),(R u1 Z102 1)⟩,Z796,(R u127 Z1598 127),(R Z2485 u128 128)⟩,⟨⟨Z395,Z3937,Z395,Z395⟩,(R u21 Z1046 21),(R u101 Z1892 101),Z2889⟩,⟨⟨Z548,Z4014,Z548,Z548⟩,(R Z1229 u84 84),(R u121 Z2106 121),Z3277⟩,⟨⟨Z695,(R Z4119 u42 42),Z695,Z695⟩,(R u85 Z1493 85),Z2365,Z3521⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3861,(R u20 Z149 20),(R u20 Z149 20)⟩,Z818,Z1644,(R Z2641 u123 123)⟩,⟨⟨Z455,Z3956,Z455,Z455⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4051,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1317,Z2203,Z3339⟩,⟨⟨Z719,(R Z4137 u56 56),Z719,Z719⟩,Z1522,Z2383,Z3589⟩⟩,⟨⟨⟨Z258,Z3899,Z258,Z258⟩,Z883,(R u36 Z1724 36),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨⟨Z496,Z3975,Z496,Z496⟩,Z1129,(R u37 Z1971 37),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z606,Z4070,Z606,Z606⟩,Z1375,Z2261,Z3417⟩,⟨⟨Z757,Z4156,Z757,Z757⟩,Z1545,Z2421,Z3635⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
