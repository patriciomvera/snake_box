import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2075141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657945423896) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 1613893) (lf 16175194319)) (node (lf 92919001325701) (lf 7449485359) (lf 5167947789) (lf 8389615707)) (node (lf 1237015) (lf 12282388627) (lf 14698602707) (lf 3277077)) (node (lf 10805797015) (lf 68723570860085) (lf 53332488618016) (lf 3260743))) (node (node (node (lf 10000343173) (lf 105565196386356) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 12027664488512367419398) (lf 141303419363505)) (node (lf 13758472325) (lf 16040452239) (lf 7449862223) (lf 68727664771132)) (node (lf 14429659287) (lf 9002857884217955877012) (lf 119311441649815) (lf 3277089)) (node (lf 53330676293649) (lf 139101174472885) (lf 56631493189671) (lf 3244381))) (node (node (node (lf 10134560903) (lf 117660629778496) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 40136939708425) (lf 679987)) (node (lf 114910844559501) (lf 91882494649641645491191824) (lf 53331750395921) (lf 137455464202430)) (node (lf 17593863946260) (lf 9076653869361651925142) (lf 8255152219) (lf 3195179)) (node (lf 12953329817) (lf 106115691405495) (lf 7047274569) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 1835104) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 8560262142083443769480) (lf 1728691)) (node (lf 7748434236364146507923) (lf 132504104607889) (lf 114912724066449) (lf 3252619)) (node (lf 155037179789339) (lf 833265998702641304) (lf 16980386013) (lf 3162431)) (node (lf 99517145063557) (lf 35738356260897) (lf 1639378441399271468) (lf 92368640737296)))) (node (node (node (node (lf 1106053) (lf 131951596797976) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 112713432342661) (lf 16040714415)) (node (lf 110511187435657) (lf 4228243471) (lf 14832771277) (lf 2072827)) (node (lf 47830433718279) (lf 33538661834773) (lf 6241689621) (lf 3211543)) (node (lf 10403111055) (lf 68723570810925) (lf 141302345441441) (lf 3195211))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 468400752277372936) (lf 127008023060679) (lf 8892402629997261095088)) (node (lf 96216999387271) (lf 26941189333009) (lf 14027448463) (lf 9445872513900345131196)) (node (lf 12282159251) (lf 30239992635415) (lf 9076770979996205891734) (lf 3195173)) (node (lf 1297089473536073744) (lf 12685058221) (lf 4353900032388126785574) (lf 3244383))) (node (node (node (lf 11208417415) (lf 131954281152576) (lf 11208417415) (lf 11208417415)) (lf 483375) (lf 468414498119122952) (lf 2007267)) (node (lf 7674638256168252850312) (lf 106114751783057) (lf 62128917192721) (lf 17248952545)) (node (lf 119307817394327) (lf 106115288719541) (lf 1810525) (lf 3326251)) (node (lf 15101075617) (lf 12953575607) (lf 62129453998121) (lf 3260783))) (node (node (node (lf 79790579942186610048679940) (lf 1884262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686285) (lf 745551) (lf 974935)) (node (lf 29138736029701) (lf 8855301943827363070096) (lf 132506252353737) (lf 3326211)) (node (lf 12550627475) (lf 4228358203) (lf 53332690001999) (lf 3309887)) (node (lf 30239724216359) (lf 35738289143856) (lf 139104127393965) (lf 109960827043856)))) (node (node (node (node (lf 1409359877) (lf 105564391079976) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487942) (lf 47834058006599) (lf 62129722499121)) (node (lf 7379454317793767399556) (lf 12819243183) (lf 8707854109071898083468) (lf 2056379)) (node (lf 10256632912558071889926) (lf 32988906012692) (lf 6174572564) (lf 3326231)) (node (lf 87971266216078) (lf 106115557187765) (lf 1153045214430625952) (lf 3342667))) (node (node (node (lf 1105927) (lf 109963377180726) (lf 1105927) (lf 1105927)) (lf 128104984289445) (lf 127008023044231) (lf 1007735)) (node (lf 13892968591) (lf 35737416605737) (lf 1071971074416623758) (lf 9445872510601273245884)) (node (lf 14429642887) (lf 531458844581576726) (lf 123709622509721) (lf 3326245)) (node (lf 1843361) (lf 1564735) (lf 9076870068535266394278) (lf 3342687))) (node (node (node (lf 1122313) (lf 1638472) (lf 1122313) (lf 1122313)) (lf 12483674284) (lf 119310502125705) (lf 2023651)) (node (lf 3422724115) (lf 97318390276241) (lf 101553901350691461298487312) (lf 141304224686273)) (node (lf 119309428007049) (lf 106115288719513) (lf 8389402717) (lf 3277107)) (node (lf 1351717) (lf 12819325111) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 138553901154406) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 1794255) (lf 7986667575)) (node (lf 10182836929063844724740) (lf 3557187603) (lf 8855446076609906966728) (lf 3293449)) (node (lf 12684845197) (lf 8254906427) (lf 53332690051153) (lf 3195205)) (node (lf 56628540153895) (lf 106115691421873) (lf 62129856897103) (lf 126453501706256)))) (node (node (node (node (lf 2483200005) (lf 126455112319016) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 56629748359175) (lf 508967238012370992)) (node (lf 95117487743109) (lf 11745419407) (lf 7449747535) (lf 68727731888189)) (node (lf 100615582834835) (lf 6936804533563976614036) (lf 423386199232135190) (lf 3326235)) (node (lf 1318945) (lf 139100906021045) (lf 1892455) (lf 3293521))) (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 6789194545579406164104) (lf 1035945575865442438) (lf 1007699)) (node (lf 2951695233922430500872) (lf 35737416572945) (lf 62128917192783) (lf 1153058960071049406)) (node (lf 18143619768341) (lf 100617327796375) (lf 123159866687640) (lf 3260711)) (node (lf 12953329809) (lf 1432179870104240182) (lf 1908841) (lf 3309923))) (node (node (node (lf 40133852209159) (lf 123159664394326) (lf 40133852209159) (lf 40133852209159)) (lf 7315267629) (lf 8560262142083443769540) (lf 2056403)) (node (lf 10134659219) (lf 132503030833297) (lf 132506252353743) (lf 3162371)) (node (lf 7969822186296669536392) (lf 101716973658265) (lf 15101305051) (lf 3244349)) (node (lf 1315079681179164676) (lf 1564855) (lf 1941613) (lf 3277179))) (node (node (lf 110512261111943) (lf 8707709976289488437388) (lf 6241787981) (lf 16577781975)) (node (lf 10268876933) (lf 12282405043) (lf 745555) (lf 3244303)) (node (lf 990879889287708812) (lf 9224227824150620029082) (lf 53332622934096) (lf 3342661)) (node (lf 10847144907794660253702) (lf 9445602264933595545760) (lf 1648379043718479918) (lf 98966247473176))))) (node (node (node (node (node (lf 155653) (lf 123155503644696) (lf 155653) (lf 155653)) (lf 100616656707719) (lf 5167980613) (lf 16175194287)) (node (lf 110511187370117) (lf 4228243495) (lf 7315628109) (lf 8389615675)) (node (lf 30238247673875) (lf 12550824083) (lf 14430134419) (lf 3293461)) (node (lf 10805797007) (lf 35738221977645) (lf 123709890961617) (lf 3293511))) (node (node (node (lf 11074084997) (lf 109963242962996) (lf 11074084997) (lf 11074084997)) (lf 216195324652584968) (lf 12027736546106405347334) (lf 132507057660081)) (node (lf 13758734477) (lf 8781505959783715618958) (lf 6375989263) (lf 563017030879117372)) (node (lf 100615582834823) (lf 9002857885867424645268) (lf 1108004270019068102) (lf 3293473)) (node (lf 1297071879269580816) (lf 12953559213) (lf 61029808136231) (lf 3277149))) (node (node (node (lf 13355786375) (lf 123158187999296) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034107016) (lf 44535120453641) (lf 549504032302579762)) (node (lf 6493974569610265067656) (lf 106114751783081) (lf 62128917192777) (lf 17249050865)) (node (lf 13745371906056) (lf 9076626847213796245654) (lf 6376087635) (lf 3244331)) (node (lf 15100813465) (lf 12953575611) (lf 7047274537) (lf 3260781))) (node (node (node (lf 40133852274697) (lf 126458870415456) (lf 40133852274697) (lf 40133852274697)) (lf 3984766962290204639244) (lf 8560262142083443753096) (lf 9224480056518695862450)) (node (lf 1220629) (lf 8855301943827497320616) (lf 132506252353741) (lf 3260675)) (node (lf 1269907) (lf 864792845495894168) (lf 16980353229) (lf 3211583)) (node (lf 99517413499013) (lf 35738356162593) (lf 139104396091597) (lf 98965710602256)))) (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (lf 127005338427527) (lf 13423386756) (lf 1080995317645164718)) (node (lf 110512261177481) (lf 7449600047) (lf 15906513101) (lf 16980599003)) (node (lf 47832447000599) (lf 29140480991253) (lf 6174687300) (lf 3227927)) (node (lf 12819062927) (lf 11658630518499585720364) (lf 1153045214430691536) (lf 3244363))) (node (node (node (lf 13221666949) (lf 131953475846196) (lf 13221666949) (lf 13221666949)) (lf 468400752277356552) (lf 118210990497927) (lf 9445818464107209818288)) (node (lf 113809185431687) (lf 62125695688745) (lf 16040714439) (lf 9445872513900345000124)) (node (lf 14429642899) (lf 34638307581975) (lf 1108004270018969750) (lf 3227941)) (node (lf 1319065) (lf 139100905971885) (lf 4353927054535982366758) (lf 3277151))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (lf 163831125229612) (lf 468418346611163144) (lf 2007251)) (node (lf 7674638256168252833928) (lf 132504104607919) (lf 101553901350691461298487368) (lf 17248952513)) (node (lf 101715094462601) (lf 101717107974313) (lf 6510321755) (lf 3178801)) (node (lf 106113677861009) (lf 12953575607) (lf 7047028777) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 1966192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906250925) (lf 181425459019852) (lf 974903)) (node (lf 1677893637) (lf 1466419) (lf 123709085524113) (lf 3350935)) (node (lf 14698111123) (lf 4094124083) (lf 1576312652513886286) (lf 3326271)) (node (lf 25841275035655) (lf 35738289143840) (lf 131957301805228) (lf 117657408552976)))) (node (node (node (node (lf 2483101701) (lf 109962437656616) (lf 2483101701) (lf 2483101701)) (lf 1035927981531652230) (lf 56630151028807) (lf 508967238281003088)) (node (lf 1155085) (lf 11879702671) (lf 1695823) (lf 16846119099)) (node (lf 10256777027746147745798) (lf 29140413874196) (lf 1761367) (lf 3162395)) (node (lf 104464343318678) (lf 12953559227) (lf 1153045214162190496) (lf 3178833))) (node (node (node (lf 1543577607) (lf 117659958689846) (lf 1543577607) (lf 1543577607)) (lf 128105521160357) (lf 963883583378350214) (lf 974931)) (node (lf 927837190414786694) (lf 26941055115281) (lf 1712209) (lf 17249034479)) (node (lf 14429905047) (lf 531454995955236886) (lf 119311441666201) (lf 3162407)) (node (lf 10805780625) (lf 35738356244535) (lf 9076843046387410583718) (lf 3162467))) (node (node (node (lf 22541129293831) (lf 126457259802696) (lf 22541129293831) (lf 22541129293831)) (lf 1417261) (lf 128107668906181) (lf 2023635)) (node (lf 3422740499) (lf 132503030833321) (lf 123709085573321) (lf 141304224555201)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 8389369933) (lf 3309875)) (node (lf 29140078370853) (lf 1564859) (lf 132506789159081) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 138554572243056) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 14631420108) (lf 2023655)) (node (lf 10268876947) (lf 3959873587) (lf 8855378520966094717072) (lf 3178765)) (node (lf 14832607387) (lf 4501284810151336230938) (lf 53332690051105) (lf 3227973)) (node (lf 56627600613383) (lf 141300197728433) (lf 62129856897071) (lf 131951059927056)))) (node (node (node (node (lf 4630683653) (lf 131952670539816) (lf 4630683653) (lf 4630683653)) (lf 57727112241189) (lf 56630687948871) (lf 508966138500743216)) (node (lf 11611021453) (lf 16040452263) (lf 6375989319) (lf 68726792364093)) (node (lf 118207768879251) (lf 9002857885867424759972) (lf 531476438915366934) (lf 3178785)) (node (lf 35736342700049) (lf 16980091067) (lf 57731273252903) (lf 3342673))) (node (node (node (lf 4764917767) (lf 131953610063926) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123428) (lf 1646665) (lf 1007667)) (node (lf 2951695242168969052172) (lf 62126769446953) (lf 53331750395977) (lf 140754267586750)) (node (lf 13745439023113) (lf 105015642742935) (lf 119311374549144) (lf 3309863)) (node (lf 15100813457) (lf 1432179870104240174) (lf 7584161895) (lf 3342691))) (node (node (node (lf 40134925950983) (lf 1753174) (lf 40134925950983) (lf 40134925950983)) (lf 4094009381) (lf 7969930299079227113608) (lf 2056371)) (node (lf 10403094675) (lf 106114751733905) (lf 123709085573265) (lf 3187075)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 16980353243) (lf 3277117)) (node (lf 1315079681447600132) (lf 1564847) (lf 68727060930637) (lf 3309947))) (node (node (lf 84122371432581) (lf 1433647) (lf 7315529805) (lf 16577781943)) (node (lf 12147957909) (lf 12550840499) (lf 679955) (lf 3178773)) (node (lf 990895282853200020) (lf 1548349) (lf 436900847076114464) (lf 3162439)) (node (lf 10847144912192706764806) (lf 9445602264933595480224) (lf 1648378493358686254) (lf 100065759117336))))) (node (node (node (node (node (lf 155655) (lf 1245208) (lf 155655) (lf 155655)) (lf 127005875314855) (lf 4899512325) (lf 16040911055)) (node (lf 110512261111941) (lf 3154436111) (lf 6241755149) (lf 8255135803)) (node (lf 47830433718291) (lf 1482805) (lf 14698569875) (lf 3326229)) (node (lf 12819112091) (lf 68723839311925) (lf 141302345474265) (lf 3342663))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 468400752277372964) (lf 118211393167559) (lf 9445818464107210014928)) (node (lf 1216014783430647814) (lf 1450033) (lf 14027448519) (lf 68726725247036)) (node (lf 118207768879239) (lf 1499191) (lf 972895731106496662) (lf 3326241)) (node (lf 1297089471455625232) (lf 139101174472877) (lf 4353927054535982596166) (lf 3342685))) (node (node (node (lf 11208351879) (lf 1572928) (lf 11208351879) (lf 11208351879)) (lf 385069) (lf 44535120437257) (lf 2023669)) (node (lf 7674566190327676371080) (lf 97318524493969) (lf 53331750363153) (lf 17249050849)) (node (lf 17593863946248) (lf 9076653869361651826838) (lf 8255168603) (lf 3260715)) (node (lf 12953329809) (lf 12953575611) (lf 7584161865) (lf 3309933))) (node (node (node (lf 40134926016521) (lf 131956428636256) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 647245) (lf 16980549813)) (node (lf 1677893651) (lf 8855234388183685070992) (lf 123709085556881) (lf 3293443)) (node (lf 1532059) (lf 864792845361676440) (lf 1135030266232520908) (lf 3244351)) (node (lf 94569275629700) (lf 35738221944865) (lf 139104396091565) (lf 100065222246416)))) (node (node (node (node (lf 9798992004) (lf 98967321215016) (lf 9798992004) (lf 9798992004)) (lf 127005875298439) (lf 13691822212) (lf 1974385)) (node (lf 110512261243017) (lf 4058562945784431820814) (lf 15906611405) (lf 16980598971)) (node (lf 47832446984211) (lf 33538661720085) (lf 6174687252) (lf 3277079)) (node (lf 12819030159) (lf 11658900736126696767532) (lf 1013430876934635680) (lf 3260747))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 128104447402149) (lf 127007083520135) (lf 9445818464106941382832)) (node (lf 11745239183) (lf 62126769446959) (lf 13893165199) (lf 9445872513899808129212)) (node (lf 118209782145171) (lf 279253416822489110) (lf 1108003719927611542) (lf 3260709)) (node (lf 1319057) (lf 16980091061) (lf 131407143297191) (lf 3293535))) (node (node (node (lf 13356032135) (lf 117661166649416) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 468418346611146760) (lf 2007219)) (node (lf 1204243) (lf 132503030849681) (lf 101553310987325458780586000) (lf 17248821441)) (node (lf 119309428007063) (lf 101717107974297) (lf 8389369947) (lf 3211569)) (node (lf 123708011454617) (lf 12953575599) (lf 132506789404873) (lf 3309935))) (node (node (node (lf 79791760605869319544422404) (lf 2064508) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12684992677) (lf 1695949) (lf 7986798679)) (node (lf 3556974613) (lf 3691421747) (lf 132505178546321) (lf 3178761)) (node (lf 14698373275) (lf 8254890043) (lf 1576312102422495310) (lf 3350935)) (node (lf 56628003282983) (lf 35738289045536) (lf 138554371571884) (lf 123154966773776)))) (node (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 56630687899719) (lf 508967238281003056)) (node (lf 1207006484530044932) (lf 16040468655) (lf 5436465223) (lf 2072701)) (node (lf 10256777044238822162438) (lf 32988905898004) (lf 52232641372183) (lf 3244315)) (node (lf 104464343318670) (lf 139101174472891) (lf 9445746396616225063072) (lf 3211601))) (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 101716705222793) (lf 1035941177416278150) (lf 974899)) (node (lf 1187857) (lf 62125695672361) (lf 53331750412361) (lf 17248936127)) (node (lf 118209782145159) (lf 531458844581478422) (lf 123709622395033) (lf 3211559)) (node (lf 12953329817) (lf 35738356211759) (lf 9076870068535266164902) (lf 3195235))) (node (node (node (lf 40133315338247) (lf 131954818023496) (lf 40133315338247) (lf 40133315338247)) (lf 3288703013) (lf 119310502109321) (lf 2023603)) (node (lf 5570224147) (lf 106114751766673) (lf 132505178595529) (lf 141303419248833)) (node (lf 7969714099905612644488) (lf 106115288703145) (lf 12839492374438441861196) (lf 3178813)) (node (lf 29139809902597) (lf 12819292335) (lf 128108541313192) (lf 3195259))) (node (node (lf 92919001325703) (lf 15906349229) (lf 1679437) (lf 2023639)) (node (lf 99516071190675) (lf 3691405331) (lf 1728595) (lf 3244301)) (node (lf 14832607373) (lf 12819341499) (lf 53332689952801) (lf 3260741)) (node (lf 56628540203047) (lf 7121298999747529801888) (lf 62129856700463) (lf 138548129792016)))) (node (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 56630151012359) (lf 132507192107217)) (node (lf 13758505101) (lf 12819226767) (lf 7449731143) (lf 68727664902236)) (node (lf 10268893319) (lf 9002857885867424759956) (lf 531472590289027094) (lf 3211553)) (node (lf 53328528744465) (lf 106115557138605) (lf 61029808365639) (lf 3178845))) (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 44535120453701) (lf 811091)) (node (lf 2951695242168969035784) (lf 62125695639569) (lf 62127843418185) (lf 140754267521214)) (node (lf 18143619768329) (lf 7010591510958326464662) (lf 123159866572952) (lf 3326247)) (node (lf 15101075617) (lf 1432179870104207406) (lf 62129454243913) (lf 3178861))) (node (node (node (lf 22541666164741) (lf 126458199326806) (lf 22541666164741) (lf 22541666164741)) (lf 3020201997) (lf 8560226109437932765320) (lf 1859795)) (node (lf 14161191059) (lf 132504104607913) (lf 123709085556937) (lf 3195139)) (node (lf 7969822190145161560200) (lf 864792845495992488) (lf 139103322218701) (lf 3309885)) (node (lf 99517413531813) (lf 1581121) (lf 68727060930605) (lf 3342715))) (node (node (lf 92918464454789) (lf 3288719399) (lf 6241755205) (lf 16577650871)) (node (lf 99516071190661) (lf 12148170899) (lf 6107619411) (lf 3195157)) (node (lf 990895282853200012) (lf 35738222026805) (lf 53332622934048) (lf 3211591)) (node (lf 10847144912193109417990) (lf 9445602264933327044768) (lf 16175194343) (lf 105563317338136))))) (node (node (node (node (node (lf 141838207991812) (lf 126454038577176) (lf 141838207991812) (lf 141838207991812)) (lf 127004935774343) (lf 1459208065542299652) (lf 16040911023)) (node (lf 92919001391241) (lf 7449468967) (lf 14027432133) (lf 1702428837122097210)) (node (lf 30238247673863) (lf 33538661834789) (lf 6241804309) (lf 3162391)) (node (lf 12819112087) (lf 68723839311917) (lf 141302345441489) (lf 3162443))) (node (node (node (lf 11074117765) (lf 1474612) (lf 11074117765) (lf 11074117765)) (lf 468396903785332744) (lf 127007486189767) (lf 9445818464107210014896)) (node (lf 9731956871) (lf 35737416622121) (lf 16040730831) (lf 9445872513900345131228)) (node (lf 118209782161559) (lf 34638307680295) (lf 1108004270019068054) (lf 3178789)) (node (lf 1297089473536073752) (lf 16980123837) (lf 4353927054535982596134) (lf 3211615))) (node (node (node (lf 13355835527) (lf 126456722931776) (lf 13355835527) (lf 13355835527)) (lf 483373) (lf 468418346611163204) (lf 2056437)) (node (lf 7674638256168252850316) (lf 132503030849705) (lf 62127843385361) (lf 17249050817)) (node (lf 17593863929864) (lf 9076653868811560468630) (lf 1126020867820241050) (lf 3309867)) (node (lf 15100813457) (lf 106115691372719) (lf 7584161833) (lf 3342701))) (node (node (node (lf 40134926082057) (lf 138553498501216) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 745549) (lf 974951)) (node (lf 3556941843) (lf 8855301943827497287824) (lf 132505178579089) (lf 3318163)) (node (lf 1794203) (lf 1531963) (lf 53332690034775) (lf 3277119)) (node (lf 1368103) (lf 292768064666468384) (lf 132507057627309) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 819750800968704134) (lf 1630279) (lf 62129856946225)) (node (lf 7379454317793767399558) (lf 11879702695) (lf 15906480269) (lf 2056411)) (node (lf 47832446984199) (lf 32988906012708) (lf 5503483924) (lf 3293463)) (node (lf 855771900466610318) (lf 11658900734477227950124) (lf 1153045214430691488) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 105565330604086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121808009) (lf 127008023109831) (lf 9445818463007429755056)) (node (lf 13892722831) (lf 62125695688721) (lf 16040714383) (lf 9335178535360133824700)) (node (lf 12282159239) (lf 531458844581576742) (lf 123709622509769) (lf 3309861)) (node (lf 1581217) (lf 16980091053) (lf 9076870068535266394310) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 123158724870216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 119311039013063) (lf 2056439)) (node (lf 1543675923) (lf 106114751766697) (lf 101553901283135817486237712) (lf 141304224686305)) (node (lf 119309428072601) (lf 106115288719529) (lf 6510321741) (lf 3244337)) (node (lf 123708011454609) (lf 1581247) (lf 132506789404841) (lf 3342703))) (node (node (node (lf 84122371432583) (lf 131956831289446) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 1794253) (lf 7986798647)) (node (lf 3556941829) (lf 3959857203) (lf 132506252353681) (lf 3211529)) (node (lf 14832328853) (lf 4228341787) (lf 1843297) (lf 3178821)) (node (lf 30239321546759) (lf 35738154827808) (lf 1957999) (lf 1179664)))) (node (node (node (node (lf 4630618117) (lf 1376296) (lf 4630618117) (lf 4630618117)) (lf 26940786663461) (lf 47833655336967) (lf 4169459615997977296944)) (node (lf 9731940485) (lf 12819226791) (lf 6376005711) (lf 68727732019293)) (node (lf 10268893331) (lf 103916265447589) (lf 531476438915366982) (lf 3277083)) (node (lf 104464343285902) (lf 12685107381) (lf 23757373539) (lf 3244369))) (node (node (node (lf 4764803079) (lf 1490998) (lf 4764803079) (lf 4764803079)) (lf 128105521225897) (lf 1035945575462789254) (lf 1007715)) (node (lf 2951623176328392572936) (lf 62126769446957) (lf 62127843434569) (lf 140754267586798)) (node (lf 1253401) (lf 101717107859607) (lf 123159866687688) (lf 3227943)) (node (lf 15100813465) (lf 11732417495893935570990) (lf 9076870067985174806694) (lf 3228003))) (node (node (node (lf 22541666164743) (lf 138551887888456) (lf 22541666164743) (lf 22541666164743)) (lf 4094042157) (lf 128107668906121) (lf 2056419)) (node (lf 3025491222364862709779) (lf 132504104607917) (lf 114912858284177) (lf 1157563658807279808)) (node (lf 7969822190145161576596) (lf 106115288703129) (lf 139103322218715) (lf 3195197)) (node (lf 1315075283132653572) (lf 12819292335) (lf 131957033337000) (lf 3219847))) (node (node (lf 110511187370119) (lf 15906218125) (lf 5436448837) (lf 2023607)) (node (lf 12147925139) (lf 11289668611578937106450) (lf 712787) (lf 3211535)) (node (lf 846764701211852940) (lf 12819325083) (lf 53332555735073) (lf 3293509)) (node (lf 56628540137479) (lf 9445602264933595545776) (lf 1648379043718676558) (lf 92369177608216)))) (node (node (node (node (lf 9463472261) (lf 100067638165556) (lf 9463472261) (lf 9463472261)) (lf 57727649128487) (lf 56630687883271) (lf 132507192107185)) (node (lf 11610988677) (lf 16040583343) (lf 5302181903) (lf 68727664902204)) (node (lf 12282175639) (lf 9002839869819446395028) (lf 531476438915268630) (lf 3244321)) (node (lf 53330676293657) (lf 12953559221) (lf 61029808365607) (lf 3195229))) (node (node (node (lf 9597689991) (lf 109964048269376) (lf 9597689991) (lf 9597689991)) (lf 8560118005452542083208) (lf 57729259987013) (lf 811059)) (node (lf 97316511015053) (lf 62126769446929) (lf 62128917192781) (lf 140753999085758)) (node (lf 18143619751945) (lf 9076653869361651925158) (lf 6376104027) (lf 3162411)) (node (lf 10805780625) (lf 1432179320012849198) (lf 62129454243881) (lf 3195245))) (node (node (node (lf 40133852209157) (lf 131955757547606) (lf 40133852209157) (lf 40133852209157)) (lf 7315234853) (lf 8560262138234951729288) (lf 1859763)) (node (lf 10403111059) (lf 132503030800529) (lf 132505178579145) (lf 3227907)) (node (lf 155037179535378) (lf 864792845495992472) (lf 15101305037) (lf 3326269)) (node (lf 95119098552453) (lf 35738356260913) (lf 1639371844329504812) (lf 83572547584016))) (node (node (lf 110510650499205) (lf 4228259887) (lf 7315497029) (lf 2056315)) (node (lf 12147925125) (lf 12550856883) (lf 5839151123) (lf 3227925)) (node (lf 990895282853150860) (lf 68723839311931) (lf 53332622835744) (lf 3227975)) (node (lf 100617059377319) (lf 9445602263833815416992) (lf 132507192058031) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a43ac4150a2d 0x20ea43bc41b0ad2 0x3243cc8390b76 0x21f6037887b80f6) (w 0xcf619e86550689 0xc6618c864d0645 0xc8e07f81e30752 0xc621a2c2f90681)) (q (w 0x146a43fc0ff03c2 0x18e4285488189ee 0xf3412848838d3a 0x174422e43c5878a) (w 0x147c3198518910b 0x1ac432386ac8a33 0x1ab607683108a3f 0x19d429146b185da))) (q (q (w 0x16a431f8332910f 0x222e07681409113 0x223602b805d000d 0xf5c35c829b068d) (w 0x147c1cd83af04a2 0x224615080b2911f 0x224e32a865f0b61 0x1ada44ac10b0281)) (q (w 0xcc244bc6530cb2 0x19d4293489985da 0x3244ec1211137 0x3244fc0f501fa) (w 0x14aa450c117023a 0x1ce2292c5250ca6 0x6f442547398f96 0x6dc0ad48a390ce)))) (q (q (q (w 0xd641ab8810914b 0x1a2436386aa914f 0x22ae30182a29153 0x1f0a456c7d70f11) (w 0x1a2435547c38f96 0xe8433288a8915f 0x22ce366858e9163 0x186245ac3db04a1)) (q (w 0x14cc42c48b78b76 0x14d442648b9909e 0xcf245cc8b90a62 0xf641a048bb87b2) (w 0xd4c41748bd8cee 0xd6c40748bf9022 0x1ff245fc8bf06a2 0x22fc3fd87f7069e))) (q (q (w 0x230e33e83409183 0x14a2462c8bd105d 0x14d442148c78852 0x1a2435448c9907e) (w 0x19d4215852a9197 0x233636288ae8a57 0xc72467c1dd04a1 0xb3c12848d18caa)) (q (w 0xa24142832e91a7 0x235e16e83fe91ab 0x165246cc1ab0321 0xbb418948db89d2) (w 0x15242ec86ae91bb 0x1b9e373870e91bf 0x1c3e326865b0d51 0x229c410835b1019))))) (q (q (q (q (w 0x1d1c3d7878e914f 0x942470c24b08d6 0xbf418e48e38c06 0x239e215800c91cb) (w 0xd02474c1dd0631 0xf3c1fe48eb8762 0x1d22477c1b511db 0xd023a4c24b0dd6)) (q (w 0x80c19e48f18cee 0x65a47ac3c911e7 0xf141fb48f7879e 0x1aaa47cc3a103ba) (w 0x94247dc3ad0cca 0x23f61e883d70bca 0x55247fc3b107d9 0x1f4438549018356))) (q (q (w 0x20341a9881e8e17 0xd641a6880e9207 0x121c23049039206 0x1bac388490588be) (w 0x241e13282508e23 0x158c484c5e30a3d 0x24361d6831c9217 0x2082487c3d104a1)) (q (w 0x210a488c825039a 0x147a489c1c30382 0x13dc28749158bb2 0x194c3308342922f) (w 0x246e34585469233 0x143a48ec6770685 0x1d1c125491f8c82 0x24860db85928e8f)))) (q (q (q (w 0x1a9a491c56111f5 0x151a447c88f0c9a 0x23da0b5c50502d6 0x191c35d4505837a) (w 0x49408d800c91ef 0x249e33e8342924b 0x243617c86651219 0x24a609181190019)) (q (w 0x24ae0e083a707fd 0x562496c08902a9 0x572497c10101c6 0x1904188493181f2) (w 0x24d634486b69267 0x1b7a49bc0650fbd 0x1c3a189398fa2 0xe641d582509277))) (q (q (w 0x1c49c878a927b 0xbb4187493988d6 0x25063e8878a927f 0x250e0b3855b0a8d) (w 0x9424a2c2ed065d 0x1ba21cdc39b075e 0xbfc33146e98dd6 0x1bae07b88e48cc7)) (q (w 0x942472c0f71219 0x3fc486494785fe 0x252e31e850e9293 0x145a4a6c3c107f1) (w 0xdec1fd494f8ce2 0x253e27b894e92a3 0x11ca4a9c4c30b01 0x18b431384a50bce)))))) (q (q (q (q (q (w 0x255e27b850c92ab 0x1896316826b0c49 0x1a7a4acc69104a1 0xe8c1e2495b8bba) (w 0x23b60d788ec92bb 0x1a4afc4c90afd 0x14324b0c6e10dbe 0x17b24b1c3130c82)) (q (w 0x17b6313862d0916 0x1a824b2c1650325 0x11fc34e4967870a 0x25ae016840a92d3) (w 0x9424b6c2f90635 0x1724225496f8402 0x25ce03389718986 0x21424bac0ed11b9))) (q (q (w 0x24ec1254977880a 0x25e62ec869c9277 0x259c1c2863b0621 0x92a4bec0ed12f7) (w 0x18fc19747438e86 0x143431c869c92ff 0x204c10288309303 0x1e2e3c5846a9307)) (q (w 0x9421c8c39104a1 0x1a821cbc3a9072e 0x261e28589858c72 0x262634781670a8d) (w 0xc724c5c91f0625 0x3b4189498d84da 0x130c26487e8931f 0x1b8436f888c9323)))) (q (q (q (w 0x1b862a7850a8dbf 0x1b6636d86d9000d 0x142a36dc1630325 0x41c0a2488d8802) (w 0x26560b384729327 0xcb24cbc6890d71 0x1b02196c3350c6a 0x3a40a3433587b2)) (q (w 0x26c16880ca8c6b 0x266e04d80c69333 0x2676188863b0d41 0x31a389c7d30e25) (w 0xf4c360499f85b2 0x268e03d80c49343 0x1a7a06dc0db0321 0x54a4d2c5dd0712))) (q (q (w 0x1e9a4d3c10100a2 0x22b62b6846b115a 0x2ca4d0c6911341 0x2340ae49a98532) (w 0x26b615c83ee9357 0x16421c8c39d0721 0x189a4d7c5490332 0x8a24d8c62d0916)) (q (w 0x26d62e489b380ce 0x6524dbc4c70895 0x26c0bf49b98162 0x26f630382509377) (w 0xfe414a826705c9 0xe4c12849bf87fa 0x27061fe83f904ce 0xc624e1c5010a45))))) (q (q (q (q (w 0x1aea4e2c3ff04ca 0x272633e89c78796 0x272e03380610fd1 0x27361c983a304a1) (w 0x23123b8c7d70ee1 0x1341a148c58202 0x18f42d449cf8096 0x274e16583fc93a3)) (q (w 0xff41ff83c71399 0x9444e6894c93ab 0x25364ea82d70596 0x163a4ebc4d90b25) (w 0x840ab49d98ab2 0x3ec18c49db82b6 0x277e14783fc93bb 0x9424e8c9d10a39))) (q (q (w 0x5941bc49e18782 0x19dc1e5833e93c7 0x279e4e7800c93cb 0x8601080230631) (w 0x5ea4e4c6cd1391 0x19dc1a249e982ca 0x27b636683f893d7 0xa5c19d8049041d)) (q (w 0x27be36989228677 0x2202483c291120d 0x197c18d49f18cd2 0x131c22649f38c92) (w 0xff414a86b893eb 0x1ba400349f7878a 0xf1c4ef833e8dd3 0x27e62e3886a93bf)))) (q (q (q (w 0x3224fdc0ad032d 0xf5c48749fd814e 0x27fe14d833e921f 0xbe41a282970685) (w 0x26364c6831e9403 0x1fca501c5ef0d81 0xcf2502c2bb0572 0x243c1a24a07851e)) (q (w 0xb8e13282e29413 0x27aa504c6771411 0x2bc25849eb8796 0x28364ac86b89417) (w 0x283e3fa82bd10e5 0x2562508c677132d 0xe541284a13852a 0x10040174a15874a))) (q (q (w 0x285414a8996942f 0xf1c50383fc9433 0x286e15e8848940f 0x180c4ac4a1d8fce) (w 0x11ca50fc6bf0d76 0x1dca510c6b70d1e 0x2506203846b1282 0x47c45e4a238bb6)) (q (w 0x22d450f4a2585f2 0x289e33985fd1342 0x28a61ce82d707fd 0x256412883d30d75) (w 0x1af432786be9457 0x9c13781e48d7b 0x1afe257889084df 0x27aa448c0451351))))))) (q (q (q (q (q (q (w 0xd3451249a98692 0x23d609788f493d7 0x21d2295c1310a55 0x19b443b48758cda) (w 0x231608588c490ef 0x223a1f9c3f31431 0x1b94003488f8d12 0x1b7636e80068dcb)) (q (w 0x92a003c6e3000d 0x1d0412546e38e7e 0x92e3a2824a8e7f 0xbda3a0c75105ed) (w 0x1e1c23542f78ea6 0x1d463c4846a8e8b 0x11aa3a9c78d08d5 0x1e4423547878f1e))) (q (q (w 0x1e263db859688d7 0x165a3c6c7bb0b2d 0x1ee42cb478f8f6a 0x165e3d985968f23) (w 0x1a1a3d9c7d90d0d 0x1f5434347b58fba 0x1a1e3ed86868f6f 0x1c1a3b0c7d30ec1)) (q (w 0x1f4c39947078fa6 0x1dee3e9877a8e67 0x1d12371c7d30dc5 0x1f4c2cb47458fa6) (w 0x1bf63eb86fc8b2f 0x1d5a394c7d70e51 0x1f5c3cf47578fae 0x1ee63eb87be8f3f)))) (q (q (q (w 0x1cfa36ec7d70db9 0x1f5c3a8473f8fae 0x1e3e3eb878e8ea3 0x1bfa3dbc7d70f6d) (w 0x1f4439546ff8fa2 0x1cde3e887368e57 0x1dfa3b9c7d10ee5 0x1f443c4477f8fa2)) (q (w 0x1cb63e5872c8f13 0x1dd23ddc7cb0f91 0x1f2c3c047758f96 0x1e3e580068f03) (w 0x1d4a125c7cb0495 0x1ebc37847538f96 0x1c0e3d787028de3 0x1dda391c7af0e45))) (q (q (w 0x1ebc3c147778f5e 0x1e663d787988f07 0x1b923d6c7af0f59 0x1ebc3c346e58f5e) (w 0x1dae3b6876a8f0f 0x1c62398c76d0e61 0x1db439e47198eda 0x1c163b687048e7b)) (q (w 0x1c923afc76d0ebd 0xd3c47a47258eda 0xfc61f883f28edb 0x223a1f9c35511f1) (w 0x172c42847af8cee 0xbc4177893a8f7f 0x1f2618a831103aa 0xc7c4c6802303c9))))) (q (q (q (q (w 0x17ac13a86aa8f97 0x1f4e17683108fa3 0x11823eac90f11e1 0x20a23ebc4e90ba6) (w 0x25823ecc823082a 0x146c28c84ff082e 0x1f6e15f83ec8a33 0xc7a3eec1230019)) (q (w 0x223e33282f903c2 0x1a9a47ac5c510a1 0x13642c547d18fa2 0x1af41338a1291f3) (w 0xf3c1fe83f90d76 0xf341fe4a138cea 0x27821f8ca1507e2 0xffc1fc82c905aa))) (q (q (w 0xfc61f883f893c3 0x254a50ac2eb0661 0xa418d4a19833e 0xc64137817e8053) (w 0x13ec27c8938944b 0x28be261844c945b 0x24ea48fc91f0621 0x1aea518c1ed03e6)) (q (w 0x17bc30a4a338d12 0x28d646589970bb2 0x94251bc1e70449 0x258251cc2d50592) (w 0x158c0be4a3b8206 0x12e425f846a947b 0x50c10e832c947f 0x160446f861a9483)))) (q (q (q (w 0x290e17d89e291bf 0x1a361fd8a390d1a 0x514522c32b0451 0x28d633a8a34948f) (w 0xfba524c2f31275 0x28b42864a4b8576 0x29362bb84b9097e 0x293e02e8057027e)) (q (w 0x250e34585011285 0xbf4281812b01c1 0x34070c0f702c6 0x6e43f74a51812e) (w 0x2956003870c94a7 0x39401c8a57822a 0x51c0a2822901d6 0x4e450a832094b3))) (q (q (w 0x1f142f04a1581c6 0x11fc2884a5b8f0e 0x39408386e894bb 0x297e0a3814501d6) (w 0x298608180e50281 0x297c02e80570dd1 0xbd41984a6394c2 0xd02533c10314cb)) (q (w 0xd240998a698792 0x142a535c67d05f2 0x7f41124a6d8a96 0x29c633a8a3294df) (w 0x9241de4a738762 0x199451a43b98772 0x293400e8510877b 0x8a40e881ef142a)))))) (q (q (q (q (q (w 0x28562bb8a4f0456 0x143428580eb080d 0x28fc2a58a3589f2 0x298c26184bf0ef2) (w 0x216c1e783bc949b 0x21121dec5c70d8e 0x78c1904a75833e 0x2b4006825101fe)) (q (w 0x64c0cb8165014e 0x4cc0d680e114ef 0x13243f7883705f2 0x19943448a7511be) (w 0x7441904a798762 0xf6453b4a7b81c6 0x4cc0d680e105f2 0x29e41f687e7105e))) (q (q (w 0x199434488df0992 0x237c526885b14ea 0xef4332868914ea 0x92c3ad43bd8b8e) (w 0x29c21c7c38f149b 0x29e63638a77879e 0x1d0a53ec1ad0fcd 0x1b7e1da8a470dbe)) (q (w 0x1aaa53fc1f10b51 0xeb41de4a81891a 0x3404b80ca877b 0x10ac22784510fe2) (w 0x7bc199444f8852 0x3ac0f78a4888a3 0x299c520832d0662 0x25c03f80ca9483)))) (q (q (q (w 0x2a163638a329507 0x184a4fec07313f9 0xf3c1fd4a878bb2 0x2a2e53c88449513) (w 0xd241fa4a8d8576 0x2a461a48340951f 0x29ae4228a6b106d 0xef61de8a8d10b5)) (q (w 0x1602546c3c9151d 0x4044d44a8f897e 0x2a560838a3a9527 0xe2a54bc5510b01) (w 0xdb454cc6e30eaa 0xfd41a488369537 0xfd254ec199079e 0x7145074a9f8796))) (q (q (w 0x1604308869c9543 0x1d0c55085510d06 0x17402b80e512c2 0xaac30681450282) (w 0x2a7c41b8a93056a 0xa9454e88370692 0x2a0a549c39f077a 0x3944b04a9d89c2)) (q (w 0x1d0c0f780eb153f 0x18e434183330a1a 0xda454c4aa18c76 0x29065208aa10d42) (w 0x5fc0f1848d04f1 0x2944128847301fe 0x2b40b38165001a 0x65c0c980a7015e))))) (q (q (q (q (w 0x4045204aa381c2 0x15443f783cf1546 0xa94182819910da 0xad415582bb057a) (w 0x29c0064a418cd6 0x1a743408a3e954b 0x21b42a885810c22 0x2a4c1cf8a4114c6)) (q (w 0x290615d8845077a 0xc840c480230185 0x3452880ff02ee 0x191c32d8aa30262) (w 0x3844d086c11472 0x26861e78675073e 0xeec549c24b0ecd 0xba554c369154f))) (q (q (w 0x50c0068a5101c6 0x404098845308ae 0x192c2d9852d0a46 0x114e21480e10c92) (w 0xcac5548aa10d41 0x17744288453142a 0x19d40ce87ef0aa2 0x79c11581d10986)) (q (w 0x8a40f8886903d2 0x186430a8a6b149e 0xe7c33589a10bde 0x67443687ef14d6) (w 0x114e1ee85c70332 0x11ac30c84a10afd 0x298c3bc8a35147e 0x160426184bf14d6)))) (q (q (q (w 0xef4229886d0aa2 0x114e1ee85c71482 0xb8c00680e3142d 0xa4c053850d0a16) (w 0x2a8c0cb8a2d017e 0x6b4028805d00ae 0x20dc52c80e10266 0x13243f7860d042a)) (q (w 0xdec2c084bf0972 0x21141f683b107de 0x2fc53086de817f 0xfbc1f6837f070e) (w 0x21b42a88a75108a 0x171c1de8a4108a6 0x10a44b98856817f 0x2a6c34e42e3881e))) (q (q (w 0x1a0c35043bd8d4a 0x115e372872e88a7 0x19d436046df83b6 0x2fe05f885a92e7) (w 0x232a4d0c4ed1505 0xf145384a158d8e 0x285e3688a150bca 0xc6419082f906c5)) (q (w 0x51401c8226946b 0x17941e24a4180ae 0x29460d78a88949f 0x1d2a52cc6cb1511) (w 0x1e4a3a5c2c10dc6 0xd2418e47938e8a 0x1b0c49a4a6b85f2 0x2a261ec8a3294eb)))))))) (q (q (q (q (q (q (q (w 0x20ea54dc5fd1269 0x1b0c5384a17942e 0xfdc1ce8a1e9543 0x2aae36583490796) (w 0x2ab609a812d0019 0x2abe13f827d0659 0x1a92558c27f065d 0xdfc2294ab384ae)) (q (w 0x2ade0dc8a58956b 0x28d255cc1af14b1 0xec2d44a3583a2 0x2af62fe88709577) (w 0x2afe02e80eb028d 0x29aa560c4a10b49 0x2aea561c6650742 0xec41974abb8072))) (q (q (w 0x2b1e1b883ba958b 0x25b2564c5fd0c59 0x2b2e1a486650742 0x20bc33283a1142d) (w 0x2a7c3c54a17907a 0x2b363a487c6953f 0x2b3e36186c71091 0x2b3c43986cb1095)) (q (w 0x2b462fe86bc959f 0x17f42e684290b5d 0x2b56276845c95a7 0x2a4256bc0670895) (w 0xb40064a9185f2 0x2b6e262844c95b3 0x2b7628f85e503c9 0x6b45418aa50191)))) (q (q (q (w 0x334072814700a2 0x290453d8146819b 0x13b40664a7b80ae 0x3940a3806710a2) (w 0x32a066cabf14ae 0xc84276826f035a 0x14403380e310a2 0x29ec06681450282)) (q (w 0xa9410a82b90fde 0xbe443683ad0cca 0x252456e40cd906e 0x21141a48acb0da2) (w 0x152410a8837019a 0x190a066c86d075a 0x7c40a387910a0e 0xfac197836d043a))) (q (q (w 0xa9c3a383b305e6 0x15c4c945078562 0x1b943358506954b 0x141e55f8a61154a) (w 0x33428388a91089 0x21b43328549075a 0x147c527868c819b 0x21143f783ad0da2)) (q (w 0x3340cc819f033a 0x21ac2a4855110da 0x6411340cd817e 0x39406a850c8a0f) (w 0x1cac0ed8a4081ab 0x22a63a387430dca 0x199452b83ad14f5 0x3544548ab510da))))) (q (q (q (q (w 0xbe40cf8abf060a 0xb420640d5906e 0x21a42e6842908ba 0xc84319863d0b52) (w 0x11dc33283ad0a16 0x133c210886d08ea 0x22a43cb8785156a 0x39442889610dd2)) (q (w 0x19c02b821d01c6 0x3540a2814100a2 0x21ac182883705f2 0x12cc15882a70572) (w 0xb60cf8abf092e 0x1e3432184f90ad9 0xfac197836d03e2 0x22a43d883b305e6))) (q (q (w 0xb43358a6114c6 0x15f42c08497157e 0xc140cf82a70562 0x20dc33e8aaa805b) (w 0x177c34e40d5908a 0xb0445484c10d06 0x130612c8ab28843 0xaa41c88a5314b1)) (q (w 0x108213dc2a504f6 0x1b4453b44218982 0x9ec210886d0da3 0x1f1c2c08845060a) (w 0x298436e874d14c6 0xa9443580d5154a 0xe7c52c40d5957e 0xb442280d50332)))) (q (q (q (w 0x2fc152886b019a 0x1b042fe86d6805b 0x19f454840cd8d76 0x19d42fe85b481ab) (w 0x108636583fa84f7 0x51c11580e31469 0x1e5e09983468e9b 0x1d3610a81370e99)) (q (w 0x22a641d82e10fc9 0xa0c3a1870b0229 0xe41f68ab5148e 0x5140a380cf0452) (w 0x1c2e3008934822b 0x19941d585e51195 0x2906098800c946b 0x6b40708aa31506))) (q (q (w 0x287c31086c094c3 0x298416c82cd12b2 0x12cc08a80610fde 0xdec2a883870b02) (w 0x67c1f783ed0762 0x1b0c45741158cea 0xd1a457c6650c43 0x20dc326810103ce)) (q (w 0x291c3a681450452 0x2a84436474d8762 0x19c4288115148f 0x2fc43586750e9a) (w 0xfb41d883ef06f6 0xb6422802d033e 0x45623b847b1105 0x6bc50f82d707f5)))))) (q (q (q (q (q (w 0xe7c3a6c6cb079e 0x1f142ef4a618cea 0x29844354a638f0e 0x2a0c4fe800c94c3) (w 0x298401649fd89da 0xcec296402d817e 0xe1c49d40bf8d82 0x29de2a8857c94c3)) (q (w 0x16bc32b865d017d 0x19e410a827b0bfa 0x21a421489f90b72 0xb601687bf0b86) (w 0x1d1a05fc1ad13f9 0x16c213dc2a70562 0x28d24fec5ff0412 0xb5c50f4a7b8d86))) (q (q (w 0x1b2c33b83cb1556 0xb6016885a9523 0x16ba551c767077d 0x10a42fe852d0cba) (w 0x14f42934aab8b9a 0x2b2e32b86c09567 0x1b0c51a890f0d75 0x13e42854add8d12)) (q (w 0x1b2c1e28a1e95bf 0xb2c1e28a0c95c3 0x26c2506c6cb05ae 0x17f450685cd0bfa) (w 0xa7c5154ae38d96 0x28d651a8a71126a 0x287a572c1eb0451 0x13e45364ae787b6)))) (q (q (q (w 0x2ba609988bc94db 0x2bae16b82cb04a1 0x14b2576c65b063d 0x20f2577c101081e) (w 0x10942394af18aa2 0x29fe3378a7e95e7 0x9be190826f02ed 0x149257ac38707dd)) (q (w 0x103422f4af78852 0x9422c4af9920a 0xae450d402588c2 0xa6014831c88b3) (w 0x182a50dc56302fd 0x29c449a8afb853e 0x2bf6281800c94e3 0x1ae257fc2f915d1))) (q (q (w 0x30a580c60307b6 0x18c56d4b03814e 0x111c24d857e95b7 0x110c0a24b05896a) (w 0x2b062098ac0960f 0x2c2616982c704a1 0x177c20387770f89 0x1434130801b1617)) (q (w 0xed40fa832e961b 0x7dc1994b0f8cde 0x1d0c3728a951623 0x7c0634b138e8e) (w 0x19d45694b158192 0x2c4e3378b1295a7 0x18dc36085ef0b4d 0x2c5e33386a10cfe))))) (q (q (q (q (w 0x10d258cc3850d3d 0x1c340884b1b8956 0x3ec18e4b1d800e 0x64414e80b2963f) (w 0x1dc00640b38326 0x20c07e815c9643 0xf141ce89c49647 0xa541c849c58d9a)) (q (w 0x19dc1f84b2587fa 0x73436983f18796 0xf2c50389c0964f 0x17f450649c18d9a) (w 0x4842934a078ce6 0x49c2934a0d8a62 0xfc636383f09653 0x572595c4c30afd))) (q (q (w 0x24642944b2d80f6 0x27dc4e64919824e 0x4740ad49f78746 0x1692597c06f0366) (w 0xb92598c5f10826 0xf141fc4b33852a 0x57259bca29166b 0x101a59cc1570082)) (q (w 0x1b0259dc6d90ede 0x1b1c1fc4b3d8d7e 0xf2c1d38b3f8382 0x196c59e4b41903a) (w 0x2d161d183f49687 0x2d1e07c807b02a5 0x324ffc29f13fd 0x325a4c129025e)))) (q (q (q (w 0x19b44404b4b81ee 0x2d3e0248210969b 0x1ba25a8c2a50c29 0x14645a9c1050212) (w 0x1e2a28cc78b08d6 0xa544e64b558e56 0x6bc1e783f90d7a 0x27fc4ac48ed91da)) (q (w 0x2d5e48786bd0d76 0x6e60dc8a3907e9 0x2d2a5acc2bf0c31 0x13041f74b4b81fe) (w 0x7d45244b5b870e 0x2926196833114ce 0x14bc5aec4e90b25 0x14fc2a1850c96bf))) (q (q (w 0x2d86085851c8a87 0x241a46bc35511ad 0x2d8e1ff83f906ee 0x2d96176866b0661) (w 0x5025b3c0811261 0xa840cb4b69833e 0x14bc2c54b6b8d7a 0x92c3d94b6d89d2)) (q (w 0x13be277859096df 0x19cc30284270b5d 0x19cc2fe86b696e3 0x2dd6269858c96e7) (w 0x231a5bbc6010d79 0x2d8c18c48c78cf2 0x2de6344892296c7 0x24b2580c6891601))))))) (q (q (q (q (q (q (w 0x21c0a9492d8366 0xae41f64b7b8366 0x2dfe2f785a496fb 0x149a5c0c1c90b21) (w 0x1ac25c1c5230096 0x1242944b85870a 0x2e1e03181448a53 0x2bee35b8afb0d75)) (q (w 0xcc25c4c19d12bd 0xfd25c5c66b0c76 0x19645c14b8d878a 0xbb43214b8f8c9e) (w 0x2e4e26e858c9723 0x151a5cac2910c55 0x10a42da4b978d1e 0xe1c4ad4b998cf2))) (q (q (w 0x157c0d8858c92b7 0x2e762808b829737 0x231a5cfc2bb0c31 0x2740654ba18a06) (w 0x135431644e789ce 0x2c063618b009747 0x175251ac6c31469 0x3ec0bd4ba5842a)) (q (w 0x79c1144ba78382 0x2eae28085269753 0x8fa231c4e908c5 0x1dc0ad4bad840a) (w 0x1abc2ec861a975f 0x2ece1e5833c9763 0x7f25dac2050685 0x1e6439d4bb78e6e)))) (q (q (q (w 0x19dc19a4bb989a2 0x19dc1ec8346866b 0x5a60b483789777 0x290a5dec6611775) (w 0x9444ac839707a6 0xb3616c82cd1487 0x1494293843115f9 0x33c49d42d98cf2)) (q (w 0xcbc58783330766 0x234e16188d295fb 0x14725dfc67b067d 0x19cc2d74bc189ee) (w 0x120c29f846a9787 0x198e33d8662978b 0x17f42dac6730b69 0x282e26b8a0a978f))) (q (q (w 0x29622dec5bd1661 0x6f45094a59837a 0x1ba2598c6cd1427 0x261a5e4c0e701de) (w 0x36406d4bcb8aa2 0x155c280891a81b7 0x194c36286ba9237 0x13742394bcd8cb2)) (q (w 0x171443744d389a6 0x243c5084bcf8b82 0x2f461ba82509423 0x2f4e35586a704ea) (w 0x7e013801f0471 0x2402013c6751385 0x22429b4901823a 0x2c725eac15302ae))))) (q (q (q (q (w 0xc5417682f1003a 0x14925ebc5090622 0x75a5ecc1270a62 0x1b94395810f08a2) (w 0x1ed25edc7470e86 0xc444f88bc90a8a 0x2f7627b85a10c86 0x154c5efc25f0d49)) (q (w 0x2f24372846b0e8e 0xc4418780ef01ce 0x190c2a2849b17ba 0x27c427b8bc10b42) (w 0xe0c1c28b6e97bb 0x1684321854517ba 0x2dbe4f88bc109ee 0x2f7615084af0c15))) (q (q (w 0x2f861c48bdf061d 0x27dc4efc65b13bd 0xf2c36683f9139a 0x14724fbc67706a2) (w 0x2f8e0878333007a 0x223a5f2c4950845 0x51a447c34b01fa 0x19cc35d406180c2)) (q (w 0x17f4339899697cf 0x17641bd86ae97d3 0x160430d83ef0a92 0xafc26481a117d7) (w 0x2fbe32c852c97db 0x19642934bf18d82 0x2fd61ce83c497e7 0x255a5fbc5df0d3d)))) (q (q (q (w 0x13142c04bf98aa2 0x2e360da8b8c97f7 0x274a5fec43d0af1 0x2cdc5148391078a) (w 0x48c03a815293a7 0x2cde3008ba29453 0x2e8e103842d0b65 0x236a5ffc2ff067d)) (q (w 0xdec48a48db8a6a 0x123c13b85ea922b 0x300e28f8c0182fe 0x14da4d5c5351355) (w 0x30160ab8153011a 0xfda547c54f151d 0x6dc2c74c0786f6 0x302e04681549813))) (q (q (w 0x2672606c40f08bd 0x46c5d04c0f8aa2 0x17942fe8a109743 0x231e29988c69823) (w 0x14aa609c67f0d75 0x1b0c5f44c158a5e 0x2e862998ba097d3 0x2ada47cc6c911f1)) (q (w 0x14bc5ba42e185c2 0x2dd61cf8ba6956f 0x2aaa514c3531451 0x19f448c4aab8cea) (w 0x2d863388b609233 0x2b721f9c6c707e5 0x19cc5714add8cee 0x29c633a8a7095c7)))))) (q (q (q (q (q (w 0x27da4e9c6cb13a5 0x19a45e049f78382 0x2f063388be2974f 0x270257ac2b715e9) (w 0x19dc5ab49c18392 0x33633980cc96af 0x242346c1af0d19 0xba2004c08f0012)) (q (w 0x452047c2e7049a 0x19d451a40918aa6 0xb9e1d3868c822b 0xae22f802b15f1) (w 0x11aa174c5c310d1 0x1ffa346c54b0a9e 0x20ba49bc9cb126e 0x1b1449a49cb8266))) (q (q (w 0x13be36484ee946b 0x163c2c884e90a75 0x2a2633b8a8895f3 0x2f8e1b4836b065d) (w 0x9fc4bfc97f0b4d 0x42c0a14c178502 0x1a243638be69833 0x155c2ae847297cf)) (q (w 0x9d45e98a1e9837 0x233435389350c06 0x3076344870b1836 0x20f260fc63d0a19) (w 0x3086416880b13d6 0x2c7a611c63f0625 0x106c49c4b1f86b2 0x2d365a68517020a)))) (q (q (q (w 0x1d44612c7a70ad5 0x19b420a851c984f 0x19d4280852c8cdb 0x30ae0d581969853) (w 0x30b6235854d0a15 0xcca617c6e91676 0x142a618c10d05ea 0x29824b4c55312d2)) (q (w 0x143428586a10036 0x30ce14385fa94c3 0x30d636c86fb01e1 0x112a61bc3591809) (w 0x253e208894f092e 0x134261cc25503b5 0x76a61dc2b50566 0x39436f4c3d8e4e))) (q (q (w 0x50c12a80eb01da 0x1b7e0338229044e 0x55a596c0fd1659 0x21aa61fc11b01ea) (w 0x19ac41948f591ea 0x181c3604c418cd2 0x19cc4de85b69887 0x13242628854988b)) (q (w 0x4340878c34898b 0x10145164c478216 0x1a6c2ed850d0a22 0x312e33a852c9893) (w 0x3136271855f0b21 0x313e1e4834f0679 0x314613e82870c31 0x296a629c3cf0d75))))) (q (q (q (q (w 0x3156309861904b2 0x26e262bc3870d41 0x9cc5e849b987b6 0x23640bc817b053a) (w 0xe408942738326 0x149214ec331065e 0x270a46cc0410086 0x108a4e1c6790852)) (q (w 0x31663748bd18f0a 0x11ca356c2ef0d59 0x2a2262dc4e509b6 0x11e42be4c5d8d8a) (w 0x1cec0fc4c5f8afe 0xd4c41e4c618dca 0x224c1a14c639016 0x319e36c86ec98cb))) (q (q (w 0x56a22bc45703ad 0x1862634c1bf010e 0x1ecc3214c6b8986 0x31b62ad84728f67) (w 0xecc13d4c6f8ac6 0x2502638c3eb07de 0x18fc2d34c738986 0x17442d84c758666)) (q (w 0x5fa63bc65f0caa 0x16d213bc27704ea 0xd345004c7992de 0x49446c81549403) (w 0x49c1a8834098f7 0x115a63ec6610ca6 0x31fe18783110032 0x1e32640c3571645)))) (q (q (q (w 0x320e20a84171792 0x30d2642c34b12d9 0x159c3c54c87819e 0x7fc4a34c898ad2) (w 0x1b02645c33d0faa 0x100c49c4c8d921e 0x2ed633d8bb4991f 0xbb4338810b0661)) (q (w 0x16c402685ae9923 0x1e2c3bf84229927 0x325609383428eff 0x325e0ad80d902b9) (w 0x160264cc1f11289 0x3b40a14c9b8992 0x327e2ee88e0993b 0xd02650c1f10451))) (q (q (w 0x1ae25a7c33f169e 0x19045b04ca38ce6 0x43428d4ca58666 0x32a6093815a994f) (w 0x32ae07c80f30019 0x54a656c1bf02aa 0xe0c3a44caf8242 0x193419f4cb186fa)) (q (w 0x32d60ea822a9967 0x2742633cc6700d5 0xfb24e8c41f021e 0x45c5bd4cb7833e) (w 0x1cac3a14cb981e6 0x1a042a6869c9977 0x19dc1ec86ba997b 0x33060908524997f))))))))) (q (q (q (q (q (q (q (q (w 0x14a2661c0670455 0x1d243e74529809a 0x331e0268434998b 0x25f2664c5f311c1) (w 0x276c16c4ccb8aa2 0x10d24edc1b70242 0x17c54a4047808e 0x333e0818140999b)) (q (w 0x295a668c54d15bd 0x1e4c2684cd385e2 0x3356076891e8f27 0x163266bc52f0b19) (w 0x7bc4b04cd989d6 0xaec1f44cdb8e86 0x1a0429f869c99bb 0x27c409c895699bf))) (q (q (w 0x338e1d886bc99c3 0xfa21a2c34b0689 0x339e1c38ce5856e 0xdca674c2590c25) (w 0x153c2c04ceb82be 0xdf415688e099db 0xdc01a8ca499df 0xdbc0b04ca58216)) (q (w 0x33c639f873486df 0x1af2679c4790c35 0x33c40fc4cf58d9a 0x33de27b896899e3) (w 0x169a67cc0fb186d 0x7c46184cfb8c6e 0x33fe032844a99fb 0x2512680c10f12c1)))) (q (q (q (w 0x169a681c3e9042e 0xc3a682c2830516 0xa72683c945042e 0x10142884a5594aa) (w 0x342e220850a9a13 0x302a5bec1a116f9 0x79c4a24d0d8a66 0x3bc4b04d0f8762)) (q (w 0x15c08481429a23 0x345601e82289a27 0x186268bc423006e 0x1f6a68cc4a1092e) (w 0xec6434d1b8336 0x13dc33489f10a2e 0x347e24d851c9a3b 0x1b145194d219102))) (q (q (w 0xda412d87469a47 0x8a411586e50506 0x4ec08483ed07de 0x96c1f74d258272) (w 0x8a4112813f03b6 0x34a659d850a9a4f 0x22dc30a847b178a 0x1ba43978d270b46)) (q (w 0x147468c841f0dca 0x13dc3348d251102 0x22de15d80e501d6 0x2d4c374841f0a39) (w 0x2442ed861a978b 0x101c29f8ade9a4f 0x2e9a695c77908d6 0x7cc20f82290066))))) (q (q (q (q (w 0x11414c82109a5b 0x6c45dd83d9032e 0x1de42038c2c9a5f 0x34c62a08642985b) (w 0x1d4e3a987a30aa9 0x32425680a70871 0x1e942aa4d3388ba 0x147428b8b530a86)) (q (w 0x13dc286850f08fa 0x34de23485549a6b 0x1ba428e80571a29 0x1a043504d1596a6) (w 0x1e2a69dc54d1a73 0x317c2be84950a96 0x13dc334857f0a2e 0x34f61da8a4898bf))) (q (q (w 0xf2419e82a51751 0x212c1a4839f151a 0x2a3642581af107a 0x22bc3578a871091) (w 0x20ba543c6650d12 0x134a5d4c84318ba 0x1b340c9859102ce 0x9f40fe4d3f837a)) (q (w 0x11ca6a0c2270456 0x35162ac8d438abe 0x29ac41a868913dd 0x27be33283ad1752) (w 0x34d43ce849b0e89 0x143c23e85430aaa 0x1a32535c4f70a1a 0x15cc2b4814116a6)))) (q (q (q (w 0x50a69ac4f70a1a 0x2d4c3748d4780ae 0x352e2b389ee9a93 0x14746a6c03d044d) (w 0x2f9a6a7c10900ae 0x1e742aa4be7879e 0x76c12382f69aa3 0x1cbc2a08d410c86)) (q (w 0x19c20885190e6a 0x2cec36e86e50f1a 0x424082810b16a6 0x2eea17bc47d0a2e) (w 0x355641b8d5385f2 0x746abc22703ce 0x356620a8b3b002a 0x1e7c3c18d370845))) (q (q (w 0x35040cf87350e76 0x101400a801d157e 0xc1434a8d5905ee 0x42c08084f70a2e) (w 0x356623e8109020a 0x1ef45fbc68317ed 0x356e2a6874511c2 0xac46ad8d531079)) (q (w 0xf940f381ed0576 0x7455f82270456 0x105420d8b3b002a 0x1a0c34f4d5d88fa) (w 0x1cfc23485551abf 0x1ee43c185df0846 0x1cec15d82b10f3e 0x67c1f2827d0e6a)))))) (q (q (q (q (q (w 0x2afc1138d410456 0xbdc2028015003a 0x11f44228d591aba 0x145c182850d0a1e) (w 0x42c08084f70cd2 0x35664f88109020a 0x76c114824503f9 0xf9a6aecd411872)) (q (w 0x91c122825b077e 0x355c1f3cc3903b6 0x1b943b1872f108a 0x3ac09c813b0dba) (w 0x42c08083051ab2 0x355e4f88109020a 0x14346acc5491161 0x105459d4d6189ee))) (q (q (w 0x145c084810505ee 0xd2441a42f788fa 0x358e1fd83f50d9a 0x15446b2c3cf073e) (w 0x35026b3c3dd151a 0xa946b34d698e7a 0x7455f822b0332 0x143c6b082f7002a)) (q (w 0x42c08083050a1a 0x358627b866913e2 0x2cec23b857b13dd 0x10541ee8d590a16) (w 0x1cd4372872f1aba 0x19a428b83050dba 0xb8441d49ef89ee 0xd242d187e50c2e)))) (q (q (q (w 0x30e418c8229017a 0x358a6acc30503a2 0xa9405280b714a6 0x3564113822b04fa) (w 0x12042bd83cf073e 0x154c285847708fe 0x106c4f78a8d185e 0x1cd43978d5d082a)) (q (w 0x4ec36e86e50dee 0x358407180eb0272 0x4140848d5707ba 0x27c428b81010216) (w 0x27be18284f70cd2 0x2cec56b849708d5 0x355e28a810516a6 0x20bc42182f91a5d))) (q (q (w 0x1d146ad8d509ab3 0x79c0808d549aa3 0x356e5d4884a9aab 0x74113810b1aa9) (w 0x344c23e8d57002a 0x13dc286850f0a86 0x354c4174d5593de 0x19c02e89409aa7)) (q (w 0x355428e81430936 0x1434287854308fa 0x35564f784f70cd2 0xac45fbc37f17ed) (w 0x354c45b8d2504f6 0x155425085ab03ce 0x1ba40808c891a56 0x1b643ce87c512c2))))) (q (q (q (q (w 0x1b943978d5d0cd2 0x3ac07286dd0e6a 0x14fc182810b0212 0x145409d85090892) (w 0x11942a7856a916f 0x1e9c4f7853f116e 0x355407580e50dba 0xaec26848b78212)) (q (w 0x35641f3822b0572 0x322459d846915ae 0x258428a81011aae 0x35742cc87950ec6) (w 0x1b7439a86e50e5e 0xf9e182810b0212 0x42456bc6dd1849 0x354e544882e984b))) (q (q (w 0x119c23b85811849 0x22dc28583e708ca 0x39407589ef09ee 0xf9e6aa813b0272) (w 0xc6430b83491151 0x2f40e881db04be 0x5fc15280930456 0x12841cf81af1aca)) (q (w 0x152429f846b092e 0x96c35148a9860a 0xa9411581db04be 0x352c54681af1aca) (w 0x22a42858d570a8a 0x40418284f71912 0x22a61ee81090216 0x15aa45bc47f0a15)))) (q (q (q (w 0x1602546c46708ca 0x2a34346850b08ee 0x1cbc1f388a908ca 0x1b9437489610f4e) (w 0x38c4f784f70dba 0x4e408480e501d6 0x353a1f3cd550276 0x1cc468a86e91872)) (q (w 0x22a43d8856a9153 0x126c18280eb01ca 0x13dc33483e70a3a 0x1a346aa89ef0a7e) (w 0x22a44f7851d0936 0x355407580e507ce 0x309633484f7060a 0x357268ac6870c85))) (q (q (w 0x1b7437287350e5e 0x19c20a84171a97 0x126c2b584671a56 0x39445487b10a3a) (w 0x356633484f701d6 0xc7c351866510d9 0x8ac0e8825f04b6 0xbac179874704f6)) (q (w 0x1b9436f864303d2 0x19c20a84170f1a 0x15ac23385451a56 0x21146ac832506c6) (w 0x147424d80e3026e 0xf9c45487b113de 0xc146aa80eb01ca 0x356627b8c250cd2))))))) (q (q (q (q (q (q (w 0xe2c12d82570455 0x30e468b4d618d06 0x1b64396841f1a9e 0x22a43c287550eb6) (w 0x19c23b84068eb7 0x21140cf81450b02 0xf9c45487791ab2 0xc146aa80eb01ca)) (q (w 0x13dc612850b0cd2 0x126c29f856a984b 0x39445487b10a3a 0x19a427b830501d6) (w 0x101c233856a9a9f 0x1ec43bc851d0936 0x142c33483051152 0x97405c4d5989ee))) (q (q (w 0xbcc3a382b30456 0x2942b585450c86 0x1cbc0d48d5d03d2 0x1b7c37b871d0e6a) (w 0x5143c686dd0dca 0x19c20a843d082e 0x126c6a7850b1ab2 0x39445487b10a3a)) (q (w 0x19a427b830501d6 0x22c441e46df87ba 0x7241e589ec9a9f 0x20dc430839f0692) (w 0x89c61c822893db 0xaac26083bc9ab3 0x100c2354d638c36 0x9ac30f8b329acb)))) (q (q (q (w 0x28541fd86bd05ce 0x6bc1e786650d8e 0x3582173c39f10da 0x160434e86a5027e) (w 0x1d6c23b847f05ce 0x22a43bc851d080e 0x35941ee8669060a 0x1b7c2b3868d0a16)) (q (w 0x147424d88a9184a 0x355407580e507ce 0xc1427b866913de 0x542208b3a87cf) (w 0x5422089408c3f 0x1b7e28e81430936 0x15cc3adc015028d 0x13dc287850d1a6a))) (q (q (w 0x63e0b2818e93df 0x11f444085430dbd 0x2cce27b850d0a1e 0xeea56bc49b15ad) (w 0x1d8c3ae838b048a 0x205a3aec6dd0dca 0x247441b43e787ce 0x211413d89b303ce)) (q (w 0x150432182eb05de 0x35243d281010aaa 0x2cec20a86e50f22 0x11f428b8109020a) (w 0x143c28682f70216 0x309633484f713e2 0x1044612854d0a31 0x27c408481051676))))) (q (q (q (q (w 0x143c23e86690a2e 0x2092612c4f70a1a 0x34d640f882d18ba 0x20ba526ca4d0719) (w 0x13bc4154d499176 0xf9418a88250fc6 0x79c6a4819b0576 0x2afc113822b0332)) (q (w 0x15246128015003a 0x40427b850d0a1e 0x20aa612c9f10216 0x1aec69286c90576) (w 0x22f432a865b07b2 0x3ac410881f104a 0x4041b28c2501da 0xf9c4f881050216))) (q (q (w 0xa1405c4c25826e 0xbbc3a382a90452 0x2540d485410c86 0x1e446a081d30aaa) (w 0x2cec0a38415087a 0xf7408582f70c3e 0x1c745a987a50dca 0x1b6437986dd0e6a)) (q (w 0x4243348517020a 0x1434287847d13e2 0x104428c428589ee 0x11f4142854d1676) (w 0x424082850d0a1e 0x13dc334851713e2 0x314c32d8bba850b 0x35640f386cd0cee)))) (q (q (q (w 0x3b409d881f104a 0x404372872f050a 0x27c408481050216 0x208c1e48d3e850b) (w 0x27c4080881f104a 0x19dc1a342f78a92 0xf3c1fa83610a33 0x263c18a82eb06f6)) (q (w 0x8ac0f382a505ee 0x664202801d044e 0x17455f850d0a1e 0x42c612828501d6) (w 0xf9c27b89f10202 0x355c36f4285826e 0x143c23e85431a26 0xa1433484f70a1a))) (q (q (w 0x1d341d18a1e85ef 0x1d3607688268dbf 0x209a17bc3e705ee 0x16946a04c2587ce) (w 0x238439f84a10e6a 0x344e113822b04fa 0xc5431f82ef04ae 0x14541158c25131e)) (q (w 0x30640a1847d003a 0x174286850f0a86 0xa1417b800101d6 0x2cea142c4f70cd2) (w 0x104423542f788ee 0x4240828b531676 0x95c13e8a4c984b 0xc54113822b05de)))))) (q (q (q (q (q (w 0x67c612801d131e 0x153c2a8861f028e 0x3b4286850f0a96 0x145c0828109104e) (w 0x309627b866913e2 0xd82692c19f0b01 0xe9c36383f91512 0x1f8a6a4c3cf035e)) (q (w 0x20ac1bd819d05c2 0x20b46b186a50b02 0x11fc69288211a92 0x11ac346850b08ee) (w 0x27bc07580e51152 0x159c2b484f70cd2 0xa141f38137184a 0xb8407689ee85c3))) (q (q (w 0xa161f38285184a 0x1b145bc42e1902e 0x1fe4401880b07cf 0x309662e87fa9153) (w 0x20d26a4c6c915f1 0xd345044d5593d6 0x23243628c089aaf 0x35860db88da9813)) (q (w 0x35843e8848b1241 0x1b1434486a70a6a 0x21543398a9a9acf 0x2a6e3628d6710a6) (w 0x35826b3c9eb1061 0xea45124d618d92 0x20fc6b088489ad7 0x17f46268a209adb)))) (q (q (q (w 0x358442981c30ce6 0xf3c69f4a218d92 0x35c63ff88031adf 0x289607d839f1449) (w 0x244c5124d7386ae 0x3572512c3dd06ae 0x1d143c587270e6e 0x34fc29d858e9aeb)) (q (w 0x3ec1a6890c9a7f 0x190c1948d589aef 0x1c9c39e8d5c9af3 0x34d26bdc5970f1a) (w 0x2cec0868c2107ce 0x34d46aa847d0076 0xec23e8b3b021a 0x190c2a08d749afb))) (q (q (w 0x35d66a580d31af6 0x1e3439785411af1 0x1ba4372846b1af3 0x110420a8d75021a) (w 0x11f427b8d7d0822 0x30244254d7d8076 0xd3448e4c099086 0x190c1758837123b)) (q (w 0x35a43c64d7f8a82 0x15526b4c2270b42 0x106c6a087350f3e 0x13dc6b48d7f0ea6) (w 0x89c0f3803b0202 0xaec3328a9a8f3f 0x215c6b088729537 0x7c443082bb1536))))) (q (q (q (q (w 0x89c60488270f3e 0x101400a801d0456 0x11f42a489f11afa 0x1e7e27b86690a2e) (w 0x91414181db0449 0x1a6413d83e9077e 0x165c39886430d06 0x1dbc3bc87770ec2)) (q (w 0x2cec203841b01a6 0x2a6e01d847d1282 0x1534470837f1aa1 0x35461bf8d5e9813) (w 0x2fde3dc8bf70e7d 0x302420d8d410e6a 0x89c13e82b10576 0x11f400a801d0456))) (q (q (w 0x110420a8d749ad3 0x21146b48a9b0822 0xec23e84f70cd2 0x741134a9b8a9a) (w 0x187c20a81f11676 0x127450e86189afb 0x35b46b0892d092a 0x210c41f88c90efe)) (q (w 0x10142088938943b 0x208407d8a1c9273 0x24b629a892c943b 0x288442a8a0501f6) (w 0x28844154a058202 0x28745cf8861140a 0x124c24a849d0456 0x24e459d877f003a)))) (q (q (q (w 0x2a6c086861f1afa 0x1524080879f0a9a 0xec286850f08fa 0x27c427b86690a2e) (w 0x13323cfc2e1100a 0x1b946bc44cd857a 0x13dc20289390dd2 0xec0868d7d0c3e)) (q (w 0x26a46a74a0588fa 0x28861a88bb2943b 0xffa50eca1d103e 0x23ba369c3a10da6) (w 0x219a54dc3570d9a 0x27025d9ca9b1162 0x27b4412881f06a2 0xffc5fa83fc9383))) (q (q (w 0x20946b7882293db 0x27045028a25944a 0x19a428b85490202 0x20143cf89f109ee) (w 0x13dc286850f05c2 0x212c6bb882e8f3f 0x106c0f688e097eb 0x2ede5db87429a9f)) (q (w 0x2a1a6b0c9eb1075 0x190a543c84b075a 0xc0884d6d86da 0x1c4634689410e22) (w 0x10442208a051ae9 0x11f427b8875080a 0x11f43884a058076 0x35dc41b47118a96)))))))) (q (q (q (q (q (q (q (w 0x23ea6bac5511842 0x21b43448d798d86 0x12745cf8d7f90d6 0x4346be877f092a) (w 0xec23e85491aea 0x211441385510a96 0x145c1708a05100a 0x28164f884f70cd2)) (q (w 0x29a26b9c1c11ae5 0x1f0c3904a6986a2 0x1c8630981a30bc2 0x201441385491ae5) (w 0x143c3cf82e1140a 0x1ff23cfc4f70a1a 0xf1c12847c397ea 0x141a1e3c3410782))) (q (q (w 0x6411545078022 0x11344644a058022 0x210c2c8858f0966 0x29c037804e9193) (w 0x232436484590fce 0x89c0b181e7001a 0x4400c8a0504e6 0x1ff40db8d1d001e)) (q (w 0x14242a480e31086 0x19a428b840f0202 0x248a22cc9f109ee 0x232634488350d8a) (w 0x232448ec2f91239 0x13ba491c6951152 0x1f7c4048bf5838e 0x247441e4d759006)))) (q (q (q (w 0x24760f3891c9afb 0x1e4e20887930899 0x70c36488db1062 0x153448e88351076) (w 0x248c6ba8d7d0aa6 0x89c15c82bb03ce 0x34740088019140a 0x27c408085090a92)) (q (w 0x247627b86690a2e 0x2192491c1b709dd 0x19941d688cd115e 0x1fd449188729afb) (w 0x13bc3f44d8190ce 0x21526c1c6c911b6 0x70c6c187f3125a 0x17345e34d858202))) (q (q (w 0x218c432884f178f 0x154c2a687931b0a 0x7c46be8d751b02 0x89c15c82bb03ce) (w 0x34740088019140a 0x27c4284854901c6 0x13dc3348517081e 0xb8422c8793923a)) (q (w 0x35e44044d7d8f3e 0x14d442b4d798d12 0x361e15487429b03 0x1b4e1ab81cd0da5) (w 0x54c0f18b210a6d 0x1b4c0da8b8d02ae 0xd5c18e82fd0632 0xc5217ec6650742))))) (q (q (q (q (w 0xc52369c1d30706 0x352a590c1d304ae 0x10546a04b8d8036 0x2ec6334d4b8882) (w 0x11046c0815a9b13 0xa940f3822900a2 0xd441e483f5067a 0xf74405883d1146)) (q (w 0x362e053804e9b03 0x35023e1c7c31041 0x89c3a18d4f0e6e 0x21dc43a89409a9f) (w 0x20b46b9880a90eb 0x21ac60887ae9b1b 0x185a608c83710d2 0x363e1558229050e))) (q (q (w 0x21826c8cd4b1675 0x365641b8d9398ba 0x2c726cbc4e308e5 0x2c726ccc03b03aa) (w 0x1b9c0884d9b8076 0x366c00a822b04f6 0xec6cc831305de 0x366e33b8a689b33)) (q (w 0x304441e880b1096 0xbbc3a18d8f159e 0x153432185e105d6 0x24e421e87910a82) (w 0x187c59d87c7082a 0x74c37489610dca 0x11f42a484f703aa 0x1b7439a8d909823)))) (q (q (q (w 0xec286850f08fa 0x27c427b86690a2e 0x1d542a6838c9b1f 0x2c8413e86e31a9e) (w 0x363c00a82270456 0x3044189831505de 0x143c23e81011b32 0x19a428b803b0a1a)) (q (w 0x21b23aac9f109ee 0x363e1c28c119b2a 0x1d143ba8411080d 0x11f42aa879d0f46) (w 0x10543c387908f47 0x106c2cb4d918822 0x364420389410ede 0x11f43d186990c86))) (q (q (w 0x1ac26580ba9b3b 0x212a05dc2290c2a 0x15346ca88671b02 0x36061bd84f71b3a) (w 0x10446c887871a29 0xc446c78d809b3f 0x4043aa800305e2 0x19a428b850d0a1e)) (q (w 0xb843cf89f109ee 0x36061d3882e8eab 0x1d0a6c7c35102ad 0x17826d0c2b50556) (w 0x15343c54da38906 0xacc6c34da58aa6 0x361e2b088608567 0x210a6d3c561109d)))))) (q (q (q (q (q (w 0x27dc4224da98ac2 0x36ae41b8861100a 0xacc13e8c67044d 0x209a6d6c9610e86) (w 0x11045c64d7d9afa 0x28744544b8d882a 0x27046b84a1d8f86 0x34de2328d369383)) (q (w 0xec6d7c0ef1639 0x33c6d74db1819e 0x132c05b82c09b5f 0x132c26686128997) (w 0x13366c482288997 0x36265188dad0449 0x95c32185a10449 0x145a6d9c38d0f6a))) (q (q (w 0x36c627b86691b62 0xe246d94db593e2 0x36ce4b087591b12 0x36d63aa82e11b69) (w 0xae415d84791771 0x64502844d1a82 0x2e342858d1d0022 0x2ee627b8411082a)) (q (w 0x1fe4411892d0fc5 0x142c15c891d104a 0x2ee468e801b140a 0x33c08080e305c2) (w 0x19a428b803b0eaa 0x24766da89f109ee 0x24b605b86130581 0x1054235873d03f9)))) (q (q (q (w 0x15344e081fd8822 0x152422c8a1d0aa6 0x89c28581e704fa 0x4400d8019140a) (w 0x4043aa82e11a3a 0x13dc33485170076 0x1d5648e8db513e2 0x11f449c87911a61)) (q (w 0x13dc176850d0a1e 0x113248ec4150cd2 0x11e44e0c9450432 0x15043da85550766) (w 0xbb427b8c830c86 0x1d0a50ec5090f4a 0x34c61128bb983d2 0xed40f488d50519))) (q (q (w 0x24e43428bdb04f6 0x320c28586430806 0x10542fb891d143a 0x1b9433484f70822) (w 0x74c17686e90f9e 0x143c23e8b3a9a83 0x7c457e4db58a1a 0x119469b8d2895fb)) (q (w 0x36de1b687b49a53 0x36841124db98a82 0x7a41124dbb97c6 0x3bc0ea88dc9b7b) (w 0x13dc48e8db49b7f 0x291248ecdbf0dca 0xaec28583e90882 0x19a46a0830d143a))))) (q (q (q (q (w 0x24746df86e909ee 0x34c250ec10d021e 0xc3c1c1837d04f6 0x22dc2354a4585da) (w 0x287469d8da50d4a 0x1ba427b8a45061a 0x24746df86e512c2 0x22de208810d021e)) (q (w 0x270250ec2191289 0x15543da847906e2 0x15063d285090a82 0x7a44a2827f0451) (w 0x100c235868517b6 0x74c2a0850b0882 0x150620882ed09ee 0x142c12b84410455))) (q (q (w 0xc3c1b68db9071a 0x150617684f70a82 0x36943408d650a15 0xbb464186430a82) (w 0x22dc208875909ee 0x36fc4b086e90cd2 0x1506086810f123a 0x22de37487a51a51)) (q (w 0x133205dc0950175 0x2ec4e0c48508f2 0x1ba43cd88d50516 0x1b7437789610dea) (w 0x190c2ce80ba9a53 0x2f6c05283711382 0x1bd4374879b1a52 0x1b7437789610df2)))) (q (q (q (w 0x132a05dcc5903e2 0x11e449644cb812a 0x190c2ce84cb090a 0x8845ed80a506e2) (w 0x1e6c6d180bb182e 0x1be437a86e90f8e 0x69c62c81f10e9e 0x29205dc9610e3e)) (q (w 0x167430942898512 0x2dc1b882c10c86 0x133460b822117b6 0x2cec23b847f0902) (w 0x2bf40d380bb0a16 0x1d3c38f82ed03a6 0x316464c828903e2 0x258437c84f7116e))) (q (q (w 0x95c5f18dac816f 0x7c405b8225061e 0x13dc17688b718b2 0xdc41da8742816f) (w 0x1e4415c864307d2 0x74c6388afd034a 0x1c7c1768a45070a 0x1a0c5dc84cc8177)) (q (w 0x119424f8643012a 0x1b9462c8be50f22 0x258437a86e90f0a 0x142c23f86a48513) (w 0xb064b08da5185e 0x1a0c4a2827f0e85 0x1e441448643042e 0x74c18682c10836))))))) (q (q (q (q (q (q (w 0x1b944b084f705da 0x36b46c48288890b 0x121418783810712 0x13dc17680bb034e) (w 0x2dc4b0871f0dca 0x19a46df891d0a82 0x2de087810d05c2 0xa264358a2710d1)) (q (w 0x190a242c3dd1af9 0xbf443344cb86e2 0xbf64018843104a 0x145c05b8d1d0f3d) (w 0x27c417084f70cd2 0x18ec34e45418eaa 0x6c242850a8b3b 0x145c05b879f0a82))) (q (q (w 0x13dc3aa89f10cd2 0x6d43668590890b 0x22a4242845905fa 0x38c08082e10a26) (w 0x142c2a48a05054a 0x2dc3cf85410036 0x1d544f886690a2e 0x30ec3a442fd89ee)) (q (w 0x1d4432187950d06 0x36942a6878908d6 0x1134259847905fa 0x6c2858a050822) (w 0x89c19481f103d2 0x1e7c2a080190022 0x1d544f88517016e 0x20aa17ec66909ee)))) (q (q (q (w 0x1f8c6ba88611246 0x152415c82bb0f26 0x11645128d70890b 0x40417082fd090a) (w 0x6c2858549140a 0x145c05b879f0a82 0x13dc3aa89f10cd2 0xc1c1be8d9e816f)) (q (w 0x8ac2bc854b17ae 0xec220843d0806 0x1a3217ec4f70a2e 0x142c183c50f1792) (w 0x27c401d82fd08b3 0x13dc33485170822 0xbc41248d9e85fb 0x100c27b893903fa))) (q (q (w 0x7f4086893883fb 0x20120fec4030076 0x121642288371b1e 0x190c342874303d2) (w 0x320c185819912c2 0x14342bd80e3019e 0x8ac0e981fd0a96 0x1014220843d0452)) (q (w 0x19a428b803b0202 0x10ec29b84f713e2 0x116417e85130ade 0x145c20889f10076) (w 0x2f5a0fec4f70cd2 0xec21e857f07ca 0x104401d84f7060e 0xc1e5fe850a85fb))))) (q (q (q (q (w 0xc4217ec4f705fa 0x24e41788d9f1ada 0x143c22cc4f71b22 0x152c2a7868d1792) (w 0x12122a0c41109ee 0x12160cc80e30202 0x190c0d186850565 0x15ec38e848505da)) (q (w 0x100c49c86dd12c2 0x33c0778c83087a 0xbf42a0850d0a16 0x19a428b803b03fa) (w 0x10ec29b84f713e2 0xc1a0fec5130ade 0x19a428b81fd0aa2 0x165c3d941fd89ee))) (q (q (w 0xc443b7877506fa 0xc1788877080e 0x145c01d8d990e22 0x152c4f884f70cd2) (w 0x247217ec5090a9e 0x27c417e803b021a 0x7f427b86690a2e 0x187c65a42fd8a12)) (q (w 0x21d43c843079676 0x1d7c1c6836d0c86 0xc4c3bc877703a6 0xc17884070622) (w 0xbbc13e8d4e890b 0x36fc5908313044e 0x2cec30f830703aa 0xec28482fd090a)))) (q (q (q (w 0x27c427b86690a2e 0xbf62a7854b03fa 0x21a2183c0cf1639 0x185c4358851178e) (w 0x91c4a28da303ce 0xbb432187b506e2 0x125424e8791060e 0x1f1c372840f10ee)) (q (w 0x19a428b803b019e 0x36e41b88d06890b 0xc1c17686430f6a 0x1a3443b84850f22) (w 0x33c0778bc90dca 0xec2a582fd0a1e 0x27c427b86690a2e 0x259457542fd83fa))) (q (q (w 0x21ac42283a707f6 0x2cec23b8578890b 0x19a428b803b01de 0x27c428680cf03fa) (w 0x2dc17e84f70a16 0x11dc61642fd85c2 0x15e40778bc9092a 0xbf42a8850d0a16)) (q (w 0x27c428b803b03fa 0x2dc17084f70cd2 0xaec6bf882683fb 0x347400880190456) (w 0x2dc2a8854905c2 0x209a17ec1fd0f3e 0x1f0c6c6857b9162 0xd5c0e083fe8d0b)))))) (q (q (q (q (q (w 0x209c422839f100a 0x6411582a5159e 0x15fa37acd1d0022 0x1dfc24a849d0e42) (w 0x1bd415a82bd145e 0x89c28b868503e2 0x400880190456 0xb8427b86691a3a)) (q (w 0x1e7c284854f0a96 0x15442a482fd03fa 0xd5c41340b7816e 0x142c00d8d1c856b) (w 0x1e7c17082fd89ee 0xc6205bc0b703fa 0x1b0c43241fd86ae 0x12cc67f46858d8a))) (q (q (w 0x236c2c887f510ae 0x1162277c6c909de 0x1b0c5444459882e 0x20dc390c86b0deb) (w 0x146402282108e9f 0x1af432d86030bfa 0x101a022c6770d76 0x105c49c47558896)) (q (w 0x12bc36047758806 0x14d45ae4793832e 0xf6402281968f37 0x1d3c4364045823e) (w 0x1ece01b8d4c8f3f 0x147401c8033044d 0x73442247b38f66 0x21244fb883a8f87)))) (q (q (q (w 0x1d4a43ac80910ca 0x11f452d861b0ae2 0x143428785430da6 0x186a46dc2bb1a32) (w 0x250423b891d88fe 0x1d4c2418cf29247 0x11aa496cd190a7e 0x296a48eca3f123a)) (q (w 0xfbc2ba861b08fe 0x2f243d981d3061a 0x236c15d8d19123a 0x27062b3866909ee) (w 0x2f241f7830d0f65 0x2704285868d0ae6 0x13dc46d82bb1a32 0x2dc60888db8cd2))) (q (q (w 0xf2c54249c18f3e 0x20dc4228a258cee 0x296e51885a6944f 0x210a534c65b14d1) (w 0x20ba590c6c70d8a 0x2d7634486c7066a 0x19dc08f8a690d81 0x212c405883d0796)) (q (w 0x15c462a85ef144e 0x17645a84a698a9e 0x36040da8a1507f6 0x1af433b85ef0ff6) (w 0x2d466a983cf150a 0x79c50780510451 0x47c45d8bd502a6 0x202c41e83510382))))) (q (q (q (w 0x14340718a271096 0x15bc2b4856714d2 0xb8427b85131b56 0x27043cf860d016e) (w 0x270658e851c8f3f 0x1e7428e810d0db1 0x1e8e23e85550f46 0x1472507c10d01ad)) (q (w 0x25044b08459021a 0x11f43d185691912 0x36fc286850f0a86 0x13dc1768bc10cd2) (w 0xecc50e844a88b3 0x1ed424d8497116e 0x190c2a287b10ad6 0x29140e98afd0f1a))) (w 0x25843728bc90cd2 0xbb45e0845901ce 0x3d1cdbf09ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(4,900812294652559497),(15,6789194545579405975685),(16,846777897163235461),(18,8560262142083443769477),(19,120411020517574),(20,9002857885867424759941),(21,8560262138234951344264),(22,815204864639705113),(34,9445818433866076258457),(35,1035941177416278159),(48,184665178586120209),(71,1080969475564830864),(72,8389271629),(89,7600779218981177393286),(91,756661918311833641),(93,2476809127838545937523369822992097015985046854969547866116),(95,1085478022927237265),(102,9298285040065083605182),(106,7932969250889076744342),(109,87970930647182),(112,14429888659),(138,139104395911349),(180,9224227824150620029075),(181,137453719216275),(199,855786744276238478),(220,7121298999747664085137),(254,7121289988698641997972),(293,220455974060076),(311,604171565363310549508228858004),(313,8117288053045246214292),(315,1067474069577007252),(317,1819489987478298665),(322,756661917841694745),(324,140749031997542),(334,688330328327469298499432153106),(345,1783457341564592145),(346,106115288473652),(352,309509795678663536281280102404),(358,132503299301521),(364,1040450275608019076),(368,92365956767769),(369,5111739213405475959457847972274201),(371,106115020161148),(372,15435898921),(379,2988696837048477204484),(382,3468402264855359455253),(387,1992356458997481521156),(396,846777897163456660),(401,101167217877125),(406,34088551759894),(410,16779165879),(413,105014636109975),(414,855785096552431766),(418,9076653868811761819798),(439,155037179830299),(455,4575067281746565644332),(456,106115557138606),(459,12685058222),(461,16980091054),(476,174826644299830),(478,37782916774043436552929324),(482,12953575596),(483,74356059178275094828253334),(499,16980385973),(504,1139516820946346144),(505,9334921795542730481829),(528,8892199942722308931744),(551,4401815258965170228012717729169424),(552,4353679326865501896711),(553,68725651243067),(555,1623493642813708484612),(556,37480205681270916938801172),(561,72846340934460285912645768),(565,224306412503116),(578,77380587363609464412176448),(608,68725651152941),(610,1080973868241920017),(613,4353872999243141570610),(614,9500652770468108066127486679072313332726499426308),(617,123709689569481),(627,8892253978219376681096),(631,41875570485078844551189244502350544937),(642,123708011364494),(643,468396903785209861),(652,855784546461073558),(655,1153060608667254972),(658,118761685827734),(660,9076770979996205637767),(661,118761685852295),(672,2515310974021961094220107336818694),(673,6376087572),(701,139102986444852),(715,26106183779),(718,68726725247027),(730,1071984270166769830),(734,4353940564784773193801),(758,77380550699847784445903020),(783,2804224892711754342406),(784,1139544862318362812),(786,9445818464106941382829),(794,238708374114467845),(817,75566866777478066511241399),(822,463918595878494230),(834,141304223629408),(835,1819522427433730106),(838,224306882388046),(854,32989308690457),(856,32989040255001),(862,17181819070),(863,131401304367238),(872,139104395911361),(873,292763115857453076),(876,213856219611140),(877,104464343285907),(878,216055242866692),(879,1153056760711880894),(880,53331817504836),(881,213858904293420),(882,222652312633348),(883,3318039),(884,224851335888900),(885,1098981675520925843),(888,3318025),(890,16980517047),(894,3219733),(895,3252501),(897,3318037),(898,3350805),(899,3186967),(901,1153060609338515663),(903,1153060608666992819),(904,1967624011978229236263960407367686),(905,3186971),(908,3350811),(912,16980041840),(913,3318049),(914,3350817),(916,3219749),(917,3252517),(918,3285285),(920,3350821),(921,3186983),(923,3252519),(924,3285287),(926,3350823),(927,216057927548972),(928,14757656497436332810258),(929,217707194990636),(930,213861052039244),(931,222105241501740),(932,224854020571180),(933,33852284393686771224117264),(934,12079800341),(935,16979460150),(936,216060075294796),(937,4575224926977527496780),(938,802216580480057762345920823300),(939,3219773),(941,310765968152494085),(942,158475367860951619956052639748),(943,3350845),(944,3187007),(949,3350847),(950,106115154387079),(952,3219781),(953,3252549),(954,3320805786572240232466),(955,3318085),(957,3187015),(959,30830929165428868883472390),(960,3285319),(961,3318087),(963,222657145061452),(964,26643054691),(965,217709342736460),(966,27381252195),(967,26374619235),(968,27112816739),(969,9224480036175314419862),(971,9076766462650871070886),(972,3318097),(973,9445818456958035034265),(975,50779459684766898933112873),(977,2515276311398703435640648585617449),(982,3318111),(983,9445872506202152689814),(985,35667148993257142550298631),(986,1837536825943212090),(987,1769982831532654650),(988,3219821),(989,3285359),(991,13422633001),(993,123705863905344),(996,18135842856281025699545094),(997,73751264213560905136504969),(1000,77380587633871627583455436),(1001,32989040254996),(1002,828762948696899734),(1003,72846082639502610793832584),(1004,8486403092793753395252),(1005,508942496181780497),(1006,824242854582960260),(1082,8854941611319703814168),(1083,463924093772251215),(1084,1080990366620786742),(1085,689131017068421254),(1086,84122438606985),(1087,846777897163497605),(1088,64877494984726),(1089,68726725247044),(1090,69823140833611887920095368),(1091,118761685926086),(1092,35667149065308140458000406),(1093,29139205824534),(1094,13221199954),(1095,9334876759545986883717),(1096,113260906021007),(1097,1071984270166614182),(1098,391843406298685460),(1099,17181819091),(1100,531458844581601302),(1101,118761685926038),(1102,118761685926041),(1103,99516071190662),(1104,10268893316),(1105,1134995625105686592),(1106,8302007711854148894856),(1107,833250047998459944),(1108,684615319524114456),(1109,8892186424225972928654),(1110,427891448395448396),(1111,1139543211641372853),(1112,139102986444981),(1113,1013430876934512800),(1114,12819316908),(1115,307038146988066911317731098628),(1116,977365238222078024),(1117,101167352037526),(1118,101167352135830),(1119,833250047998476328),(1120,833201119059836952),(1121,7932955736791659724950),(1122,58035228545009892223819799),(1123,8523364151435908554902),(1124,1139510773430353974),(1125,1153060609204256956),(1126,1139544861244620988),(1127,837769048171552933),(1128,9113790554088039424148),(1129,106115355779241),(1130,531454995955310607),(1131,77380144655277889508679840),(1132,118761685328007),(1133,2515298596737336034732042275430441),(1134,30240126828564),(1135,42041906573270440252408935167459459104),(1136,3320765255823988736044),(1137,132507191689388),(1138,1139511873076895891),(1139,968384434159108228),(1140,6936804533563641110676),(1141,9076626847213796114495),(1142,17181450424),(1143,1153027619828400281),(1144,855785096552530070),(1145,7010591510957722353799),(1146,16107765865),(1147,140753999143102),(1148,1085491220020134095),(1149,1153060609606779061),(1150,1139543212782248119),(1151,105007722922016),(1152,972861642084778119),(1153,833250047327371304),(1154,8560262140434176327816),(1155,105015844151461),(1156,9445872508950931939516),(1157,1153060609002676412),(1158,1139511873076895892),(1159,12819292332),(1160,6641553030194527731764),(1161,88520954478656),(1162,1153060607592603709),(1163,5839028244),(1164,65289927250955564112724121),(1165,1139534415481462938),(1166,1010193228048634083570570797104),(1167,37387422310420),(1168,1153045214162190489),(1169,279805884270571176111448129540),(1170,118207768879236),(1171,7932928714643804045462),(1172,100615582834820),(1173,9445872482560236716185),(1174,37480869840641306955325488),(1175,7969822186295728988181),(1176,7969822190145161461893),(1177,45633759518740),(1178,140754468913390),(1179,900803498021822473),(1180,222855504012178968680335556614),(1181,2140029502323630850052),(1182,139100905971886),(1183,32989040255012),(1184,3320765255824928448516),(1185,16980336855),(1186,531458844581601318),(1187,100617327853740),(1188,1139511873076895877),(1189,6644334612),(1190,9445818439364708327584),(1191,3837314623934776664072),(1192,9445602264932790042685),(1193,508960090381426720),(1194,633898146676441616215547707565),(1195,6174728212),(1196,16845750444),(1197,563017031214440493),(1198,12953575613),(1199,508960090515308561),(1200,218254266122244),(1201,50581091942420),(1202,104466155307158),(1203,563017029805154357),(1204,68727664689229),(1205,13423386789),(1206,9002857885867559002276),(1207,1040433780048076967),(1208,4169401049959085973512),(1209,137454927143102),(1210,30240126828569),(1211,13422338053),(1212,130300517498972),(1213,563000535318700052),(1214,563000535318700057),(1215,35667370430758767011749926),(1216,68726725246996),(1217,8523296573793340145704),(1218,68725651431484),(1219,68725651308604),(1220,14765744338),(1221,37386952409108),(1222,9002839869819446468756),(1223,29140413874201),(1224,900799097895395409),(1225,247715573369208839),(1226,13826097307),(1227,1153060609338491070),(1228,7674624750318179721352),(1229,7674638263316085088398),(1230,563000534983155732),(1231,72845455256526777146785932),(1232,8892235963820867199109),(1233,62870046267194771252543621),(1234,563017031214342189),(1235,6789122479188066099209),(1236,106115154485398),(1237,68009493773195773224362132),(1238,292766963879641105),(1239,1153045213624377377),(1240,9445818464106941358256),(1241,3837251556495415623705),(1242,4169292949822187552793),(1243,4169432575156477370376),(1244,113811198836890),(1245,8117414164280642797713),(1246,131407143190700),(1247,5192891141994123632034088530215056),(1248,2393539759583294855671400743616516),(1249,1040451924943102153),(1250,68009198656824039009681556),(1251,1153058960070680759),(1252,1126023616330735799),(1253,968379483134885942),(1254,12953559214),(1255,9076694401758298259591),(1256,35667149065317486306836487),(1257,1085473625417883808),(1258,9445602261634725052576),(1259,9445818456959042052256),(1260,1153045214363582624),(1261,8523409190731656921241),(1262,846777897163456665),(1263,633901169285962898889598427296),(1264,77378373745326616365760657),(1265,1126004373065261234),(1266,869295895434641574),(1267,74356280539203979342659716),(1268,990895284665188500),(1269,12282405017),(1270,9445602261634590834848),(1271,436901396495933460),(1272,6308945942),(1273,1022420481855627428),(1274,4169432575156343152648),(1275,123708011634841),(1276,16106987561),(1277,855780147206471825),(1278,74357830281905344559374511),(1279,9076874545743393079471),(1280,9076622342514455814294),(1281,137455463809135),(1282,468400752277233669),(1283,132506654875825),(1284,828762948898226326),(1285,1071970524258156689),(1286,1108009217821393049),(1287,26297162090371741957390355),(1288,1153060608801169580),(1289,1153045214094958776),(1290,1139544861982597308),(1291,64986478234348858208944182),(1292,4169401060404647960601),(1293,9334975842585475711116),(1295,1153056760711856300),(1296,869295344537772182),(1297,309519165997544756919897989124),(1298,16980123831),(1299,16979066934),(1300,6752269527285920596103),(1301,140753998561452),(1302,373841655125557252),(1303,4169432588350818648072),(1304,31131979875570177766735876),(1305,140754468913342),(1306,139104731644129),(1307,752158315597078564),(1308,106115355779217),(1309,14646962506250328260612),(1310,9334975842585475760268),(1311,1837530776884428881),(1312,118207634620548),(1313,12148129964),(1314,1000375239235944641954280972324),(1315,132505581109372),(1316,2393579367619369442409394106056708),(1317,508942496047636512),(1318,4575080794195117850668),(1319,1139543212782264511),(1320,140750441906352),(1321,12953329680),(1322,2393537277658033766501095275806724),(1323,3173083187703512612868),(1324,1085491218207965360),(1325,19608344260406572436115033634510094340),(1326,59929558360084),(1327,1842002486311985160),(1328,2535603285634363845710905885212678),(1329,4132561614353581309996),(1330,531458844581347347),(1331,531458844581371923),(1333,307044796596655691682904440836),(1334,6510305348),(1335,5963285945831363328468749115490310),(1336,9445872508401847296206),(1337,140754468659263),(1338,139104731668718),(1339,68725987065888),(1340,16980304065),(1341,139104395632813),(1342,105563921317904),(1343,3837386691973973729321),(1344,77380587633871627382005948),(1345,7674750854956036792453),(1346,139104731275454),(1347,544751652403188684672771686464),(1348,17181941943),(1349,16980303936),(1350,192420978090061),(1351,62128917159968),(1352,132504104657077),(1353,175375997321260),(1354,1787959290313760772),(1355,68725986951200),(1356,2361457992901419450412),(1357,1013416031178588313),(1358,7564070390513779482757),(1359,27203708975691972105781252),(1360,139104395911358),(1361,1801474489457229870),(1362,247720521641435143),(1363,288265014660677676),(1364,288265014862004268),(1365,1085494518219350166),(1366,118209782145156),(1367,30239858483222),(1368,4353679326866038972454),(1369,74357203016034098152145046),(1370,68725651284027),(1371,8302025743298712903840),(1372,132504104698032),(1373,4353900032388126400519),(1374,1135039613288546406),(1375,22542136057861),(1376,35667149065323536305479753),(1377,1139516820879220884),(1378,860252403705200678),(1379,1432212305764409390),(1380,9445818460808339390640),(1381,135255903985854),(1382,200664764760108),(1383,141295566585920),(1384,140753663484094),(1385,1085494518957662409),(1386,72846340826363998915141768),(1387,29017724957488105341894660),(1388,108312969494662),(1389,3837359656632179695633),(1390,139104395649205),(1391,6174761028),(1392,135256105033900),(1393,1085494517548261569),(1394,3837138965954975301639),(1395,1153056760711733420),(1396,118209849516210),(1397,132504104681649),(1398,9261364504478491115668),(1399,1108003719926571031),(1400,1135007168165814326),(1401,981902929958609095),(1402,563012080190726176),(1403,1040450275608436886),(1404,77380144799410671985098904),(1405,9445859000902171279566),(1406,19608202186965514929376545890013069316),(1407,118209849516213),(1408,139104731668655),(1409,6493974569610130817159),(1410,3837359659931050475552),(1411,2988701341748555882518),(1412,132503634845865),(1413,33853944681730844303654916),(1414,277331515423079926740690706493),(1415,463906499438460975),(1416,4353895502396998729735),(1417,2089231806845254059076751080964100),(1418,7674638256168252850309),(1419,609123927916993239555825434662),(1420,563017030878896181),(1421,1076486768202145926),(1422,1992356458997280194564),(1423,9002857884217955917977),(1424,141304223498304),(1425,65289410679069454651039877),(1426,633897540553135675138825953440),(1427,9335065917328413089945),(1428,9076770979996205768857),(1429,508960090515644448),(1430,65288783476248604302254213),(1431,972878684850626695),(1432,123709488111800),(1433,531472586463428628),(1434,9445602263833815384224),(1435,9445818460806728720560),(1436,7969822190145161560199),(1437,2804229396311381688324),(1438,9224480026826378436742),(1439,9334921800491338236057),(1440,58337460022476083848773672),(1441,9076653866610255323270),(1442,7121298997547969650848),(1443,6789122479188201316485),(1444,12282159236),(1445,12147925126),(1446,19608202258776616674080447321509773316),(1447,609136019573626447386241253544),(1448,633901773674725397950705877016),(1449,1842020078028251140),(1450,161084493905996),(1451,1153022671958982828),(1452,4169459613797343305745),(1453,563000535318634528),(1454,1157564208427565110),(1455,9445818456958974894240),(1456,391858252256043033),(1457,633883637721715640168799756436),(1458,34088551882774),(1459,7969822195093433688197),(1460,436884899660742676),(1461,1153025969956847766),(1462,9445818456959310553289),(1463,160630392761859270800758842032052452376582),(1464,1044962122311262409),(1465,140754267545831),(1466,990898033041555609),(1467,140753663287486),(1468,140754468741301),(1469,6789163011584847675537),(1470,436884902143926289),(1471,8818075149170713051206),(1472,1153045214430625985),(1473,1108004270019068039),(1474,562985691240636441),(1475,328780366661992465),(1476,508960090515251217),(1477,67624126308374),(1478,141571921474356271168995001462617060556806),(1479,138003206561927),(1480,4501537032622733451317),(1481,8302025743848334500000),(1482,77380144857966262831538351),(1483,120960977617050),(1484,8781695141207319584934),(1485,123709555343565),(1486,1108005919353659527),(1487,4169459613797343305769),(1488,1040449724912705683),(1489,74357498236005667703169159),(1490,128108541313065),(1491,5839044630),(1492,1139516265283977270),(1493,1108005919353659542),(1494,70126220762173494038659208),(1495,65289410679057909309161607),(1496,5132068673496107718019775329861680),(1497,66498041337265356341739616),(1498,8523224525002509721750),(1499,30829748465705265861550086),(1501,100617260679318),(1502,116010759012502),(1503,8523251547150365376678),(1504,391858251249369095),(1505,1071984270166999238),(1506,1012670619247540833861540921348),(1507,1085494517279801510),(1508,224853684822022),(1509,68725986852924),(1510,139103322136766),(1511,131956831232073),(1512,15053002574194771812358),(1513,77380587633871626241040558),(1514,554661821920322225003855773841),(1515,28110071226967416541208582),(1516,1013428126947401881),(1517,19607877651080695952663447735000776708),(1518,131957436235919),(1519,563000534983090213),(1520,563000534513369133),(1521,531458295094239270),(1522,12027736547755672788998),(1523,16980435137),(1524,139104396042430),(1525,42041906573247772561218232999414726688),(1526,626473226744648405331644784657),(1527,1130538760830238870),(1528,9076870059187202670742),(1529,1130538760897486998),(1530,132506252443793),(1531,118781573967600687872589868),(1532,68725987008532),(1533,436899746289025041),(1535,9076653871010986516646),(1536,8855504629451168415892),(1537,77380587588822433680064660),(1538,554661821920362761248994148500),(1539,9445602264933327044669),(1540,2535578528042909844646350723334188),(1541,65289410611503914898604180),(1542,8560262138234817019975),(1543,563003283762225172),(1544,8322285622),(1545,140753998692475),(1546,123709488177287),(1547,35667149065299893718212646),(1548,391843405828882440),(1549,139103322218702),(1550,9445872511701321916641),(1551,6644531220),(1552,1134975279442591768),(1553,54429382639636),(1554,1139534410983850008),(1555,432397797070323788),(1556,120410953269398),(1557,104463873523854),(1559,309509795678681557276859351044),(1560,531472588476825619),(1561,1648378493358686247),(1562,1918569481602930360324),(1563,554661821809682296806736838804),(1564,1315079681783144452),(1566,1747425245675167748),(1567,65289927187903518518485139),(1568,14362787959),(1569,1126035162276544687),(1570,8523413684433733386406),(1571,3209981195393813356548),(1572,309519165997490710974851874822),(1573,118211594469526),(1574,1153054010859167904),(1575,869295344739205270),(1576,508963937866604583),(1577,140754267586753),(1578,307043285955930541509908742220),(1579,563017029805154349),(1580,30830486416546749686530052),(1581,123709689569425),(1582,16980385975),(1583,1783478785061609504),(1584,30829305680793252013326340),(1585,9297992271997732044824),(1586,609138438975003848568770707606),(1587,21761550277852453192908804),(1588,7969822195092963901585),(1589,4169459613798484222000),(1590,139103053660364),(1591,16980353230),(1592,14905261978522136944672),(1593,279803768650400364608279322628),(1594,35667370430758766541848598),(1595,8781690621112601616550),(1596,71939646596761015184359593),(1597,7969961801733610045575),(1598,7933050317332106633369),(1599,18135842874295424141901830),(1600,65289410719601851297374341),(1601,3652847179899012030485),(1602,9002857885317668872356),(1603,1918569482702643314692),(1604,1783478785128718412),(1605,7010591510957923836054),(1606,1126035162746249388),(1607,27203708962205362278154244),(1608,391847256133115929),(1609,9076870068535266394247),(1610,74356870835014338048475289),(1611,7969822190145161552008),(1612,4353895506245625225257),(1613,508960090381090833),(1614,29138736037896),(1615,309519165997544756920166334510),(1616,3837386668332997222408),(1617,1153058959534121150),(1618,4353823444801282973703),(1619,4353854987594686193683),(1620,65289927187904618030112904),(1621,10268876934),(1622,7969682573058617966726),(1623,7932928701997742456968),(1624,1842007985816510510),(1625,9076901570639759335590),(1627,436884902143983641),(1628,828755250437578897),(1629,161082346160172),(1630,8389492827),(1631,17181917367),(1632,118761685827737),(1633,3837251556495415607321),(1634,201764276387884),(1635,1035941177416278183),(1636,279808000370424894123485380652),(1637,563003284097769497),(1638,14647043587536429703177),(1639,247715573369307155),(1640,8389353540),(1641,25993897608793307228454916),(1642,37387422310425),(1643,8302025743298780012704),(1644,8302025743848065728657),(1645,143617668984422448746939432964),(1646,508942496182009897),(1647,68726725271643),(1648,423388948346445849),(1649,17181818943),(1650,508942496182009901),(1651,563012080190865453),(1652,4169459613797343174701),(1653,698235057715145910666859528210),(1654,53331683287072),(1655,2292135137996567806707508437196844),(1656,30829748429675369062522886),(1658,130856984780990),(1659,68727664730189),(1660,67707741920127233496916118),(1661,4538430527368699109414),(1662,4353895519989520474131),(1663,3837283095438648746001),(1664,14647106637931078631428),(1665,292173496603584993958035791909),(1666,4353900032388126728239),(1668,50582433988613),(1669,414376250594353161),(1670,64987179156600257604927636),(1671,860279345967980597),(1672,1787958190533656582),(1673,88307583774492318557949226395483902369995284593836038),(1674,1000293032796868319265371406386),(1675,807168341448865030987638505513),(1676,508963938873499696),(1677,508942496181723153),(1679,4353859491194313760790),(1680,531472590289100822),(1681,139104731537598),(1682,436899746759057433),(1683,563012082808234032),(1685,15052971048997648662532),(1686,3837386685925183266823),(1687,8486515684439812800662),(1689,38552277361872608571644550915801882760),(1690,810716109090504756),(1691,1567320846489067599),(1692,68725651497020),(1693,8389353532),(1694,19608202186965514818696072651729846276),(1695,5192853998051322204221545657860246),(1697,123709890969806),(1698,15101305038),(1699,184661330094096391),(1700,8892344074404803903640),(1701,48851238431118070454551571324933013510),(1703,9500764294615695641006561732046626002703617163270),(1704,68726725025851),(1706,1008905832601747510),(1707,824258249155092630),(1708,88255421988844984502124548),(1709,864759304619032630),(1710,48855051566222282389220541967431155716),(1711,68726724984891),(1712,1080963426639806518),(1713,2535581007550171765673003395219497),(1715,900819441544658998),(1716,1393938148325425485681941050970099364994793477),(1717,66497709295870381309296788),(1718,4353872999243007352882),(1719,1013430875927879830),(1721,990898033041670297),(1722,8117252001154656829456),(1723,139100503318681),(1724,9335043392731058405400),(1725,2109623168470694459698347409195012),(1729,72846082657494466294251536),(1730,557139514243870209186671550480),(1731,16980353120),(1733,7305658333200229924999),(1736,3652860698394811244615),(1737,16980041824),(1738,16979329078),(1739,1085491219885859022),(1741,869295345343078550),(1742,160629229809119322389026540708877876740100),(1743,20605427481854931160672444673375551538),(1744,1783487578738401321),(1745,1639378441399410732),(1746,217711691669582),(1747,1139532215182164040),(1748,1139532214645293120),(1749,52780853542936),(1751,1992487063936565420038),(1752,28412966737636129614520341),(1753,11264047739963831946971569600698059718084716292475035131290843704115380228),(1754,3025590298257861427204),(1755,1837536825943212093),(1756,1837536825943236669),(1757,8032126391051324439258410065903652),(1758,3837170491702525632548),(1759,30240126869509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2075141,get4 s2075141 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2075141 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287619981f118b1 0x32642d5828b0bf1 0x190c641879103e2 0x11a423385451a56) (w 0x29a63e784f705da 0x1e3432183710f69 0x2ee617689450b56 0x1e341878db70c85)) (q (w 0x112c5dc81f10432 0x126c24b84a1116e 0x22de3d882ed0ad6 0x219a590cb210d79) (w 0x17bc590884b19ea 0x7c464c85ab0762 0x34ac3218c830f22 0x22dc23484670a8a))) (q (q (w 0xbb407386e51792 0x116433487a309ee 0xbb45e08dbf016e 0xfa2234c79f09ee) (w 0x14745dc832b042e 0xc3457e84230bee 0x1b9446d8a4503a6 0x100c2b387cf0f0a)) (q (w 0x2f242b4868d0a16 0x39c4b086691912 0xbb45e08dbf08b2 0x145450e45f789ee) (w 0x294c1e784848f47 0x328a242c101108a 0x21c41e788b78bfa 0x2b3c242884b10e6)))) (q (q (q (w 0x86410b80b90c2e 0x17ec052830f128a 0x1ed4124836d06e2 0xbb43c686430cfe) (w 0xaf40d142178f9e 0xa2c2fc8a8f0c36 0x85c0f88c990b56 0x12042fb87a30a3a)) (q (w 0x142c201847708fe 0x15a42b38c890d1a 0x1f3c38d86f708d2 0x2f2436c86dd12c2) (w 0x2dc170845901ce 0xbb45e086691b7e 0x177a10bc79f09ee 0xaf623582499a32))) (q (q (w 0x1b6437482a70f7a 0xc540ea86d30f92 0x2b921b6c31105e2 0x1e1c470805b04f6) (w 0xa9c37143719282 0xe42ef82290f7a 0x128428e8b9f0066 0xdc61b8849b092e)) (q (w 0x18ec177869f06da 0x1b4c18a831103aa 0x27021b6c669070a 0x19a41788b3b1272) (w 0x864225445989ee 0x1de43c684070b56 0x88410c828c88d3 0x165c0f685aa8433))))) (q (q (q (q (w 0x86422584070ede 0x11a43b587490772 0x309c24b84a30942 0xe0434c8d9d0c86) (w 0x1164189831103a6 0x154c1b685510cd2 0x13dc28785430a1a 0xaac15484d08433)) (q (w 0x1e540f5844b0452 0x1d44470841700b6 0x366c42141eb9282 0x35d44898d83106a) (w 0x1dcc6d082b310ea 0xe42258229080e 0x125c28e81010066 0xbac17781eb0936))) (q (q (w 0x116633487b303a6 0x16ac20387770f21 0x128401980390896 0x7ac321851d092e) (w 0xc441c086991b3a 0x8643d981d308b2 0xdb42a885490cd2 0x143c2a1850d0aa6)) (q (w 0x353c68941eb89ee 0x18fc177838904fa 0xc4c18a82270456 0x7ac00081d5002a) (w 0x143428785430aa6 0x14720f5c4f70cd2 0x11fc59d8b1d1a96 0xc2431d85090d46)))) (q (q (q (w 0xc2c3d986dd0e6a 0x86607380ef09ee 0x25846d28b1d1a3d 0x39c07784f70f66) (w 0xc2c10c850b0613 0x8660f584f70cd2 0x2f84352847f0579 0xe1455a827b1a76)) (q (w 0x151432142bd8f8e 0x14743ba8c830617 0x13dc07380ef163a 0x20fc489879a86db) (w 0x271a22cc7fd1086 0x36cc62c44858cee 0xb0428e830d0702 0x101c2328467163a))) (q (q (w 0x1b943bc82bd06da 0x86407380ef1792 0x7ac284866909ee 0x1a9423f83708583) (w 0x13dc3348ab51a76 0x1aec339883886db 0xdc622c83cf090a 0x74c186836d1b55)) (q (w 0x13dc28482c10f66 0x85c0f580ef0cd2 0x177a1b6c2e1016e 0x105c02d87c512e2) (w 0x1a9423f89410f0e 0xc341b685690ace 0x142416087b303a6 0x2dc10b81eb01de)))))) (q (q (q (q (q (w 0xb0633484f705c2 0x1c3424d81110a39 0x13dc5e4800708d6 0x11221b6c0e701de) (w 0x309a224c41700b6 0x11662a9853f0aa2 0x1d9c0d283bf07d5 0x13463a3824b0e46)) (q (w 0x17de2ef87890f81 0x13443418d5f0c86 0x8a42d582b9054e 0x14745cf80330072) (w 0x116424d84970942 0x154c2a8866909ee 0x190c2fb869e8bf3 0x210c36584848bef))) (q (q (w 0x1b241b84617906a 0x21d42fb867f0c2e 0x1d0c1dc8cea86e3 0x190c3c487650e2a) (w 0xdc430982ab0d2e 0xcc01c82290b56 0x126c24b84a10a3a 0xdb422485f908b2)) (q (w 0x154c18481d3061a 0xb0428585510a7e 0x19a40f580e70432 0x13dc10b80b705c2) (w 0x1284374846883d7 0x1474613810d092e 0x154c34c8d9d0c86 0x23742a183110aa2)))) (q (q (q (w 0x19a46df850d0a1e 0x86627b82ed1782 0x1332160c1f10b55 0x2f6c0f4894504fe) (w 0x1bcc17681d3012a 0x1a6418740958db2 0x1e343218683012a 0x111c05d81a70582)) (q (w 0x126c24b84a30942 0x154428485531b4a 0x25843728bc90cd2 0x86407386d90e36) (w 0x36fc27b82ed1782 0x7c41868dba812b 0x29a4321878d1a76 0x39c4b086e50a8a))) (q (q (w 0x2f0410c8bc91b7e 0x2ee33484f705da 0xe041598dbd0e8d 0x2f8435281a3061a) (w 0x15ac23b847f0b02 0x69e3d882ed08d6 0x74c11082490d49 0x88623282ed061e)) (q (w 0x7a44a2827f0449 0x88418683890e8e 0xb043c686430d06 0x125c25084070896) (w 0x2ec0d384650936 0x1c6c04a850b057a 0x1b944b087790f8e 0x8640738bc90db2))))) (q (q (q (q (w 0x36fc10b80b705c2 0x13dc1768bc10cd2 0x11046ae409583d6 0x202205dc51d0cda) (w 0x30820d3c80315f2 0x7ae04a82e11b2a 0x101c10bc7770e5d 0xe42258d590433)) (q (w 0x126c24b851d0066 0xe428e42218002 0x1cbc20b805b1ab2 0x411087871282) (w 0xaf615d8bea8493 0x17bc15e8b5d16a1 0x19943a7868918aa 0x15c42b9854f104e))) (q (q (w 0x159c2b484f70a1a 0x2dc17081eb1842 0x1cec05d41eb812a 0x147205dc0cf0e5e) (w 0x6c27b8b1d171a 0xdc66aa88028613 0x207c41086890909 0x1e1c05d83088893)) (q (w 0x13dc00d84030492 0x11a650289230177 0x133600d80bb1281 0xaec2b884690a15) (w 0x20842f7882b173e 0x2a2454286c10d86 0x207c344867707b2 0x17e62b3856909ee)))) (q (q (q (w 0x11a230bcd611011 0x159c2b4874f0576 0x1a2415e874e88d3 0x11a428585710ae6) (w 0x19a42fc866509ee 0x11a64f587fc857b 0xe8459f46979586 0x1fec4178357079e)) (q (w 0x19a42fc82bd0d2e 0x1b1c22442bd81c6 0xaf461044499042 0x2dc17081eb1822) (w 0x181c51a41eb812a 0x17e649e82bd8ce6 0x1aac35382750511 0xa2634286650d12))) (q (q (w 0xb0414482bb1a31 0xa26613849b0942 0xa2234bc10d14c9 0x17e442342898cd2) (w 0x17e633288b1119a 0xb042fc88b11085 0x17e6613849b0942 0x1ba400e8015044d)) (q (w 0xa242fc46a39862 0x15242a18669104e 0x13dc286850f08fa 0xfe414983908513) (w 0x2ecc1ab83cf0a0a 0x21cc5cf884b0d9a 0x128428e84ef0202 0x19a4613849b092e))))))) (q (q (q (q (q (q (w 0x20b44058867036e 0x150c2a4847d0512 0xa2627b850d0a1e 0x13be00d877518b1) (w 0xd5c0e689c507f1 0x1bce01b8d588bf3 0x1bcc28e46f783de 0x1ca436e810f03de)) (q (w 0x1c5604a88268de7 0x1a8c3bd81f10845 0x101c398876f0dee 0x218238dc4671a56) (w 0x1c5638a875187ce 0x1d2a3cacc470a39 0x1cac55782b304aa 0x1ecc37b8d1705e6))) (q (q (w 0x1df427787751782 0xace00d84f70de6 0x345c179872b1b41 0x1dd43be8bc10dee) (w 0x6c27b86f309de 0x1c5610a87148def 0x30d23cfc2f30c85 0xa1404a87a38036)) (q (w 0x1bdc15947c9842a 0x13dc3e4810f0a3a 0x1a540f580950cd2 0x2dc38a85670ad2) (w 0x2f9c41442b3842a 0x2b1c32146f79042 0x1e143c7876b0f93 0x132c6cf47cf8efa)))) (q (q (q (w 0x1f3c21184031b22 0x30c434b851d03d2 0xacc002810d01a2 0x1a540f5866909ee) (w 0x2dc38a85670ad2 0x274461a42b3842a 0x25414286691862 0x1a540f5801b03e2)) (q (w 0x2a1a159c2b3042a 0x3c2173c69505ce 0x1bda265cc310a0e 0xb9e0f88c3305ce) (w 0x1d143e686fb0996 0x15242b8854f0f0e 0x19a427b82b30a16 0x1a540f58285012a))) (q (q (w 0x2dc38a85670ad2 0xb9c35142b3842a 0x1e1c124868d0f9a 0x143c2a485710a9e) (w 0x19a427b82b30a1a 0x15a434a81eb012a 0x85405b87150ace 0x16041f18d168567)) (q (w 0x147419684770806 0x1e8c08781ef0492 0x19a427b86f30efa 0x1a540f58285012a) (w 0x85405b85670ad2 0x6c28487150566 0x1e3c3db864285cf 0x108c2018d9e8def))))) (q (q (q (q (w 0x14741d986f70efa 0x1408680d10d2e 0x7ac33484f705ce 0x1c542b385690d2a) (w 0xb9e1598215016e 0x190a37bc2f31ad9 0x9ec34383ed064e 0x31c426583278dee)) (q (w 0x1a343c387050f22 0xb9c28585730a9e 0xa1404a866909ee 0x1c5415985670ad2) (w 0x85405b869503d6 0x31c419386a285cf 0x1a343c382490f22 0x143428785730a9e))) (q (q (w 0x25433484f705ce 0x159c2b4869503d6 0x1c541598215016e 0xb9e2838c348567) (w 0x143c2a786a308d5 0x30c44e882e70a1a 0x15a42b382b303e2 0x13dc34a81eb0e2a)) (q (w 0xa1404a80b70cd2 0x1f2434b42b3842a 0x1a8c37481e901a2 0x924193c76b0036) (w 0x15a42358c890f12 0x2f4428e44cb8ace 0x18dc5e08c47064e 0x100c4368cf70c76)))) (q (q (q (w 0xacc04a866909ee 0x6c10a80b70ad2 0x2dc33484f70996 0x29ba265c215012a) (w 0xe2c12284c104b6 0x1df43c287570e7a 0x1a1e643851d0846 0x1c56380872d03b5)) (q (w 0x143d980f104b6 0x33dc35286830d0e 0x7ac05d84cd08fe 0xa1433484f70996) (w 0x2dc2b38569012a 0x132e00d8509042a 0x76a30bc9d30c2d 0x1544285468784be))) (q (q (w 0x13dc265886d0eaf 0xdac3a044cb8566 0x1c9c39685970c86 0x151466f8d3b0d0e) (w 0x6c0f58285099a 0x25411087b3000a 0x19a427b8215016e 0x190c2208d7a8e83)) (q (w 0xc2406780d10a3a 0x254142866909ee 0x190a184c01b042a 0x101c068876f0b2e) (w 0x13342a28309185e 0x25405b866909ee 0x6c10a81eb050a 0xc1c68f43098e82)))))) (q (q (q (q (q (w 0x6c05b87410612 0x13dc3348215050a 0xe40198d588613 0x30e468b85978a3a) (w 0x108c28e47418f66 0x1ca43c08741060e 0x100c2b587a70f56 0x13dc184846508ce)) (q (w 0x25405b82850cd2 0x1fea184c01b042a 0x36aa1a4c34906ae 0x1df610a82850996) (w 0x1d14396849b0b2d 0x407886fb0e02 0x126c6134597800a 0x8541428daa8f6f))) (q (q (w 0x147420b871a8f93 0x19a427b810f0492 0x105e10a8095016e 0x1dac1dd83690d41) (w 0x309c2a286430f1a 0x344618869703d2 0x147424d8417186a 0x2dc33484f7188e)) (q (w 0x132c10a8285012a 0x105e00d85090efa 0x1af41fc86070721 0x228c1ab86cd079e) (w 0x202c425887110ce 0x25420b871b905a 0x132c1598215050a 0x1e043a08326882f)))) (q (q (q (w 0x1eac3d887290f1e 0x100c00d856b0f4e 0x13dc20b846508ce 0x85404a80b70cd2) (w 0x17e2193c77d0996 0x1b341ab81cd164a 0x309c2a9871a882f 0x25405b82850a7e)) (q (w 0x142c26582b3042a 0x2182193c4f7064e 0x211441388051536 0x2546238a05054a) (w 0x126c28e84cb050a 0x1df410a80b7064e 0x1e7a193c4f70cd2 0x33c07844cb8d06))) (q (q (w 0x11ac4a087050cda 0x1b2c02245f98036 0x30e2022c8211056 0x1c043d98d2d0e5a) (w 0x19a427b80f1186a 0x1c6e10a8285012a 0xd2642283490c2d 0xd243fc8045103d)) (q (w 0x66438d8cfd042a 0x11dc23f85811ac6 0x15443ab801b0bf2 0x254142866909ee) (w 0x2dc2b38569064e 0x27441734045842a 0x7ac173c1f11862 0xa1404a8669008a))))) (q (q (q (q (w 0x20ba022c327042a 0x6f4401434988d2 0xc1c28e4469836a 0x886232849b0442) (w 0x105e4e284170d79 0x19a417380450f91 0xc9c10a8285012a 0x1145fc87c8808b)) (q (w 0xc9e36688ec85cf 0x152410a8d731089 0x201402284f70a1a 0x265230bc215050a) (w 0x4043f1819309ca 0x253c1e7851d00ca 0x13dc61384930936 0x25441280b70cd2))) (q (q (w 0x163c29a8823042a 0x1fe448886cd0b22 0x15242a98617104a 0x2fe4173850d0a86) (w 0x2dc142809509ee 0xb9e4228045042a 0x7c46198c55159d 0x1e1c35183f90f9a)) (q (w 0x153c346839f0492 0xf3c286850f0ae2 0xd5c2b48567036a 0x7ac416880b0512) (w 0x2dc33484f705ce 0xacc10a8285012a 0x345a022c845008a 0x1cfc3bd81eb83da)))) (q (q (q (w 0x1ac28e86ef0dda 0x1ecc112822b060e 0x14740f582288513 0x3c400280cf00d6) (w 0x1dec37186f10e06 0xa240ed87270e5e 0x1a940d0838707ca 0x2ec23b847f0b02)) (q (w 0x15a404a8285099a 0x154455a80b70ace 0x1d5c00d8045042a 0x1c6a035c4f70cd2) (w 0x1e8a05dc66919fa 0x7ae34b832d03de 0xe1c11586870d49 0x2384395827b0882))) (q (q (w 0x15a464487871282 0x1a92144cab50ace 0x11dc23f858107c2 0x14740f583b50512) (w 0x1d5c00d806b188e 0x2dc33484f70aa2 0x11410a8285012a 0x76c0f6822480d7)) (q (w 0x9ec35283870e7e 0x1e9c3d6847f0e52 0x2dc184856b184e 0x6c55a806b012a) (w 0x13dc10a80450a16 0x1ecc38a80f083d7 0xaec30d4289800a 0x1a1c153822485cf)))))))) (q (q (q (q (q (q (q (w 0x34ac2d087310e92 0x315c28e866d0c86 0x151466f80cf01a2 0xc240f5871b08ce) (w 0x1ac04a80b70cd2 0x114285801b156a 0x6c11084f7042a 0xa1433484f70a16)) (q (w 0x7ae10a8095016e 0x321c110c7b70a39 0xa1404a866909ee 0x85405b853f00d6) (w 0x2fdc38443098aa6 0x126c28e81118222 0xa9c15882bb1812 0x165c1848003140a))) (q (q (w 0x13dc0f5853f0aa6 0xa1404a80b70cd2 0x7ae0358045042a 0x1eac3c4830b0ad5) (w 0x30c40f4824b0e86 0x126c1448c3501a2 0x309a144cc470a3a 0xe1c69d86a508fe)) (q (w 0x2ec55a806b0512 0x6c623851d0936 0x7ac14280950a16 0x2dc27b8669008a) (w 0x311c11040bb842a 0x1ac04a866909ee 0x85405b853f03d6 0x190a110c0bb0aa6)))) (q (q (q (w 0xdfc34c87430f12 0x694391827a8513 0xa242fb83eb0d06 0x1474184c3290656) (w 0xaec0f88c090936 0x141c15382b10572 0x2ec2a98221140a 0xa1405b866909ee)) (q (w 0x7ac0358045042a 0x2ee0d283ec80d7 0x101c11280650506 0x1cc4392877703b6) (w 0xa243c68791054e 0x1a6432183871af6 0x19410e80ba83d7 0x1d9c20383bf0896))) (q (q (w 0x1d1c12587790e46 0x7ac2d581ed0e92 0x128428e8b1d01a6 0x924613849b092e) (w 0x2ee1c3837f0cd2 0x7ae15382b909a1 0x1ddc0d28065080d 0x8a40ed872f0e46)) (q (w 0xa0c5db41ed844a 0x7ac1f483ef03da 0xfba0f5c5f70d06 0x112c032821d034a) (w 0x1f143928777080e 0x18dc34f85df0f8e 0x7ae0f585a50b56 0x1c8c2038cff0349))))) (q (q (q (q (w 0xefc3b187690ee2 0x91415883e907de 0x2c7406981eb048e 0x125c250851d173e) (w 0x19a41248c270936 0x143c14280950176 0x154c5fc80b70a86 0x11427b806b0a1a)) (q (w 0xaec08840bb842a 0x8ac28e82a70562 0xc00e80151ad2 0x154c287824917f2) (w 0x11403585430a1a 0x85414280b7012a 0x2ee05d866909ee 0xe1c069c3b50e8d))) (q (q (w 0x69413d8c7107da 0x1c743c880650996 0x36d437986e5129e 0x128416080950492) (w 0x309c24d851d021a 0x154c5fc85430a1e 0x2dc142806b0a1a 0x13dc3348215008a)) (q (w 0xae418440958176 0x8ac11382a70562 0x2e7c04a801d002a 0x125c250851d0582) (w 0x143c3348c270936 0x14342a98bf90a86 0x1ac02280bb09ee 0x11610a8285016e)))) (q (q (q (w 0x11602282b310d9 0xe4035c0330451 0x2de1cf83f8812b 0x2ee40486c9034d) (w 0x17aa088c4491059 0x22bc357848f04ee 0x27fc49e41eb82fe 0x1a244c6831d191a)) (q (w 0x19940f541ed8cee 0x6ac0f5c3ad0d12 0xb843fb421d81f6 0x6bc53e4221808a) (w 0x1b341e780b68493 0x219c05bc1b106aa 0x1b34365886484ef 0x9de13b884a84f7))) (q (q (w 0xa161cf81c911ad 0x1432144c40f0a39 0x20843fe82b381da 0xc2616189cc85c3) (w 0xf2c36683fd07f2 0xca60e4830b869e 0x111a224c2ed1781 0x2f22247c49b092e)) (q (w 0xe4459a44cd8892 0x13464f682c3059e 0x118e04685d308c5 0x165e2c08a8f18e5) (w 0x184c26082810779 0x6c4a08a231a4e 0x4fc3ba844a877b 0x15d41de880501ca)))))) (q (q (q (q (q (w 0x159c2b483050b2e 0x17de27b87570036 0x21ac36581af09a1 0x21b411083550bee) (w 0x13422fbc4f70a1a 0x6bc43084d18d9a 0x17de2fb822106aa 0x1af455c86031399)) (q (w 0x185e1e786cb05ba 0xfe41ff82cf0789 0x1bc63a688048d47 0x17de27b850d0bee) (w 0x1dd40d180550895 0x24744a087251792 0x156073801b1a4e 0x2d9a379c045102d))) (q (q (w 0x47421d800d0a6e 0x144c43683bd022e 0x30dc27b81990a16 0x6c2cb81990aea) (w 0x15bc2b485670a16 0x38c18284f70a26 0x73420b470386b6 0x1c0c43044178d9a)) (q (w 0x105e1ad80e3082e 0x1c0e36582dd11dd 0x105e1ad841710d6 0xde408e86551679) (w 0x25640b28193032a 0xb0c16d82cf11a6 0xf3c0e0835b07ea 0x147408081568e13)))) (q (q (q (w 0x250421d87750a6e 0x1c241bd86a508fe 0x15bc2b485670eae 0xd6c33484f70a26) (w 0x23b238ac1c110e6 0x3bc073871504f6 0x9ee071835b1056 0x9ea38acbe118fd)) (q (w 0x1bcc20b835b0e06 0x204006427b8bee 0x55c0ae8b39022e 0x20b41de843b0a6e) (w 0x68a1dec19901c6 0x238439282af855e 0x1304341847f08d6 0x165c02a86a10d4a))) (q (q (w 0x15627b850b0036 0x2472381c11f1915 0xc3c5e48c7f04aa 0x11427b82ed0892) (w 0x1c0c41e471b81ce 0x1541d1871b079e 0xd6c09b870906f6 0x15d41de84f70a16)) (q (w 0x159c285801b0b2e 0x13dc289856f0ad2 0x17dc379841706b6 0xc9c29b405584f6) (w 0x4040ab8153011a 0x11fc613849b0a3a 0x142c35086a50a8a 0xdec1ad86690a26))))) (q (q (q (q (w 0x219a13dc4f70e12 0x7041ad827b064e 0x17dc37980e300aa 0x9ee1e5883680ab) (w 0x1aea02ac05512ad 0x47c1ec88bd0cb6 0xabc3a143278cee 0x243c50f42af8e3e)) (q (w 0x2d0c0cb43bd8cee 0x47c1ec88bd16f6 0x211220bc6771452 0xd54476405580aa) (w 0x201407688270d8e 0x15427b850d0442 0xfcc17d88d28b2f 0x19941d08319063a))) (q (q (w 0xf1446983fc87e7 0x1a8c1d283950bef 0x11fc30943958d8e 0x1ca60e083948e07) (w 0x165c379873f86b6 0xf04469405580aa 0x21121e0c3ff07f2 0x167c37b405580aa)) (q (w 0x17ac5808a2a8b2f 0x1aac32a81dd091a 0x1a2418e83191196 0x1874601459f8cca) (w 0x1aac28f8645146a 0x234237bc5910d12 0x238c36047418c8a 0x1fea3bdc65b05f6)))) (q (q (q (w 0x1e2640f877d81da 0x94417f818106f1 0x3b4402478f9916 0x20a40728bc48f23) (w 0x1e7e33484f70ff2 0x2582266c4f70999 0x39454a8145194a 0x1e2426687f90f67)) (q (w 0x43c55747b78cd2 0xed434b83ed12c2 0x2d6c3a347c98cd2 0xd9c3fbc86d0f9f) (w 0x191c360860304a2 0xf7436b877b063a 0xbcc3a443678e82 0xfac4b082571782))) (q (q (w 0xd9c1d8869707da 0x322423587870f92 0x15bc33484770aea 0x13dc28585670ad2) (w 0x1dee692880486cf 0x40428e843d1281 0xd9c41b8a0910eb 0xc640ee877b08ee)) (q (w 0x6c07185670ad2 0x255c27b86690a16 0x1edc23543678442 0x15a423b85751912) (w 0x1c523dbc01b0ace 0xe1422480e705da 0x349440587f90e2b 0x255c02287890f6e))))))) (q (q (q (q (q (q (w 0x255a3dbc4f70a16 0xecc3fb48af8de2 0x255c00d87c907d6 0x13dc28584770f0e) (w 0x11dc43a83408fef 0xfaa1a0c67705f2 0x1fdc41b83410762 0xdec23b85751912)) (q (w 0x15a445783670ef6 0x19a4285801b0ace 0x1f3a1a0c95709ee 0x1ecc4054367956a) (w 0x1e1c41b87c906ce 0x19a423b85751912 0x142c00d85670ad2 0x255c1a5877b09ee))) (q (q (w 0xd061a088af0442 0x21b23d9c7c906cd 0x6c41b87c906ce 0x32243c389eb0f9f) (w 0x159c2b484770aea 0xd0427b850b12ae 0x14dc27680ca8fef 0x3403d8b2d012e)) (q (w 0x2f541668117023a 0x174c56a48758fc2 0x17e40fc48af810e 0x1434b8c31076a) (w 0x322437f873701e2 0x17e600d85670ad2 0x100c3f788af10a1 0x19a42fc48af8802)))) (q (q (q (w 0x78404b802e91a3 0x20da46bc00d010e 0x103c45788d113d6 0x21d461b81010a3a) (w 0x1fdc2c081990342 0x38c0228513060a 0x255c27b86690a16 0x4dc1ee856f0dae)) (q (w 0xfaa3fbc0550682 0xe141b383ef04fe 0x20b243ac81f107a 0x21d426687c906ce) (w 0x255c27b850b0036 0x1f260d5841686cf 0x3224235878706ce 0x159c2b484770aea))) (q (q (w 0x142c4ab881701c6 0x14da1b3c04509ee 0xc40ae800d1342 0x2f240438cb905be) (w 0x15d6071881f0fca 0x15d443ac4cd0bf1 0x15bc334851308d6 0x13dc28585670ad2)) (q (w 0x15d60d08199026e 0x20f446dc3850d49 0xf845c548ed903e 0x311c488ccf70d4a) (w 0x142c23f801b105a 0x236c436492389ee 0x11fc4cac8ed1246 0xf742b786d70aea))))) (q (q (q (q (w 0x1f2427b850b102e 0x1fdc40b83670b02 0xd044ab80e3008a 0xd6440b47f780aa) (w 0x18ec5f085de9343 0x318c47683850d42 0x21d41a981371206 0x15a423587870f8a)) (q (w 0x268440b81370ace 0x19a427b850b12ae 0x16023e2c04500aa 0x21d623b847f132a) (w 0x268440b83530f8a 0x1b5c30683410fee 0x142c2b783dd008a 0xd0602a895709ee))) (q (q (w 0x51437480370a39 0x13dc0cf80e516a6 0x17e43fd47f78cd2 0x15a4334846b0fee) (w 0x13dc285801b0ace 0x1dee23b877a8bf3 0x2d5c1ec88f71319 0x1dec2fc82f90cee)) (q (w 0x13dc28580e3008a 0xc141a0805512ae 0x13dc3e7850a8ef7 0x47446b47cf92ae) (w 0x68461b87e5022e 0x15bc28987cf0332 0x142c200895701c6 0x32243c388d109ee)))) (q (q (q (w 0x142c2b38569008a 0x1bcc02a895709ee 0x1f3e3bd8137060a 0x13dc285847f1221) (w 0x40441b886d11af 0x11dc2c08199186e 0x38c2b785130f9e 0x13dc02a850b12ae)) (q (w 0x1dec4f5877b0de6 0x1f3e31d830e8ef7 0xe142ee86a103ae 0x207c41e88ed1076) (w 0x23dc26688d091ef 0x11ac2ba872b11a3 0x205c2b385691912 0x4dc27b850b0036))) (q (q (w 0xed41d98b6e8aeb 0x14745b2833309de 0x236c3fa8b7b0202 0x248c073844905da) (w 0x6842ba847f11da 0x15a43db83670b02 0x1dec40b80e30ace 0x19a427b850b12ae)) (q (w 0x202a1b3c04500aa 0x13be3fb879f12ce 0x11dc67b8d251015 0xcfc10284ef08d6) (w 0xf6435d865b0cfe 0x255c27b850b0036 0x205c1b387c90cee 0x159c2b480450ef6)))))) (q (q (q (q (q (w 0xd0402a895701c6 0x1fec62388d686cf 0x11dc69285811016 0x11418289a10bf2) (w 0x255c27b850b0036 0x183446844ef80aa 0x322423587c50e56 0x6c2b38569008a)) (q (w 0x4dc4ab84f70a16 0x15d602a84ef0f6e 0x133448e83e50e35 0x18b42fe8d328bf3) (w 0x13bc43a85748e37 0x1544ab84f70a16 0xd2c11044ef86ce 0x259c3fc4575869a))) (q (q (w 0x11dc235477b9016 0x142c00d8d250fee 0xd9a3cfc95709ee 0x304a3dbc4ef0aea) (w 0x1dec1ec83410cee 0x1542b485670f3e 0xd9a1a0c7b709de 0x13bc40b834106a6)) (q (w 0x34f462c4341808a 0x142c652844114c2 0x19a428e8c57156a 0x253c409436789ee) (w 0x55c0a9853500a2 0x11060228815036e 0xf437183b50659 0x13be0788c350df6)))) (q (q (q (w 0xed42d087490f19 0x34434b8c310c86 0x311c28e84ef0df7 0x1ede613854518ae) (w 0x235c3d487ad0f65 0x119400d8c470ad6 0x1ea627b850b08ce 0x2d4c09d87790ea9)) (q (w 0x1ece24d84970a3a 0x6c3cac49b0f29 0x255c27b86690a16 0x177c21e86188f8b) (w 0x29243e0828718b2 0xcb401e896114c2 0xd9c0a283e107ca 0x147437d84ef06cf))) (q (q (w 0x337c69d8c57188e 0x20dc3e28c270a8a 0x142c00d83050682 0x19a455a895709ee) (w 0x315c1b346fb80aa 0x309c2a28cdf1a76 0x1bec3d4883686cf 0x255c182834100aa)) (q (w 0x1c5428646fb90da 0x42c1b3471589ee 0x1fe43e280e516c2 0x1434285801b0cd2) (w 0xd9e02a8ab509ee 0x1edc33484f70f29 0x20dc38a8367026e 0x142c00d8341008a))))) (q (q (q (q (w 0x1bec55a84f70a1a 0x1ea21b3c0550cd2 0xd9c23f88ed11b6 0x1bec285850d0682) (w 0x302a1b3c4f700aa 0x9541f446fb8a6a 0x7e23cac30f18fe 0xcc419983b50b42)) (q (w 0xe0c3a345a18a2a 0xd9c43647a986fa 0x1ece3d98c2686cf 0x19a4285801b0682) (w 0x21aa3dbc95709ee 0x323436485ef0c26 0xdec18c81dd16ae 0x2184352867f0cee))) (q (q (w 0x1edc23b847f19ee 0x38c1a08221100a 0xbe427b850b12ae 0xd9a3dbc3670aea) (w 0x26aa3dbc7b713d6 0x2d2445e47c58386 0xdec18c822103c2 0x255c07185750d42)) (q (w 0x1edc2a289eb05f2 0x3b441247b786ce 0x1ecc40248759006 0x19a4285801b0682) (w 0x209a3d9c95709ee 0x142c3d9847f11b6 0x1ece3db805509ee 0x1ecc2a2874d0ef5)))) (q (q (q (w 0x15163db805512ae 0x209a3a6c7cf0d41 0x1ddc3aa477b8f6e 0x75c28e872f0066) (w 0x2f84187849b092e 0x34ec1b6863b184e 0x236c1c2847f0d42 0x6c2a281370ef6)) (q (w 0x19a427b89570a16 0xc941a08055008a 0xe5c43f434186ce 0x4a41b3c1ff001a) (w 0xf6445e833f025e 0x1cbe17c85458cee 0x1d5629a808d0fad 0x1e7a1a0c34110d9))) (q (q (w 0xd023bbc5690ace 0x201402a87770ea2 0x16841d98d148ef7 0x1406886970a3a) (w 0x25022d0c0f1188e 0x22bc435479f9b3e 0x16040d083e30c36 0xecc3cf847708fe)) (q (w 0x103c34a80d10d2e 0x6c1828c470a3a 0x13dc33489570a16 0xdec1f1826281a3) (w 0x76418e84ef0b02 0xcb423b847f0902 0x250439682eb05e6 0x1dd43808bc1007a))))))))) (q (q (q (q (q (q (q (q (w 0x147406880f10f46 0x19941828045188e 0x142c00d80e3026e 0xd644ab84f70cd2) (w 0x15a42b386f3106e 0x3463bd834100aa 0x65a0ecc53508c5 0xf4c35e826397ba)) (q (w 0x118e51582510ce6 0x21a2277c3db16d5 0x3443a847018cda 0x38c0f640d18682) (w 0x15d417c866512ae 0x20aa068c34101a2 0x14320f6c80901da 0x1cb627b80d10de2))) (q (q (w 0x1abc04d809d0bd5 0x303428e45eb82fe 0x22120a6c101029a 0x310a3a8c4d7084e) (w 0x16823bdc67307b6 0x11ac37f8737099a 0x19a427b8c890f0e 0x1c6a37fc5670ad2)) (q (w 0x13b416f86c30ba6 0x17e404687ef10d6 0x160442881ab0342 0x11dc2018817104e) (w 0x1a5402285130dfe 0x1434285801b0802 0x159c2b4813709ee 0xd04068872d106e)))) (q (q (q (w 0x40438045f980aa 0x1bdc1cd84ef0ef6 0x21846c384070d8a 0x1de43d88a8d0356) (w 0x6c0718827099a 0x13dc068850d0a16 0x17e41a086890e5a 0xafc03445f9906e)) (q (w 0x1a60228d19129e 0x118a37fc5ef0d79 0x13243ef446389de 0x1c060cc81ad0b02) (w 0x59c12880a308e5 0x31bc0bf817b02ca 0x1a243bd86050736 0xdb425987028e37))) (q (q (w 0x107c3ff808508b6 0x1474336800d081e 0x65c080812f0252 0x1c0438d880717ba) (w 0x1b0c36081ed0bde 0x14e43fc8a8907b2 0x1a2419285130442 0x38c2b3856f0cee)) (q (w 0x19a4285840112ae 0xd4c20b441f89ee 0x19b654486c31036 0x6cc0cc8c9b0fc5) (w 0xc944068903082e 0x11cc04b8a1a8e03 0xa8435f800d0736 0x11d41b642a1895e))))) (q (q (q (q (w 0x59c150803108e6 0x12bc071832502c6 0xf640c981970d82 0x159c33b8689023e) (w 0x107c39087010356 0x19a43bb895701c6 0xe6c37b436d808a 0x1541b68d92883f)) (q (w 0x1562fc80d10682 0x3ac0a28ca5153d 0x20f440580d18216 0x3443fe43418cd2) (w 0x1fda068c669105e 0x6b42f5436d81d6 0xeb43068bed0fbe 0x22c4068836d1af2))) (q (q (w 0x15241a086890cca 0x153c2b985510a7e 0x15407185690d1a 0xe7c2d0884a81a3) (w 0x474006800f10fe 0x6ac1ac8c37022e 0x19a4289881d107a 0x34410e813701c6)) (q (w 0x15bc2a4804509ee 0x153c29f87870aa2 0x15434687050e7a 0x27bc40540d18ad2) (w 0x17ae4f787fc8683 0x17ec1f58597065d 0x1d2430982f30766 0x1abc15682b70bb2)))) (q (q (q (w 0x1fec6bc83ad11be 0x199445885eb13de 0x152427b83410d12 0x19a42b985710aa2) (w 0x15a43c387cd0d1a 0xd0602a854f0a7e 0x6541498891003d 0x5c404b83db1372)) (q (w 0x78443f802f072e 0x45c08e800d0102 0xd6407d81ab186e 0x143c200821d103a) (w 0x144c2b7855109ee 0xd0402280550a92 0x80c19f401f81a2 0x32140ee890f001a))) (q (q (w 0xbe41d688e51292 0x882068c6650cee 0x30820b8c5750e5e 0xc940b881371aee) (w 0x7e02a8551003e 0x20120b8c4f716c1 0x309c24d883716c2 0x1542a9853f09ee)) (q (w 0xd06464829390da 0x3ac0728bc50bf5 0x24b428787bb0502 0x11f43d587b10c26) (w 0x126c3a9856b08f2 0x1abc34281710bb2 0x13dc1d688fb1152 0x15429f85490cd2)))))) (q (q (q (q (q (w 0x19943448695003e 0xa4e00f82930682 0x112a1a0c37b07d5 0x126c24b851d134e) (w 0x154c4d58c271062 0x13dc4648c2101f6 0x203c02a853f0cd2 0xdc40db80451206)) (q (w 0x6de00f8293026e 0x9de10e82771039 0x219c42b83591355 0x4422681eb103a) (w 0x9dc28780e30b42 0x1eac3d686fd0e72 0x154c23c847d0f4e 0x19a427b8c270ad6))) (q (q (w 0x15429f8549008a 0x7c0d581b7026e 0xe7c38441eb8526 0x2d8a13bc8151086) (w 0x3ec5ba839f0d9a 0x6ac2a48277108a 0x205213bc045114e 0x1dc4804371986e)) (q (w 0x3c409800d0a6a 0x1142848c47088e 0x14d4269858c8b2f 0x1b2462684728b43) (w 0x1b7437780691036 0x245c2d08813080a 0x9cc0b181670b2e 0x124c09b8549008a)))) (q (q (q (w 0x4340878101092e 0x2ca034c49b174e 0x21c03a800d02c6 0x1a41ac81530102) (w 0x11428980fb06e2 0x2e9c08084930356 0x1540f5849b04ee 0x7e0db8293003e)) (q (w 0x1bca034c6c90b21 0x2ce17c85750a8a 0x23a20dbc101174d 0x7ae1eb890f072e) (w 0xd9a00fc0b3003d 0x7ac1a2833f0232 0x28a407d867705f2 0x2ce2ba80fb0386))) (q (q (w 0x5c424d845900a9 0x7e00f882682e3 0x1a8c1c983a30bed 0x1b1420f42778d9a) (w 0xd9e1028bdc8527 0x321b8c12311e5 0x1544430439381f2 0x27bc3fd43a380aa)) (q (w 0x283a20fc3050f12 0x744b0869706de 0xbb426683130a1e 0x1c6433484f70892) (w 0x20242f78c5486df 0xf6434486c30d82 0x3b422cc80b1512 0xdbc20f86770ae2))))) (q (q (q (q (w 0x153c64485690d1a 0x151600f80550a7e 0x19dc2b489ef08b1 0x1a341b7841f0a8a) (w 0x15a42b8854f1912 0x107e00f80550a7e 0x1166334810b1665 0x107e1d1841f10c1)) (q (w 0x20422a2c4171039 0x6ac2a283f1082e 0xa2c1df4417917e 0x1f6c1f7861906d2) (w 0x318c2a243bf857e 0x33ba2a2c137103a 0x243c1f683eb04a6 0x59412845978762))) (q (q (w 0xe6c0bf817b0136 0x1e2c1b7883682f7 0x7c2b4868d0a9e 0x322f5c0550a7e) (w 0x17de40e884b0eda 0x204400683d906e1 0x3cc07c85f707e2 0x105e45f84170356)) (q (w 0x15141b883010725 0x47c0d583d9117a 0xe4e09b881d18c6 0x59c15080a70fc1) (w 0x65c36083bf02c6 0x47c1ec866d04e6 0xa8634486770356 0xa842a2c3530f91)))) (q (q (q (w 0xdbc1d184170726 0x14fc00f854f0f16 0x15cc2b4868d0ed6 0x11402a85490ae2) (w 0x1f82150c41f0bd6 0x65c40d80a7077e 0x24a454483d90d86 0x1d3a1dfc1ab001a)) (q (w 0xd4c00683710b2e 0xa8407980f9077e 0x1dac2b985710726 0xdbc02285eb082e) (w 0x15a4346854f0f16 0xe8c20f80550a7e 0x143a150c861003e 0x15ac23e87b11792))) (q (q (w 0x1e821b8c53f184e 0xdc469b87a506de 0xdbe27b84490a7e 0x6c41e786cd1a7d) (w 0xc2c42243a3905e 0x88415081b10617 0x144c28e81010746 0x126c2a4866909ee)) (q (w 0x15429f8553184e 0x32a1d1c2a10ade 0x11cc051807d18b6 0x29c0568251001a) (w 0x1f7c0b2816302ce 0xafc0cb8193054a 0x15bc05d83d91a32 0x1c9c0eb43bf8926))))))) (q (q (q (q (q (q (w 0x1a7c36c825f082f 0xc4418a863b003a 0x3b4084810519aa 0x6c41df441f808a) (w 0x2e9c080841f0ff6 0x309c24d83a3070a 0x7c29f85490a26 0x154c11082a10ade)) (q (w 0x95c1c643a380aa 0x1c940d482ef0172 0x51c18983150ebe 0x5400e80170f4a) (w 0x143c24b84a31a6e 0x3b4535800106e2 0x7c02a866909ee 0x202a00bc2a10ade))) (q (q (w 0x7ec14641a9984a 0xf841c187330dc6 0x1e7417785a507ca 0xc5424d84a30942) (w 0x15540a383131846 0x5400e80010ea6 0x143c00b8a6b08fa 0x13dc1d181a901da)) (q (w 0x15429f80450cd2 0x6150856f003e 0x5e3fd83290ff9 0x15bc45181bd1751) (w 0x1af43398bdc8353 0xf3c3628505150a 0x1af20dec83d105e 0x1b34627850506ce)))) (q (q (q (w 0x2ea20fdc84b07b2 0x35240de81fb144a 0x20ba0d4c56f0352 0x20420dec80f04ee) (w 0x244c0de41fb93ee 0x7ea12bc8bf0ade 0x70c02282570616 0xdc20fdc2a10002)) (q (w 0x123c2268447006e 0x1684247881284af 0x260a146c5490a12 0x34bc5dd844b0b42) (w 0xc445eb82eb0066 0x64c0b3828d0a1e 0x126c09b854907b2 0x1512146c101092e))) (q (q (w 0xbac45e430b81c6 0xa341a9830b0622 0x309c24d851d0202 0x14fc022866909ee) (w 0xa8400081c30ade 0xe1402a8553106e 0xe4a0fdc1fb003e 0x11441b81fb18ba)) (q (w 0x20f2000c2a10002 0x20420fdc82f072a 0xa3640e880f144a 0x9643e980e718fd) (w 0x17bc30986190d36 0x69c2c886bd0966 0x1ff436681c9079e 0x15bc2a480450a26))))) (q (q (q (q (w 0x69e17684f70892 0x2374287801d1675 0xc2e21d86fb01c6 0x20fc1b3c35b04ed) (w 0x1b641c4841686e3 0x14242028bd711ba 0x14fc613849704ae 0x43418583710aa6)) (q (w 0x309c24d851d0202 0x15bc29f80450cd2 0x70c2a984f70892 0x7c0008171034e) (w 0x69e37982a100aa 0xe1468c82b718fd 0x144c0d880ba84af 0x43412b81710a92))) (q (q (w 0x69c334849b0a3a 0x1542a9853f184e 0x427b844905da 0x11400f82a10ade) (w 0x97412a80b88177 0x95c05d8d8518fe 0x123c36c86ed00da 0x2f5c08680e301de)) (q (w 0xe1428e87d3061e 0x69c24d84970946 0x19a42a98171184e 0x15429f8549008a) (w 0x13dc22482a10ade 0xdbc00f800105da 0x4150856f00aa 0x1cbc41e4001803e)))) (q (q (q (w 0x15608089f0803f 0x2ee2ba8355105d 0x2c720b8c9a91189 0x15f400d803b19c2) (w 0x255c067850b0a2e 0x69e33484f713e2 0x7c45880d1105d 0x4442a885490442)) (q (w 0x208200fc1a70aa2 0x2ee05d881f069e 0x1fea00fc221003e 0x1d6c28740d181a2) (w 0x44627b836d16a6 0x1fec405857501a1 0x1a32068c2210ff2 0x446088857f092a))) (q (q (w 0x27c428b80d1033e 0x13dc0d38551003e 0x2d1200fc0010cd2 0xf2c64580d1859e) (w 0x66408088c1034f 0x29dc4f880ed0f12 0xc14110804517f2 0xb0c167878e84af)) (q (w 0x322a150c3cb07ee 0x1b1c15083a500aa 0x1fec40583cb0d12 0xacc460880b072a) (w 0x11427b82e104ae 0xa8202ac3050442 0x1a241f886c7074e 0x95e3fd87fd1016)))))) (q (q (q (q (q (w 0x2d343c28be50afd 0x6640a3801516a6 0x19a428b81091272 0x2d32150c10509ee) (w 0x8144c78847003a 0x69c46288bb05d6 0x42428782a103f6 0x95c07689f10202)) (q (w 0x152c110866909ee 0x7c02a854f0aa2 0x187c0a341a78002 0x230408281090332) (w 0x95e27b86690a2e 0x8dc11a802b1805 0xe9c36383fb05ba 0xf3c1a7883d1062))) (q (q (w 0x1dd42078257108a 0x3b4082850f0a2e 0x153c0d388c113e2 0x1542a4854b0aa2) (w 0x4022866909ee 0x15bc28985390442 0x19a42a04055803e 0x67c08882b2834f)) (q (w 0x1544f88517100a 0x433484f7003e 0x15608589f0803f 0x400f8111900a) (w 0x8d625586b6803f 0x38c2be81991809 0x8de2b7851312ae 0x1bca12bc90f1915)))) (q (q (q (w 0x23044f88101046e 0x2042150c137008a 0x4dc460880f1682 0x95c0e080d08567) (w 0x404394883d0796 0xacc09b88c113e2 0x17943d740d1808a 0x154406888448567)) (q (w 0x40411b40d18542 0x36d211bc35b13e2 0x237428782a1803a 0x2340a980e305c3) (w 0x150442b430b8876 0x145c67c882d0616 0x434087873f0382 0x13dc28989f10202))) (q (q (w 0x15441ad856f0cd2 0x7c06886f3046e 0x9ca068c8450002 0x15440d3423782ce) (w 0x11dc21e8b3a834f 0x15e428580cf0036 0x19a428b803b12ae 0xd12185c9f109ee)) (q (w 0x13243f2436d83d6 0xace36182b286df 0x20b41c6c1ab19f1 0xe4e0808513103a) (w 0xe3210ec21d1019 0xe4c10e88270ade 0x154428981010ade 0x27c4022830b0a92))))) (q (q (q (q (w 0x251210ec01f0002 0x186415683e303f2 0xc2c2a8886c8727 0x6844af43958002) (w 0x95c159886a8747 0xe96080883706a6 0x32c0bf82c50735 0x11ca1dfc4e1013a)) (q (w 0x4043f983bf046e 0x343c5f44237811a 0x103469943f1978e 0x13b41df840d9506) (w 0x174c1f887f105be 0x8de289808d046e 0x14dc3f4808702a9 0x21dc0cc81a1046e))) (q (q (w 0x25843468c5f0926 0xb8407180ef1792 0x15bc28983a5021a 0x69c2a4840f0202) (w 0x19a428b89f10076 0x344185821d09ee 0x1bcc1ca801f0002 0x186424e8710846f)) (q (w 0xec2bb8bd707ca 0x266412b43958a1e 0x20dc1a987ef037e 0xe962bf84b3011a) (w 0x14dc3f4835318d1 0x36c41ca83a51062 0x69c080856f0a26 0x13dc28b89f10076)))) (q (q (q (w 0x7c09b830b043a 0x19a411b83a30de6 0xe4a00fc00101a2 0x317c39a8877093a) (w 0x258436e868d147e 0x43417080ef1792 0x152c0228237003e 0x145c4f8803b034e)) (q (w 0xc2c10e84f70cd2 0x6f200fc00101a2 0x34641a882f0392 0x20820d3c0171005) (w 0x44f841bd8652 0x40417c8170843b 0x5c40de882482e3 0x11410e80d1034e))) (q (q (w 0x44411080bb003e 0x73426840bb8002 0x320b8c84510c2 0x58c13941bd82c6) (w 0x1144538170843b 0x209c00f80bb0de6 0x5c633b836c8177 0x20da11bc0e30a19)) (q (w 0x27c4080822102e2 0xd0c1018b4a82e3 0x5c441b867705f2 0x44f881010442) (w 0x30bc31b8cf682e3 0x3c21d841b0b4e 0x343ec88290bde 0x79c10182050d82)))))))) (q (q (q (q (w 0x196c18088bb07b2 0x41469a88bd0a2e 0x19dc4f881010212 0x13dc0b887f9103e) (w 0x88400f80010cd2 0x209c2ba883682e3 0x11fc59d417182e2 0x4088817085c3)) (q (w 0x4dc17e850c82e3 0xe3440a42fd89ee 0x70c6b5430b8a26 0xdb64078a0901f6) (w 0x1141b680b3106d 0x152408080451206 0x1f84263881a8167 0x342c8806f0d92))) (q (q (w 0x1dd4226800f0966 0x14d46d2881312c2 0x55c220816300a2 0x11407d827302a6) (w 0xdb60d5854d0a92 0x204080821d0019 0x1524080815300ea 0xec080836d01f6)) (q (w 0x87605981ab021a 0x32461582a511fd 0x27d40d287e1014e 0x16440a886c91036) (w 0x3422684b30b1a 0x2584392800f0022 0x1dd46d2846b122e 0x59c2d088130822)))) (q (w 0xd6407d827302c6 0x2cc08681ab043a 0x40409b80450616 0x13dc33485170076) (w 0x15342a9854913e2 0xb385fa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980100183),(3,220453289377796),(4,900812294652559497),(11,8301796025073502961688),(15,6980116567),(16,846777897163235461),(18,8560262142083443769477),(19,120411020517574),(20,9002857885867424759941),(21,8560262138234951344264),(22,815204864639705113),(34,6980034601),(35,1035941177416278159),(42,51682885427225),(48,184665178586120209),(52,1085491220020068512),(53,3837138962656239214599),(71,1080969475564830864),(72,8389271629),(74,468400752277250055),(89,3671494985695742891220312024162356),(91,123708011618473),(93,57180443639860),(95,1085478022927237265),(102,9298285040065083605182),(104,6789221527038149967912),(105,14905261980171605827628),(106,7932969250889076744342),(109,87970930647182),(112,14429888659),(136,83569192656951),(138,139104395911349),(166,38551689127421308164375667378991325266),(180,9224227824150620029075),(181,137453719216275),(184,83569863745588),(189,9335043388883304874129),(199,855786744276238478),(211,6235684096838042304536),(212,4564086919122678446218276883660854),(219,10134151238),(220,7121298999747664085137),(222,10402971780),(236,8892344063958235553945),(245,7047484999105946919060),(246,1080962876816883733),(253,55617303078312078591131702),(254,7121289988698641997972),(267,2662693),(268,1319596477093814276),(272,92369178132567),(282,1153058960070795463),(283,9999974482),(292,10805051408),(293,220455974060076),(299,828762948294221974),(305,8855513642148115513494),(311,604171565363310549508228858004),(315,1013416031379857568),(317,12953575478),(322,9445818456957498335401),(324,896281202871910422),(326,756672911414575144),(329,9335065932171148787860),(334,688330328327469298499432153106),(336,24785635944015228852912134),(343,980482665629869768148489871384),(345,9335137989765790802070),(346,106115288473652),(350,139103724904623),(352,35667370430758767548620841),(358,132503299301521),(364,1040450275608019076),(368,4021714505176212094980),(369,5111739213405475959457847972274201),(371,4169450606598088564777),(372,15435898921),(379,2988696837048477204484),(387,1992356458997481521156),(388,106115557105833),(396,846777897163456660),(401,101167217877125),(403,140749837885593),(404,123708011634857),(406,34088551759894),(410,16779165879),(413,105014636109975),(414,855785096552431766),(416,103908211408928),(418,9076653868811761819798),(420,864790638552858648),(435,1013416030373150873),(439,6715263423305535332406),(440,68009456812148683121950784),(455,4575067281746565644332),(456,106115557138606),(459,12685058222),(461,16980091054),(476,174826644299830),(478,140753663090860),(479,5131994385306022792143294522597512),(480,77378373745326616365834400),(482,12953575596),(483,74356059178275094828253334),(499,16980385973),(505,9334921797192333467796),(518,38552277361872608682347533356196044936),(523,1747420847360221188),(527,37782769177570649783345175),(528,8892199942722308931744),(548,391858251249393671),(551,4401815258965170228012717729169424),(552,4353679326865501896711),(553,68725651243067),(555,1623493642813708484612),(556,47832447000596),(561,1153053457546215574),(564,106113677393944),(565,224306412503116),(578,140754267152567),(608,68725651152941),(610,1080973868241920017),(613,4612217497064990793783),(614,1842020080041762837),(617,123709689569481),(627,8892253978219376681096),(631,140749233717398),(642,123708011364494),(643,468396903785209861),(652,855784546461073558),(655,1153060608667254972),(658,118761685827734),(660,9076770979996205637767),(661,118761685852295),(673,6376087572),(701,139102986444852),(718,68726725247027),(719,77380587354615461377810580),(730,1071984270166769830),(734,4353940564784773193801),(758,77380550699847784445903020),(779,16174817449),(783,2804224892711754342406),(784,1139544862318362812),(786,9445818464106941382829),(794,238708374114467845),(817,75566866777478066511241399),(835,1315111018065862660),(838,224306882388046),(843,531472588946726931),(849,9445602263833815359648),(854,32989308690457),(856,32989040255001),(862,17181819070),(863,131401304367238),(872,139104395911361),(873,292763115857453076),(876,213856219611140),(877,104464343285907),(878,216055242866692),(879,1153056760711880894),(880,53331817504836),(881,213858904293420),(882,222652312633348),(883,3318039),(884,224851335888900),(885,1098981675520925843),(888,12080840725),(890,16980517047),(893,68009493705636830541693076),(895,17181425775),(898,3350805),(899,3186967),(901,1153060609338515663),(903,1153060608666992819),(905,3186971),(906,37782326455715629667622952),(913,3318049),(917,3252517),(920,3350821),(921,3186983),(923,3252519),(928,1112492474403037332),(929,217707194990636),(930,213861052039244),(931,222105241501740),(932,224854020571180),(933,33852284393686771224117264),(934,563000534983155748),(936,69823103940122639177228424),(937,4575224926977527496780),(938,8892344063958369771673),(939,68725986967620),(942,158475367860951619956052639748),(944,3187007),(952,3219781),(953,3252549),(954,3320805786572240232466),(957,16779108527),(958,819738698689454101),(959,30830929165428868883472390),(960,3285319),(961,3318087),(963,222657145061452),(965,217709342736460),(966,27381252195),(968,10200981525),(969,9224480036175314419862),(970,160950945671151469604966121478),(971,9076766462650871070886),(972,3318097),(973,9445818456958035034265),(980,1819489987679658030),(982,3318111),(986,1837536825943212090),(988,3219821),(991,13422633001),(993,123705863905344),(994,8301940157860812103828),(997,73751264213560905136504969),(999,67623992074276),(1000,77380587633871627583455436),(1001,32989040254996),(1002,828762948696899734),(1006,824242854582960260),(1082,1008905282778824725),(1083,463924093772251215),(1084,1080990366620786742),(1085,689131017068421254),(1086,84122438606985),(1087,846777897163497605),(1088,64877494984726),(1089,68726725247044),(1090,69823140833611887920095368),(1091,118761685926086),(1092,35667149065308140458000406),(1093,29139205824534),(1094,13221199954),(1095,9334876759545986883717),(1096,113260906021007),(1097,1071984270166614182),(1098,391843406298685460),(1099,17181819091),(1100,531458844581601302),(1101,118761685926038),(1102,118761685926041),(1103,99516071190662),(1104,10268893316),(1106,8302007711854148894856),(1109,8892186424225972928654),(1110,427891448395448396),(1112,139102986444981),(1113,1013430876934512800),(1114,12819316908),(1115,1153058959735447742),(1116,977365238222078024),(1117,101167352037526),(1118,101167352135830),(1119,833250047998476328),(1120,833201119059836952),(1121,7932955736791659724950),(1122,58035228545009892223819799),(1123,8523364151435908554902),(1125,1153060609204256956),(1126,1139544861244620988),(1127,837769048171552933),(1129,106115355779241),(1130,531454995955310607),(1132,118761685328007),(1133,563009333223759925),(1134,30240126828564),(1136,3320765255823988736044),(1137,132507191689388),(1139,968384434159108228),(1141,9076626847213796114495),(1143,1153027619828400281),(1144,855785096552530070),(1146,16107765865),(1148,1085491220020134095),(1149,1153060609606779061),(1150,1139543212782248119),(1151,105007722922016),(1154,8560262140434176327816),(1155,105015844151461),(1156,9445872508950931939516),(1157,1153060609002676412),(1158,1139511873076895892),(1159,12819292332),(1162,1153060607592603709),(1163,5839028244),(1164,65289927250955564112724121),(1165,1139534415481462938),(1167,37387422310420),(1168,1153045214162190489),(1170,118207768879236),(1171,7932928714643804045462),(1172,100615582834820),(1173,9445872482560236716185),(1175,7969822186295728988181),(1176,7969822190145161461893),(1177,45633759518740),(1178,140754468913390),(1179,900803498021822473),(1181,2140029502323630850052),(1182,139100905971886),(1183,32989040255012),(1184,3320765255824928448516),(1185,16980336855),(1186,531458844581601318),(1187,100617327853740),(1189,6644334612),(1190,9445818439364708327584),(1192,9445602264932790042685),(1193,508960090381426720),(1194,633898146676441616215547707565),(1196,16845750444),(1197,563017031214440493),(1198,12953575613),(1200,218254266122244),(1201,50581091942420),(1202,104466155307158),(1204,68727664689229),(1205,13423386789),(1206,9002857885867559002276),(1207,1040433780048076967),(1208,4169401049959085973512),(1209,137454927143102),(1210,30240126828569),(1211,13422338053),(1212,130300517498972),(1213,563000535318700052),(1214,563000535318700057),(1215,35667370430758767011749926),(1216,68726725246996),(1218,68725651431484),(1219,68725651308604),(1220,14765744338),(1221,37386952409108),(1222,9002839869819446468756),(1223,29140413874201),(1224,900799097895395409),(1225,247715573369208839),(1227,1153060609338491070),(1229,7674638263316085088398),(1230,563000534983155732),(1231,72845455256526777146785932),(1233,62870046267194771252543621),(1234,563017031214342189),(1237,68009493773195773224362132),(1238,292766963879641105),(1239,1153045213624377377),(1240,9445818464106941358256),(1241,3837251556495415623705),(1242,4169292949822187552793),(1243,4169432575156477370376),(1244,113811198836890),(1245,8117414164280642797713),(1246,131407143190700),(1247,5192891141994123632034088530215056),(1249,1040451924943102153),(1250,68009198656824039009681556),(1252,1126023616330735799),(1253,968379483134885942),(1254,12953559214),(1255,9076694401758298259591),(1257,1085473625417883808),(1258,9445602261634725052576),(1259,9445818456959042052256),(1260,1153045214363582624),(1261,8523409190731656921241),(1262,846777897163456665),(1263,633901169285962898889598427296),(1264,77378373745326616365760657),(1265,1126004373065261234),(1266,869295895434641574),(1267,74356280539203979342659716),(1268,990895284665188500),(1269,12282405017),(1272,6308945942),(1273,1022420481855627428),(1276,16106987561),(1277,855780147206471825),(1278,74357830281905344559374511),(1279,9076874545743393079471),(1280,9076622342514455814294),(1281,137455463809135),(1282,468400752277233669),(1283,132506654875825),(1284,828762948898226326),(1285,1071970524258156689),(1286,1108009217821393049),(1288,1153060608801169580),(1289,1153045214094958776),(1290,1139544861982597308),(1291,64986478234348858208944182),(1292,4169401060404647960601),(1295,1153056760711856300),(1296,869295344537772182),(1297,309519165997544756919897989124),(1298,16980123831),(1299,16979066934),(1301,140753998561452),(1302,373841655125557252),(1303,4169432588350818648072),(1304,31131979875570177766735876),(1305,140754468913342),(1306,139104731644129),(1307,752158315597078564),(1308,106115355779217),(1309,14646962506250328260612),(1310,9334975842585475760268),(1311,1837530776884428881),(1312,118207634620548),(1313,12148129964),(1315,132505581109372),(1317,508942496047636512),(1318,4575080794195117850668),(1319,1139543212782264511),(1320,140750441906352),(1321,12953329680),(1322,2393537277658033766501095275806724),(1323,3173083187703512612868),(1324,1085491218207965360),(1325,19608344260406572436115033634510094340),(1326,59929558360084),(1327,1842002486311985160),(1329,4132561614353581309996),(1331,531458844581371923),(1334,6510305348),(1336,9445872508401847296206),(1337,140754468659263),(1338,139104731668718),(1339,68725987065888),(1340,16980304065),(1341,139104395632813),(1343,3837386691973973729321),(1344,77380587633871627382005948),(1345,7674750854956036792453),(1346,139104731275454),(1348,17181941943),(1349,16980303936),(1351,62128917159968),(1352,132504104657077),(1353,175375997321260),(1354,1787959290313760772),(1355,68725986951200),(1356,2361457992901419450412),(1358,7564070390513779482757),(1360,139104395911358),(1361,1801474489457229870),(1362,247720521641435143),(1363,288265014660677676),(1364,288265014862004268),(1365,1085494518219350166),(1366,118209782145156),(1368,4353679326866038972454),(1369,74357203016034098152145046),(1370,68725651284027),(1371,8302025743298712903840),(1372,132504104698032),(1373,4353900032388126400519),(1374,1135039613288546406),(1375,22542136057861),(1376,35667149065323536305479753),(1378,860252403705200678),(1380,9445818460808339390640),(1381,135255903985854),(1382,200664764760108),(1383,141295566585920),(1384,140753663484094),(1385,1085494518957662409),(1387,29017724957488105341894660),(1388,108312969494662),(1389,3837359656632179695633),(1390,139104395649205),(1391,6174761028),(1392,135256105033900),(1393,1085494517548261569),(1395,1153056760711733420),(1396,118209849516210),(1397,132504104681649),(1398,9261364504478491115668),(1399,1108003719926571031),(1400,1135007168165814326),(1401,981902929958609095),(1402,563012080190726176),(1403,1040450275608436886),(1405,9445859000902171279566),(1407,118209849516213),(1409,6493974569610130817159),(1410,3837359659931050475552),(1411,2988701341748555882518),(1412,132503634845865),(1413,33853944681730844303654916),(1414,277331515423079926740690706493),(1415,463906499438460975),(1416,4353895502396998729735),(1417,2089231806845254059076751080964100),(1418,7674638256168252850309),(1419,609123927916993239555825434662),(1420,563017030878896181),(1421,1076486768202145926),(1423,9002857884217955917977),(1425,65289410679069454651039877),(1427,9335065917328413089945),(1428,9076770979996205768857),(1429,508960090515644448),(1430,65288783476248604302254213),(1431,972878684850626695),(1432,123709488111800),(1434,9445602263833815384224),(1435,9445818460806728720560),(1437,2804229396311381688324),(1443,6789122479188201316485),(1444,12282159236),(1445,12147925126),(1447,609136019573626447386241253544),(1450,161084493905996),(1451,1153022671958982828),(1452,4169459613797343305745),(1453,563000535318634528),(1455,9445818456958974894240),(1456,391858252256043033),(1458,34088551882774),(1460,436884899660742676),(1462,9445818456959310553289),(1464,1044962122311262409),(1465,140754267545831),(1467,140753663287486),(1468,140754468741301),(1470,436884902143926289),(1471,8818075149170713051206),(1472,1153045214430625985),(1473,1108004270019068039),(1474,562985691240636441),(1475,328780366661992465),(1476,508960090515251217),(1479,138003206561927),(1480,4501537032622733451317),(1481,8302025743848334500000),(1482,77380144857966262831538351),(1483,120960977617050),(1484,8781695141207319584934),(1485,123709555343565),(1486,1108005919353659527),(1487,4169459613797343305769),(1488,1040449724912705683),(1489,74357498236005667703169159),(1490,128108541313065),(1491,5839044630),(1493,1108005919353659542),(1494,70126220762173494038659208),(1495,65289410679057909309161607),(1496,5132068673496107718019775329861680),(1498,8523224525002509721750),(1501,100617260679318),(1502,116010759012502),(1503,8523251547150365376678),(1504,391858251249369095),(1505,1071984270166999238),(1508,224853684822022),(1509,68725986852924),(1510,139103322136766),(1511,131956831232073),(1513,77380587633871626241040558),(1516,1013428126947401881),(1518,131957436235919),(1519,563000534983090213),(1520,563000534513369133),(1521,531458295094239270),(1524,139104396042430),(1526,626473226744648405331644784657),(1527,1130538760830238870),(1528,9076870059187202670742),(1529,1130538760897486998),(1530,132506252443793),(1532,68725987008532),(1533,436899746289025041),(1535,9076653871010986516646),(1536,8855504629451168415892),(1539,9445602264933327044669),(1543,563003283762225172),(1544,8322285622),(1546,123709488177287),(1547,35667149065299893718212646),(1548,391843405828882440),(1549,139103322218702),(1550,9445872511701321916641),(1551,6644531220),(1555,432397797070323788),(1556,120410953269398),(1560,531472588476825619),(1563,554661821809682296806736838804),(1566,1747425245675167748),(1567,65289927187903518518485139),(1568,14362787959),(1570,8523413684433733386406),(1571,3209981195393813356548),(1572,309519165997490710974851874822),(1573,118211594469526),(1574,1153054010859167904),(1576,508963937866604583),(1577,140754267586753),(1579,563017029805154349),(1580,30830486416546749686530052),(1581,123709689569425),(1582,16980385975),(1584,30829305680793252013326340),(1586,609138438975003848568770707606),(1587,21761550277852453192908804),(1589,4169459613798484222000),(1590,139103053660364),(1591,16980353230),(1594,35667370430758766541848598),(1595,8781690621112601616550),(1596,71939646596761015184359593),(1597,7969961801733610045575),(1598,7933050317332106633369),(1599,18135842874295424141901830),(1600,65289410719601851297374341),(1601,3652847179899012030485),(1603,1918569482702643314692),(1604,1783478785128718412),(1606,1126035162746249388),(1607,27203708962205362278154244),(1608,391847256133115929),(1609,9076870068535266394247),(1610,74356870835014338048475289),(1611,7969822190145161552008),(1612,4353895506245625225257),(1613,508960090381090833),(1614,29138736037896),(1615,309519165997544756920166334510),(1616,3837386668332997222408),(1617,1153058959534121150),(1618,4353823444801282973703),(1619,4353854987594686193683),(1620,65289927187904618030112904),(1621,10268876934),(1622,7969682573058617966726),(1623,7932928701997742456968),(1624,1842007985816510510),(1625,9076901570639759335590),(1627,436884902143983641),(1629,161082346160172),(1630,8389492827),(1631,17181917367),(1632,118761685827737),(1633,3837251556495415607321),(1634,201764276387884),(1635,1035941177416278183),(1636,279808000370424894123485380652),(1637,563003284097769497),(1638,14647043587536429703177),(1639,247715573369307155),(1640,8389353540),(1641,25993897608793307228454916),(1642,37387422310425),(1643,8302025743298780012704),(1644,8302025743848065728657),(1645,143617668984422448746939432964),(1646,508942496182009897),(1649,17181818943),(1650,508942496182009901),(1651,563012080190865453),(1652,4169459613797343174701),(1654,53331683287072),(1656,30829748429675369062522886),(1659,68727664730189),(1661,4538430527368699109414),(1664,14647106637931078631428),(1665,292173496603584993958035791909),(1666,4353900032388126728239),(1668,50582433988613),(1669,414376250594353161),(1670,64987179156600257604927636),(1672,1787958190533656582),(1676,508963938873499696),(1677,508942496181723153),(1680,531472590289100822),(1681,139104731537598),(1682,436899746759057433),(1687,8486515684439812800662),(1692,68725651497020),(1693,8389353532),(1697,123709890969806),(1698,15101305038),(1699,184661330094096391),(1704,68726725025851),(1707,824258249155092630),(1709,864759304619032630),(1715,900819441544658998),(1719,1013430875927879830),(1731,16980353120),(1733,7305658333200229924999),(1738,16979329078),(1739,1085491219885859022),(1741,869295345343078550),(1742,160629229809119322389026540708877876740100),(1744,1783487578738401321),(1745,1639378441399410732),(1746,217711691669582),(1747,1139532215182164040),(1748,1139532214645293120),(1749,52780853542936),(1751,1992487063936565420038),(1754,3025590298257861427204),(1756,1837536825943236669),(1759,30240126869509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2075141 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209a0a8c5351149 0xf9c43640b38166 0x2ec0b880b310c2 0x2ce4138001003e) (w 0x218205dc385083d 0x15346ce4171803e 0x14342878517003a 0x36d210ec8dd0622)) (q (w 0x143c178801d0eea 0x34ec27b8311062a 0x143c150831284e7 0x31fc1be874685fb) (w 0xdb62638b588617 0x23c200bc0ed002d 0xe3608088c5079e 0xc44189801d1b39))) (q (q (w 0xe3406843938cd2 0xe366b7882e81a3 0xe361c6834f1089 0xe3441f834f1061) (w 0x1dd41c982eb01a2 0x1142a681a7020a 0x143c2868549003e 0x13dc00089f10202)) (q (w 0x2cc0b88221002e 0x40428981a881a3 0x13dc286854901a2 0x88400b800113e2) (w 0x13dc28b80b302e2 0xfea00bc0010cd2 0x3464e6816511a6 0x11a41e7819309de)))) (q (q (q (w 0x1ff44f886cd0202 0x7c000801700aa 0x9ca00bc22102e2 0xec1c280bb1b5e) (w 0x13dc33485171822 0x7c059801713e2 0x13bc14940178002 0x44400b40bb8ac2)) (q (w 0x4dc6d540178002 0x5fa088c017003e 0xfec12882691a86 0x12bc4e6816502ce) (w 0x141427781930d7a 0x69e40886cd079e 0x190a0d4c1c306e1 0x142c3ba8c830d02))) (q (q (w 0x1bec0d484111b4a 0x25840808517034e 0x444176844913e2 0x4022866909ee) (w 0x70c07780e701c6 0x8860b880170166 0x211c6d482bd0525 0x10540e183671096)) (q (w 0x69c28b86fb0352 0x70c11089f10202 0x11433484f701c6 0x5c0b8801f0002) (w 0xf2c16783fc834f 0xbb410e41a98d9a 0x433484f70222 0x4460d380b3003e))))) (q (q (q (q (w 0x20444078b271039 0x6a4422421d917e 0x7ec4f8810104ae 0x11445f821d0f86) (w 0x7412d84568353 0x43446e83110a1e 0x6a4176844913e2 0x11427b81a70222)) (q (w 0x5c0b880b30002 0x1dd46d2850a8223 0xc1a0d3c4f70822 0x2e40d241a9826e) (w 0x31fc12e825507de 0xc3c6d28495093e 0x1b40d482ed0e2a 0x2584377871d034e))) (q (q (w 0x9cc07380ef0dba 0x4dc02283851a76 0x1b1405d41a58076 0x38c08081a510da) (w 0x13dc33485170356 0x408889f102e2 0x2ee00b801f0166 0x30420b8c2a10629)) (q (w 0x27c43348517034a 0x13dc00f80170002 0x115a00bc0b30222 0x2374188801d0706) (w 0x143c00b82ed021a 0x27c428b803b0176 0x19a427b80b30222 0x1862000c001008a)))) (q (q (q (w 0xbe45da40178be6 0xed415683ec803f 0xe6c4f48250808b 0x2ee14181f88167) (w 0xa12088cc310d2e 0x101464741a58daa 0x39407586e8834f 0x7e6486886c8353)) (q (w 0x54a0a8c08d02a1 0x16420fdc0e30356 0x2594128421d89b2 0x70c37d4221921e) (w 0x9a612d81d684af 0x2752139c0fb0f89 0x652142c3c10612 0x17fc2d8429397ba))) (q (q (w 0x2d8458385808543 0x2fea15ec10b033e 0x122c2c843078342 0xd9e1d689dc8613) (w 0xc621b8c1c507e9 0x31621c6c0fb072e 0xbec4674393807a 0x14321cac31d0632)) (q (w 0x7d42d343a38aa2 0x176c64f43a58be6 0xf9e6288c608783 0xfc630d84990c29) (w 0xe6a208c6090d81 0x2b9c5154415853e 0xa160e482848837 0x107e30286731469)))))) (q (q (q (q (q (w 0x180c12082970d79 0x167c1cc893d1612 0x180c2f6429786b2 0x110602c81428733) (w 0x1b02219c6050865 0x247a223c19717ba 0x126c1c94457803a 0x13dc28e88810666)) (q (w 0x123e147821288d3 0x12562a9854d11c1 0x177a24cc2831551 0x67464d449d959a) (w 0x128e1e98964893f 0xa121eac3d5068d 0x3440ca4285869e 0x7ee02881fa81a3))) (q (q (w 0x1a8a13bc1c904ed 0x3222268c1c1139a 0xb0c1fe45058e6e 0x13460e084d1079a) (w 0x186228bc1f71275 0x26f444945398992 0x1c9a2a0cbbf05fe 0x75c2a581610e26)) (q (w 0x43406b838306fa 0xc44189850d0006 0x35e27b82ed05fa 0xc44189838303ad) (w 0x151665d81d682c3 0x15561d983b51275 0x34a1dfc563077d 0xe6c46640d38766)))) (q (q (q (w 0x5c448f456b8ac2 0x15c61d8895082e3 0x3422b9c25b1499 0x185c1fd8bdd0586) (w 0x19cc35e81af074e 0x1d4a068c3cf150a 0x3b45b444bd897a 0x1822bbc10b0aeb)) (q (w 0xa6c19e4061833a 0xfe413583c48b2f 0xe9c0e0892b1196 0xe9e47e8be884d7) (w 0xec41fc81991129 0xbb41888c9106f6 0x293c313459f81da 0x168650385fd17d2))) (q (q (w 0x16822f5c9f9102d 0x13422f6c5eb0b72 0x181c2d844d186b6 0x17e626885ec8bef) (w 0x17e417484d11031 0x13463638001100a 0x21ac1ad82dd1255 0x16ec5678805102e)) (q (w 0x134434a80010b86 0x17e61ad881689a3 0x410a85ed05d1 0x17fe2f184728bdb) (w 0x9a64ba82690d61 0xa3451283610b3d 0x17b409b8695101a 0x8da068c0d109a2))))) (q (q (q (q (w 0xd5445883f30a92 0x17b406884f7102e 0x8de358882681a3 0x21ac146c5bb10d1) (w 0x211436380d087e7 0x9444b785f681a3 0x19ec63244d18ce6 0xebc3018a108b3f)) (q (w 0xf4c45a45ed8736 0x185e2b088cc8bef 0x56a321c4d70189 0x15c0a2466d823e) (w 0x1a9c24587d08d0b 0x82610483d48d47 0x2c521eac43d0a1d 0x16c4b846dd98b6))) (q (q (w 0x1bce2f88cc88ddf 0xf6408f82630669 0x1bde0e9830e84c7 0x8a2104c67b0411) (w 0x14bc4e1405b80b6 0x1c0634c8db88dfb 0x1c2a00fc34b003d 0x1b3462947038d8a)) (q (w 0x1c2e3388c308e13 0x1d4234bc6710d2d 0xd6413947118116 0x1c4e33d89fc84e7) (w 0x323238ac5c31941 0x19bc64c47198cee 0xb0633782c08e37 0x16821d2c66f0749)))) (q (q (q (w 0x1b0c2f645a18d96 0x7ae1a581ea8bdb 0x305a135c6c704d5 0x19c4652471d83ea) (w 0x1b7e1e786de8e43 0xefa002c0050221 0xda43ae41118116 0x52e0a5814c877f)) (q (w 0x53633283ad0dd5 0x276a30fc0370c3d 0x19bc38e46eb8a62 0x1b7e36586de8e3b) (w 0x11a2002c6710009 0x18c0a344698ce2 0x196c1a347258336 0x27ec110464f8c9e))) (q (q (w 0x2b40ca4729921e 0x1cbe54088ca8e5b 0x89239ac6051415 0x33142fd47378b7e) (w 0x197c17d84d08bf7 0xeb41b38b1f03ba 0x59c0c947398cca 0x1cfe0ea83128e7b)) (q (w 0x5143a7c05108b9 0x10461ed84108ea3 0x190a3a9c07b02a9 0x6c42c84643815e) (w 0x2d841c9832c8eb7 0x1a5c27b80eb0216 0x22c088840c8727 0x1d22088c4ed035a))))))) (q (q (q (q (q (q (w 0xe52206c2b7055a 0xba440b4395927a 0x20542e1886289db 0x1d7e3df88168ebb) (w 0x1dae34486c316e5 0x42f5800109da 0x2c244aa84d08edb 0x1fbc16f81108eeb)) (q (w 0x95412e84770172 0x294187806d1676 0xc2c3d486ed0a16 0x1b9436c868d0df2) (w 0x39c0778bc912c2 0x214406b8b0f01c6 0x21dc2bb844905da 0x21a443088370b82))) (q (q (w 0x16e427b85130dea 0x1dac413876d042a 0x1d6a052c0d10002 0x170442884e91b0e) (w 0x2942b786c310d2 0x3162052c0010ed6 0x2d840a285690e42 0x3ac0cf80550216)) (q (w 0xe52088c4f701ca 0x152447d425d8cca 0xbda16fc6c30d12 0xaf40a28581006e) (w 0x3940cf810b16c2 0x13dc286850b0036 0x1fbc0438296857b 0x18b425985810342)))) (q (q (q (w 0xd6412e82c70c06 0x143407182bd100a 0x1b0c430883705be 0x42dc84f715ba) (w 0xa5e052876d01a2 0xaf642885c110d1 0xa5c3678b790149 0x41400a8b3a814b)) (q (w 0x11f40a081470212 0x10ec27b850f0a1a 0x4160cf800111ea 0x209c0fcc34b03f1) (w 0x44407180ed106e 0x34434a8599020a 0x201447a843b0eda 0x3654082c0a50002))) (q (q (w 0x294000832507e6 0xa5e22c88368223 0x7e2088c8050222 0x3b441380e30d2a) (w 0x19cc69141f9900a 0x2d8424d83930762 0x4440fc883700aa 0x13dc402810510c2)) (q (w 0x166447a843b0eda 0x15600080a507e6 0x243c18982eb177d 0x90413281d1104e) (w 0x23d404685b9175a 0xd4c05283f3040a 0x4163b6800100aa 0x41400f888f1251))))) (q (q (q (q (w 0x405283f30eda 0x112406b410580aa 0x43414440d789ee 0x112420082fd08be) (w 0x16e433484f7122e 0x14d4176843b0002 0x85441380d710c2 0x1db447a808d0876)) (q (w 0x294082883700aa 0x1ce206bc0d10002 0xd6405283f30b72 0x43b6805501ae) (w 0x23d4080815081af 0x197c17f84d0820b 0x994102890f177e 0x8141a9823f0482))) (q (q (w 0x23d404683f30b72 0x6843f741118002 0x2cec3888a8f02a3 0x158c28584730802) (w 0x7e621d85490ab6 0xe6c05989bb0fdd 0x2cec547877b0342 0x1a24071843b0a16)) (q (w 0x21ac0fc80550356 0xfcc06b80e701de 0x1db4052800111ea 0x31fa059c4f701a2) (w 0x152c38087b5048e 0x13343c68b910166 0x13dc34a88610892 0xfcc2cc82150cd2)))) (q (q (q (w 0x20dc17680d701ce 0x209c3b680550222 0x1bea059c0a50002 0x10ec23481ab0202) (w 0x44441b82ed0166 0x1db441380e701de 0x2941f9859911ea 0x35c07180550002)) (q (w 0x4040cc8c368167 0x4462898ba707de 0xdec0888105174d 0x31e463b840f063a) (w 0x80412082a5052a 0xd6412e824d049e 0x35c07180b30cca 0x23d41f98055011a))) (q (q (w 0x1db400085b901a2 0x16ec4294055814a 0x136c2c640a590aa 0x62462d80c48167) (w 0x2bc0cb40d182ce 0x4161258aa281af 0x342088c29104a1 0x2ec2068c0970362)) (q (w 0xc420c4c37b07ca 0xda467841f985de 0x1f4c141872104b6 0x237464883331832) (w 0x92e085867105da 0xe0c18a825507dd 0x9760848684849f 0x242a144c19b170d)))))) (q (q (q (q (q (w 0x17a412842918bda 0xbde27e851a85bf 0x5ea17ec4ff194d 0x29c062417b835a) (w 0x121c25384728617 0x43e08784508727 0xcca1cac0ad1155 0xcfa228c2ed03e2)) (q (w 0x1fba266c6530cc2 0xf6c5e944fd8992 0xf3c5bb44ff8d12 0x2965e780a48a37) (w 0x34a316c1cd0f35 0x194e1f783eb056e 0x1a16175810111e1 0x135e27084d708e5))) (q (q (w 0x145620785150ea1 0x340237acd671045 0x24c0bf46f9821a 0x1e1c3d486528127) (w 0x1c063c1873a8ca7 0x1c4641d85c51061 0x1c8640385bb1011 0x1ce642485bb108d)) (q (w 0x13fe36284ff1799 0xd1a39dc63f1a09 0x137c2394751825e 0x71c66c44d589aa) (w 0x1d4610687508eb7 0x16b43b5c4ab0c15 0x1964327852d0536 0xa6e33b86bb0d7a)))) (q (q (q (w 0x148a3b6c127118d 0x255412847778a5e 0x1a3c34887130b5e 0x17f45038ca30cae) (w 0x1dda389c3cb0d96 0x1e0e33e89c90cb2 0x323c2c64b0a45 0x14f42924787804a)) (q (w 0x1e3e499850c8f13 0x2c623cdc1e919b5 0x1724635479d8bb2 0x1e7e09383468b93) (w 0x29c23d0c47f0bbd 0x13a435147a38d8a 0x1a8e34585570b16 0x19e466382a304a1))) (q (q (w 0x216c2388bab0a4a 0x1a8c27986230c3a 0x5b40c081850306 0x6ec02a846f08e2) (w 0x1aac13a858b0b1e 0x5b634585570d4e 0x1a2c0b684ff0a8d 0x149c42d416d8aae)) (q (w 0x191432585470302 0x163c345805502da 0x15442d416d8aae 0x60e5c184348303) (w 0xcc02f82ed19a5 0x6160a081470622 0x5c2237c6750e11 0xd1a0b8c64105e2))))) (q (q (q (q (w 0x1914659404d809a 0x13fe212852289e7 0x13fa30ec4ab0c55 0x19742db44ff8a5e) (w 0x28d2311c6790a46 0x19143c2468b8cea 0x1aae33a87768d47 0x2f0a21bc521086d)) (q (w 0x31fa290c605085e 0x2ad43a147098bba 0x19d4691477796b6 0x1e9634486ae8f0b) (w 0x1bda3d3c3c91185 0x5451646f78712 0x51c288850d0066 0x15441947ab8282))) (q (q (w 0x1ec600088408f5f 0x17863a487c70bc1 0x1e1a3d9c385061d 0x19e45d085330a52) (w 0xe141f445298852 0x1ed629885928f0f 0x1aba3dbc55f1725 0x158e2b186211802)) (q (w 0xbb407380ef14a9 0x12b42578bf08c43 0xd72257c1970cea 0x34423ddc1571a1a) (w 0x10642d547c381ce 0x14323e2c66f03ee 0x129421a47c989f6 0x1f464c2850c8f9b)))) (q (q (q (w 0x220a3dac6cd0f69 0xc423ebc4030bb6 0x2eea34cc63b0d32 0x66c1f747d98266) (w 0xf241a347db857e 0x1ca21a3c67d0266 0x14c466047298266 0x1f5e2a987d68fc3)) (q (w 0x1f8e07280eb0dc9 0x15e23fbc0671939 0x26c0bb47f98aa2 0x203e2e38000901b) (w 0x2f0a408c1cd1165 0x195c34786910eea 0x1b245b985fd0b9e 0x5b6362816c8eeb))) (q (q (w 0xc3c18880ef03ad 0x32177c37d05de 0x1cc185481380de 0x20560d089ac80e7) (w 0x16002850505f9 0xbf606584a90185 0x1cda164c2c91399 0xaec3c344a98576)) (q (w 0xf061d283c08a0b 0x14921e3c947078d 0x10bc29147378956 0x9641f748198cf2) (w 0x1644c9425984c2 0x36406f81769037 0x207e1c0879a903b 0x330a3d9c2ed0f65)))))))) (q (q (q (q (q (q (q (w 0x125c26748218b96 0x12f2267c5810afa 0x1b2456444bd896e 0x15440488580904b) (w 0x20ae07c81549053 0x32440c9bf0d71 0xb6616c81310256 0x1e6a447c9cd07f5)) (q (w 0x59c0ca489585e6 0x275416489e09147 0x18bc2fe85d48593 0x9c5ce84348bab) (w 0x4cc33e852c914f 0x17c02c89609153 0x22be33e8b289157 0x22c609981af0325))) (q (q (w 0xcca459c4710ac9 0x22d632084fb0f36 0x1b0245fc6cb16e5 0x225c44342938526) (w 0x2c42461c4a7094a 0x6c4a048c59576 0x14b2463c50b0a1a 0x29d219cc6610672)) (q (w 0x233630088c98cea 0x76c20280190a1d 0x1b8620186e0919f 0x1ca2037c06f0615) (w 0x1b2c317430b835a 0x234633a8ae08e53 0x19f4180812d0685 0x1c4e33d871291af)))) (q (q (q (w 0x2b4246fc68f15f5 0xa7c49a48e58d96 0x23a634486bb17a6 0x1ffa471c8e30e31) (w 0x442411c82301f6 0x1bda088c37504ce 0x2372476c95b0c76 0x18d631a80e90026)) (q (w 0x63a039c4e100e5 0x63e0d68a390786 0x1d421e1c6911889 0x26343ea44e18cf6) (w 0x154400475185f2 0x23de3e387a091e7 0x238247dc2ff120d 0xfac352827f08f6))) (q (q (w 0x11ee5ad8ab507de 0x1c0621187010175 0x23f632b869109a1 0x2ee19880bb0665) (w 0x19fc31b8b7f0d81 0x240e0b281949203 0x10da28dc6cb0a35 0x6ec06b44378096)) (q (w 0x18b636a862c921b 0x12123dac1cd0f69 0x4cc3d344858d1e 0x1e7e33e879e8f4f) (w 0x43a3cbc67d0f2d 0xf24458410f8ce2 0xf0e32b83c28793 0x158a338c03d0e01))))) (q (q (q (q (w 0x19bc63a45638d12 0x22c633788c48e03 0x20923ddc5330f75 0xd6c13b48c589d2) (w 0x21adc0010bd6 0x16ec43849118bd6 0x50c30f8ba69227 0x245c27b850d08fa)) (q (w 0xa5e14b8804923b 0x27c4001849b1281 0xa5a48ecba7123a 0x3b4416429786b6) (w 0x1bc414b482d9016 0x17ac19480b706b6 0x112456b40b78002 0x209c41b80e701de))) (q (q (w 0x100448b850b0a7e 0x4040a58ba713e2 0x15bc4d586fb06a6 0x19a400085b909ee) (w 0x21ca0a5c91104e6 0x10b41f942739226 0x245c006840108be 0x52c07180f301f2)) (q (w 0x23429a80010b72 0x21b20a5c1c31222 0x42448e429780aa 0xc4448b847d02e2) (w 0xe14076897d1a76 0xa5c21d8845100a 0x20da084c0b70296 0xfcc080810b003e)))) (q (q (q (w 0x50c01b877e803f 0x245c286847d0a9a 0x166414b843b09ee 0x2e9c4f8849b07e6) (w 0x20140848827003e 0xca600089110296 0x142c2a9854d184d 0x22c27588850802)) (q (w 0xdc0a2819b0fde 0xca407580e518b2 0x2e9c4f8840f0936 0xfcc4138599003e) (w 0x42b78845100a 0x52c14b843b09ee 0x7e08480b71222 0x34ec65e8b0d15bd))) (q (q (w 0x2de27b84670a9a 0x426364868f16e5 0xcc20a5c90f17fd 0x42c17686b10ae2) (w 0xa140d28837104e 0x18b416e88050392 0x13b400f86690daa 0x10043a741a58002)) (q (w 0x42dc89170286 0x1fba142cba7081e 0x145422e819b0116 0xca620784ed0b72) (w 0x1a6274819900d1 0x51401b81a908d5 0x15242a6855300d2 0xa1419484010a16)))))) (q (q (q (q (q (w 0x13dc5d389f10936 0x694422801f09d2 0xde000805510da 0x19fc413879d0c5d) (w 0xef465f834505a6 0x20dc36483d90cee 0x16e401b81010216 0x69442284ed09d2)) (q (w 0x7c000805510da 0x4040718256806f 0x103c2008ba7122e 0xdc402875503b2) (w 0xde00084ed003e 0x195c4ac828f0b61 0x20945b980698ce6 0x42dc85fd0d92))) (q (q (w 0x42e01b801f09d2 0x42c2fe86c90c49 0x16e400f84e9006e 0xaf4000401f8002) (w 0xaf43ba875e806f 0x2e02085c01f0002 0x42c47a41a58d9a 0x1a8200fc01f0002)) (q (w 0x14fc350410b8aa2 0x1a8c47441d98d02 0x136423942578d8a 0xa3e25d8cec850b) (w 0x16437481a9199d 0x124202fca5f00be 0x14b2051c0a30bce 0xc84323864b046a)))) (q (q (q (w 0x21020d4c67d05f2 0x2ac41124329803e 0x1006092800c86b7 0xdae1b583690661) (w 0x1ca22ec0fd03f9 0x166c2344073813a 0x11a62f0861288cf 0x242a23ec05510b9)) (q (w 0xe141f7449b86f6 0x5dc08881948977 0x16aa06dc0db02c6 0x1cf2275c2830516) (w 0x12242c945158356 0x60c35145358b1e 0x15c630389588307 0x199c2e181f11111))) (q (q (w 0x1a063db8af28c5b 0x151e0b385590a8d 0x484374c53315ed 0x5841c18cba8de3) (w 0x19c437080048df7 0x1c2c34b8ba70b36 0x433484f7021a 0x1a3c0b38292800b)) (q (w 0x22044ef82e4821b 0xf2c1fe83f904ce 0xa4e34786ba84cf 0x92172c6cb1591) (w 0x3d44f3402589a6 0x2bb21fcc2f901fa 0x13ec0d3459b8c8e 0x69e288850d09f2))))) (q (q (q (q (w 0x19c60928533175d 0x3234bc2f9124d 0x226a338c671187e 0x1b86298811b0a06) (w 0x2a5a3a7ca030c31 0x27fc5a74755833e 0x1dd632386b68ebf 0x1d1a0c1c64b0305)) (q (w 0x224656477f8fc6 0x22ca044c5250856 0x1d2447b442b88da 0x11ac2ef8cbc88db) (w 0x26c4cf479d8f8e 0x121636684849103 0x198e12889590cc5 0x32f430984b70e89))) (q (q (w 0x14b42d686c0910b 0x22ce34486d69113 0x1d4a044c5330111 0x11ec2c048f781f2) (w 0x9f414085aa88f7 0x199c27583ed0b57 0x244e2e180009223 0x1b3413b82c904cd)) (q (w 0x9de6238ba684cf 0x18f41998aef0b51 0x1b8a164c64109ea 0x1ef419785a9876a) (w 0x245e20287a10f36 0x24762a1801b080d 0x248e00a801d0455 0x20aa220c1070881)))) (q (q (q (w 0x48416c835d0102 0x11c446f482b8dd6 0x1a06297868091bf 0xd6a023c4ad008d) (w 0xd5c4e9435b83d2 0xe444134357904e 0xe861d088268723 0x3112256c1031625)) (q (w 0x19cc14949278862 0x192c1a687509253 0x24ae00f885a8ea3 0xd740c880810379) (w 0x5540ab8c7b008e 0x1f4a0dec1210f76 0x20ac0de892d81c6 0x7c42d87e10a62))) (q (q (w 0x6f618283dd064a 0xec430680cd088d 0xf743358d03122e 0xa723f0c2ed0d2a) (w 0x1c9c38386e3076a 0x19d442887e103ae 0xc9428981210f76 0x1ecc402830507ba)) (q (w 0x18e428586830cfe 0x236c1768be10216 0xa7643085510cd6 0x2f0463f85cb1675) (w 0x11fc14e885b0002 0x18e42858be111b6 0x39c07785510216 0x24b43e9886105da))))))) (q (q (q (q (q (q (w 0xe1409b81ab037a 0x2f41bd8092837b 0x18c0a380e30fb6 0xfba049c2bf0336) (w 0x30425840bd833e 0x21b2060c6090546 0xa7627b80550746 0x5ac181817513c5)) (q (w 0x11cc128800d0d26 0x26c05780ad014e 0x3020b5c097013a 0x11cc006804b0092) (w 0x65c0b3816304a2 0x6b40b581951206 0x17dc04b809d0136 0xf3c42240c18136))) (q (q (w 0x21b4430816b9996 0x3cc402855b1a8a 0x11cc4c480f7104e 0x102a06ec0dd015e) (w 0x94413a849108aa 0x163408883750196 0x5d66a284e502fa 0x28f20b5c16b104d)) (q (w 0x21840b5886d0736 0x3dc40280dd02ea 0x58c06081ad01e6 0x201206ec0ad015e) (w 0xf6441b8ccb037a 0x209c422886d10c2 0xe5c4e6839b1a8a 0x2b406e817702f2)))) (q (q (q (w 0x58c06081ad015e 0x3760b181ad0322 0x5120b5c4db1a89 0x21844ae8845033e) (w 0x30c063805102d6 0x207440280db02f2 0x404450818d01b2 0x58c06081ad01ba)) (q (w 0x209c396839681bb 0x6520b5c1ad0aee 0x5ac4308d45015e 0x201441b817910b6) (w 0x228409480d90256 0x3740b180c1035a 0x3740b181ad0326 0x211439689cc82d7))) (q (q (w 0x3740b181ad02d6 0x5ac40e819282d7 0x3040d6816301ba 0x16140d4836281bb) (w 0x24ac18c804111b2 0x2114483897d104e 0x63c088816f02ca 0x1c440281970322)) (q (w 0x3142a4806f0082 0x11cc05784db018e 0x5960d885590abe 0x28e416a83c51205) (w 0x4cc1b1802082d7 0x5ac0ca890d02e6 0x36c006807d00f6 0x6c426d80c5018e))))) (q (q (q (q (w 0x15642af8473015e 0xf641b1416f8182 0x209c0b781110042 0x201400f885b12fa) (w 0x1524006807b00fa 0x36c062856110da 0x136c063816b108a 0x156423980af0182)) (q (w 0x3040b281b10abe 0x66c3f7856110da 0x2be17a88948043 0x2fe206dc0ed181d) (w 0x1e84288416581da 0x5be60a800c82d7 0x114a0bac6351529 0xa0c2b941798702))) (q (q (w 0x5f6199833106d6 0x1a940c6c47f1615 0x18e4077850b17c2 0xbb42a8810b133a) (w 0x144400e8b0a831f 0x145a0c8c8dd1302 0x19ac44c83330506 0x2c8c33841a985da)) (q (w 0x9d603087f2837b 0x27644eb8d430b29 0x13a429786d50392 0x19a4333885c85ab) (w 0xb5616a892a86eb 0x21aa205c0ed12c5 0x7c42e42d585aa 0x1156548882688a7)))) (q (q (q (w 0xc5216ac2d510a1 0x78c22e449184be 0x209c548886a88bb 0x145e02a885889b7) (w 0x1fea2adc0e51675 0xdf4356455f9996 0x15de25384f08ae7 0x1616188863b1631)) (q (w 0x209a133c1c904cd 0x1636665802d805a 0x204a2cac09111c1 0xbda334c15511ee) (w 0xe4c23042f78ace 0x18821c9c45f0b6a 0xbb4198832f0072 0xcc4057832c88c3))) (q (q (w 0x159e1c4881e815f 0x1ba213c4270e69 0x374006406f8366 0x2b41ed81948b6b) (w 0x290c1cb880c8ce3 0x1a4e07b81630ce2 0x19c40bb809b1485 0x104024839282ef)) (q (w 0xe4e2a88a188083 0x1fca356c6051269 0x16044a984c5898a 0x17742ce46d58876) (w 0x33c2383c331015e 0x18cc45a472d86fa 0x51c0318a528e6b 0x8d40c140638332)))))) (q (q (q (q (q (w 0x1bca0c1c6470d46 0x8d630a861b08f2 0x11e641d87db0fc9 0x12a2351c4f70ead) (w 0xecc2d444a983e2 0x1d5e33a88de8b53 0x24d23ddc39f104d 0x1f8633a88870956)) (q (w 0x203625c85690af1 0x1adc315867f12f1 0xf3c09586da9027 0xe7c11b412b835e) (w 0x33dc463423786f6 0x119c199439f89ee 0x2e9c00d839f0c76 0x4351829d000a))) (q (q (w 0x209a002c66b0aa2 0x2bac55c40298052 0x7d40fb877e873f 0x119e2128cc083eb) (w 0x1f3236dc5cd1731 0x26c4cd80c30086 0x3b43d54043808e 0x1dfe2e688c48187)) (q (w 0x1ae63018b950d71 0x1d4a07dc0fb104d 0x11c445347538366 0x20761ec82928f9b) (w 0xfbc58c82550f9d 0x230a12cc38304b2 0x209a3e7c7b50d9a 0x78c41343a98752)))) (q (q (q (w 0x7760ee882683c7 0x209a18dc31b104d 0xc8c413431f863e 0xc7618e88268647) (w 0x209a1cec39d104d 0xc6441343218642 0x207e43f88268633 0x209a07fc0ff104d)) (q (w 0x3d441340f781ee 0x3f607e882681eb 0x209a332c665104d 0xd64413435586aa) (w 0x7860f0882686b3 0x209a1a5c34b104d 0xbe4413434d869a 0xbee17d882685f3))) (q (q (w 0xd821b2c30506c9 0xc141af4361860a 0xd76182835c86bf 0x209a18bc317104d) (w 0xeac41343ad875a 0x21fe4b688268757 0x209a1cbc397104d 0x24f4413488793d6)) (q (w 0x22865048826912b 0x209a462c9f3104d 0x1f2c41340e181c2 0x231e50b88268f97) (w 0x209a06ac0d5104d 0x29ec41348df95ba 0x45608a882691ef 0x209a481c9c5104d))))) (q (q (q (q (w 0x2bfc413426f84de 0xb361668826921b 0x209a48bcc3f104d 0x3204413492d965a) (w 0x24e650088269267 0x209a1a2c345104d 0x2d2c413493b9aae 0xd261a48826927b)) (q (w 0x209a43ac30510e9 0xc140f649479486 0x7ae0f5882683db 0x209a3a0c741104d) (w 0xd9c413438d871a 0x5360a6882686cf 0x20b20fec1fd104d 0x1a5c413482d860a))) (q (q (w 0x166e2cd88268d2f 0x209a1fcc3f9104d 0x227c41341bd837a 0xc16182882a913f) (w 0x209a3a8c751104d 0x1a4c413445d88ba 0x5de0bb88268d27 0x4c2878641131d)) (q (w 0x14c43e64827802a 0x162c0a785909057 0x25260838d46829f 0x44a4a7c9231445) (w 0xc524a8c0070e1a 0x1cfa22bc0ef08ae 0x22cc35e40e981d2 0x251a39fc6730d82)))) (q (q (q (w 0x182a459c3971376 0x3840b7460b93fe 0x1bcc0ea8a5a82df 0x134c37e875692ab) (w 0x33ea2c9c59316be 0xcec36049578c62 0x2dc430285d10c46 0x148c32e86590a4a)) (q (w 0xe5a19dc4290cf2 0x1b920bbc1770ce2 0x1a1a311c79b00b6 0x50a338c5dd1976) (w 0x15645fa414381c6 0x155c2ae8af28cf3 0x1a1e0d88c4c8aaf 0x2576197863f14fd))) (q (q (w 0x257e33a868f0d6d 0xc124b0c2ed0665 0x49c3a843058a62 0x195418f4751915e) (w 0x29740c8431f8c8a 0x22c44a841919302 0x259632084fb0666 0x25760f8866f12b9)) (q (w 0x25741d886ff0581 0x1ed424488108dff 0x2046090852c8f6b 0x1a8458c84830bbd) (w 0xb2c1fb4483870a 0x16a420b42cb8d96 0x3bc230893f12cf 0x265c088862692db))))))))) (q (q (q (q (q (q (q (q (w 0xeb407d831c8223 0x259631e896492df 0x19ac143828b1289 0x2f843418544850f) (w 0xa1c30c428b8d42 0x5a2a2c5c70556 0x237441e40178556 0x136025804c92e3)) (q (w 0x75a328c6511595 0x1b245bb497996aa 0x26260f183209307 0x134c2c5498d8752) (w 0xc3c12f86149327 0x3142187c383056e 0x131c04949958986 0x238424a8d388127))) (q (q (w 0x265e0768724898f 0x1e723fcc4c30ff1 0x12dc3094999892e 0x22be29888ae933f) (w 0x34624d0c0ed08c1 0x2224d3c49719d2 0x4b429649a98242 0x2d52096c67d0a06)) (q (w 0x740eb84f90806 0x3b4205850d0a22 0x251401c88989357 0xbb45f0896c8073) (w 0x22661c2897b0cd6 0x1eaa4d6c7c3034d 0xe6a23bc51108ee 0x137c2f1890b0d72)))) (q (q (q (w 0x26ee071832089bf 0x147a25ec4c30979 0x1b143458785082a 0x15a400244158ac2) (w 0xa5c14e8c4713e2 0x1b140b68992800b 0x172c02d416d8a5e 0x15a62ae890880b7)) (q (w 0x147a484ca790301 0xc62184c55d0612 0x1d1a2aec35503c2 0xc2423946238c46) (w 0xed41d986228613 0x1fe63fc87fe8c47 0x35143ff852f0eb5 0x28fc24984b71006))) (q (q (w 0xab43ef874911c2 0x1bcc30a8613057e 0x2ad428481f88eb7 0xf42d2499386fe) (w 0x1d0c31b89570f86 0xe1455a86a1133a 0x26f62a48812807b 0x5a24dfc5511301)) (q (w 0xf1426888fd0606 0x40c08386d882d3 0x327401a80ba8607 0x1c9c399830312c2) (w 0x16ca01ac66b04d2 0x31aa05dc5b10866 0x7c41944338bde 0x10a435544d1906a))))) (q (q (q (q (w 0x23f617680348e67 0x205a0bdccab02f5 0x240c35d42438486 0x8c2cd831f0d9a) (w 0x21840e6853102ba 0xc7e42d82b501fa 0xad40e689170019 0x216c18f88610a62)) (q (w 0x15ec2468a14863f 0x2572246c6650742 0x197c18e457b8b82 0x23640ad45c18c92) (w 0x49443081cd0a62 0x73642d82b5063e 0x7043dd83cf07e9 0x7f218fc2a5056a))) (q (q (w 0x74446cc0fb0f76 0xc7c02888170456 0x13b45d0800c863f 0x205c3df808300ee) (w 0x35218fc85b063e 0xe7422e40d58796 0x21ac27e858088bb 0x13b422e88d089db)) (q (w 0x154449981990396 0x24940e6885b0a66 0x239c292445d90b6 0x11740ac80fd01ea) (w 0xc7c42d82b50a66 0x20dc09280d488bb 0x214a06ac89f10b6 0x14b4207843114fe)))) (q (q (q (w 0xdac45a44ed8cea 0x1014003870d0226 0x4dc018812509da 0x13ec31e84f50a22) (w 0x216c00682610a1a 0x143431c86a10cd6 0x38c06a87bf1302 0x7342a880f501fa)) (q (w 0x32ba018c45d102e 0x264426240d5856a 0x204c13885d481eb 0x1b2c1ce82d70632) (w 0x12cc07a867511a2 0x3540cc81cb0b02 0x11740188551056a 0xc60e6885b063e))) (q (q (w 0xc4436866504d5 0x37c2004031856a 0xbec348837902a6 0xf141fa88d3045e) (w 0x70446c855d03ba 0x216c15a80fb0f76 0x49c49c40318062 0x192c330831a81ab)) (q (w 0x6600c822281bf 0xc720e5c6a3052d 0x320e6c6470cb6 0x7742ae81691746) (w 0x16e41f988f50bd6 0x1d040e083570002 0xc415a81fd0b82 0x5a64fc80008063)))))) (q (q (q (q (q (w 0x1c020fec3990721 0x1eec018422f83e2 0x9ae2dd80008063 0x205a018c0fb0061) (w 0x8fc40b407580ea 0xad64828472847f 0x1f3a18fc1271275 0x7fc1cb43578a62)) (q (w 0xdae1a582f9067e 0x65c12680a70421 0x2012185c3d90616 0x24b40064379910e) (w 0xe6607d81528723 0x34ba200c93d02fd 0x3dc006445d85f2 0x22840f582030646))) (q (q (w 0x11741a583450686 0x207bc67705f2 0xc2c0f5c8590eba 0x1fb41ec8bbb068a) (w 0x19dc0cc82f901ee 0x3de1bc819f0336 0xc2e4a383971311 0x207a0f5c13303d5)) (q (w 0xf640f5834b06d6 0x320f5c6771692 0x19dc1a5836b103e 0xa4c239434587b2) (w 0x1b244c186870527 0x164426e853a86d7 0x11762398d450a6a 0x191c22e86090615)))) (q (q (q (w 0xc2e07f86bb0d7a 0x2c415180d1011d 0x78c011894704de 0x10da137c0ff0642) (w 0x34405984b100fe 0x26e4047817318b6 0x9bc1cb80b10546 0x5fa047c6470d66)) (q (w 0x251c1cb809f0042 0xf7407f808f0822 0x4dc1b5810d0616 0x14ec5cd408f8332) (w 0x121c004802e8163 0x28407f80b109ca 0x1fac13587f28013 0xbc03f80b18fe2))) (q (q (w 0x5fc18b80090812 0x23c2398d450142 0x3fc1a282f9066e 0x4a4006836b021a) (w 0x7ac33b8133025e 0x4dc0cd819f01ee 0x261ec819906f2 0x6543e580d10161)) (q (w 0x2d3c19a82990c8e 0xdac004833f0ebe 0x4a41a2800d01fe 0xbe41ec8133025e) (w 0x67c07b81eb0cee 0x260cc83790336 0x218203fc1331255 0x201403f808f833e))))) (q (q (q (q (w 0x121c017407f910e 0x78c4d1807b08e6 0x35143238792805f 0x27c0f1817f0642) (w 0xe5c49e8163001a 0x138410481930442 0x27e33b82f907b2 0x26004819900fe)) (q (w 0x221c004808f1009 0x1fe00f87ea8013 0x23e3ef819f0fd9 0x2860cd81a11005) (w 0x2c61d686650c2d 0x2ce47b890f1541 0x1cba07bc6cf0ad1 0x22ac22541298d12))) (q (q (w 0x69c55d87f6825f 0x307c12d85bd1356 0x1714076840b0f1e 0xab423441638cce) (w 0x22b41be8d190942 0x67c2bf824f030a 0x171407680010986 0x238439882ee82e7)) (q (w 0x5fe2a5854f0d1a 0x69a0c2cd250ff5 0x162a0c9c4610072 0x174c40b41958d92) (w 0x7ae33a881083c7 0x119a104c0311009 0x19dc40e42218a66 0x23e050808e84df)))) (q (q (q (w 0x2d1a050c6550671 0x6b40394299837e 0x876364821c80e7 0x372151c165052d) (w 0x19cc356400b8016 0xbbe33a87cc81bb 0x25ba185c52f0b25 0x14c43da43178cca)) (q (w 0xce63358960866f 0xa5a165c3cd0595 0xd341fc434599ee 0x6f629981bc86d7) (w 0x20aa1fcc6c90779 0x19d420d44098cea 0xe633580388817 0x2fa00bc5bf002d))) (q (q (w 0x2dc14b40bf8016 0x95e33a8256816f 0x163a20dc66b1289 0x19140c14437838e) (w 0x112e1c285848307 0x240205dc6730175 0x19cc444445d8c62 0x119e0df866888c3)) (q (w 0x22ca0bbc1ad02ed 0x1b0c0884487835a 0x12c607588268223 0xb22262c0ed0c41) (w 0xb3c40b42c98c66 0xb461688816859f 0x205a169c2d3102d 0x77440b41df83be))))))) (q (q (q (q (q (q (w 0xb0e161881683bb 0x205a16dc2db102d 0x173c40b42dd85ba 0x13862e8881689bb) (w 0x205a1a7c34f102d 0xb1c40b435586aa 0xb161628816858f 0x205a118c231102d)) (q (w 0x22c40b4087810e 0x23604688168117 0x205a040c081102d 0x1c440b407d80fa) (w 0x1e603c881680e3 0x205a0f0c1e1102d 0xd2c40b435386a6 0x8ce11988168697))) (q (q (w 0x205a0ffc1ff102d 0x81c40b42018402 0x8161028816840f 0x205a042c085102d) (w 0x80c40b422d845a 0xd661ac88168407 0x205a11dc23b102d 0x90440b42398472)) (q (w 0x8f611e88168483 0x842107c215041d 0x8540f24211842a 0xd8e10a836283cb) (w 0xd92272c2150bad 0x8541b04365842a 0x85610a835c86c3 0x9021aec1d11375)))) (q (q (q (w 0x8142d944ed85ba 0x1576101800c89fb 0x117e04681e308bd 0x13f22b4c5f911dd) (w 0x76423d44fd8cf6 0x15f40ecc581092e 0x161600587ee88f7 0x8fa276c34f09d9)) (q (w 0x32522c7c353011a 0x13a2c9c67d06a6 0x3428084730156 0x2ab433e812d0a5a) (w 0x4b6181817c809f 0x264168807d0195 0x366c32d84608133 0x14f22d9cc7d1442))) (q (q (w 0x166429388a9089e 0x2a7429e444f8cf6 0x196436085ad0a4a 0x3405a8a39089e) (w 0x1b3433d820d1122 0x128c2d988e50536 0x6bc25781970256 0xb8c45440b587b2)) (q (w 0x11cc05a83470cc2 0xf240d78167095e 0x1b3443385b31016 0xf6447288730536) (w 0x1b042d68bd8841b 0x1372171c67b019a 0x195c2d785b7041e 0x2632107cb730bfa))))) (q (q (q (q (w 0x3fe32d864701fe 0xf261ed86070e7d 0x1b92208c411128d 0xfda227c7e30f92) (w 0xb1c12845af86aa 0xc0eb45bf85a6 0x1b9c37181130e4e 0xc4c3d4837d0706)) (q (w 0x268419881f70622 0xe176866f065e 0x65c32c80471021 0x48433a8113888e) (w 0x154446d43138356 0x174610189188b9f 0x2322e9c3850fa5 0x17560ab8155042a))) (q (q (w 0xccc4a2803b0aa9 0xa4636182908aab 0x175e102834f13c9 0x267a2f5c0a70421) (w 0xfc06346178be2 0x15c435d403f8196 0x1f740ad40c78d7a 0xe0c6724571992e)) (q (w 0x18c61a8894c8c43 0x235c47883d70421 0x1dc0068ba10602 0x49c0ac8083011a) (w 0xcec01382b480ef 0x88428084728107 0x19642234221913a 0x18ce1d880cc856b)))) (q (q (q (w 0x17bc31f8ac512e5 0x7c433782c114fe 0x195602381968583 0xc622e8c8e70ba1) (w 0x32aa334c0fd03c2 0x19be0ab815b00ea 0x8fe121848f047d 0xcf41a188fb0481)) (q (w 0xcf40ff82508687 0xbfe3ea890f05fe 0x942247c6170f15 0x1374120467b8586) (w 0xc046cd467d840a 0x7400d88dc8d47 0x7e61c081f88d5b 0x52a351c1190d45))) (q (q (w 0xe1c3cd414b8cee 0x1c458146b386fe 0x1296252861c8d9f 0x84230ec6750dbd) (w 0xb5c0a583c70092 0xfdc16582dd15d6 0x122435c414b8796 0x178c09486a7112a)) (q (w 0x52a094c6650d12 0x10d43c4414b869e 0x21a438d8a26878f 0x178e0ee83c487ef) (w 0xf0a353c95f08e5 0x13b2105c20b0862 0xf0e03c81e30406 0xa820a4c14905fd)))))) (q (q (q (q (q (w 0xc6a150c4dd0402 0xb433081dd06aa 0x19d451987e1078a 0x25fa276c3a10cca) (w 0xdac3a846b983e2 0x1c0648488448dcf 0x306c474864b1419 0x149206ec67501ba)) (q (w 0x5b42ab852f030e 0x365a0b6c30b0f0a 0x14c4204819511f2 0x65626c8920830f) (w 0x1a22abc6450ee9 0x17f441280698c4a 0x1d5c19b84728c4b 0x11cc1e789288c8b))) (q (q (w 0x1912386c357066e 0x724626472f86ae 0xd5c20484728e83 0x260c1494337866e) (w 0x312a3aec6750ea3 0x103c2f78101112e 0x7c437f86b9065a 0x1dd60e4888e8ebf)) (q (w 0xb7417289b10509 0xa162fe810909ba 0x83c2db80491895 0x195c2fe88970ce6) (w 0x179c315404996e6 0x10bc239820f89c6 0x2e9439442e58092 0x11cc27183f90bce)))) (q (q (q (w 0x121624283cb1306 0x182a2f5c0ad0bd5 0x272435e84290cb6 0x19d41e58783069e) (w 0x206040800c8c17 0x1a24131407580ea 0x1572315c8370dae 0x18aa1a1c34303be)) (q (w 0x77443f455d8356 0x1ca647583ea8c57 0x1e2633b83d9088d 0xf1a3c5c54302e5) (w 0x149433084ab009a 0x19dc1ec8527066a 0x4cc29e8689009b 0xf1e2ae88370dae))) (q (q (w 0x2cac54780ed0f15 0x1540cf885f109a 0x145c3d888f30d2a 0x157436b80a5078e) (w 0x80c09a8696878f 0xeac31541358696 0x321d5c6650696 0x80c014831d01b2)) (q (w 0x243c19f81ff112a 0xbe433283ab05fe 0x20dc33b83c70696 0xd4c19340d98dae) (w 0xc9e000885a8407 0x7741c643c7814a 0xd6418f80d50abb 0x20ca06ac8370cea))))) (q (q (q (q (w 0x4cc14d462b8002 0x20dc06c869787b2 0x103423540d9878e 0x11ae1a5890c881b) (w 0x14242f0837d0fa5 0x2c142f88617134e 0x2cac2c0853f0ca6 0xbb4587828f0986)) (q (w 0x1e2e1f080028ca7 0x1d3a3c7c2ed161e 0x26843d4c3b107c6 0x1ec6261878f0fa6) (w 0x2c3c18983b10005 0xe439683ea8f6b 0xc4c1d886210836 0x4dc3da886f008a))) (q (q (w 0xa396c51305da 0x1f2e17687b5961e 0x1f2c437899519e1 0x1f343da88528f9b) (w 0x268412987d306fa 0xec42fb841b0072 0x4843968199088e 0x144c17681370cd6)) (q (w 0x211434480a50cea 0xec44d047b581b2 0x1e3c18987d30f9b 0x144c09b866b10e2) (w 0x154444c472d8e5a 0x144c09b872d0f1f 0x64c60f85bc8e5b 0x154418983b11342)))) (q (q (q (w 0x212c423883f1092 0x4dc33587b50e5a 0x11320c9c51301b2 0x143c00984f9097a) (w 0x3bc35688dd0a22 0xc4c1d887ca897b 0x210c4318513026e 0x64e1e380d90326)) (q (w 0x17843d283b30681 0x12844d386130bb2 0x160429f8549115a 0x41478b2b008a) (w 0x19d43d443418986 0xd9a396c4c30d12 0xd6418985f703ba 0x1ed616885f68f53))) (q (q (w 0x15723d4c7a910d9 0x4843e5c46309de 0xd6426185810332 0x1a5436b886b0aa2) (w 0x294000885b0f52 0x4840d983988f53 0x19945f687e9010e 0x213442a83590d12)) (q (w 0x54a1ccc0a50002 0x3d404381b31046 0x1f3e1ac81370b02 0x4843e781990f95) (w 0xe6436b886d0aa2 0x29400087a9109a 0x64e422819306b2 0xe662f7836d0fd9)))))))) (q (q (q (q (q (q (q (w 0x5ca0c9c19310c1 0x2cac2c088070a7e 0x5ce14784c30ca6 0x2c3c1278a3b0e85) (w 0x15cc40d86351116 0x5cc404886f03da 0x10cc360417385da 0x201c34487b08867)) (q (w 0x5cc0cf880b1012 0x19d428980a50cd6 0x222c1c184ac82e7 0x1ac40cf85730c6a) (w 0xbb442987ff161e 0x5cc5c2878e8a7f 0x1c9a0b9c5130a7e 0x12f4096c269025a))) (q (q (w 0x1ac40b1898f0aa2 0x211c41f88490ffa 0x64c33583c702e6 0x5ce06c80a505da) (w 0x2e142b984bd0df5 0x200c43a8b0f0d62 0x218c427884310ca 0x36405282ed02e6)) (q (w 0x19941a041738326 0x29406c817310da 0x111c02185f684d3 0xc821e3c6750a4a) (w 0x24f400682eb03c2 0x38408081310662 0x111c3da83c68ca7 0xeb433a86fb8ca6)))) (q (q (q (w 0x200434486650e5a 0x664047819f1016 0x5cc29e866b04d2 0x29400080d90326) (w 0x2b6c284872484d3 0x14260cf86d50fe6 0x158c04b85770189 0x51449e800d00a2)) (q (w 0x111c5ee81010262 0x19d433286890d82 0x5160d680e1075a 0x194c16880430a49) (w 0x6b40a283b10bee 0x19940cf83ad0a12 0x9a4439880910be 0x64c0b9853d0cd6))) (q (q (w 0x9a6052800101b2 0xf8435d867f0215 0xe5c32945098762 0x1adc57d86090e6e) (w 0xe4c40245778cea 0xa3c5ad89988727 0x67c02f8a770eaa 0x9a42a883931012)) (q (w 0xf1a134c0d90326 0xec42fb865305a2 0x2fb43f48145035a 0x19ac3448665075a) (w 0xa3e052819f10aa 0x22b4075840719a1 0x1ddc24b87730f56 0x215c2a88a770eaa))))) (q (q (q (q (w 0x67c5478045051e 0x9a442a87ff109a 0x64c0b9853d0002 0x9a642280a501b2) (w 0x29436081450731 0x1a2433a8865109e 0xa940d683c6828b 0x346c1f686530fda)) (q (w 0x19941d681450762 0x516432866b0d12 0x19645c78b1b0a45 0xa3e33a86bb0d7a) (w 0x15dc07f8b8f0019 0x60c14783b10bee 0x3840a283938dae 0x442c88431006))) (q (q (w 0x3120a2c0a50cd6 0x34259809700fa 0x17bc5ee81310c32 0xec41f186c1088e) (w 0xeb437d81990cea 0x66433a86890cca 0x23c070839301c2 0x21940008859028a)) (q (w 0x14f40b982691086 0x29406c866b0326 0x164c663852c812f 0xdec354870f0c96) (w 0x179455083b107d6 0x1a241a9812705fe 0x20dc46686750d86 0x11ea062c00110b6)))) (q (q (q (w 0x21b406cc3850aa2 0x237c3d740c5818a 0x6fc2b84145822a 0x1fac29b862b010e) (w 0x19a437a830701aa 0x15442be81d906f6 0x3141ac814510da 0x20da062c001012e)) (q (w 0x31b415940d586f2 0xd4c09382ff0522 0x19b20a2c8cd106e 0x1ebc3f58353010e) (w 0x6840cc81450a6e 0x13c0508ae8828b 0x10c04384e70532 0x49c17f82d30fea))) (q (q (w 0x1cac3e0404f86a6 0x2f2c3d0817383ae 0x173c2a884570e9a 0xbfc129804f070a) (w 0xc9c1a9860d024e 0x6840a280d5106e 0x25c00080c50332 0x102a027c2bd026e)) (q (w 0x250c239890b075e 0x442d86c3119a 0xfbc12a896c818b 0x4335893f0fa6) (w 0xfb438e886881ab 0x125c3ce8749076a 0x2d6c2c0857d156a 0x31443685511052)))))) (q (q (q (q (q (w 0x31602780970c1a 0x21a45878a730005 0xe00086c305da 0x216a0a2cb7708e5) (w 0x409b80970006 0x5341c84003809e 0x45429b87eb165e 0x404b800306b2)) (q (w 0xe06281a10332 0x64e257873d08e5 0x13c09b878f10d9 0x32ba001c0030002) (w 0x3ec1ac87ef010e 0x6640d0800310b6 0xe15e8001018a 0xbbc2398291106d))) (q (q (w 0x9bc0a2404f919a 0x13c3d7829107b2 0x126c358404f8d86 0xbbc23986c3100a) (w 0x25c027885b119a 0x13e00180010a7a 0x2334177812908e5 0x13c0c086c30cea)) (q (w 0x13e001853d012e 0x19d40998bf30099 0x2c3c12784ac818b 0x20b42b9888b0c6a) (w 0xbb406c880b10e2 0x67c3c7880a828b 0xc9a0a2c001028a 0x14f40a28837018a)))) (q (q (q (w 0x20da12ac04f0006 0x243fd426988d6 0x17c3ce4299833e 0x2d6c414860d100a) (w 0x15442c0857d092e 0x32f4075818c80bf 0x22b43d580eb99a2 0x15f424b805f0ffe)) (q (w 0x18344148b5b0b02 0x201202fc5510002 0x21b402f82b3833e 0x13c12a885b04d2) (w 0xaf400180970002 0x18dc4584003908a 0x9644b383ea809f 0x127202fc7b3070a))) (q (q (w 0xc43040978806 0xd4c09388a48007 0x1d4298883d04ab 0x230c49042598dc2) (w 0x21b2183c6c50f46 0x14c418343918302 0xc1e001839110da 0x20dc1c9c3531951)) (q (w 0x1b8403a85310386 0xebe09081548733 0x174c071805f0332 0x1b8429880750732) (w 0x7c42d838508ae 0x9521ccc3070006 0x38c1d742558a62 0xebe03a85310fa6))))) (q (q (q (q (w 0x75c37988850e4d 0x23742a6869b0d5a 0x13d4071850d0a1e 0x1d4298889b02aa) (w 0xe041c487d70dc2 0x1f0c0eb88dc878f 0x3c37187430e4e 0x2d94006828303ee)) (q (w 0xf1c08081250672 0x70c1d783890702 0x1b8403a8255105e 0xe6419488471092) (w 0x7de0528003060e 0x1a2c2b084a70b21 0x21aa12ac6c50f46 0x71c3f788051a36))) (q (q (w 0x21b43c282550762 0x10da183c00303ee 0x265c03f86c50ac2 0xc1c29d880110da) (w 0x1fe0fb8003003e 0x1d143e385bd0905 0x18fc0eb87270e62 0xc4418a855304be)) (q (w 0x3b44be844b0d32 0xe1469d8457100a 0x17d430c43078cce 0x1d1437184b7055a) (w 0xc5412f81d70e4e 0x1f5c07685730896 0xe1469d886f100e 0x1fc1c28457060e)))) (q (q (q (w 0x25e203fc0a503ee 0x18ec31f89a50b7a 0x115c69d8311062a 0x2a4c1db43078fae) (w 0x185c34d8c1e8653 0x169a1ccc6670b7a 0x9f42d5843d1296 0x125437982350c26)) (q (w 0xe644d5854d0d36 0x1f5c0fc83070712 0x199c07687011096 0x1fc42388490ffa) (w 0x95a03fc0a503ee 0x12ac2b788b91b4e 0x213442b87a30d16 0x71c12a41f7803e))) (q (q (w 0x7dc3ff8d1b0fd2 0x1e141d88855107e 0x7de00f884d10ae 0x1d41c983af1061) (w 0x15bc45c86e10386 0x95e1c2801f109a 0x1bcc1d7c41d0b49 0x97c511863f02e2)) (q (w 0x112c18883150aa6 0x3b42b9897d19aa 0x215422b82570ffe 0x199c05283851a76) (w 0x176c379417190a6 0x5c40fb403d807a 0x1fe001807f107e 0xb140cb8b151481))))))) (q (q (q (q (q (q (w 0x21b20b8c1bb015a 0x2c603f80030162 0x70c63d808102b9 0x1b841ac853101f6) (w 0x11ca040c00300fe 0xfc064809d0156 0x312a055cc5b013b 0x111c0cb8659008e)) (q (w 0x2a412840478cea 0x161c01f80c90136 0x2ac2388757114e 0x34201fc67500e2) (w 0x4c4006817700fa 0x1ed401f407d81c2 0x71c09884a3008e 0x2a649e813508f2))) (q (q (w 0x266c24385830a49 0xf6c0c582d10086 0x5dc03e80470bee 0x11ac0548479038e) (w 0x2a609880468087 0x2e5a064c93d0362 0xfc05583770a02 0x101400340ab80e2)) (q (w 0x57c09e8717089a 0xbcc1b986110662 0x299c69d86831aa2 0x1d0c209812e800f) (w 0x12dc3f880d18e3a 0xa940558007081a 0xfac1f48a670332 0x152406483b119ce)))) (q (q (q (w 0x38c49e87d10882 0x1f5c021866b1a76 0x1862055c0a50fb6 0x34ec37984c7096e) (w 0xf5430d412f8fae 0x256c2ee863908ba 0xec40a083e3025e 0xcca0afc3b50766)) (q (w 0x18ec22e86150b46 0x19ac097895b0bba 0x4be1da83b30762 0x1034068c4b701a1) (w 0x57c072812f056e 0x19d43f880470202 0x2943ed87d71a76 0x11a097c3b30762))) (q (q (w 0xec4097815f80fa 0x201402181b10156 0x1c30787c48157 0x34426340079aa2) (w 0xfac67387d7000e 0xfa4156866b14ce 0x201402180ab10d2 0x1f43f94007814a)) (q (w 0x2a4080893d0512 0x262021c1b1008e 0x1004006855918b6 0x1fcc04d803f00fb) (w 0xfa41d4819b054a 0xec42fb83d307d6 0x1c0d880e10086 0x1a6c2854007900a))))) (q (q (q (q (w 0x186430a863d087a 0x4142f98d051222 0xdfc1c383e107be 0x3240af40998cce) (w 0x26c03e40ab8362 0x1f4168803e80fb 0x38405585f707a6 0x346c3f7803f8362)) (q (w 0xdec05288690132 0x33340a3407d90d6 0x34c3a187e30282 0x2661da83e11036) (w 0x1d0c3f188ab028d 0x11440d80ab8e8e 0x69c65e82348193 0x34622083991892))) (q (q (w 0x34409c81f50659 0x4e601f87f0825f 0x299c06483e5025d 0x19ac1c3837f0132) (w 0xdec04c8d1b0272 0x29403e837f070e 0xfb438e80aa8133 0x2ae3358a671036)) (q (w 0x2ac0cd803f0fe5 0x26443780430762 0xdec1c3837f00fa 0xc0408805000e) (w 0x216c058807f014a 0x143a003c003003e 0x1c422403f888a 0x664394400790a2)))) (q (q (q (w 0x49c45783930cc2 0x1b8403a853106a6 0x179420a40438cea 0x327203ec3f91016) (w 0x1c9c36c80591576 0xc5431f82f103ae 0x10c03e80ed0622 0xfe412984570cce)) (q (w 0x3074436405990d2 0x19d436485310306 0x10544a185fe80fb 0x1ac403e880b0e06) (w 0xc0038059106e 0xe4415e88510cea 0x179460d851e80b3 0x246a03ec6c9119a))) (q (q (w 0x180c239825106ee 0x1a2c46680f700fa 0x6546a1407d8f0a 0x1b242988409030e) (w 0xdec03e886c80ff 0xc00380590103 0x273c21a40598722 0x22bc5ec81950cc2)) (q (w 0x120a04cc53106a6 0x25f418a869902e6 0x2ae1c2845701da 0xfe41298099100a) (w 0x16400386c90c1a 0x1d7204cc6750006 0x17c0cc8c4d0f9a 0x26441b866b0fa6)))))) (q (q (q (q (w 0x7c00386c908ae 0x17e02c8003070a 0x228c33c811d0d7d 0x313435e84730a2a) (w 0xec44c181c30d92 0x1ac43e988011342 0x1d4204cc01f070a 0x1b2410140b18d92)) (q (w 0x2ac248844a81ef 0x134407b880101da 0xe1402f83750132 0x1c306856f00b2) (w 0x21b202cc003003e 0x164003805f822a 0x1a3c280854680b3 0x18044de821c8133))) (q (q (w 0x1a1c04c847309b2 0x2ae33a86c90362 0x1c364840b05a6 0xc49580590006) (w 0x1e60d88e88007 0x16633a86c91839 0x3de1ac855d128d 0x2cd2001c0031089)) (q (w 0x484089411d859e 0x44e33a83cf036a 0x1c24247412f8006 0x34ec3e980e70f86) (w 0x13c085413985da 0x202a027c2ed0272 0x196c026415f94f2 0x20dc1a787a70266)))) (w 0x136097853d0006 0x40429283cf0ca9 0x19ac1ee817d00c6 0x2e7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,852055),(1,126457260539944),(2,240187571662362860725553397764),(3,9445872511701321785550),(4,100609676443681),(5,1204369),(11,508963388110790697),(12,1771072099552969424901),(15,1843287),(16,1013431416555577369),(18,70125999554385140944257157),(19,120411020517574),(20,9002857885867223064628),(21,8560262138234951344264),(22,436896446344929305),(23,296760455085202850214973725348550941909044),(24,12953264180),(26,30829637780739422731575300),(27,15436677207),(28,34088551882759),(30,11419297439440135044564035563668754537493641412652),(31,369339704564416521),(32,574474001738252496559116836999),(33,68010010277517434995310632),(34,508942495712141344),(35,72544035647535540675543190),(36,77380144826429519896690862),(38,72544035688076184329306152),(39,170159960915535337415513941967477095702568),(42,2072663),(44,1139544862318403799),(45,328789163828887559),(47,132505580568628),(48,436871705521192977),(49,869283243667693588),(52,633901169101698146527235145905),(53,3837138962656239214599),(55,936832844864520327),(56,79723788034088),(57,112713431916679),(58,84122438541352),(59,65289927264466362994729108),(60,110510113611816),(62,1139543211977138364),(63,8892366595151787262105),(64,1085491219683835965),(65,70126220906306276448321672),(66,110510113595432),(67,84122371432488),(68,968384431072133265),(69,110510650499112),(70,110511187370024),(71,1008889889078911009),(72,8389271629),(73,66496823545855086094917649),(74,468400752277250055),(75,33853944668218395415920684),(76,15101288663),(78,65894131807253458274287751),(79,8523409172586023796788),(80,968382783818195111),(81,8892321549808993599661),(82,131956832010345),(84,72544035647535540675543175),(85,1085491219684262013),(87,35665599322618872151064580),(88,1108018014585454782),(89,1139543211305787444),(90,69823399106040568711798934),(91,61578758774856),(93,70126220951341722898841734),(94,436884902009765913),(95,132504641470609),(96,1187981),(97,3394552232118491283481),(98,69521499742081929860014232),(99,1153056760040767660),(100,2292093044105559062198619973296146),(102,9298285040065083605182),(104,1393950399820065424682234301650920255114125332),(105,1819489987813892140),(106,257511175429784850867501137944),(107,932349587208978577),(108,563003284097769504),(109,563003283762225177),(110,9445872503453709426841),(111,950362887817560116),(112,14429610036),(116,238718270792998917),(117,37783064343496824111439893),(122,1080973871396167761),(123,95667779698728),(125,10268876852),(126,84122639835188),(127,138000320208948),(130,283758665985802284),(132,132506655138011),(133,68727664812092),(134,9076879074634203906208),(135,391843407506776071),(136,76473634974207928319148221),(137,8855473101505803329689),(138,139104395911220),(142,77378373745326615963107368),(148,9445872511701120294964),(149,14429986963),(150,168799661403948565330144459741396392419332),(151,8855473101505803001896),(154,968374534258720808),(156,170159960915535331068542649976687601975302),(161,81915294171144),(162,5111736718481310726769302821052456),(164,65591014940166058457374760),(165,633899657944387578000385171496),(166,139100570148916),(167,9445746396615688003737),(168,79171347292193),(175,968380032958300184),(176,88253983147315782721110020),(177,4169428082002412085273),(178,563003285574164505),(180,16106840105),(181,13429734148748377161748),(182,1153060607929016521),(183,1013428127148310580),(184,557138005115926724832186736680),(185,21011494809789240923191041502856896597863610654740),(186,14646962521644095184919),(187,84672328638516),(188,68725651234869),(189,9335043388882835087494),(190,307044795415910930987654357014),(191,240188478024654652073356656680),(192,2072790),(193,9445836474106330669256),(194,55011733039563781911879734),(196,42041906573280111658965842854001745953),(198,4132561604457372418052),(199,37783064370518422949650485),(200,309518863138819477317527896084),(201,968386082822684822),(210,123709823779009),(211,414374051570679814),(212,255033179546553311831286497284),(219,10134151238),(220,7121298999747664085137),(222,7933005276386017091636),(229,6510272580),(230,1130506872912248884),(236,37782510959200007860224032),(238,95118829191208),(239,95118829854760),(240,90718635196456),(241,132506789158952),(242,94569074032681),(245,118211594469529),(246,1080947480969256981),(252,68723436593172),(253,828746454142197769),(254,5192920853160968250519298239725620),(255,100617059360808),(256,127005338427432),(258,127005875298344),(259,127004801294376),(260,12952436760),(261,9261305974725362942087),(262,623991603198883650422568878121),(263,77380144857960215316136109),(264,1035923583015108649),(266,864792845494951977),(267,2662693),(268,1319596477093814276),(270,1085491220020060320),(272,972895730703868057),(278,128104313167912),(279,4058752127205888040982),(280,128104984256552),(281,128105521127464),(282,2292179711696996158189207577559084),(283,106115556106265),(284,6789194543930004275240),(285,8560118009300832780328),(286,8560081975006121230376),(287,574473698252265853157117050920),(288,8560118009300832550952),(289,8560118009300698333224),(292,10805051408),(293,30830818381368988665061396),(295,292763115857379348),(298,9335133491666540486816),(300,76170628638912848150839336),(302,391835709717291015),(305,9224453027221464154265),(307,9076879071883679957175),(308,118201124290600),(309,7584145495),(311,17181663415),(313,1135039062928752745),(314,72540862343627466164346900),(315,3210048751039437512708),(317,12953575478),(322,9445818460258180800552),(323,61026586763311),(325,2535528999559530187260511503294468),(326,15435964521),(327,9445768912415271485630),(328,139104395829431),(329,1153056758363160766),(331,1015895),(332,5608247083309310836769),(333,9445813947860111515798),(334,6510272532),(336,9076883578784056729640),(337,53332152852505),(343,980482665629869768148489871384),(345,83569393803297),(346,74357793379399000353144982),(352,75565796294297009319764009),(353,106114751782952),(355,132503030849576),(356,74356870474682381017473062),(357,1085473625686343855),(358,132503030603828),(359,106114751766568),(360,97318390079528),(361,132503030833192),(362,123708011053128),(364,127008090284164),(365,106114751537192),(366,132504104607784),(367,1139541011611467950),(368,4021714505176212094980),(369,5111786259963262684464281174728857),(370,348489191548199489154535333897286492471469),(371,4169450606598088564777),(372,15435898921),(375,1035948325315731656),(379,531478088451285014),(380,12282388532),(381,12550823988),(382,7637744768020833730696),(383,828762948294066216),(385,1751930493294796804),(386,571996308160163752784331743285),(387,2535593388461684914926502661128212),(388,77380587521267340966068384),(389,1153045214095024288),(391,34156213156219589218418733),(393,8855473101505803305113),(395,1139511872741122100),(396,846777896022474804),(397,9002857885867223318580),(398,9002857885867223187508),(399,968374536742576180),(400,9002857882567748780084),(401,101166680678452),(403,1753192),(404,2361467000100808409132),(406,34088551759894),(410,16779165879),(411,8486515702033475444889),(412,30240126844950),(413,1040450275608486089),(414,855785096552431766),(416,42041784581684541222704419491826556960),(417,40878466845031459475914359228731555880),(418,8187994189),(419,968380035039117478),(420,864726316451528728),(421,101717106917416),(422,101717107744820),(423,106115288719400),(425,101717107744808),(426,106115287646248),(427,1013428127551463577),(428,101715093651496),(429,35667148849124362691092516),(430,9002857882560231677973),(431,864792845495762997),(432,833265996822650921),(433,864792845495762985),(434,864792843481686057),(435,1139511871801598004),(437,9076694401206528942132),(438,4169459613796873543697),(439,6715263423305535332406),(440,7121298999747529801873),(442,15436791927),(444,12281348120),(454,828757999954894900),(455,4575067281746565644332),(456,1753212),(458,8892186424225972928657),(459,12685000756),(460,309519165813135863527781146644),(461,16980091054),(462,106115557072948),(463,132504104698042),(464,139101174472756),(465,68725986967572),(466,4169432591651031146543),(467,1139543212782575799),(468,12684992564),(469,1139511322648936488),(470,16980090932),(471,35667370430758769427865607),(476,174826644299830),(478,140753663090860),(479,19345137678335519978733572),(480,20771479616326887588873453073735303223),(481,8892235973168259457064),(482,12953575596),(484,1080990919195885743),(499,2292169807571370176393482675994628),(504,508966138500735024),(505,16108011625),(507,9335088364399861604393),(517,140753663353004),(520,1126035160665784372),(522,139104060448983),(523,1747420847360221188),(525,34088551882790),(527,139103724904655),(528,8892199942722308931744),(531,127007486189713),(533,138553499295951),(537,619044375590868149092443824176),(544,328793011045695495),(547,75566940604988955676639382),(548,391858251249393671),(549,563009331411722260),(551,1824008428297699332),(552,4353895502397200211990),(553,126458938441830),(554,132504104656948),(555,4026966021),(556,47832447000596),(559,72845750530553640209555496),(560,75566387090065758589608086),(561,1153053457546215574),(563,7969682573058819375249),(564,2515298598550982951010975776882732),(565,118209781334056),(566,4132561602807366795308),(567,137454054727873),(571,3394565744015475679252),(574,139103657705574),(578,596756620472116792888850251817),(579,990887585466425396),(582,139101979811892),(586,4612104896077579534380),(588,288265014861987879),(590,4132561606655657492524),(591,508960090381033489),(593,12550668438),(594,9445818463005751959728),(596,4169428067157797052452),(599,968387732090126486),(600,29138735931397),(605,562985691106377760),(606,37480869840628659886923781),(608,68725651152941),(610,35666484797865655720386566),(613,4612217497064990793783),(614,950363987329343654),(615,831929559901807477600748306448),(616,117659958771766),(617,123709689569481),(618,132505782591689),(619,119860794826897),(621,106115153920052),(622,132506789404712),(623,77380587633872727162069193),(624,128108608430120),(626,131957033336873),(627,8892253978219376681096),(629,4353900032386247680047),(630,42540427849602116177448944234031120409),(631,140749233717398),(633,1103486374659940518),(638,8560329705973257527336),(639,9076811512392852299977),(642,4612194960923569856553),(643,468396903785209861),(644,77380328816423816378441761),(650,120409275179158),(651,139103255052384),(652,855784546461073558),(653,16174932161),(655,1153060608667254972),(656,1044962122311327951),(658,118761685827734),(660,574474001627545014367587459225),(661,118761685852295),(666,1153045214162165920),(668,4169459613798484017169),(671,569512869970502745070672207925),(672,70126220789195642498285734),(673,6376087572),(674,4169324478868675223593),(682,19607553149858198186630467268401840132),(683,17181876462),(685,22972247214586688088096772),(686,6789185540578301345832),(687,55011733165667319250599989),(689,9335151492318671143060),(691,309503447969474753250602401796),(692,1153027619291340840),(693,139104597319854),(697,35738087759897),(698,436884901539815446),(701,3800358080444033851433),(706,1204240),(710,4612122914874605248537),(711,70125113953016125653721128),(713,7932924208294592192552),(714,37782252641724884092043308),(715,8818399452329718177942),(717,1130504672546816052),(718,68726725247027),(719,71939646596753318401589398),(720,1139543212447031489),(724,1751935993403334700),(725,4353900032386247565359),(727,77378373754336014173110312),(729,69823399051995723915796630),(730,9731883140),(735,132503634845736),(736,1022420481855356980),(740,4169459609948582707241),(743,563009333559304245),(744,35893517101965026810166544732173402152),(745,562985691240636436),(746,4381498184319708211448209474748469),(747,1040437629077045288),(752,4575283464424686731308),(753,869299742516346920),(757,1035919733248090153),(758,139104395698359),(763,1564844),(764,106115288473640),(765,4095636594410358423596),(773,5192891137763694992189071203688488),(782,16174997697),(783,342312608973602825),(784,508942496181952557),(785,17281444722056220637806851161548013572),(786,77380513806356338425209040),(789,117659958837302),(790,463909248217456662),(792,9445818439364641030297),(793,9298285040065083605055),(794,247727118711201797),(801,7637857358011517993096),(802,633897844149807280532712071321),(807,1130507972356915350),(808,15973769406),(817,73752998410183410258919596),(818,16980549684),(820,6936804518167793008680),(823,7969822190145161576488),(824,309519165997400627436425879556),(829,869296994543566888),(830,72846303856306410151280680),(832,8302016736099055493280),(834,855785096551489559),(835,140753663434957),(837,139104194666711),(838,224306882388046),(841,87970796412980),(843,140753596244151),(849,106115154256019),(851,1153052360920645836),(853,1013428127752855750),(854,37936842579973),(856,32989040255001),(857,309504657116664303963546468356),(860,35667370430758767011749929),(862,17181819070),(871,6493974569610130808872),(872,139104395911361),(873,292763115857453076),(876,213856219611140),(877,8892402627247341117606),(878,68010120926460533521105029),(879,16510755009),(880,123709487784083),(881,213858904293420),(882,222652312633348),(883,74356907868122870344523828),(884,1040449724912705686),(885,1040455223410622617),(887,4169401049959085973511),(888,127008023060633),(889,34156250045217882449068076),(891,562979093835259945),(892,1787976884513071108),(894,1040455223679312073),(895,9445201396730083860521),(896,2072640),(898,3350805),(899,2535593388461279037014535565393924),(901,47832447107091),(902,9445773420962701123737),(904,1080973873946370102),(905,1085495069048840375),(906,463901001410486280),(908,137454926880940),(909,463904850171043881),(910,468430989786751023),(912,1080990364607520792),(913,3318049),(914,328798508603834385),(917,3252517),(919,77380107928443271549296793),(920,3350821),(921,1040455223410835657),(922,25087350827038277195972612),(924,1080990367291875392),(925,4353900032385777819695),(927,8855509139100525920446),(928,1153054010859167937),(929,217707194990636),(931,222105241501740),(932,224854020571180),(933,33852284393686771224117264),(934,563000534983155748),(935,75566940379744647105871920),(937,7969682573058819367045),(938,563003285104500761),(939,1153053461439013079),(941,2397537019298666116522667863213494864250765336),(943,633890284230819019452202803241),(944,3187007),(949,1080995317645107374),(950,8523364151435908800665),(952,3219781),(953,3252549),(954,9445746381771072995502),(955,14610384306913283522592),(957,16779108527),(958,819738698689454101),(959,1085494518890438832),(960,3285319),(961,8302003217603390611639),(962,139103322169534),(963,562985691710398512),(964,9224453027221464154262),(965,17115554893907349162522098376273829912),(966,27381252195),(967,309514329445603468376216502296),(968,10200981525),(969,9224480036175314419862),(970,160950945671151469604966121478),(971,968378385771675814),(972,3318097),(973,17531453724441157293981700),(974,15053106175678301700140),(975,7932955736241568268441),(976,1639371844329447468),(978,1139544861982818492),(981,3394552232117081939988),(982,3318111),(985,562985691240636452),(987,1013428677173125280),(988,3219821),(989,12953559092),(991,13422633001),(993,218256615055366),(994,4058752127207096115207),(996,6174179347),(1000,68725651243028),(1001,32989040254996),(1002,828762948696899734),(1003,68727060668489),(1004,118209782366374),(1005,508942496047505425),(1019,328791912607850518),(1020,60451899353941948777611288),(1030,508960090381541455),(1031,7584014377),(1033,633899657944423615042935562332),(1034,436884902009708561),(1036,1040450275608510671),(1040,328789163828871193),(1044,68725986926624),(1046,1134990677303009301),(1082,1008889885857587221),(1083,463924093772251215),(1084,1080990366620786742),(1085,689131017068421254),(1086,84122438606985),(1088,8892267487368991350926),(1089,68726725247044),(1091,12282175540),(1093,29139205824534),(1094,13221199954),(1096,113260906021007),(1097,1071984270166614182),(1098,139100905914420),(1099,17181819091),(1101,118761685926038),(1102,118761685926041),(1104,828762948294066228),(1108,118211594469559),(1110,427891448395448396),(1111,1013428127752708249),(1112,3837386691972967055367),(1115,1153058959735447742),(1116,977365238222078024),(1117,101167352037526),(1118,101167352135830),(1119,137455128600769),(1120,833201119059836952),(1122,1022420481855488052),(1123,64986477977637079157751860),(1124,139104396099799),(1125,1153060609204256956),(1126,139104395911375),(1127,10773267874351486959653),(1128,132505581133996),(1130,531454995955310607),(1134,30240126828564),(1136,3320765255823988736044),(1137,1126032410477519020),(1138,132506654875838),(1142,4612194960922965811241),(1144,855785096552530070),(1145,139102583455768),(1146,16107765865),(1147,139104395567156),(1150,3763383518155996602372),(1151,105007722922016),(1155,105015844151461),(1156,2072769),(1159,12819292332),(1161,6912925737),(1162,1153060607592603709),(1166,11953918051761269571653),(1167,37387422310420),(1169,468412297619251205),(1170,118207768879236),(1171,69823804979442337566736519),(1173,1843414),(1175,7969822186295728988181),(1176,7969822190145161461893),(1178,140754468913390),(1179,900803498021822473),(1180,9076622339214444511284),(1182,10000318516),(1183,32989040255012),(1184,3320765255824928448516),(1185,16980336855),(1186,531458844581601318),(1187,11678351412),(1188,247720521171632135),(1191,20771479616326887109168025268530839593),(1192,3172948079714691497988),(1193,508960090381426720),(1194,10779834708993706439414797338658168811693629808658),(1195,554003234286264358),(1196,16845750444),(1198,3837386676580274069545),(1201,50581091942420),(1202,2393581855892081538009342152998916),(1203,19647369106213182938324996),(1204,68727664689229),(1205,13423386789),(1208,9297978736455073431572),(1209,137454927143102),(1210,30240126828569),(1211,13422338053),(1213,563000535318700052),(1214,563000535318700057),(1216,68726725246996),(1217,132506252337342),(1218,68725651431484),(1219,68725651308604),(1221,37386952409108),(1225,562987890935029813),(1228,123315045791165993712189484),(1230,563000534983155732),(1232,4353818945051959926805),(1236,118210990121105),(1237,27808171872003882517594137),(1238,14647129168576954933254),(1239,1153045213624377377),(1241,3837251556495415623705),(1242,4169292949822187552793),(1243,4169432575156477370376),(1247,68726725287956),(1252,1126023616330735799),(1253,968379483134885942),(1259,9445818456959042052256),(1265,1126004373065261234),(1282,468400752277233669),(1283,132506654875825),(1289,1153045214094958776),(1292,4169401060404647960601),(1295,1153056760711856300),(1297,309519165997544756919897989124),(1298,16980123831),(1302,373841655125557252),(1303,4169432588350818648072),(1304,31131979875570177766735876),(1306,139104731644129),(1307,752158315597078564),(1308,106115355779217),(1315,132505581109372),(1317,508942496047636512),(1320,140750441906352),(1323,3173083187703512612868),(1324,1085491218207965360),(1329,4132561614353581309996),(1331,531458844581371923),(1334,6510305348),(1339,68725987065888),(1340,16980304065),(1345,7674750854956036792453),(1348,17181941943),(1349,16980303936),(1351,62128917159968),(1354,1787959290313760772),(1355,68725986951200),(1356,2361457992901419450412),(1360,139104395911358),(1362,247720521641435143),(1363,288265014660677676),(1364,288265014862004268),(1365,1085494518219350166),(1366,118209782145156),(1369,74357203016034098152145046),(1370,68725651284027),(1371,8302025743298712903840),(1372,132504104698032),(1374,1135039613288546406),(1375,22542136057861),(1376,35667149065323536305479753),(1383,141295566585920),(1385,1085494518957662409),(1388,108312969494662),(1393,1085494517548261569),(1396,118209849516210),(1400,1135007168165814326),(1402,563012080190726176),(1415,463906499438460975),(1419,609123927916993239555825434662),(1432,123709488111800),(1435,9445818460806728720560),(1437,2804229396311381688324),(1451,1153022671958982828),(1453,563000535318634528),(1458,34088551882774),(1462,9445818456959310553289),(1465,140754267545831),(1470,436884902143926289),(1474,562985691240636441),(1476,508960090515251217),(1487,4169459613797343305769),(1490,128108541313065),(1502,116010759012502),(1503,8523251547150365376678),(1504,391858251249369095),(1508,224853684822022),(1509,68725986852924),(1516,1013428126947401881),(1518,131957436235919),(1519,563000534983090213),(1520,563000534513369133),(1521,531458295094239270),(1526,626473226744648405331644784657),(1527,1130538760830238870),(1528,9076870059187202670742),(1529,1130538760897486998),(1530,132506252443793),(1539,9445602264933327044669),(1549,139103322218702),(1551,6644531220),(1556,120410953269398),(1566,1747425245675167748),(1568,14362787959),(1571,3209981195393813356548),(1573,118211594469526),(1574,1153054010859167904),(1579,563017029805154349),(1580,30830486416546749686530052),(1581,123709689569425),(1582,16980385975),(1587,21761550277852453192908804),(1589,4169459613798484222000),(1591,16980353230),(1597,7969961801733610045575),(1603,1918569482702643314692),(1609,9076870068535266394247),(1613,508960090381090833),(1614,29138736037896),(1621,10268876934),(1623,7932928701997742456968),(1624,1842007985816510510),(1627,436884902143983641),(1630,8389492827),(1637,563003284097769497),(1640,8389353540),(1643,8302025743298780012704),(1646,508942496182009897),(1649,17181818943),(1651,563012080190865453),(1666,4353900032388126728239),(1668,50582433988613),(1669,414376250594353161),(1680,531472590289100822),(1693,8389353532),(1698,15101305038),(1709,864759304619032630),(1733,7305658333200229924999),(1739,1085491219885859022),(1741,869295345343078550),(1744,1783487578738401321),(1745,1639378441399410732),(1754,3025590298257861427204),(1759,30240126869509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2075141 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ca0c3ca7910cd 0xbb4358897501da 0x1234276847282e7 0x251a0cac5130d8e) (w 0x66e1fa82cf0586 0x215a0cac19510d9 0x61c0ca817314f2 0xc02682ef02be)) (q (w 0xc620afc12f0a7a 0xe641e04173927a 0x15444df8c1f0a86 0x2aa414387c4830f) (w 0x3bc4d081a912a2 0x13c1c0818701ce 0x2f8440487f90fae 0x13e33582ed0aa2))) (q (q (w 0x307c25a8ac10af1 0x2f8402780ed1356 0x13e176866b0aa2 0x69c068871d0929) (w 0x7e422083990712 0x219440188750d62 0x22c459d404f809e 0x3462ed86ad0c7a)) (q (w 0x26043e485110a1a 0x21ac3ff855101da 0x13e176804f109e 0xd540d787bb0335) (w 0xf740278187879e 0x1ab4288404f8a26 0xfd41aa80ed11fa 0x66416d8237079e)))) (q (q (q (w 0x154424f89530fe2 0x218c4378853100e 0x4bc0af804d009e 0x15a2026c003014a) (w 0xc02686cb05ba 0xbfc1a18242809f 0x1b2c1e7828e825f 0xc026804f0a7a)) (q (w 0xf74380883c809b 0x57e1a78266809f 0x1fea027c675009e 0x6561ee88c104ce) (w 0x69437984b30c25 0x26ac2a4854d0d36 0x1f5c18383890732 0x3b40fc86671076))) (q (q (w 0x20e20cdc67502be 0x13c0ca819b02be 0x1b3439780a50cea 0x1eec08e83fe809f) (w 0x4761aa86cd0392 0x19ac096404f809e 0x12f44ba86b105da 0xd54509412d9016)) (q (w 0x1cbc1ee8873025a 0x19ea096c9090d9a 0x1aec1fd8691059e 0xdec3e28138832b) (w 0xf3c35e81950bde 0x202440387d70392 0xf3c0ca41398d9a 0x18e1bd8063032b))))) (q (q (q (q (w 0x1b3409c86b101da 0x19d4027812d023a 0x134366872f014a 0x7240ca404f8006) (w 0x57c41886b106f6 0x1ffc08e80a58d9a 0x1b3433a872f009e 0x1dd2027c04d0006)) (q (w 0xb7436688370796 0x13402788d1049a 0xcdc402412d8006 0x1ac41bd8a588273) (w 0x13c16e812d0272 0xa027c003009a 0xe026804f023a 0x2564026c5ef12e5))) (q (q (w 0xa9416782c318d6 0x4446e404f87ea 0x4b63568a2f0026 0x216a09cc1c11261) (w 0x11ca001c003006e 0x1b0c466894309be 0x174400640378d12 0xd4c03b80f301f2)) (q (w 0x20dc079c0030a66 0x48465585d481f3 0xc940afc5330a56 0x3e60d5800301f2) (w 0x64201bc675006d 0x8820c8c2ed17c2 0xdbc30c41958a66 0x41422382ad035a)))) (q (q (q (w 0x15cc445824f0202 0xec43fd877d033e 0x69615f85388337 0x1a5c3fd8ccb1079) (w 0x17941de41a78dae 0x1b0c4668c6f0a3e 0x8640b041bb8bda 0x13ec3e4850f0a9e)) (q (w 0x12c40198a5705e2 0x67c076888b028e 0x2114289843b100a 0x71e07c800310c2) (w 0x1d6a0fac2ed02c1 0x7d43568a6d0bc2 0x93c1be87430e56 0x2c3c289878f0fa6))) (q (q (w 0x111a0fbca8f05da 0x1f7c101c101035a 0x17bc18781a50352 0x26841d883b312e6) (w 0x19d428980e701de 0x201c40482ed0cd6 0x1f4c3c581f6834b 0x5145878689034a)) (q (w 0xbb42898809100e 0xc0c39381f4834b 0x67c07686350282 0xdc0a241a5834a) (w 0x1c9c0b04145834a 0x3b431a81410606 0xdc4054161833e 0x51428987210f1e)))))) (q (q (q (q (q (w 0x105a0a2c2ed02c2 0x3b40a086350606 0x586358897504b6 0x251416881e70471) (w 0x111a0d2c3b10bee 0x1a240be81a98202 0x1f2406841f58d2a 0x15444c083a30a22)) (q (w 0x22c0d281f51096 0x5840cc819d0fce 0xbb4335843b1092 0x74435880ed108e) (w 0x15440c840d192ea 0x183401b884b03eb 0x1ce406841f78876 0x5143fe80ed03ee))) (q (q (w 0xc941af86750006 0x5160ba814081a3 0x22c5b281a50351 0x5140cc808f07c2) (w 0x74434480370e86 0x25d42b988670706 0x21d45878b850d62 0x34443188431006)) (q (w 0xc9433582ed06be 0x19d400180f9038e 0x23e362816c806f 0x9641c28043106d) (w 0x70c0af4043811e 0xc01b8043064a 0x101c10b81d68087 0xc5448f855304be)))) (q (q (q (w 0xe144be844b08ae 0x10ec402886d01da 0xc01b8043011e 0x143427a84fe8087) (w 0x11ca068c5491a8a 0x14bc3db8ab70132 0x19d406881b1028b 0x10c07c87fd01da)) (q (w 0xc9a01bc0370006 0x11fc4a0404387e6 0x2dc0e585cf10ee 0x3e642d829709ee) (w 0x3e20b6c3850721 0x5b422b860d0876 0xc021886110d2 0x211401b892b006e))) (q (q (w 0x145406b8472806f 0x1cec08240438366 0x225206bc1f90622 0x2ab419f802903fe) (w 0xd2c1d587d5121e 0x3e6332867505f2 0x5d64368037106e 0x2d5c1bd81dd02e5)) (q (w 0xbe42a8857d03b2 0x4d443080090696 0x5d434a86d7106e 0x20ea09ac60d006e) (w 0xdc02f887301f2 0x11ac41d40f9826a 0x5d60f0800c82e7 0xd64092811b047e))))) (q (q (q (q (w 0x46c07d81588237 0x2342998359024b 0x11dc07588ac834b 0x29dc24b809116b6) (w 0x1fec0c2819f01d7 0x10ec41a8af1034a 0xaa0c2c6950002 0x234299807706d6)) (q (w 0x612015c34b0cea 0x3e40b981e308d6 0x211409a80370006 0x8c436785b480ef) (w 0x3e60d680c103c2 0x11cc2b180731279 0x30404581ad0c86 0x250c1d686650fde))) (q (q (w 0x19943448bed026b 0x218443680370006 0xd640d581bc82e7 0x6960d08c9a830b) (w 0x1dcc470891d19a1 0x2bd42c08777092e 0x2ad40228a8f0afa 0x6f615981a98aa2)) (q (w 0x5cc43081850876 0x5ce03b80370006 0x616436811510d5 0x26fc24b854314c5) (w 0x20a42be858116b6 0x56c0ac819901c6 0x23429983590236 0x78c4028551064a)))) (q (q (q (w 0x3ac3aa411b90d6 0x10ec08d819f01d7 0x21840c285510002 0x1dc01b800302e6) (w 0x2f6203bc327108a 0x46e41b86750dce 0x32f41f885950c35 0x152427a888c82b3)) (q (w 0x21466b86ab08b6 0x6c40b784d30d02 0x5ce001852f0132 0x5ca03bc03700ee) (w 0x1dc1934173806e 0x1da0c2c3f300ef 0xac09241c7851a 0x2014046853306b2))) (q (q (w 0xdc00180770b72 0x67c2a880ea8057 0x21b4289843b10c2 0x71c1f981150006) (w 0xae015803700ee 0x3ae2a889850745 0xae0b9802b1089 0x15423e85bb10bd)) (q (w 0xa7400d8004822b 0x2de42d80b70396 0x183421d8861106e 0x24e42ae88a0824b) (w 0x90a0b9c34b0cee 0x340f0838d058e 0x2340b981230232 0x278c47141238696))))))) (q (q (q (q (q (q (w 0x73418c81dd121e 0x125c1bd847701c6 0x201453b8a9703b2 0x2443085510246) (w 0x21b409282f90696 0x16e401b80030302 0x21140c2802b00ee 0x19ba015c02b1256)) (q (w 0x2340e08139124a 0xc01585330bf2 0xde1f9800110b6 0xb6c541809d0019) (w 0x2760ce87ee80ef 0x27404584d700ed 0x4ac086880502c2 0x218433a83cf035e))) (q (q (w 0xdc001802b106e 0x27643c862a80ef 0xe8c554863d0749 0x1b1c0f3886d0836) (w 0xb6c0458a51047a 0x96c0e8819d0fd6 0x1ac44ba816106f6 0x4400885d01da)) (q (w 0xc015886b07ba 0x22e03b809d006e 0x9cc390816510b9 0x21ac04585bb022a) (w 0x216201bc077006e 0xc9a045c86304d6 0x22c01b810d8b72 0xc2a01bc86b00ee)))) (q (q (q (w 0x7c42d80778392 0xac00180370d9a 0x2cec2f883ae806f 0x1a842ed8a230c6e) (w 0x15445e58d3b0d4a 0x45616d83708117 0x1fba091ca2510d9 0x36c24f837b022a)) (q (w 0xd3c1e581230aa2 0x21ac0798861100a 0x182a079c0370056 0x3cc3668783084a) (w 0xc9c01b802b0006 0x19ac41c403787e6 0xdc0c340f38cce 0x1a140a040378056))) (q (q (w 0x24bc19941158622 0x9040e881e711ba 0xbb404685330486 0x3cc16e81e3100a) (w 0x4962fc88048247 0xdc00188370246 0x15a43fd41238056 0xf3c603818e8257)) (q (w 0x216c14b85691006 0x5861bd8ab88273 0x4e42fc8803031e 0x48c42d82970256) (w 0xb74001860d0876 0x48e01580370d96 0x90c11d80790425 0x1e616e81e30596))))) (q (q (q (q (w 0x10ec36881f510d9 0x20dc43080ed0c1a 0x48c01580370006 0xa8c22c84d08257) (w 0x48c076812b10b6 0x1a8c093812e8247 0x20141a78677011a 0x117a095c2dd03c6)) (q (w 0x90c56c826d0292 0xf0c0f1808d0d46 0xb7436583cb07fa 0x4ac21c8805069e) (w 0xc1e181e3166e 0xb7436586770296 0x4ae0158123006e 0x66409580ed0229))) (q (q (w 0xd3c0a583fd06f6 0xb7409186770796 0xb5401580370d96 0xdc30680030876) (w 0x178c03c41158056 0xd5436582dd0b5e 0x7f203cc60d09b6 0x1e41ce83a10d96)) (q (w 0xdc08a81e305ba 0x11a2001c0030056 0x3540bf837d0942 0x2a3c2bf8581008a) (w 0x9e424584f08057 0xde04d80cb05fa 0xae42281510055 0x94c01b80f510d6)))) (q (q (q (w 0x6ac1cd84a304a2 0x1a243bd86950242 0x1e632e81ea806f 0x1b3c01b81df0019) (w 0xac043800b0182 0x6ac251825104a6 0x1e3c1e488050242 0xb44261851311ea)) (q (w 0x944129802b10da 0x48426181ab0946 0x1e3c00183c9100a 0x2114428851311ea) (w 0x1e2005c83710d6 0x2182015c521085e 0x3c16c400b8016 0x14f441b800f91fa))) (q (q (w 0xc2cc800b026e 0xde388862a8017 0x2c03cc8f5064d 0x49c1a988ba8017) (w 0x2c0018205100a 0x1e5c330889a8183 0x14f4001820507b2 0x67c0a08101026e)) (q (w 0x149a065c86101da 0x14f406589cb177a 0xc9433980c1026e 0x2e001800b040a) (w 0x1e2060cccb0721 0x1b1406e400b8016 0x20140e183048197 0x23f206ac00b0006)))))) (q (q (q (q (q (w 0xc2206ecb85097a 0x1b1420f80990362 0x2e141bd80dd10ae 0x23d42cc88370d62) (w 0x2c00180d510d6 0x2c00f885b108a 0xd4c03a815a81ab 0x70c3708531024e)) (q (w 0xbac3ec40dd900a 0x317443683850622 0xc10280dd01da 0x216c422800b01aa) (w 0x20a005c00b003e 0x10a4270808d0a66 0x23f206ac8050107 0x21840cf81470962))) (q (q (w 0x166406a80ed106e 0x13f432f87d881ab 0x10a427080d5040a 0x356001800b108a) (w 0x112407380ef05c1 0x13dc14e81cb0b9e 0x218441b885b052e 0x37606a800b0876)) (q (w 0x904132890f0a81 0x138404683530b1e 0x2c06e8805040a 0x30443040dd8006) (w 0x2e2060c0d501ba 0x1b446a81a3055e 0x1d1c54784bf0902 0x2e6060884480db)))) (q (q (q (w 0x9428180410019 0x1bf421487330a4a 0x138442d80258a5e 0x2e400f80030016) (w 0x81444985928017 0x17f4464886c8083 0x2182060c0030173 0x10440240d58f1e)) (q (w 0x17f406080d5106e 0x144c001800b09ba 0xe9c08888ca8083 0x3062fe86730d86) (w 0x8142d8864910da 0x13742fe8673106e 0x2182007c599001e 0x4dc29e800f1996))) (q (q (w 0x2114001800b0082 0x106464883c801f 0x10419c81011555 0x3c36d820503ce) (w 0x106001800b0bfa 0x14cc294802709a9 0x10a42fe86db09ba 0x20d2013cad30cba)) (q (w 0x1ac440140dd8abe 0x1041c280dd031e 0x1b6c102843b0c1a 0x2c00780270bfa) (w 0x19f2007c8450006 0x4641e880750b7e 0x224c1a9859f177e 0x1e442fe84dd040a))))) (q (q (q (q (w 0xc2a8897b106e 0x2f844b340278722 0x3bc27b8bc10f2a 0x35417687b301ce) (w 0x332c2a8802712f6 0x2c1c8838510c2 0x365a007c845001e 0x2dcc32b86250a42)) (q (w 0x24ac013c1090d92 0xc00584dd001e 0x814099833c8017 0xc41b83cb069e) (w 0x130c1f3400f8016 0x29e44364041825a 0x9fc3a740d58016 0x24fc33f89a10516))) (q (q (w 0x13c1bd810b01d6 0x66409682ed0a26 0x171433584c30b02 0x1f24020404f8aa2) (w 0x19ac20d8039098a 0x49402740398b8a 0x4b447e80390762 0xc33985990b8a)) (q (w 0x21ac2a885130016 0x218442880d5001e 0x175c32f84fc801f 0x138421488370073) (w 0xd2020c0030016 0x154407685110d5a 0x104402803585da 0x3c041859901aa)))) (q (q (q (w 0xe44007c8610006 0xe402580ba8083 0xd3c10283cb067a 0xdc08685d70cbe) (w 0x90201bc00b0006 0x343318085059e 0xc04449842d0c0e 0xe427984cd0cbe)) (q (w 0xf2c1a782050bae 0xc01b84e1106e 0x1d201bc00f0016 0x38c0ab815d022e) (w 0x14dc42d829d0382 0x54a01cc8610bf2 0x38c0738c59036e 0xa7440686ad0382))) (q (q (w 0x216c27b8bc10396 0xe421d808d10d6 0xbb42fc88610aa2 0xd601a88008073) (w 0x2cec26586ed00d9 0x1e3438f86d90dca 0x1f0c35680e70b8a 0x72c14e88091792)) (q (w 0x427b81651782 0x19ac2a88be1006a 0x92c42c403585da 0xe401a880310ea) (w 0x16640078041006e 0x3e00583dd0006 0x22fa01ac0ed137d 0x21b42a8869d0cfe)))))))) (q (q (q (q (q (q (q (w 0x218431385a10bb2 0xb7436585fd09ba 0x3e0058003001e 0x272201bc6cd0e19) (w 0x24ac41b85d70cb6 0xe6001800b001e 0x292012c4e10049 0x201407686b100c6)) (q (w 0x19cc36682850072 0x3c4958037004a 0x32005c0030016 0xbec0ee822d124e) (w 0x5341b386690b82 0xd641d680fb062e 0x9443038c92801f 0x170417d81dd001a))) (q (q (w 0xc5c0a683670cd2 0xd6433983ad01f6 0x10600582688073 0x233436181290d4d) (w 0x2c007886c8097 0x2c01c400f8006 0x3e436800f0006 0x21ac402819f0681)) (q (w 0x211447a866510a2 0x2c020800f10c2 0x17a44a3403990da 0xf243d2849308e6) (w 0x15242a588ad1286 0x127c5c48a8f06f6 0x201409a819f0fb6 0xe400586650a26)))) (q (q (q (w 0x2114435800f0006 0x32ba007c86d10c2 0x3ec3f78087037e 0xe62a881a506b2) (w 0xe44028a1910a1 0x21aa01cc86b0aa2 0xe421d8083037a 0x104422800b0006)) (q (w 0x21b2007c861001e 0x19cc01cc5fd0096 0xa8432b877a809f 0x18ca031c0f70ce6) (w 0xb4c1638cb712b2 0x32f42ec8629054a 0x20a42598497115a 0x17f40cf87550afa))) (q (q (w 0x2012036c55109ba 0x12c289806d00c6 0x211402786730bfa 0x2184001800f0016) (w 0x8141ec8bbe801f 0x12025c2f90696 0xa7400d8c4705ee 0x20dc21d885b0396)) (q (w 0xc03c804b1882 0x16430800f0016 0xc005804b106d 0x421f82768097) (w 0x72c14e897710a2 0x10ec05b404f90b6 0x3c005804b009e 0x61c43080050c1a))))) (q (q (q (q (w 0x107c00340058016 0x1e33986c50cca 0x81c03881311b15 0x1dec4a3400f8862) (w 0x14003886c8097 0x1baa003c0030016 0x3c3f7404f86b2 0x18e071893d0e4a)) (q (w 0xc640e681dd0095 0x166c07c85b08097 0x8043bd87ef0ca2 0xe5c3ed85f70c0e) (w 0x18c025837b0752 0x1fca036c673100a 0x38c49e8725001e 0x166c1058174801f))) (q (q (w 0x12c1d483970ef6 0x1b440480e1001e 0x8cc190400f908a 0x19442d886470cb6) (w 0x17dc30382010ef6 0x1fba025c673128e 0x1eaa036c093090e 0x2ad424980c901ca)) (q (w 0x1b42a48d450042 0x6c43eb824d04a6 0x1fbc62d81708043 0x17dc025837b0fb6) (w 0x3840318021128e 0x211443588050132 0x94428804f001e 0x2c00180070082)))) (q (q (q (w 0x1400f885b000a 0x3e013885a800f 0x7c001800709ba 0x2c002811d000a) (w 0xf5c2cb87188007 0x1dac0504005849a 0x1e19e88f112e6 0x26b2005c1f300b5)) (q (w 0x17c465887430d1a 0x1724261800b002e 0x20e2005c37d0576 0x3374310800b066a) (w 0x17bc34486c10762 0x2e33a82bb0b92 0x20ec00bc1ab04c5 0x2c00b88308043))) (q (q (w 0xc43086890042 0x14f406288368017 0x57a005c00b004b 0xf7400b80418356) (w 0x66a005c00b0d12 0x15cc65b81050be6 0x20e43be87fb0da6 0x12e15d86750d12)) (q (w 0x4cc002c005000d 0x2c1b2804b07b2 0x1a241ee80030b8e 0x841b28004800f) (w 0x1c41d83d90266 0x218434483dd0006 0x2e15d8432800f 0x5e34480170139)))))) (q (q (q (q (q (w 0x18444582030fd5 0x5c47980ed033e 0x27442c867707b2 0xc3448055000e) (w 0x1b5c34b8836800f 0x3414082401787ba 0x171c407850510ba 0x244c42f402186ea)) (q (w 0x18dc341802110de 0xe143a686a103a6 0xc00b886d0aa2 0x14fa003c861000e) (w 0x40400584470356 0x19ac38d84510762 0x17ea005c5c70d12 0xdf400bc5e108ca))) (q (q (w 0x1b041d88cdd0c42 0x172430d85450bde 0x1a5400588530986 0x19d42e382bb0d12) (w 0x152c6d182348017 0x1d0c3e187c90f7a 0x75401985550b52 0x1c5416083b303a6)) (q (w 0x2c3c38d84510952 0x1a54176866b03e2 0x862e382bb0d12 0x2a5436980450e85) (w 0x15cc0cf888b157e 0x104403404b81da 0xc941ee800b0042 0x60400180070096)))) (q (q (q (w 0x20240f682748017 0x40422381ab035a 0x1c6c22886750762 0xc005886f10be) (w 0x15434480070cd6 0x111c0d588028017 0x74c0ea8743152a 0x19d41d883b30202)) (q (w 0x2c3c38d84510952 0x2c43188650a2e 0x1c176866b0d12 0x2fbc35d400b8006) (w 0x1bfc1d88101081e 0x8633a871b08a2 0xe1428285091495 0x19ac33a802110e2))) (q (q (w 0xf7400586d7000e 0xf2027c0030b8e 0x34ec2e78b0f156a 0x21742a883850dee) (w 0x171c407804f10da 0xc00382ed0cd6 0x25c0c7403d8016 0x1bdc2e783b3130e)) (q (w 0x2c3c38d8551070a 0xbb401e886f10e6 0xf60058003000e 0x40438a81fb10e9) (w 0x219c22882bb0ba6 0x2c01e886310ca 0x1c192866b042a 0x1bba003c00307ba))))) (q (q (q (q (w 0x1c545400b8832 0x1a5a01ec05510b6 0x156417804f8dae 0x203c01e80071082) (w 0x196c00240638006 0x1609383511b36 0x9603181130049 0x6d409082b51139)) (q (w 0x1b629983cf0cea 0x176c31e84f912a9 0xe8c4b187c90bba 0x20f43be89bf03f2) (w 0x1c633385c715e2 0x1cc32780ad0421 0x1fd43c48193032e 0x202c41680610492))) (q (q (w 0x17ac44840738266 0x1e2425781970c9e 0x326c12440758266 0x1cc2a880750332) (w 0x1c4001806d079e 0xf4003802500da 0x216a012c0630006 0x1c6001806d901e)) (q (w 0xf2c0024025804a 0x127c1248074800b 0xf2c2a88005100e 0x9441c885d10e2) (w 0x203c01e800700c6 0xc341ad40058006 0x1bdc58b83a31552 0xec418940258aa2)))) (q (q (q (w 0xb02039c71b00c7 0x149c2928659081e 0x1cc29980798cea 0x19ac2e384510202) (w 0x171c29e807880e7 0x41c6da40838006 0x202c41680e90206 0xbb4164802505da)) (q (w 0x7c433584510cea 0x20c21d871b0762 0x1c228810100e6 0x19ac00185c7007a) (w 0x14cc5f94025800a 0x19d40908113088e 0x1722039c1af079e 0xa9459d87470bea))) (q (q (w 0xfd42ed844f145a 0x25241d185110f92 0x8dc01a80e903f2 0x1cc403836101da) (w 0x154437b83cf035e 0x1c0128871108e 0xbb41928003007a 0x39c3e44025800a)) (q (w 0x2c096895080e7 0x2e33585c708a2 0x23741d181d512c9 0x2aa2041c1f10cd6) (w 0x2544045803b09d6 0x203c005808301de 0x114438d82ed0dee 0x171c2a880730cd6))))))) (q (q (q (q (q (q (w 0x14442ed8b3a8017 0xd40b180e9020e 0x1144039800b01da 0x94436885d0aa2) (w 0x203c002866b05da 0x21ac01e80070006 0xa7c2b5400590c2 0x28d43c2808f0306)) (q (w 0x1e29886750d8a 0x21b2005c3d900e9 0x1412003c005000e 0x96417804100c6) (w 0x22bc09386590f11 0x1c00281ab004a 0x1b3432240078006 0x1e002800706ae))) (q (q (w 0x17bc30a85d90829 0xaec4368675146a 0x15bc6ad80030b86 0x1d43be4025800a) (w 0x292c1d8819901ae 0xee1c288ed0a0a 0xec41781b10015 0x199c00185c3004a)) (q (w 0x2012012c007000a 0x1b7201dc937193a 0xea01ec1cf1472 0x2ab45ee803d00ee) (w 0x1a4414d86bd0202 0x1b343ab89c90796 0xc0038025000a 0xec1b08b308077)))) (q (q (q (w 0x140018007004a 0x14bc2c48046800f 0x841d8810100f2 0x14003871b08a2) (w 0x21ac00185c30cce 0x24ac002400790d2 0x118428c4005800e 0x17643d2864b0c9a)) (q (w 0x1a2439f85ef0c2a 0x31bc0bd4007944a 0xdb43f68197014e 0x17bc30286070b92) (w 0x33740cc83b10e7e 0xcd2012c2bb1496 0x31bc003403b8bde 0x6ac1e484af0736))) (q (q (w 0x171c00282bb07b2 0x20dc51281270006 0xf641b8a25108a 0x1cfc003860518dd) (w 0x16ca003c3d9144a 0xf443640478796 0x13c0938046807b 0x1441b803d0d2a)) (q (w 0x151400b82e6807b 0x130c2e4838306fa 0xf40028599004a 0xc2e382bb07ba) (w 0x48400286e910a2 0x213a00bc86110da 0x3bc28486230082 0x141425d86d701ce))))) (q (q (q (q (w 0x5c34a85d30dee 0xbb419280050ce6 0x171c01e82bb07ba 0x21b454580178006) (w 0x106341810a804b 0xaac03540478702 0x106c19c8aa712a2 0x154403980470f36)) (q (w 0x171c28980250dee 0x36fc00b82ed026e 0x5e4308003007a 0xaec2e4803b106d) (w 0x4cc00340258006 0x15d43fd40079062 0x1aba01dc1010266 0x31bc23984a305be))) (q (q (w 0x22f43f28427035a 0x14b4325866117da 0x250c1cd80070852 0xf741e486890ce6) (w 0x1434480250076 0xf741b285c70576 0xf740d38003002e 0x19842304007802e)) (q (w 0xf6457480259176 0x29e441783651396 0x4cc106403b8d12 0x1c01d883d1096) (w 0x1e00b8003000a 0xee34a83dd034d 0x198436085ad068d 0x4cc29285270cb2)))) (q (q (q (w 0xf6339853d106e 0xd1c30280b508e5 0x30a432c86610d82 0x10a441b81331152) (w 0xec02a83cf007a 0x1433980070d2a 0x2012003c861002e 0x1c00b80030096)) (q (w 0x128c0dc403b9516 0x9243fa8101079e 0x1840be884b06f6 0x20b44b8804b0d62) (w 0xbb4335803b1016 0x5c003832506c2 0x1b5c28440178006 0xee34a83dd01b2))) (q (q (w 0xcc633813d0185 0x8a425c84bf0992 0xa1c15585450b92 0x106c19c803b154e) (w 0x11c37b80730f36 0x1433980170aa2 0x1c6df82ed0b8e 0x40c2b340078006)) (q (w 0x218200bc7f7136a 0x1e7a003c86b000e 0x854375403b85c6 0x19841ec803a807b) (w 0xdc01e88af0cb2 0xc00380050196 0x337448a8614806f 0x17bc1d887010576)))))) (q (q (q (q (q (w 0x107c34587851836 0x171c00380050d8a 0x9201dc86d0006 0x20dc57481330cb6) (w 0xf741b285050762 0x2cc441740258006 0x1b3434b403d86c2 0xec012803d108a)) (q (w 0xdc0018007000a 0x1b940358338804b 0x39c1d980d30f36 0xe142e9850508ae) (w 0xbb401d86f70576 0xf600185c7004a 0x1fdc00b8a951b41 0x20fc0688144802f))) (q (q (w 0x1ac407481f9002e 0xbb43fe81b101da 0xd8401d803d1662 0xc01b8025064a) (w 0x21ac00380050ce6 0x217a003c071000b 0x14003801782d2 0x23fc47840058006)) (q (w 0xbe41a68009024e 0x2f8c2f9838e800f 0x6641d88446804b 0x1fa201bca4b19ba) (w 0xf8422383410366 0x342a01dc6890762 0x1c540f882c10592 0x1524434803d8cea)))) (q (q (q (w 0x199434484c30312 0x1ae2025c2bb0b8e 0x12c42981f1004a 0x66422385f704a6) (w 0x48401b803b07da 0x1c07988370cea 0xc2e38bed0576 0x1443686890cca)) (q (w 0x1fc407e8752804b 0x14ac03c8503001a 0x942998121113a 0x21b4332868917da) (w 0x171c15d8007106e 0x1e92012c003000a 0xf417385490bb2 0x1e41bd88b90886))) (q (q (w 0x1c5409082c1006e 0x144c41b802510c6 0x21b433286890cea 0xc2e382bb000e) (w 0xac6374007800a 0xb9c2ec86af09ca 0x171c33286890986 0xf2444a81210dd2)) (q (w 0x21b400180070062 0x4843748851000a 0x132003c861000e 0x7c4196822f0762) (w 0xc40038844804b 0xb44024007800a 0x144c01688608057 0xc0038005100a))))) (q (q (q (q (w 0xccc17a8db4800f 0x17402b813d027e 0x7c43338715136a 0xee289802a806f) (w 0x144c002802b0005 0x8941ae85428057 0x6a445681050506 0x130c35d86470cb6)) (q (w 0x16041bd83b1092e 0x20a452583ed0afa 0xaec33a851315ea 0xf62a885c7156a) (w 0x32025cc870745 0x1594017848900de 0x121c189818b0856 0x384044809b02ee))) (q (q (w 0xbe09087e501f6 0x7ac207857b10d1 0x171c63585ef112e 0x19c40ac404d8576) (w 0x12a438a85f30026 0x171c67382bb0d72 0x13c0268852809f 0x4842778463005e)) (q (w 0x2ad43ab81990342 0x2407985090aa2 0xf7436b803d0cea 0xc00280070d2a) (w 0xbc02787f10112 0x1d5c09084ef08c6 0x6840cc8551156a 0x19d400480f30a12)))) (q (q (q (w 0x1a541ee86d7007a 0xbe0018005000e 0xbc3fd804f100d 0x154455a86750a12) (w 0xf400480f3033e 0x1c34a83dd0dae 0x2112017c0050006 0xbc002804d8062)) (q (w 0x13e01687fc805f 0xc002802f0075 0x1b5c01e804c805f 0x1a5400180050062) (w 0x253a01dc805000e 0x15444df85110c22 0xea01ec5c70986 0xc2898005005a))) (q (q (w 0x13400488368077 0xcb40198c8680ab 0x7a42a185070452 0x12842fd85db115a) (w 0x15445cf82e70af2 0x13e401e40578576 0x321a01ec4b90746 0xf45028707012a)) (q (w 0x2ad42848ce700ae 0x171c33a85130576 0x4dc026866b0aa2 0xc436b80550b32) (w 0x1c34a8003000a 0x2184015803b005e 0xae15d8036800f 0x34c0ac869b089d))))))))) (q (q (q (q (q (q (q (q (w 0x292c1f6838706fe 0x2afc55282bb008a 0x14c408d402f8b8e 0x11ca01bc005000e) (w 0xee32c868f1032 0xf637e833b08e5 0x9420786590d55 0x9603c81010c5a)) (q (w 0x1fc42078051136d 0x1494233815510a6 0x171c01b812100f2 0x14c400280fb0006) (w 0xe5a01bc0070dc2 0x198401183210ef6 0x226c0aa86590c96 0x14c407d8c7b001a))) (q (q (w 0x1401b81210dc2 0x1edc0ca4023800e 0x70c00385310046 0x1a043554023800e) (w 0x31a01bc6590d1e 0x1edc01e4045878a 0x2c41b403d8a5e 0xc8c208400b8006)) (q (w 0xd8c04c816f08e6 0x20dc099809e809b 0x2e00280070016 0x156033871510d1) (w 0x1c5202bc0231009 0x176438885700ce 0xc00582bb00a9 0xb24015405580ae)))) (q (q (q (w 0xbc02a885303e2 0x2c33a82bb00ba 0x1c12a80030b8e 0x251a015c84500ae) (w 0x1af414a800d01fe 0x11bc1e78a510152 0xac36687bb01c2 0x132015c007000a)) (q (w 0xc2c3db80370d9a 0x19d4002802b0a5e 0x1c00583250046 0xfc115402b8006) (w 0x17bc0e880e3173e 0x13d44b9831b063a 0xbe15d86590cc2 0x1ad40e88a370b6d))) (q (q (w 0x19d4330802f0636 0x404625864b0576 0xc6449e81430862 0x74403385c7118a) (w 0x166a017c2bb1042 0xec419589730286 0xdec1cb8cdd0c0e 0x26cc41081d1005e)) (q (w 0x171c005800500ce 0xbe00182bb0056 0x10c408080df1895 0xde18c893d0286) (w 0xe5c66e860719c5 0xbc0e8803706f6 0xaec42880671042 0x8c1b1802b000a))))) (q (q (q (q (w 0x15c001800b064a 0x4c4625400b908a 0x196407f800d0862 0x1b3402280e108de) (w 0x1c01586750016 0xac003803d000a 0x1643580070362 0x1e2e1852f0049)) (q (w 0x2e001800500d9 0x26cc3598a051a11 0x1400580168047 0x59c0bb40058006) (w 0x3bc491898a8017 0x2cc433401783aa 0x1e4c1378472804b 0x1b0c148811f0356))) (q (q (w 0x21b440086770d12 0x216a015ca471066 0x21b414b80051542 0x23dc18f402f8762) (w 0x216c016886d100a 0x940018005052e 0x183414b885b118e 0x16c36c4025800a)) (q (w 0x63408287bd0506 0x264c2e781d30f42 0x39c4c2850b0e9a 0xe142a8899d01de) (w 0xbc00180050c1a 0x19743b6403790c2 0xf63df880515a6 0xfe001800505d2)))) (q (q (q (w 0x32f400984450319 0x22b4112822914da 0x15f408284970506 0x242c08b5b1052) (w 0x143068ab5106e 0xdc28985510006 0x163401f4045805e 0xc2898045106e)) (q (w 0x221c400403f805e 0xc41b80010b1a 0xa74414855a808b 0xb455f825d0396) (w 0x2402285cb06f2 0xc017803f106e 0xca201bc861006e 0x1d3431b81d31a0a))) (q (q (w 0xc341d1403f8d42 0x28c468282250c7a 0x11c01f83890652 0x15440398667002e) (w 0x1b2c0e08630802f 0x211201fc847100e 0xc43fd40458e26 0x1154002404d905e)) (q (w 0x19d436f882e80ab 0x16e472884480af 0x5aa02ec057007e 0x36c01a80ed0712) (w 0x14306801700ba 0x1d8c3dc85510762 0xbc00180370772 0xd630e8846802f)))))) (q (q (q (q (q (w 0x16e42e1805d808a 0x140018057002e 0x15c0024017806e 0x154016834880af) (w 0x5c289800300ae 0x136c4224017806e 0xc3424c822280c3 0x68c35286f700a6)) (q (w 0xd14414847f0c76 0x72c07787c3080e 0x172c2a882a3053a 0x18441b40638002) (w 0x1d943b8872300c6 0x216c1dc87630ed2 0x143068003002e 0x5e4308037005e))) (q (q (w 0xec401bca470009 0x2f2c37b846c80c3 0x18e1c282ed0b9e 0x2f7a035c5a91879) (w 0x894009806b070e 0x1a92035c71503e2 0x1b62a88bcb0f42 0x20a42be89990b01)) (q (w 0x1d243de806d07c2 0x15441da83b30b52 0xb34273804280df 0x1c640387f10242) (w 0x97c1158051019a 0x205435281990cfe 0x1bc1c38b5b18ae 0x15441ee83b100d6)))) (q (q (q (w 0xed403080630d2a 0x1430680170766 0x18c289802d0006 0x5c1d983b500c2) (w 0x14600180050c1a 0x201c42989a90fe1 0x205433f80bd019a 0x172c037838718ae)) (q (w 0x1a542a880510b86 0xec4002860d00c2 0x14600b83dd0006 0x79c1ca40618722) (w 0x97c1668225128e 0xe1c40a86a50fd6 0xec4000806f04a6 0x184031855100a2))) (q (q (w 0x183400b83b3076a 0x216a035c003000a 0x1c1407880cf1a42 0x11fc4a084070ef2) (w 0x34ec35286390036 0x315c05e80eb1796 0x1ac2e5806f070e 0x144030855100c6)) (q (w 0x1430683b3076a 0x14600b866b0006 0x254407680670321 0x1860398dbf0066) (w 0x172c0c7830d0321 0xce403082290446 0x11c03986f70f36 0x1862a88dbf05da))))) (q (q (q (q (w 0x1b8c39888cf06b5 0x1a0c3de87c7031a 0x1a944c28a050c76 0x1f443508bcb00da) (w 0x26fa035c66b0aa2 0xe2a037c55102d6 0x1d60ed872b0eb2 0x1ac1b48499044a)) (q (w 0x248c502851080d7 0xbd4067833280ef 0x1dc030806a80f3 0x68c2c0406b8aa2) (w 0x101c032c44500ca 0x1da43b88723089e 0x8ac0f783bb0ec6 0x1a9423f825f044a))) (q (q (w 0x91c2a880771796 0x15b42bc4083848a 0x21620384650122 0x1dc439187ad00ca) (w 0xefc3b1876901ca 0x32f444181ef0776 0x984112822b137e 0x154403b808304b6)) (q (w 0x1840358245048e 0x1a9400d818c80cb 0x1ae2a880eb1796 0x15444df818d0a21) (w 0xcc09d89508107 0x142c0c6859c810f 0x1e404387350666 0x126403a82230106)))) (q (q (q (w 0x1ac1b480610aa2 0x1d633580650b96 0x5600e80150445 0x5428880110031) (w 0xda403a8a9903d2 0x172c030855100d6 0x1d841dd401180ca 0x1a9423f84070ede)) (q (w 0xc2e585511796 0x1dc43d68084802b 0x220c1dd87630ed2 0x154400a8261197a) (w 0x91c00185cb0a26 0x6c5e54015848a 0x6c441401981d6 0x5400c8261137e))) (q (q (w 0x183428980650022 0x14400b8003000a 0xe7a008c02f0aa2 0x33200ac8470946) (w 0x20a40cc8015117e 0x43c1998b3b0202 0x1c2c34e859d0cfe 0x1ac24c818d06f6)) (q (w 0x15441d880050c1a 0x42e585c30d2a 0xc14e81cb0036 0x18ec08740158cd6) (w 0x348428e83450846 0x1dc43c086f9080e 0xeec3b187670eca 0x6c00a8247048a))))))) (q (q (q (q (q (q (w 0xa740e585c30b96 0x4442d800109ee 0x19ac0018051005e 0x21b2008c861002e) (w 0x441d880178f0a 0x66008801f10b6 0x761f789af0d41 0x2db40a78bf5126d)) (q (w 0x1f1c2ef869d0a92 0x4c18d81db0e62 0xa0c112822903a2 0xdec1c2837f020a) (w 0x64001860d003a 0x11d433f865b0c8e 0x1aec347847309c6 0xec44c186c90cea))) (q (q (w 0x42009c0050022 0x173403440199256 0x1b242fe88b70efe 0x4c00c402f89d2) (w 0xb5c21d84848027 0xc41e884b05aa 0x1ff200cc0050c1a 0x1d841dc40518e82)) (q (w 0x183434f85df0f7a 0x1b24028406188ea 0xb544224051800a 0x20dc457805100ce) (w 0xda419482830452 0x11cc33f865900c2 0x644c186bb0d1e 0x19d450f86bd0bfa)))) (q (q (q (w 0x216c1d887850d92 0x4c00f80050c1a 0x28a009c0030022 0x14c41b1831b12d6) (w 0x1a742a4858b16da 0x138c23a860d093a 0xc9400e837b070a 0x11cc43684e307ba)) (q (w 0x191c32d867f0d1e 0x19d43c28a1f0d76 0xc00289830d92 0xec41d983b510b6) (w 0x2e9400388688033 0xc42282d70c5e 0x179c27186bd0bfa 0x260c35d868f08e6))) (q (q (w 0x7c42d8675143e 0x4c00c80050d92 0x1e1d88011003e 0xc009c02705d1) (w 0x213200cc5b9000a 0x172c00c8453005e 0x6600280030b86 0x216c3648675143d)) (q (w 0x7c00c800704a6 0x1e00283b10022 0x144308cb70055 0x139c053887a8023) (w 0xb3434981970086 0x2df414c87e50242 0x441c28009106a 0xc1f683e90332))))) (q (q (q (q (w 0x21140008007000a 0x15440b086a08023 0x1436586bb0cfe 0x4443088d105ae) (w 0x4601b8675000a 0x7c401982c90095 0x662a880770e2a 0x1fc403880e110f9)) (q (w 0x1ec273401d900e 0x16143f7800d059a 0x14f4218842f08e6 0x196434785270a5a) (w 0x6400e80cd1556 0x154403b80af0202 0x19d40028cb716fa 0x1a541f6819907ba))) (q (q (w 0xc1f48037070a 0x36008866b000e 0x17bc207810117e1 0x7c435c895d065a) (w 0x34430401d8cea 0x7455e86bc801b 0x143068acf1542 0x1e6a013c66b0006)) (q (w 0x154420d804700e6 0xc401688068057 0x16c017c003108e 0x21842a880770056) (w 0xc0008005003a 0x4400680270cd6 0xac430400d800e 0x2a2441b40119b7e)))) (q (q (q (w 0x20f200ec0050d86 0x3400e802787b2 0x1a245b983f6803b 0x143068acf0006) (w 0xf2c4254025804a 0x2202012c025107a 0xce2b2818b0912 0x2c0bb824d090e)) (q (w 0xa643f285f701f6 0xe14004883516fa 0xc1f683e90332 0x2112021c695000a) (w 0x74021804b84f6 0x21a200ec00d000e 0x23245b985ef0d72 0x1b0c34480030cd6))) (q (q (w 0x2c0194043800a 0x1fbc07d8177090e 0x1440285f707b6 0x21b41c28b7d0332) (w 0xfb41f48cb70086 0x7400680070006 0xfdc438400b90c2 0x21b2019c0030e36)) (q (w 0x19d401985fd126a 0xce002860d159e 0x211c46485ef0d71 0xc016820910da) (w 0xcc01c80050cd6 0xce33a8001000a 0xe8a01cc3cf108d 0x7c400c813b0592)))))) (q (q (q (q (q (w 0x225c55940198e2a 0x211433a86cb0062 0x6401c85fd1556 0x1c0198675000a) (w 0x1dc05781010006 0x1c01985510022 0x743358003001a 0x442d88610016)) (q (w 0x14361840a8017 0xfa41c3886d10b6 0x2c1298001000e 0x216c0128036801b) (w 0xe243a640118002 0xc0e980110aa2 0xc7c02a804e8023 0x1c008800300ae))) (q (q (w 0x34000885b10c2 0x2112008c00b04a6 0xcc42d4019878a 0xbb437b401d8002) (w 0x1a84130869c8063 0x2344066802e8067 0x6434a800510b6 0x18ec33f832f03e2)) (q (w 0x742a880310066 0x340058253000e 0x4433580030002 0x1f4013400b90c2) (w 0x1400b83e906f6 0xfb2006c00b000e 0x3442d40118012 0x19d4058400d8002)))) (q (q (q (w 0xd8c483831a802f 0x14c432d86911026 0x275c35b85570a92 0x11cc26c8601043a) (w 0xdec62680170132 0xfb41f481990012 0xf7400180050d92 0x2c00687870cea)) (q (w 0x442684009800e 0x1c00687870012 0xfa2004c00b0ade 0x2c00280070102) (w 0x1b246268016801b 0x8742a480228033 0x264403847314ce 0xc2c03f8853189a))) (q (q (w 0x14d401d401d8d92 0x12425284728047 0x794126820f04e2 0xd8c014831b120e) (w 0x196c34880230a62 0x17f40848b730aae 0x1e1c00c801d0d92 0x14364875f001a)) (q (w 0xfb40cc832507ba 0x2433583e906f6 0xc9c00380030016 0x1b2434380168013) (w 0x2c000885b000a 0x34004804a801b 0x1af42fe8868801b 0x19ac000885b0ebe))))) (q (q (q (q (w 0x5e00286c90006 0xb9200cc0091089 0x641e28a07079a 0x5c01c85fd0212) (w 0x34192866b0ebe 0x2c364800910b6 0x1c00280030002 0x2e00182e90013)) (q (w 0x25ec3df86f10f21 0x1924060400d8aa2 0x143df886d15a6 0xf200bc0030b72) (w 0x218400b800d005a 0x1428988370016 0xfa2006c0030012 0x20da00bc00702da))) (q (q (w 0x1c00680170022 0x1402e8836801b 0x4600185c30b72 0x211c26d82a3007d) (w 0xc2e188631072 0x14306801110b6 0x4402288368023 0x242dc8005001a)) (q (w 0x144c4d088dc801b 0xfa44a2816d0436 0x19ac0018009000e 0x25a424e400d801a) (w 0xb3405f40118b3a 0xc00287bf0fde 0x21840038b7d001a 0x822003c0030012)))) (q (q (q (w 0x144c006c845005a 0x146c14940178006 0x211457186cb079e 0x1c00586730f7e) (w 0x1e0018009000a 0x1c00f800f0015 0x1e00280090b72 0x160426784b50f39)) (q (w 0x1ef403683e51052 0x1d1c37187490f32 0x89a004c551156a 0x1f0c01f8a3100a6) (w 0x1b407680ef061a 0x1b8c3a587bd00de 0x1cc002860d0e86 0xc0bc80070982))) (q (q (w 0x255c01f400b8aa2 0x3e2a880db0d42 0x142c186861f044d 0x16ac31e83a312d2) (w 0x1cc33385a712ae 0x66140827d0aa2 0x1fc442381c50841 0xaa4007837b0032)) (q (w 0x15c005827d0502 0xc00382a5000a 0x2c1ec80568017 0x20dc0dd886c8017) (w 0xae4004400f800a 0x2184004c2b1054e 0x143068003001e 0xec40124019800e)))))))) (q (q (q (q (w 0x1541a4401d806e 0xc005802d009a 0x6400e88610002 0xc174800110b6) (w 0x19ac01088688017 0x1b0c43640198006 0x17c00cc0050032 0x4005885b000a)) (q (w 0x9fc0318aa6803b 0x13046df80470056 0x2400340218aa2 0x8e00180050c1a) (w 0x18ec32082f30021 0x2a9c55480408023 0x7c438e8011065e 0x4633585510982))) (q (q (w 0x216c00880350009 0x1c002860d0046 0x7443080010006 0x1674197400b8016) (w 0x72c00a801b031a 0x2a008c85b053a 0x12005c00305d2 0x561c8800b0172)) (q (w 0x20dc42283cb11c9 0x1c00a80090016 0x2e002860d0006 0x2c01080090019) (w 0x1c002860d0006 0x643080150002 0x19ac4a2827f1551 0x3400b8010801b)))) (q (q (q (w 0x19ac260800900d6 0x183400a85510016 0x410f85cb000a 0x64308003000e) (w 0x262fe868b10d9 0x400f800f10b5 0x16400c86648017 0x21b40058001000a)) (q (w 0x2600280010012 0x1400485b90025 0xe1c880030002 0xc15280ab0009) (w 0x44958001000e 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h44 h50 h63 h64 h106 h111 h114 h124 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u78 := (R (R (R Z3953 u14 14) u50 50) u114 114)
  have u79 := (R (R (R Z3973 u15 15) u50 50) u114 114)
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have u60 := (R (R (R Z4145 u50 50) u114 114) u124 124)
  have u127 := (R (R (R Z4147 u50 50) u63 63) u114 114)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2075141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3930,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,Z1712,(R u127 Z2840 127)⟩,⟨Z181,(R u21 Z1133 21),(R u37 Z1912 37),(R u57 Z3111 57)⟩,⟨Z512,(R u121 Z1277 121),(R u121 Z2102 121),Z3417⟩,⟨(R u79 Z751 79),Z1507,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4035,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1001,(R Z1787 u33 33),Z2894⟩,⟨(R u78 Z291 78),(R u85 Z1171 85),(R u37 Z1972 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z545 79),Z1339,Z2205,Z3472⟩,⟨Z797,Z1539,Z2610,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4069,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1040,Z1822,(R u57 Z2928 57)⟩,⟨Z395,Z1206,Z2026,(R u127 (R Z3263 u111 111) 127)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1390,(R u37 Z2284 37),Z3519⟩,⟨(R u78 Z815 78),Z1580,(R u60 Z2655 60),Z3813⟩⟩,⟨⟨⟨Z158,(R (R Z4133 u50 50) u114 114),Z158,Z158⟩,(R u21 Z1085 21),Z1869,(R u121 Z2944 121)⟩,⟨Z455,Z1228,Z2050,Z3322⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1444 u124 124),(R u78 Z2371 78),Z3606⟩,⟨Z923,Z1609,(R (R Z2778 u50 50) u53 53),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3936,(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,Z1751,(R u127 Z2852 127)⟩,⟨Z185,(R u21 Z1143 21),(R u101 Z1933 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z521,Z1294,(R u42 Z2135 42),Z3424⟩,⟨(R u79 Z761 79),Z1518,Z2480,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1014 u28 28) u148 148),Z1799,Z2908⟩,⟨Z332,Z1188,(R u101 Z1988 101),Z3206⟩,⟨(R u79 Z550 79),Z1355,Z2220,Z3489⟩,⟨(R (R Z801 u14 14) u15 15),(R u78 Z1543 78),(R Z2618 u179 179),Z3753⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4075,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1050 21),(R (R Z1842 u44 44) u164 164),(R u121 Z2932 121)⟩,⟨Z404,Z1216,Z2031,(R u127 Z3298 127)⟩,⟨Z598,Z1421,Z2329,Z3525⟩,⟨(R u78 Z819 78),(R u79 Z1585 79),Z2666,Z3822⟩⟩,⟨⟨⟨Z162,(R (R Z4141 u50 50) u114 114),Z162,Z162⟩,(R u85 Z1105 85),(R u37 Z1879 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z473,Z1234,Z2054,Z3327⟩,⟨(R u78 Z650 78),(R u21 Z1449 21),Z2387,Z3611⟩,⟨Z941,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2799,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4019,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z985 u81 81),Z1770,Z2875⟩,⟨Z193,(R u85 Z1157 85),Z1957,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z533 u15 15),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3430⟩,⟨(R (R u79 Z772 79) u111 111),Z1527,(R Z2485 u111 111),Z3670⟩⟩,⟨⟨⟨Z88,Z4053,Z88,Z88⟩,Z1028,Z1811,(R u57 Z2919 57)⟩,⟨(R u79 Z346 79),Z1193,(R Z2009 u111 111),Z3210⟩,⟨(R u79 Z556 79),(R (R Z1364 u28 28) u155 155),Z2256,Z3496⟩,⟨(R u79 (R u78 Z807 78) 79),Z1553,Z2642,Z3757⟩⟩,⟨⟨⟨Z141,(R (R Z4106 u50 50) u114 114),Z141,Z141⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1853,(R u121 Z2936 121)⟩,⟨(R u1 Z414 1),Z1220,Z2035,Z3305⟩,⟨Z611,Z1426,(R u42 Z2341 42),Z3559⟩,⟨Z883,(R u127 Z1592 127),Z2683,Z3854⟩⟩,⟨⟨⟨Z173,Z4152,Z173,Z173⟩,(R u85 Z1109 85),(R u101 Z1895 101),(R u57 Z3015 57)⟩,⟨(R Z480 u14 14),(R u57 Z1245 57),Z2058,Z3357⟩,⟨(R u78 Z705 78),(R u21 Z1462 21),Z2437,Z3633⟩,⟨Z945,Z1634,Z2812,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,Z1775,(R (R Z2884 u64 64) u184 184)⟩,⟨Z285,(R u85 Z1167 85),(R u37 Z1961 37),Z3168⟩,⟨Z541,Z1335,(R (R Z2192 u44 44) u171 171),Z3449⟩,⟨Z777,Z1533,Z2594,Z3694⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1036,(R Z1817 u97 97),(R u57 Z2924 57)⟩,⟨(R Z376 u136 136),Z1199,Z2019,(R u127 Z3259 127)⟩,⟨Z566,Z1381,(R (R Z2272 u106 106) u124 124),Z3503⟩,⟨(R u79 Z811 79),(R (R Z1576 u15 15) u63 63),Z2647,Z3773⟩⟩,⟨⟨⟨Z150,Z4124,Z150,Z150⟩,(R u21 Z1080 21),Z1865,(R u121 Z2940 121)⟩,⟨(R u65 Z434 65),Z1224,Z2045,Z3317⟩,⟨Z615,Z1434,(R u78 Z2359 78),Z3601⟩,⟨(R (R Z907 u17 17) u50 50),(R u127 (R u79 Z1598 79) 127),Z2753,Z3870⟩⟩,⟨⟨Z177,Z1128,(R u37 Z1907 37),(R u121 Z3039 121)⟩,⟨(R u78 Z496 78),(R u121 Z1265 121),(R u57 (R u42 Z2070 42) 57),Z3385⟩,⟨(R u78 Z719 78),Z1496,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩,⟨(R Z959 u17 17),Z1655,(R (R Z2830 u53 53) u63 63),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3931,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,(R u42 Z1723 42),(R u127 Z2841 127)⟩,⟨Z182,(R u21 Z1140 21),(R u37 Z1913 37),(R u57 Z3112 57)⟩,⟨Z515,(R u121 Z1280 121),(R u121 Z2106 121),Z3418⟩,⟨(R u79 Z752 79),Z1511,Z2472,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1010 u28 28) u148 148),(R Z1788 u33 33),Z2901⟩,⟨(R u78 Z293 78),Z1180,(R u37 Z1973 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z546,Z1340,(R Z2217 u111 111),Z3473⟩,⟨(R (R Z798 u14 14) u15 15),(R u78 Z1540 78),Z2613,Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1041,Z1825,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z400,Z1213,Z2028,(R u127 Z3292 127)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1391,(R u37 Z2287 37),Z3521⟩,⟨(R u78 Z816 78),(R u79 Z1582 79),(R u60 Z2656 60),Z3814⟩⟩,⟨⟨⟨Z159,Z4134,Z159,Z159⟩,(R Z1102 u150 150),Z1870,(R u121 Z2945 121)⟩,⟨Z459,Z1230,Z2051,Z3323⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1445 u124 124),(R u78 Z2375 78),Z3608⟩,⟨Z926,Z1614,Z2793,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3938,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,(R (R (R Z1762 u97 97) u106 106) u114 114),(R Z2855 u117 117)⟩,⟨Z186,(R u21 Z1144 21),(R u101 Z1934 101),(R u121 Z3137 121)⟩,⟨Z522,Z1296,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3425⟩,⟨(R u79 Z764 79),(R Z1521 u14 14),(R Z2482 u111 111),Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1015 u28 28) u148 148),Z1800,Z2909⟩,⟨Z333,Z1189,(R u101 Z1996 101),Z3207⟩,⟨(R u79 Z551 79),Z1358,(R Z2221 u111 111),Z3491⟩,⟨(R u79 (R u78 Z804 78) 79),Z1544,(R Z2619 u179 179),Z3754⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4077,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z1843 u44 44) u164 164),(R u121 Z2933 121)⟩,⟨Z405,Z1217,Z2032,(R u127 Z3299 127)⟩,⟨Z599,Z1422,(R u42 Z2330 42),Z3545⟩,⟨Z820,(R u127 Z1586 127),(R u60 Z2667 60),Z3823⟩⟩,⟨⟨⟨Z163,(R (R Z4144 u50 50) u114 114),Z163,Z163⟩,(R u85 Z1106 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u42 Z474 42),Z1235,Z2055,Z3328⟩,⟨(R u78 Z651 78),(R u21 Z1452 21),(R (R Z2406 u15 15) u63 63),Z3612⟩,⟨Z942,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2802 u114 114) u117 117),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4022,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z988 u81 81),Z1771,(R (R Z2880 u64 64) u184 184)⟩,⟨Z247,(R u85 Z1158 85),Z1958,(R u121 Z3150 121)⟩,⟨(R Z534 u15 15),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2170,Z3441⟩,⟨(R (R u79 Z773 79) u111 111),(R u78 Z1529 78),(R Z2486 u111 111),Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4055,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1030,(R Z1813 u97 97),(R u57 Z2921 57)⟩,⟨(R Z349 u69 69),Z1194,Z2011,(R u127 Z3239 127)⟩,⟨(R u79 Z557 79),(R (R Z1365 u28 28) u155 155),Z2258,Z3498⟩,⟨(R u79 Z808 79),Z1554,Z2644,Z3765⟩⟩,⟨⟨⟨Z147,Z4107,Z147,Z147⟩,Z1076,Z1858,(R u121 Z2937 121)⟩,⟨(R u1 Z420 1),Z1221,Z2042,Z3306⟩,⟨Z612,Z1428,(R u42 Z2346 42),Z3560⟩,⟨Z894,(R u127 (R u79 Z1595 79) 127),Z2692,Z3866⟩⟩,⟨⟨⟨Z174,Z4163,Z174,Z174⟩,(R u85 Z1110 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u78 Z486 78),(R u57 Z1248 57),Z2060,Z3372⟩,⟨(R u78 Z707 78),(R Z1470 u157 157),Z2439,Z3635⟩,⟨Z946,Z1647,Z2813,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4030,(R u1 Z44 1),(R u1 Z44 1)⟩,Z993,Z1782,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u78 Z287 78),(R u85 Z1168 85),(R u37 Z1969 37),Z3178⟩,⟨Z542,Z1336,(R (R Z2193 u44 44) u171 171),Z3469⟩,⟨Z794,(R u78 Z1536 78),Z2604,Z3696⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4061,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,Z1818,(R u57 Z2925 57)⟩,⟨(R Z377 u136 136),Z1200,Z2022,(R u127 (R Z3260 u111 111) 127)⟩,⟨Z567,Z1384,(R (R Z2273 u106 106) u124 124),Z3505⟩,⟨(R u79 Z812 79),(R (R Z1577 u15 15) u63 63),(R u60 Z2652 60),Z3774⟩⟩,⟨⟨⟨Z151,(R (R Z4125 u50 50) u114 114),Z151,Z151⟩,(R u21 Z1081 21),Z1866,(R u121 Z2941 121)⟩,⟨(R u65 Z437 65),Z1225,Z2046,Z3318⟩,⟨Z616,Z1437,(R u78 Z2365 78),Z3602⟩,⟨(R (R Z908 u17 17) u50 50),(R u127 (R u79 Z1599 79) 127),Z2767,Z3871⟩⟩,⟨⟨Z178,Z1129,(R u37 Z1908 37),(R u121 Z3040 121)⟩,⟨(R u78 Z497 78),(R u121 Z1268 121),(R u57 (R u42 Z2074 42) 57),Z3412⟩,⟨(R u78 Z720 78),Z1500,(R (R Z2457 u44 44) u176 176),Z3642⟩,⟨(R Z960 u17 17),Z1656,(R (R Z2832 u53 53) u63 63),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3932 u50 50) u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,Z971,(R u42 Z1727 42),(R u127 Z2849 127)⟩,⟨Z183,(R u21 Z1141 21),(R u37 Z1914 37),(R u57 Z3124 57)⟩,⟨Z516,Z1288,(R u121 Z2109 121),Z3420⟩,⟨(R u79 Z753 79),Z1513,Z2473,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1011 u28 28) u148 148),Z1796,Z2906⟩,⟨(R (R Z326 u5 5) u15 15),Z1182,(R u101 Z1985 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z547,Z1341,(R Z2218 u111 111),Z3475⟩,⟨(R (R Z799 u14 14) u15 15),Z1541,(R Z2615 u179 179),Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4071 u50 50) u114 114),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1044 21),Z1831,(R u121 Z2930 121)⟩,⟨Z401,Z1214,Z2029,(R u127 Z3293 127)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1392,(R u37 Z2290 37),Z3522⟩,⟨(R u78 Z817 78),(R u127 Z1583 127),(R u60 Z2664 60),Z3816⟩⟩,⟨⟨⟨Z160,Z4137,Z160,Z160⟩,(R u85 Z1103 85),(R u37 Z1873 37),(R u121 Z2979 121)⟩,⟨(R u42 Z463 42),Z1231,Z2052,Z3325⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1446 u124 124),(R Z2376 u106 106),Z3609⟩,⟨(R (R Z932 u81 81) u114 114),Z1620,Z2794,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4017,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z982,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2859⟩,⟨Z187,(R Z1154 u151 151),(R u101 Z1939 101),(R u121 Z3138 121)⟩,⟨Z528,Z1305,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3427⟩,⟨(R u79 Z767 79),(R Z1524 u14 14),(R Z2483 u111 111),Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1019,Z1801,Z2910⟩,⟨(R u79 Z334 79),Z1191,(R u101 Z1997 101),Z3208⟩,⟨Z554,(R (R Z1362 u28 28) u155 155),(R Z2222 u111 111),Z3493⟩,⟨(R u79 (R u78 Z805 78) 79),(R u78 Z1545 78),Z2639,Z3755⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R (R Z1844 u44 44) u164 164),(R u121 Z2934 121)⟩,⟨Z406,Z1218,Z2033,(R u127 Z3300 127)⟩,⟨Z601,Z1423,(R u42 Z2335 42),Z3546⟩,⟨Z822,(R u127 Z1588 127),Z2679,Z3824⟩⟩,⟨⟨⟨Z165,(R (R Z4146 u50 50) u114 114),Z165,Z165⟩,(R u85 Z1107 85),(R u101 Z1889 101),(R u57 Z3013 57)⟩,⟨(R u42 Z475 42),(R u57 Z1239 57),Z2056,Z3351⟩,⟨(R u79 Z660 79),(R u21 Z1456 21),(R (R Z2408 u15 15) u63 63),Z3613⟩,⟨Z943,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2804 u114 114) u117 117),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,Z1773,(R (R Z2881 u64 64) u184 184)⟩,⟨(R (R Z272 u5 5) u14 14),(R u85 Z1159 85),(R u37 Z1959 37),Z3158⟩,⟨(R Z538 u15 15),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2188,Z3445⟩,⟨(R (R u79 Z774 79) u111 111),Z1530,Z2487,Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1032,(R Z1814 u97 97),(R u57 Z2922 57)⟩,⟨Z353,Z1195,Z2016,(R u127 Z3246 127)⟩,⟨Z558,(R (R Z1366 u28 28) u155 155),Z2267,Z3500⟩,⟨(R u79 Z809 79),Z1558,Z2645,Z3767⟩⟩,⟨⟨⟨Z148,Z4110,Z148,Z148⟩,(R u21 Z1077 21),Z1859,(R u121 Z2938 121)⟩,⟨(R u1 Z421 1),Z1222,Z2043,Z3310⟩,⟨Z613,Z1431,(R Z2353 u14 14),Z3598⟩,⟨Z897,(R u79 Z1596 79),(R (R Z2697 u114 114) u124 124),Z3867⟩⟩,⟨⟨Z175,(R u85 Z1111 85),Z1905,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z488,(R u57 Z1251 57),Z2064,Z3375⟩,⟨(R u78 Z717 78),(R u85 Z1475 85),Z2444,Z3637⟩,⟨Z954,Z1653,Z2816,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,Z1784,Z2888⟩,⟨(R u78 Z288 78),(R u85 Z1169 85),(R u37 Z1970 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z543 79),Z1337,(R (R Z2194 u44 44) u171 171),Z3470⟩,⟨Z795,Z1537,Z2606,Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4063,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,Z1819,(R u57 Z2926 57)⟩,⟨(R Z379 u136 136),Z1201,Z2023,(R u127 (R Z3261 u111 111) 127)⟩,⟨Z570,Z1388,(R (R Z2275 u106 106) u124 124),Z3506⟩,⟨(R u79 Z813 79),(R (R Z1578 u15 15) u63 63),Z2653,Z3810⟩⟩,⟨⟨⟨Z155,Z4126,Z155,Z155⟩,(R u21 Z1082 21),Z1867,(R u121 Z2942 121)⟩,⟨(R u65 Z441 65),Z1226,Z2048,Z3319⟩,⟨Z617,(R Z1442 u124 124),Z2369,Z3603⟩,⟨Z920,Z1606,Z2768,Z3872⟩⟩,⟨⟨Z179,(R u21 Z1130 21),(R u37 Z1910 37),(R u121 Z3041 121)⟩,⟨Z499,(R u121 Z1271 121),(R u57 Z2076 57),Z3413⟩,⟨(R u78 Z721 78),Z1501,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩,⟨(R Z962 u17 17),Z1657,(R u127 Z2837 127),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3933,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z972,(R (R Z1735 u33 33) u50 50),(R u127 Z2850 127)⟩,⟨Z184,(R u21 Z1142 21),(R u101 Z1932 101),(R (R Z3129 u53 53) u63 63)⟩,⟨Z520,Z1293,(R u42 Z2124 42),Z3422⟩,⟨(R u79 Z756 79),Z1515,Z2478,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4042 u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1013 u28 28) u148 148),Z1797,Z2907⟩,⟨(R u79 Z331 79),Z1187,(R u101 Z1987 101),Z3205⟩,⟨Z548,Z1352,(R Z2219 u111 111),Z3488⟩,⟨(R (R Z800 u14 14) u15 15),(R u78 Z1542 78),(R Z2616 u179 179),Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1046 21),(R (R Z1839 u44 44) u164 164),(R u121 Z2931 121)⟩,⟨Z403,Z1215,Z2030,(R u127 Z3294 127)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1393,(R Z2325 u111 111),Z3524⟩,⟨(R u78 Z818 78),Z1584,(R u60 Z2665 60),Z3817⟩⟩,⟨⟨⟨Z161,Z4139,Z161,Z161⟩,(R u85 Z1104 85),(R u37 Z1875 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u42 Z469 42),Z1233,Z2053,Z3326⟩,⟨(R u79 (R u78 Z648 78) 79),Z1447,Z2383,Z3610⟩,⟨Z936,(R (R Z1627 u28 28) u160 160),Z2795,Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z4018,Z35,Z35⟩,(R Z983 u81 81),Z1765,Z2863⟩,⟨Z192,(R u85 Z1156 85),(R u101 Z1941 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z532,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3428⟩,⟨(R u79 Z771 79),(R Z1525 u14 14),(R Z2484 u111 111),Z3668⟩⟩,⟨⟨⟨Z87,Z4050,Z87,Z87⟩,Z1027,Z1808,Z2911⟩,⟨(R u79 Z335 79),Z1192,(R u101 Z2000 101),Z3209⟩,⟨(R u79 Z555 79),(R (R Z1363 u28 28) u155 155),Z2254,Z3495⟩,⟨(R u79 (R u78 Z806 78) 79),(R u78 Z1546 78),Z2641,Z3756⟩⟩,⟨⟨⟨Z139,Z4105,Z139,Z139⟩,(R u85 Z1066 85),Z1849,(R u121 Z2935 121)⟩,⟨(R u1 Z408 1),Z1219,Z2034,Z3304⟩,⟨Z610,Z1425,(R u42 Z2340 42),Z3547⟩,⟨Z823,(R u127 (R u79 Z1589 79) 127),Z2680,Z3825⟩⟩,⟨⟨⟨Z172,Z4150,Z172,Z172⟩,(R u85 Z1108 85),(R u101 Z1891 101),(R u57 Z3014 57)⟩,⟨(R u42 Z479 42),(R u57 Z1242 57),Z2057,Z3352⟩,⟨(R u78 Z704 78),(R u21 Z1461 21),Z2435,Z3632⟩,⟨Z944,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2806,(R (R Z3910 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4026 u50 50) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,Z990,Z1774,(R Z2882 u184 184)⟩,⟨(R u78 Z284 78),(R u85 Z1166 85),(R u37 Z1960 37),Z3166⟩,⟨(R u79 Z539 79),Z1325,(R (R Z2191 u44 44) u171 171),Z3446⟩,⟨(R (R u79 Z775 79) u111 111),(R u78 Z1532 78),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4057 u50 50) u114 114),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1033,(R Z1815 u97 97),(R u57 Z2923 57)⟩,⟨(R Z375 u136 136),Z1197,Z2017,(R u127 (R Z3258 u111 111) 127)⟩,⟨Z565,Z1375,(R (R Z2270 u106 106) u124 124),Z3501⟩,⟨(R u79 Z810 79),(R Z1575 u63 63),Z2646,Z3769⟩⟩,⟨⟨⟨Z149,Z4112,Z149,Z149⟩,(R u21 Z1078 21),Z1864,(R u121 Z2939 121)⟩,⟨(R Z429 u137 137),Z1223,Z2044,(R Z3316 u124 124)⟩,⟨Z614,Z1432,Z2358,Z3599⟩,⟨(R (R Z906 u17 17) u50 50),(R u127 Z1597 127),(R (R Z2699 u114 114) u124 124),Z3868⟩⟩,⟨⟨Z176,(R u85 Z1112 85),(R u37 Z1906 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u78 Z491 78),(R Z1256 u17 17),(R u57 (R u42 Z2067 42) 57),Z3384⟩,⟨(R u78 Z718 78),(R u85 Z1487 85),Z2450,Z3639⟩,⟨Z956,Z1654,(R (R Z2827 u53 53) u63 63),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4034,(R u65 Z62 65),(R u65 Z62 65)⟩,Z996,Z1785,Z2889⟩,⟨(R u78 Z290 78),(R u85 Z1170 85),(R u37 Z1971 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z544 79),Z1338,(R (R Z2195 u44 44) u171 171),Z3471⟩,⟨Z796,(R u78 Z1538 78),Z2607,Z3743⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4067,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,Z1821,(R u57 Z2927 57)⟩,⟨Z382,Z1202,Z2025,(R u127 (R Z3262 u111 111) 127)⟩,⟨Z576,Z1389,(R u37 Z2278 37),Z3517⟩,⟨(R u78 Z814 78),(R (R Z1579 u15 15) u63 63),Z2654,Z3811⟩⟩,⟨⟨⟨Z156,Z4129,Z156,Z156⟩,(R u21 Z1083 21),Z1868,(R u121 Z2943 121)⟩,⟨(R u65 Z443 65),Z1227,Z2049,Z3321⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1443 u124 124),(R u78 Z2370 78),Z3604⟩,⟨Z921,Z1608,(R (R Z2776 u50 50) u53 53),Z3895⟩⟩,⟨⟨Z180,(R u21 Z1131 21),(R u37 Z1911 37),Z3105⟩,⟨(R u78 Z502 78),(R u121 Z1274 121),(R u57 Z2080 57),Z3415⟩,⟨(R u78 Z723 78),Z1504,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨Z967,Z1658,Z2839,Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
