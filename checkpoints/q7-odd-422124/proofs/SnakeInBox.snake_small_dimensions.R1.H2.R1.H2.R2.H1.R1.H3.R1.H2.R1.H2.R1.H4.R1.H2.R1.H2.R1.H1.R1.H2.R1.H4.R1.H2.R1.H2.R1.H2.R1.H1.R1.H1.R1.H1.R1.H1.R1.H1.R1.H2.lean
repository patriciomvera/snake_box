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
private def s2076022 : Store4 := (node (node (node (node (node (lf 57349) (lf 8560081976655523119240) (lf 468418346611163144) (lf 2007219)) (node (lf 110511187370117) (lf 62125695639569) (lf 62127843385361) (lf 141304224555201)) (node (lf 100615582834835) (lf 106115288719541) (lf 6510321755) (lf 3293515)) (node (lf 53328528744465) (lf 106115691405495) (lf 7584161865) (lf 105565196386356))) (node (node (lf 10000343173) (lf 4094009381) (lf 181425459019852) (lf 7986798679)) (node (lf 6493974569610265067656) (lf 8855301943827497320616) (lf 123709085524113) (lf 3293455)) (node (lf 17593863929864) (lf 4094124059) (lf 6510338139) (lf 3178861)) (node (lf 29139809902597) (lf 35738289045536) (lf 139104396091597) (lf 123158187999296))) (node (node (lf 10134560903) (lf 4228259887) (lf 15906513101) (lf 2056411)) (node (lf 1677893651) (lf 33538661834789) (lf 6174687252) (lf 3227943)) (node (lf 12550627475) (lf 35738221977645) (lf 141302345474265) (lf 92368640737296)) (node (lf 56627600613383) (lf 112713432342661) (lf 16040911055) (lf 126458870415456))) (node (node (lf 22541666230281) (lf 12819226767) (lf 16040730831) (lf 9445872510601273245884)) (node (lf 1677910035) (lf 34638307581975) (lf 123709622509769) (lf 3326269)) (node (lf 2214780943) (lf 12953559213) (lf 4353900032388126785574) (lf 117657945423896)) (node (lf 26940786663461) (lf 127007486189767) (lf 9445818464106941382832) (lf 26940786663461)))) (node (node (node (lf 1106053) (lf 385069) (lf 114912455614601) (lf 2023603)) (node (lf 110512261177481) (lf 106114751783081) (lf 123709085573321) (lf 3187075)) (node (lf 118209782161559) (lf 106115288719513) (lf 8389402717) (lf 3244369)) (node (lf 10805780625) (lf 12953575599) (lf 132506789404873) (lf 131953475846196))) (node (node (lf 11074183301) (lf 11879686309) (lf 14631420108) (lf 2023639)) (node (lf 7674638256168252850312) (lf 3959857203) (lf 8855378520966094717072) (lf 3326229)) (node (lf 88520954929289) (lf 8254873627) (lf 6376087639) (lf 3342701)) (node (lf 99517413531813) (lf 141300197695665) (lf 131957301805228) (lf 138551351017536))) (node (node (lf 13355835527) (lf 3154436111) (lf 8707854109071898083468) (lf 68727731888189)) (node (lf 3556974613) (lf 32988906012708) (lf 52232641372183) (lf 3195179)) (node (lf 10805797013) (lf 11658630518499585720364) (lf 1153045214430625952) (lf 109960827043856)) (node (lf 10847144912193109417990) (lf 47834058006599) (lf 1974385) (lf 1966192))) (node (node (lf 79790579942186610048679940) (lf 35737416622121) (lf 16040714383) (lf 140754267586750)) (node (lf 3691192343) (lf 531454995955236886) (lf 123159866687688) (lf 3227973)) (node (lf 6375858203) (lf 139100905971885) (lf 9076870068535266394310) (lf 131951596797976)) (node (lf 57727649128487) (lf 127008023109831) (lf 974899) (lf 57727649128487)))) (node (node (node (lf 1089541) (lf 1433773) (lf 7969930299079227113608) (lf 1859795)) (node (lf 11611021453) (lf 106114751766697) (lf 123709085573265) (lf 3260675)) (node (lf 963853893275631750) (lf 101716973658265) (lf 15101305051) (lf 3277149)) (node (lf 15100813457) (lf 1581121) (lf 131957033582792) (lf 117659958689846))) (node (node (lf 1105927) (lf 12684992677) (lf 7315529805) (lf 16577650871)) (node (lf 3422724115) (lf 11289668611578937106450) (lf 679955) (lf 3178789)) (node (lf 6789122479188201341064) (lf 16845873339) (lf 53332690051105) (lf 3342703)) (node (lf 94569275629700) (lf 9445602264933595480224) (lf 62129856897071) (lf 126457259802696))) (node (node (lf 1122313) (lf 4058562945784431820814) (lf 7449747535) (lf 68727664771132)) (node (lf 99516071190675) (lf 6936804533563976614036) (lf 119311441748119) (lf 3326251)) (node (lf 990879889287708812) (lf 12953559227) (lf 23757373539) (lf 126453501706256)) (node (lf 127005875314855) (lf 47833655336967) (lf 508967238012370992) (lf 138554572243056))) (node (node (lf 110510650499207) (lf 62126769446959) (lf 62128917192783) (lf 17249050865)) (node (lf 47832447000599) (lf 100617327796375) (lf 8255152219) (lf 3211591)) (node (lf 1318945) (lf 35738356244535) (lf 9076870067985174806694) (lf 105564391079976)) (node (lf 468396903785332744) (lf 1035941177416278150) (lf 811091) (lf 468396903785332744)))) (node (node (node (lf 2483200005) (lf 1417261) (lf 8560262142083443753096) (lf 16980549813)) (node (lf 1171471) (lf 132504104607917) (lf 132506252353741) (lf 3178761)) (node (lf 18143619751945) (lf 864792845495894168) (lf 16980386013) (lf 3195235)) (node (lf 123708011454617) (lf 35738221944865) (lf 68727060930637) (lf 131953610063926))) (node (node (lf 4764852231) (lf 15906218125) (lf 7315628109) (lf 8255135803)) (node (lf 10134659219) (lf 12550856883) (lf 14698569875) (lf 3309861)) (node (lf 7969822190145161576584) (lf 1548349) (lf 53332622934048) (lf 3277179)) (node (lf 25841275035655) (lf 5167980613) (lf 16175194343) (lf 1753174))) (node (node (lf 40133852209159) (lf 16040468655) (lf 5302181903) (lf 9445872513900345131196)) (node (lf 99516071190661) (lf 9002857884217955877012) (lf 1108004270019068054) (lf 3178813)) (node (lf 990895282853150860) (lf 16980091067) (lf 56631493189671) (lf 98966247473176)) (node (lf 819750800968704134) (lf 56630687883271) (lf 132507057856721) (lf 819750800968704134))) (node (node (lf 84122371432581) (lf 35737416605713) (lf 62128917192781) (lf 17248952513)) (node (lf 3691175943) (lf 9076653869361651925142) (lf 4501428942933745877018) (lf 3162443)) (node (lf 4362346513) (lf 4362592303) (lf 62129454243881) (lf 126455112319016)) (node (lf 97318121808009) (lf 40136939708425) (lf 2023669) (lf 97318121808009))))) (node (node (node (node (lf 155653) (lf 8560118005452542083208) (lf 468418346611146760) (lf 2056439)) (node (lf 110512261111941) (lf 62126769446929) (lf 62128917192721) (lf 141303419248833)) (node (lf 118207768879251) (lf 101717107974313) (lf 68725987057755) (lf 3342667)) (node (lf 53330676293657) (lf 12953575611) (lf 7584161833) (lf 109963242962996))) (node (node (lf 11074084997) (lf 7315234853) (lf 1695949) (lf 7986798647)) (node (lf 7674566190327676371080) (lf 8855234388183685070992) (lf 132505178546321) (lf 3178773)) (node (lf 88520954929301) (lf 8254890043) (lf 53332690001999) (lf 3195245)) (node (lf 1315075283132653572) (lf 35738154827808) (lf 139104396091565) (lf 1572928))) (node (node (lf 11208302727) (lf 3288719375) (lf 14027432077) (lf 2056379)) (node (lf 3556941843) (lf 33538661834773) (lf 5503483924) (lf 3309863)) (node (lf 14698111123) (lf 68723839311925) (lf 1153045214430691536) (lf 98965710602256)) (node (lf 56628540203047) (lf 13423386756) (lf 16040911023) (lf 131956428636256))) (node (node (lf 40133852274697) (lf 16040583343) (lf 14027448463) (lf 17248936127)) (node (lf 30238247673875) (lf 279253416822489110) (lf 123709622509721) (lf 3277119)) (node (lf 4228128791) (lf 139101174472877) (lf 4353927054535982366758) (lf 123155503644696)) (node (lf 22542605918217) (lf 127008023060679) (lf 9445818463007429755056) (lf 22542605918217)))) (node (node (node (lf 1204357) (lf 483373) (lf 128107668906183) (lf 2056419)) (node (lf 110512261243017) (lf 132503030849705) (lf 132505178595529) (lf 3195139)) (node (lf 118209782145171) (lf 101717107875993) (lf 8389369933) (lf 3293521)) (node (lf 12953329817) (lf 12819325111) (lf 132506789404841) (lf 138550545711156))) (node (node (lf 13221666949) (lf 12685025453) (lf 1679437) (lf 2023607)) (node (lf 7674638256168252833928) (lf 3557187603) (lf 1728595) (lf 3244315)) (node (lf 119307817394327) (lf 4501284810151336230938) (lf 6376054863) (lf 3211631)) (node (lf 95119098552453) (lf 7121298999747529801888) (lf 138554371571884) (lf 117661166649416))) (node (node (lf 11208417415) (lf 7449468967) (lf 1695823) (lf 68726792364093)) (node (lf 3556941829) (lf 32988906012692) (lf 531476438915366982) (lf 3244331)) (node (lf 12684894363) (lf 11658900736126696767532) (lf 1153045214162190496) (lf 117657408552976)) (node (lf 100617059377319) (lf 56630151028807) (lf 508967238281003088) (lf 2064508))) (node (node (lf 79791760533807327459983364) (lf 26941189333009) (lf 1712209) (lf 140754267521214)) (node (lf 5838675991) (lf 531458844581478422) (lf 119311374549144) (lf 3260741)) (node (lf 6375858199) (lf 16980091061) (lf 9076870068535266394278) (lf 138548666662936)) (node (lf 26940786647049) (lf 127007486173319) (lf 1007715) (lf 26940786647049)))) (node (node (node (lf 1409359877) (lf 1532077) (lf 8560226109437932765320) (lf 1859763)) (node (lf 13758505101) (lf 97318390276241) (lf 123709085556937) (lf 3293443)) (node (lf 1253401) (lf 106115288604825) (lf 16980353243) (lf 3342685)) (node (lf 15101075617) (lf 35738356260913) (lf 128108541313192) (lf 123157516910646))) (node (node (lf 1543577607) (lf 11611185293) (lf 6241755205) (lf 2056315)) (node (lf 3422740499) (lf 12282405043) (lf 5839151123) (lf 3195173)) (node (lf 7969714099905612644488) (lf 12819325083) (lf 53332689952801) (lf 3252619)) (node (lf 98967590576260) (lf 9445602264933327044768) (lf 62129856700463) (lf 131954818023496))) (node (node (lf 13745036271623) (lf 11879702695) (lf 5436465167) (lf 563017030879117372)) (node (lf 12147925139) (lf 9002857885867424759972) (lf 135804250415255) (lf 3178801)) (node (lf 990895282853200020) (lf 139101174472891) (lf 1884387) (lf 131951059927056)) (node (lf 127004935774343) (lf 56629748359175) (lf 508966138500743216) (lf 127004935774343))) (node (node (lf 92919001325703) (lf 35737416605737) (lf 53331750412305) (lf 17249050849)) (node (lf 3691175955) (lf 105015642742935) (lf 6241869851) (lf 3227975)) (node (lf 2214797329) (lf 4362592315) (lf 1908841) (lf 109962437656616)) (node (lf 468400752277372936) (lf 1035945575865442438) (lf 811059) (lf 468400752277372936)))) (node (node (node (lf 4630683653) (lf 3288703013) (lf 647245) (lf 974951)) (node (lf 9961593105863934074886) (lf 106114751733905) (lf 123709085556881) (lf 3211529)) (node (lf 17593863946260) (lf 1531963) (lf 16980353229) (lf 3228003)) (node (lf 123708011454609) (lf 292768064666468384) (lf 68727060930605) (lf 138550679928886))) (node (node (lf 2617434119) (lf 8707709976289488437388) (lf 6241755149) (lf 1702428837122097210)) (node (lf 10403111059) (lf 12282388627) (lf 6241804309) (lf 3326245)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 436900847076114464) (lf 3309947)) (node (lf 56628003282983) (lf 4899512325) (lf 132507192058031) (lf 126458199326806))) (node (node (lf 40134925950983) (lf 12819226791) (lf 7449862223) (lf 9445872513900345000124)) (node (lf 12147925125) (lf 9002857885867424645268) (lf 9076770979996205891734) (lf 3244349)) (node (lf 2214813719) (lf 106115557138605) (lf 61029808136231) (lf 100065759117336)) (node (lf 1035923583082487942) (lf 12027664488512367419398) (lf 9445818464107210014928) (lf 1035923583082487942))) (node (node (lf 92918464454789) (lf 62126769446957) (lf 53331750395921) (lf 17248821441)) (node (lf 5838659591) (lf 9076626847213796245654) (lf 14832853147) (lf 3195211)) (node (lf 6509830161) (lf 4228341815) (lf 7047274569) (lf 131952670539816)) (node (lf 128105521225897) (lf 44535120437257) (lf 2056437) (lf 128105521225897))))) (node (node (node (node (lf 155655) (lf 8560118009301034123400) (lf 114912455614661) (lf 2023651)) (node (lf 92919001391241) (lf 91882494582086001678942224) (lf 101553901283135817486237712) (lf 1157563658807279808)) (node (lf 100615582834823) (lf 101717107974297) (lf 8389369947) (lf 3178833)) (node (lf 53330676293649) (lf 106115691372719) (lf 62129453998121) (lf 123157382692916))) (node (node (lf 13221568645) (lf 7315365933) (lf 1794253) (lf 7986667575)) (node (lf 7674638247921714299016) (lf 1466419) (lf 132506252353681) (lf 3227925)) (node (lf 101715094462613) (lf 4228341811) (lf 6510338135) (lf 3244397)) (node (lf 1315079681179164676) (lf 141300197728441) (lf 132507057627309) (lf 126456722931776))) (node (node (lf 13355786375) (lf 7449485359) (lf 15906611405) (lf 16846119099)) (node (lf 29138736029701) (lf 29140480991253) (lf 6174572564) (lf 3326247)) (node (lf 14698373275) (lf 68723839311917) (lf 1013430876934635680) (lf 100065222246416)) (node (lf 56628540137479) (lf 13691822212) (lf 16040714415) (lf 138553498501216))) (node (node (lf 40134926016521) (lf 16040452239) (lf 16040714439) (lf 140754267586798)) (node (lf 47830433718291) (lf 531458844581576742) (lf 119311441666201) (lf 3350935)) (node (lf 6375612439) (lf 16980123837) (lf 131407277777095) (lf 1245208)) (node (lf 57727112241189) (lf 118210990497927) (lf 1007735) (lf 57727112241189)))) (node (node (node (lf 1204359) (lf 483375) (lf 119310502125705) (lf 2056403)) (node (lf 9731940485) (lf 106114751783057) (lf 114912858284177) (lf 3227907)) (node (lf 118209782145159) (lf 106115288703145) (lf 12839492374438441861196) (lf 3178845)) (node (lf 15100813465) (lf 12819292335) (lf 128108608430249) (lf 105565330604086))) (node (node (lf 13221798021) (lf 11879686285) (lf 5436448837) (lf 16577781975)) (node (lf 1204243) (lf 3959873587) (lf 712787) (lf 3326235)) (node (lf 119307280507017) (lf 12819341499) (lf 1843297) (lf 3285391)) (node (lf 99517145063557) (lf 9445602264933595545776) (lf 1957999) (lf 123158724870216))) (node (node (lf 13355901063) (lf 4228243471) (lf 5436465223) (lf 68727664902236)) (node (lf 10182836929063844724740) (lf 29140413874196) (lf 531476438915366934) (lf 3260715)) (node (lf 14832378005) (lf 11658900734477227950124) (lf 9445746396616225063072) (lf 123154966773776)) (node (lf 127005338443943) (lf 43435608825863) (lf 508967238281003056) (lf 131956831289446))) (node (node (lf 79791760605864921497911300) (lf 62125695688745) (lf 53331750412361) (lf 140753999085758)) (node (lf 30238247673863) (lf 105015777091735) (lf 123159866572952) (lf 3293509)) (node (lf 279240770828025870) (lf 16980091053) (lf 9076843046387410583718) (lf 98967321215016)) (node (lf 216195324652584968) (lf 127008023044231) (lf 1007699) (lf 216195324652584968)))) (node (node (node (lf 2483101701) (lf 1532079) (lf 8560262138234951729288) (lf 1728691)) (node (lf 13758472325) (lf 132503030833321) (lf 132505178579145) (lf 3326211)) (node (lf 13745439023113) (lf 864792845495992488) (lf 139103322218701) (lf 3318163)) (node (lf 106113677861009) (lf 35738356260897) (lf 131957033337000) (lf 1490998))) (node (node (lf 2617319431) (lf 15906218149) (lf 7315497029) (lf 8389615707)) (node (lf 5570224147) (lf 12550840499) (lf 14698602707) (lf 3227941)) (node (lf 7969822190145161576596) (lf 16845856923) (lf 53332622934096) (lf 3187075)) (node (lf 1368103) (lf 9445602263833815416992) (lf 1648379043718479918) (lf 138551887888456))) (node (node (lf 22541129293831) (lf 12819243183) (lf 6375989319) (lf 68726725247036)) (node (lf 10268876933) (lf 9002857885867424759956) (lf 1108004270019068102) (lf 3244337)) (node (lf 990895282853200012) (lf 12685107381) (lf 1892455) (lf 138548129792016)) (node (lf 127005875364007) (lf 56630687948871) (lf 132507192107217) (lf 127005875364007))) (node (node (lf 110511187370119) (lf 26941055115281) (lf 53331750395977) (lf 17249050817)) (node (lf 5838659603) (lf 7010591510958326464662) (lf 6376087635) (lf 3293511)) (node (lf 4362346521) (lf 35738356211759) (lf 7584161895) (lf 123156577386536)) (node (lf 468400752277356552) (lf 1646665) (lf 679987) (lf 468400752277356552)))) (node (node (node (lf 4630814725) (lf 4094042157) (lf 745549) (lf 974935)) (node (lf 113811198713999) (lf 132504104607913) (lf 132505178579089) (lf 3326217)) (node (lf 13745371906056) (lf 4228358203) (lf 1135030266232520908) (lf 3309923)) (node (lf 1351717) (lf 35738289143856) (lf 1639371844329504812) (lf 109964048269376))) (node (node (lf 4764917767) (lf 1433647) (lf 14027432133) (lf 2072827)) (node (lf 14161240211) (lf 12550824083) (lf 6241689621) (lf 3162407)) (node (lf 1269787) (lf 68723839311931) (lf 53332622835744) (lf 3342715)) (node (lf 30239321546759) (lf 5167947781) (lf 16175194319) (lf 131955757547606))) (node (node (lf 22541666164741) (lf 11745419407) (lf 4058707078566841466894) (lf 9445872513899808129212)) (node (lf 810731505810817156) (lf 1499191) (lf 1108004270018969750) (lf 3277117)) (node (lf 4228128795) (lf 12953559221) (lf 4353927054535982596166) (lf 105563317338136)) (node (lf 1035927981531652230) (lf 12027736546106405347334) (lf 9445818464107210014896) (lf 1035927981531652230))) (node (node (lf 110510650499205) (lf 35737416572945) (lf 62128917192777) (lf 141304224686305)) (node (lf 5838921751) (lf 9076653869361651826838) (lf 1126020867820241050) (lf 3244363)) (node (lf 6510092321) (lf 4228309039) (lf 7047274537) (lf 138549740404776)) (node (lf 6789194545579406164104) (lf 468418346611163204) (lf 2007267) (lf 6789194545579406164104))))) (node (node (node (node (lf 141838207991812) (lf 8560118009301034107016) (lf 119311039013063) (lf 2023635)) (node (lf 110511187435657) (lf 91882494649641645491191824) (lf 101553901350691461298487312) (lf 3162371)) (node (lf 118207768879239) (lf 106115288719529) (lf 6510321741) (lf 3211601)) (node (lf 10625756967207516176400) (lf 12953575607) (lf 7047028777) (lf 1474612))) (node (node (lf 11074117765) (lf 3984766962290204639244) (lf 1794255) (lf 2023655)) (node (lf 7674638256168252850316) (lf 3691421747) (lf 8265082710607389065360) (lf 3277077)) (node (lf 119307280507029) (lf 8254906427) (lf 6510338127) (lf 3309933)) (node (lf 1315079681447600132) (lf 106115557105825) (lf 139104127393965) (lf 131954281152576))) (node (node (lf 11208351879) (lf 4228243495) (lf 15906480269) (lf 2072701)) (node (lf 1677893637) (lf 33538661720085) (lf 1761367) (lf 3162411)) (node (lf 119859250946194) (lf 68723570810925) (lf 1153045214430691488) (lf 105562780467216)) (node (lf 10847144907794660253702) (lf 1630279) (lf 1080995317645164718) (lf 1884262))) (node (node (lf 40134926082057) (lf 1450033) (lf 13893165199) (lf 1153058960071049406)) (node (lf 1677910023) (lf 531458844581576726) (lf 123709622395033) (lf 3178821)) (node (lf 6375858209) (lf 12685058221) (lf 131407143297191) (lf 126454038577176)) (node (lf 26940786663433) (lf 127007083520135) (lf 974931) (lf 26940786663433)))) (node (node (node (lf 9798992004) (lf 163831125229612) (lf 8560262142083443769540) (lf 2056371)) (node (lf 95117487743109) (lf 132504104607919) (lf 132506252353743) (lf 3252619)) (node (lf 819738705199775878) (lf 106115288703129) (lf 139103322218715) (lf 3195229)) (node (lf 12953329809) (lf 864796144299327662) (lf 132506789159081) (lf 109963377180726))) (node (node (lf 7231862348606289805445) (lf 15906250925) (lf 6241787981) (lf 16577781943)) (node (lf 1543675923) (lf 3691405331) (lf 745555) (lf 3326241)) (node (lf 119307817394313) (lf 12685107355) (lf 53332690051153) (lf 3309935)) (node (lf 99517413499013) (lf 9445602264933595545760) (lf 62129856897103) (lf 1638472))) (node (node (lf 13356032135) (lf 7449600047) (lf 6376005711) (lf 68727664902204)) (node (lf 10268876947) (lf 32988905898004) (lf 531472590289027094) (lf 3309867)) (node (lf 846764701211852940) (lf 106115557187765) (lf 1859683) (lf 1179664)) (node (lf 100616656707719) (lf 56630687899719) (lf 4169459615997977296944) (lf 138553901154406))) (node (node (lf 84122371432583) (lf 35737416622097) (lf 62127843434569) (lf 137455464202430)) (node (lf 47830433718279) (lf 101717107859607) (lf 6376104027) (lf 3342661)) (node (lf 423372451980984334) (lf 1564735) (lf 9076870068535266164902) (lf 100066832859176)) (node (lf 468400752277372964) (lf 963883583378350214) (lf 1007667) (lf 468400752277372964)))) (node (node (node (lf 4630585349) (lf 12483674284) (lf 8560262142083443769480) (lf 9224480056518695862450)) (node (lf 13758734477) (lf 106114751766673) (lf 114912724066449) (lf 3350935)) (node (lf 18143619768329) (lf 833265998702641304) (lf 15101305037) (lf 3162467)) (node (lf 123705863905425) (lf 35738356162593) (lf 1941613) (lf 126456051843126))) (node (node (lf 4764803079) (lf 15906349229) (lf 5167947789) (lf 8389615675)) (node (lf 3025491222364862709779) (lf 12148170899) (lf 14430134419) (lf 3260709)) (node (lf 7969822186296669536392) (lf 9224227824150620029082) (lf 436900847076114464) (lf 3219847)) (node (lf 30239724216359) (lf 1613893) (lf 1648378493358686254) (lf 123159664394326))) (node (node (lf 22541666164743) (lf 11879702671) (lf 7449731143) (lf 9445872513900345131228)) (node (lf 12147957909) (lf 9002839869819446395028) (lf 972895731106496662) (lf 3309875)) (node (lf 990895282450497676) (lf 139100906021045) (lf 57731273252903) (lf 92369177608216)) (node (lf 127005875298439) (lf 56630151012359) (lf 132507192107185) (lf 127005875298439))) (node (node (lf 110512261111943) (lf 62125695672361) (lf 62127843418185) (lf 17248952545)) (node (lf 47832446984211) (lf 9076653869361651925158) (lf 8255168603) (lf 3342663)) (node (lf 6509830169) (lf 4362592311) (lf 62129454243913) (lf 1376296)) (node (lf 128104447402149) (lf 44535120453701) (lf 549504032302579762) (lf 128104447402149)))) (node (node (node (lf 9463472261) (lf 7315267629) (lf 745551) (lf 974903)) (node (lf 113261375774854) (lf 132503030800529) (lf 132506252353737) (lf 3244303)) (node (lf 17593863946248) (lf 4094124083) (lf 53332690034775) (lf 3342691)) (node (lf 29140078370853) (lf 35738289143840) (lf 1639378441399271468) (lf 117660629778496))) (node (node (lf 4765048839) (lf 3288719399) (lf 14832771277) (lf 16980599003)) (node (lf 1220629) (lf 1482805) (lf 6174687300) (lf 3211559)) (node (lf 1270064576834265106) (lf 68723570860085) (lf 53332488618016) (lf 83572547584016)) (node (lf 56628540153895) (lf 1459208065542299652) (lf 16175194287) (lf 1835104))) (node (node (lf 40133852209157) (lf 16040452263) (lf 14027448519) (lf 9335178535360133824700)) (node (lf 1237015) (lf 30239992635415) (lf 1108003719927611542) (lf 3309885)) (node (lf 6375612443) (lf 139101174472885) (lf 4353927054535982596134) (lf 109961363914776)) (node (lf 1384489) (lf 118211393167559) (lf 9445818464107209818288) (lf 1384489))) (node (node (lf 92919001325701) (lf 62126769446953) (lf 53331750363153) (lf 141304224686273)) (node (lf 47832446984199) (lf 9076653868811560468630) (lf 1810525) (lf 3260747)) (node (lf 35736342700049) (lf 11732417495893935570990) (lf 57731273269289) (lf 100067638165556)) (node (lf 8560118009301034123428) (lf 468414498119122952) (lf 2007251) (lf 8560118009301034123428))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132a3e9c377073d 0x148c26547d5879e 0x182417e47d787aa 0x180416d42f585ea) (w 0x6bc1b382d185a2 0xacc17c42db81b6 0x36c0d682d085fb 0x1f6e25684cc8fb3)) (q (w 0x1f761188233029d 0x1f7e32685ed097d 0xe0e1c18389042d 0x1f8603a8081001d) (w 0x197633085fb0cb9 0xa9c330c0c90595 0x1f9631484d48fc7 0x1f9e2b085f305d1))) (q (q (w 0xbfa3f4c0c90235 0x85c1c6866704be 0x1fae32e835906da 0x1fb630486130ad5) (w 0xe3a3f7c0f10235 0x1fc6332866b0c56 0x1fce303860d0cc9 0x5440ac832f028d)) (q (w 0x17a42fa84cc82a3 0x1fd615382e6865f 0x18a426c47f781fa 0x34406c800e8ff3) (w 0x135c30384dc8ff7 0xc44187877089af 0x18f433a865a89bb 0x1ffe31e865a8ffb)))) (q (q (q (w 0x20061af86190ff9 0x1eda401c67b0a8d 0x1eaa402c7ad09ca 0x201640284e309ce) (w 0x201e3b8830b0f19 0x201c18483130edd 0x1d5c183875c900f 0x136a404c8070eb6)) (q (w 0xc343ae480b87c6 0x196226ec4dd0eae 0x19cc3ff480d8c7a 0x20460d48216901f) (w 0x85a409c60905a9 0x92417248158522 0xa741da424d849a 0x206624f854c902f))) (q (q (w 0x197a40dc2a70599 0x196240ec4ff0b2e 0x1c0240fc6010c1e 0x83c21086cf0e2a) (w 0x208e2df82169043 0x3a412c2b705a9 0x6a4168482787ca 0x20ae1b782f89053)) (q (w 0x1b4610786970da1 0xeb2416c62b05f1 0x20be1af81a90706 0x20c61b586190cb5) (w 0xe2c1c685a3042d 0x20d61b783a09067 0x20de3b6830b0efd 0x20dc18883050edd))))) (q (q (q (q (w 0x105421e8416906f 0x20ee11482169073 0x146c41ec5a10cb9 0x744317856e907f) (w 0x210e1b582d49083 0x1e02422c38b042d 0x1e82423c7850332 0x1972424c18d0316)) (q (w 0x12b4261484b8b2e 0x181c30a82fa909b 0x214631f84fc909f 0x130a429c62b05f5) (w 0x1b3c10748558bea 0x215e28c88308d9f 0x1fae3f586010cad 0x50e25c814309f9))) (q (q (w 0x12e62d182950bc5 0x21660838103001d 0x216e0c580d70275 0x210a42ec63105f5) (w 0x3a421c2b30c32 0xed242fc1050202 0x4ca430c18b06ca 0x2340504863810e)) (q (w 0x37c05f813690cb 0x21a606a813a90cf 0xb2a322c6450c2d 0x18f4332486b8bea) (w 0x21be032873e90db 0x1b2c438c7330d19 0xda410b4873800e 0x21c437e435786ae)))) (q (q (q (w 0xb22438c421000e 0x1ccc37e4875854e 0x21e615382e490ef 0xd661ac836d042d) (w 0x185a34ac6970d29 0x34c41246978572 0x21ee0698842904b 0x210a43ec2b9042d)) (q (w 0x17c4261487f81b6 0x220e31f86169103 0xec2442c381075d 0x11f429f48878672) (w 0x117c2d284289113 0x1302445c5e10bba 0x8bc2ed488d895a 0x18943fb45db8bc2))) (q (q (w 0x223e32182168fef 0x14f2448c59b0c9d 0x1a3400348938906 0x17d4260468d8d1e) (w 0x11042d5468f859a 0x19122d5c5dd0bc2 0xd0c3284645896a 0x225e06f811a912b)) (q (w 0xf0a44cc4350c99 0xacc16943c3805a 0x22760e682169137 0x227e23e85850801) (w 0x83a450c0c91035 0x165c326487390e6 0xd0c2f782ca9147 0x22960648895912a)))))) (q (q (q (q (q (w 0xb92365c6cb041d 0xdbc33748a78be6 0x13042f6864c9153 0x1bf637e84209157) (w 0x85a456c34f042d 0x19421aac36706aa 0x22c625f88af8bda 0xb52459c8550599)) (q (w 0x32416648b58462 0x11f42418748916f 0x22ee04681589173 0x1a45ec507097d) (w 0x47a343c6890d0e 0xddc175468981da 0x18f433348bf8c4a 0xbac2f482e29183))) (q (q (w 0xbae2fa82e885c7 0x2aa461c0c50241 0x29a462c0910526 0x17bc32848c78122) (w 0xa9417c48c98596 0x233603c80a29197 0x193a467c37710f1 0x282468c59b068e)) (q (w 0x22c09d48d384ba 0x22b61ad88ac91ab 0x235e27f81710a91 0x23662f084410bb9) (w 0x7ca12ec25d013d 0x16162c288db80ce 0xecc1d7828d1159 0x237e2e1821691bb)))) (q (q (q (w 0xebc12c822b0545 0xd4410b48e18766 0x238e1d983af0456 0xb42472c4b509a9) (w 0x19a2473c3b50452 0x23ae31888e9870e 0x23b603380610e91 0x23be1a88361042d)) (q (w 0x84c15a81b105a5 0x23ce0c983b491e3 0x23d6026804f05f5 0xb5a47bc5f10ac1) (w 0x23e606c813b0046 0x23ba47dc28f0765 0x23f61d983b5070a 0xa3c10b88ef1109))) (q (q (w 0x152a442c8fd0532 0x14442a348ff891e 0x94c08281da9203 0x21a2481c2f705f2) (w 0x35c16849058102 0x242612983b2920f 0xe0c45682970769 0xed246ec8dd0712)) (q (w 0xbda485c5a9045e 0x23dc267490d83aa 0x243e1c0821691ef 0x2446315838705ed) (w 0xb42489c8f5001d 0x23aa48ac0210046 0x18ac17e48eb8cf6 0x246633d83ae922f))))) (q (q (q (q (w 0x96c179804b03b1 0x20ee12a883a9237 0xb4a48ec61d0fb5 0x199a48fc5fd0c26) (w 0x24861c183b304b2 0xbda34ac695000d 0x1f22484c3851212 0x75c17d49238b06)) (q (w 0x21161c68844924b 0x199c493c25f05ed 0x24a6315863d071a 0xacc17e825b05f5) (w 0x2436317890c9257 0xb5a496c62f05f9 0x16b433748b5916a 0x24c612982f4925f))) (q (q (w 0x2aa499c84505f9 0x18ac4994935894a 0x245e1c389169267 0x24a6159892906ad) (w 0x230249bc88f0ccd 0xd4c10b49398c56 0x24c41d9493b86c6 0x16fc4474931870a)) (q (w 0x19a249ec66d0cd2 0x17bc31982e706de 0x108443b86e8927f 0x25062cc8877877e) (w 0x250e2c385830f65 0x25161ad82990769 0x19ae33586030cd9 0x19b601382330361)))) (q (q (q (w 0x245a023c04704b9 0xc3c42d425d8602 0x1f5631087d490b7 0x22fa3ebc6210fad) (w 0x179449f48bf81fa 0x1fae31e87ea922f 0x1a349c693000d 0x1a44003468b8d16)) (q (w 0x1a46363820e800f 0x83a363c6c9041d 0x1b5c158420f8d9a 0x1b2637c84208563) (w 0x1082366c6fb0841 0x1c0421046d78dfe 0x108638184208df3 0x154237dc71b0aa1))) (q (q (w 0x1c642a846ff8e3e 0x1c0e38e85508e03 0x18ea2a8c7170aa1 0x1cf431d47178e72) (w 0x18ee39d863a8e33 0x1a4235ec7350d79 0x1cd436446918e6a 0x154639a85508d93)) (q (w 0x1c3a359c7370d65 0x1cdc391470f8e6e 0x1a2e39b868a8e37 0x1b32363c7370d8d) (w 0x1cdc38046cd8e6e 0x1a9639986a48e03 0x1b0235ac7330d69 0x1ccc37446c18e66))))))) (q (q (q (q (q (q (w 0x1bce39986f28dd3 0x1ada37dc7330df5 0x1cb437546b78e5a 0x1e39680068dd7) (w 0x1b5a107c72d041d 0x1c5435046d78e5a 0x1bb638a86ec8d43 0x1c2a37ac7150de9)) (q (w 0x1c54349470b8e2a 0x1be638a86f88d27 0x1ab235dc6e50d75 0x1b9436246ad8dca) (w 0x1a76372869c8d8b 0x1b82354c6e50d51 0x1b9435746e18dca 0x1b96186882e8d5f))) (q (q (w 0x1eba38ac62b0fd5 0xaa4439471d8b0e 0xb2c0d0871f8556 0x3f41734723859e) (w 0x8dc32d472d86ee 0xa9c16547338b52 0x1cde422882c8e6b 0x1ce624f858f082d)) (q (w 0x21b43348263071d 0x14a437c473b8c7a 0xa0c1d0473d8a56 0x20be082800e8fd7) (w 0xacc49fc1ad05ad 0x16043d749478c32 0x1cce39986569293 0x1e3a4a5c48f0a85)))) (q (q (q (w 0x7442b5494d86ee 0xa5c487494f8b72 0x243e1da83af051a 0x2aa444c1831111) (w 0x984050495188d6 0xa4169426184aa 0x23c647882b50053 0x254e168866d02b1)) (q (w 0x255625884af10e1 0x16a24abc47d0805 0xb2a4acc445046a 0x704439485590aa) (w 0x18f4334495b8376 0x257e0da81ee92bb 0x23c615a88f105a9 0x258614b828d042d))) (q (q (w 0x10824b1c0e30d19 0xb8a4b2c47108f2 0x174a4b3c11d03ce 0x14e240ec53f103a) (w 0xab443949698a42 0x25b613f83a292d7 0x167a4b7c18f0e89 0x13124b8c6f90e4e)) (q (w 0x3b434a4973886a 0x48408f80c70182 0x38c060811a92eb 0x17402b869492ef) (w 0xb9a4bcc97712ea 0x25f6071897b855e 0x3044bfc0e70d29 0x2606090811f018e))))) (q (q (q (q (w 0x212a4c1c62912b9 0x261629f85d309fe 0x46a4c3c50112d1 0x1a544c4c0c101c2) (w 0x25944c0805d00ae 0x5dc4c2898b930e 0x2636180889a930b 0x26162c186751309)) (q (w 0x46a4c7c4450b51 0x60c3d1499181d2 0x2fc0ce82d89327 0x18f44c5881c932b) (w 0x160c4c289930c32 0x1b7610786dc903b 0x6fc2b04985869a 0x265e222865a9327))) (q (q (w 0xba240ec36b1039 0x6f44b54999837a 0x259c17182e7018e 0x1f4055496792fa) (w 0x19d44ae499b811a 0x267e2cb85ca933b 0x1f4214848d0155 0xc0417c49a1811a)) (q (w 0x269623c853e9347 0x1e5418086750769 0x39c08f49a784ce 0x269c3d149a980ae) (w 0x37c12e49a784fe 0xc0416a80bf0236 0x1864140896f0566 0x25be13f89a70f46)))) (q (q (q (w 0x172a4d3c98712c9 0x197c210859708b6 0x14f427f85070a02 0x18f44bc89a70a7e) (w 0x20744b785830c32 0x258a40ec36b02ee 0x3a4173496381da 0x269e0a3815492df)) (q (w 0xd224d5c5090a7d 0xc8c1a4c6910db2 0x26be060868c935b 0x14fa107c20f0dc5) (w 0x5dc3e585091316 0x26b432646e3903a 0xdbc1d8481d8caa 0x26b631b86509317))) (q (q (w 0x19ba4d8c6930d71 0x19d440649b38c52 0x168c1c18982936b 0x26e633f89b7936a) (w 0x15c08f803b03e1 0x26f62d183829377 0x1b4e14386910da5 0x12144dfc6c90e09)) (q (w 0x270e338886c9383 0x271608f81e705d1 0x260a4dcc9b90f31 0xd6c49e49c78ce2) (w 0x19e41808387075a 0x434085800e9393 0x90411f82e29397 0x273e12082e4939b)))))) (q (q (q (q (q (w 0x26b24e8c21d0ca9 0xf42b049d3867a 0x275e2dc87ce93ab 0x276602e80c70241) (w 0x26de30c835f136d 0x276e22a845b0ab9 0xb924eac03b13a9 0x16e42f049dd86de)) (q (w 0x18641af889a93bf 0xd7c4dc49e18602 0x26e63cd878d0c32 0x1ca24d7c9af0df9) (w 0x19d43d349e38da2 0x19e43d449e58ce2 0x19aa4f2c9e50fa2 0xf8c2b449e78b72))) (q (q (w 0x5ba4f4c5b90b12 0x1b2c1b9839f0642 0x104a4f5c9a90d1a 0x19c20049ed8946) (w 0x268e15989a293df 0x149c4f584530a79 0x114e0c186950842 0xe7a4f8c02d001d)) (q (w 0x6c24f9c33d06e6 0x4824fac65d0b46 0x265602b89bb132a 0x114e4ec80e108a5) (w 0x29404c852713d5 0x1ebc16c84a30cda 0x19c05f89af0182 0x114c08f811b00a2)))) (q (q (q (w 0x9cc3a789d9132a 0x99c0ef827d04d2 0xdac28085070c32 0x2663ca82b30f96) (w 0x278433f887f13e9 0x1e5404c87a30602 0x1f2c1b584ff03be 0x1c0c25d85f68133)) (q (w 0xc8c0f381bf0242 0xdc4156839f05ca 0x29613982690d9e 0x292229c0570d11) (w 0x25dc22986930c3e 0x1ff43d140a593b2 0x13fc1b58099014a 0x14240bb87cb0c32))) (q (q (w 0x7c204cc6e30f92 0x2d426040a58032 0x69c4dd40b58182 0x1b3c36586930d6a) (w 0x260c41986588947 0xe7c31e86710672 0x274c3e5861902d6 0x276415f80b50946)) (q (w 0xf1205ac7950306 0x16241f18413005a 0x179c2f885610f8e 0x18641b584bf05b2) (w 0xf6c3e5842b085a 0x1c2437b89d3090a 0x1ebc34686950946 0x15c0f380bf0182))))) (q (q (q (q (w 0x47c08d805100ce 0xafc3ca82b3016a 0x9cc134827d0f92 0x60c4ec844f08d6) (w 0xdc40748966805b 0xb430f89770946 0x9cc29c853f13b2 0xb615f818304d2)) (q (w 0x1e8c3ca86311391 0x79e10f89d0816b 0x10842fa842d097d 0x25e40748987138a) (w 0x14fc22780b50c3e 0x5dc3e482670a72 0xb63718099005a 0x19a433785b90d09))) (q (q (w 0x2d631889a28133 0x1a2631485b90add 0xe82384c6790761 0x3a417447fd86f2) (w 0x25de2de886c92cf 0x18641b485a31019 0x26241bc84a292f3 0xc7415f834513b2)) (q (w 0x128e0c183a30742 0x1ffe30c86710ffd 0x128c4cac9c70f95 0xe841b786e30f92) (w 0xb63d1802d0306 0x128e21684310fbd 0x261c4d4898910e1 0x14e422784a313b2)))) (q (q (q (w 0x1f2a4d1c5090a7e 0x26be33c89a3136e 0x26de37c87270b39 0xb40bb89af0f91) (w 0xbcc26f402d8dc6 0x262443946e38cde 0x26be4f989d91352 0x26ee337891b09bd)) (q (w 0x14e24e2c34510e5 0x18444dd49d18a12 0x1a242dc85690c16 0x248c2b9862d03be) (w 0x1c742be87c707c6 0x9cc367402d805a 0x7542b5468984d2 0x19c44bc41d58b76))) (q (q (w 0x272414c893c8b77 0x272633c862b070e 0x15a2016c02d0f71 0xf8c2dc84df0c22) (w 0x13b426c49e18b12 0x27d6305866e93d7 0x19c44bc88450cd1 0x6d40f849f78c7a)) (q (w 0x27ee25784be93f3 0x27f633c83831279 0xa641478383126d 0xcc447849378cf2) (w 0x26244ec868c8663 0x6e40f948f19352 0xa6414782169353 0x25e64bc838293ff)))))))) (q (q (q (q (q (q (q (w 0x137a500c60f05ad 0x15b2501c0df078e 0x1e6a502c4df0c22 0xf7c2144a078a12) (w 0x264e31189929413 0x282e16c866d029d 0xe8a506c9650a7d 0xf8c26b4a0f868a)) (q (w 0x20e41e284149423 0x105c012840e878b 0xa601482d4804b 0x21b4207c2630b8d) (w 0x43426b4a139306 0x12dc0074a1587ca 0x28660498158942f 0x85a3fec26f0ff9))) (q (q (w 0xb9a50dc2950516 0x14f250ec0e906ee 0x1bb439349db93b6 0x6c50fc59d077e) (w 0xb92510c4c1044a 0x288e31183750386 0x258c512c1c505d1 0x258e36786cb0d26)) (q (w 0x276c228844d0ab9 0x289e1e383fc93b7 0x29e054801f014d 0xbda514c5270a79) (w 0x18a44f44a2b8396 0x253e2c5894e93d3 0x157a4b1c62312c5 0x18cc2f5866f0b5a)))) (q (q (q (w 0x193a516c61b0ca2 0x11941f84a2f8686 0xb522b2c5651463 0x1d40074a3381ae) (w 0x20406c813a946b 0xe0c1ad88e6946f 0x96445648e78cf6 0x18bc4924a398766)) (q (w 0xe1c49888e2924b 0x16e449b48e38cf6 0x42426c49318c4e 0xeb42eb89b49477) (w 0x175e46085bf1276 0x14f251ec6751181 0x1e409d4a3f88fa 0x213c26d4a4181aa))) (q (q (w 0x24844774a438212 0xf2c2ae492186c2 0xe0c1d74a458b5e 0x2472524c945148f) (w 0x10409d4a4b81fa 0x1b9c1df4a4d826a 0x2440554a4f8d0e 0x294e1c382f894a3)) (q (w 0xd940c58675075d 0xeaa52ac77d070e 0x16043bd4a5786c2 0x5f4292853c94b3) (w 0x35403c813094b7 0x249e131892694bb 0x175a52fc0d3001d 0x12c0ed45d792f2))))) (q (q (q (q (w 0x394077869492f3 0x298e35a86fc94c3 0x19ac3348927111d 0xa0c2e84a65908a) (w 0x297e06d8a5e94cf 0x29a61a281e70745 0xb9c4be81c312d5 0x127c2a5496b85c6)) (q (w 0x1302536c4e114d7 0x133a27ac4ef09ea 0xc3440b4a6f81e2 0xebc199883a902f) (w 0x187c1734a71876a 0x5ec4494a73854e 0x127c270854294eb 0x29e6252854894ef))) (q (q (w 0x189c2e083e10ad1 0x189c2dc866494f7 0x29fe04a815094fb 0x19aa540c4890a89) (w 0xd9432e4a838b7a 0x2a1e2e08570950b 0xb42405c62d1015 0x18f442b4a7194e2)) (q (w 0x56400f81329513 0xa9c4b7401f81aa 0x2a2e042813092df 0xe82546c17d0a71) (w 0x16b42ae4a8f84fa 0xcd419986689523 0x2a4e0c98548866b 0x2a5619a84b5028d)))) (q (q (q (w 0x2a5e26a804d09b1 0xddc54cc17d0741 0x2a761a187e29537 0x19a254fc04b09b5) (w 0x2a5a207c665081e 0x17da550c6030c1a 0x124c2a24aa3854e 0xddc0ba839e954b)) (q (w 0x2aa612a85de954f 0x19aa555c64109f9 0x2042084aad88c2 0x18b41f1856e955f) (w 0x22461a288909563 0x1742559c4b5152d 0x12dc4054ab584fe 0x127404980aa956f))) (q (q (w 0x2ae624585e0893b 0x54a55dc1df0b25 0x80a55ec18b01ae 0x12d426c4abf83a6) (w 0x2b0e31e88ea9583 0x80a20cc49f0831 0x1d409c4ac583a2 0x2b261c382f4958f)) (q (w 0x1972565c1d105f5 0x22c09c4acd865a 0x1c2c3614acf89ce 0xc0c16a4ad1890e) (w 0x5060a0833695a7 0x135c26c83ed142d 0xa2440a4a178c5a 0x2b5631782f6902b)))))) (q (q (q (q (q (w 0x15a256bc4ad099d 0x18bc34b4ad98c4e 0x15be313856e8d2f 0x20c43c04adb8b72) (w 0x15dc5224add8192 0x30c06586948aef 0x2b7e28488b0948b 0x214628784b510a1)) (q (w 0x122624484930851 0x124e2bd85810f99 0x85a49cc8451271 0x196c32b8237065a) (w 0x1c7e38f82ca95c3 0x135a571c62911c9 0x68a572c10909c6 0x1a4c35a80ff1332))) (q (q (w 0x19524ccc6cf0d96 0x11a42e34ae78446 0x2b9c1644ae984ca 0x183c4844ae7868e) (w 0xebc477892115d7 0x18ac18483870cf6 0xba401f84ce9243 0x3644a34aed81fe)) (q (w 0x8410149478606 0x2ec0884021835a 0x482578c1cf15df 0x189c3344af380c2) (w 0x16e431388c095eb 0x1a7634e806a95ef 0x19bc57cc60d09bd 0x2bf61ad838295f7)))) (q (q (q (w 0x223257fc59d0c9d 0x11fc29f4b018a12 0x2c161fb85349607 0x2514456838311f5) (w 0x1cc09848fb9492 0x16f455c4945820a 0x74c1f3856c9493 0x2ae615c82f683a7)) (q (w 0x212a40cc4e71031 0x8e42d4484b8672 0x2c1e32e8159088e 0x13a246ac4e711a9) (w 0x2c2609a81310116 0xeb24d2c5071349 0x16fc49d4b0b8672 0x2c3e0458132961b))) (q (q (w 0x2ada588c5091191 0x16e449c4ab78206 0x168c32e4b138b46 0x202e272880a962b) (w 0x2c5e0cb84a50a95 0x2bda58cc365107d 0x139455b4af78ce2 0x2c6633f8b18956f)) (q (w 0x253a4a5c6771295 0x1384540494f8c4e 0x2af61ae8abc9503 0x1cb24a2c30b1289) (w 0x18a44f0472d8c4a 0x290e3188a4293c3 0x29ba3fec1790ff9 0x19d43724a6f8c4a))))) (q (q (q (q (w 0x27de31589f68dcb 0x23ea509c6291425 0x181c54a48fb8cf2 0x24860c58920952b) (w 0x2bb256bc61d15ad 0x18c43714aed8c4a 0x26ee31489ba8dc7 0x238a507c27b141d)) (q (w 0x18ac53248e38326 0x266313809894cb 0x2a522ebc6790bad 0x142c2514a95817a) (w 0x175e30c85d68947 0xae20a802b0789 0x10821e2c57d0f8d 0x1d7a58dc5010a0e))) (q (q (w 0x1992437c8ed10de 0x23b62fd85f90b82 0x29e258ec67310d9 0x127c2754a798cee) (w 0xb9258fc5470a92 0x157a590c31d063e 0x91412088a7914e 0x2c96078811c9647)) (q (w 0x2bd631e867515e9 0x2c9e31e862b0c2d 0x143c594c5150851 0x8dc570893c9657) (w 0x203c32b886d0b7e 0x2cb631e89771656 0x2a1258bc4e3162d 0x17c42604a858cea)))) (q (q (q (w 0x28ce1888a32965f 0x188631083cf099d 0x2cc631484b509bd 0x2cce2108505097d) (w 0xba259ac695149e 0x12fa59bc0f7055e 0x271259cc50b1132 0x130425f86510036)) (q (w 0x2cee12585b6938b 0x2cf634386a30199 0x69a59fc3111611 0x9d42434b418436) (w 0x34409a4b4384ee 0x25243e44b458206 0x189c46f85709293 0x120c23f87b2968f))) (q (q (w 0x3dc07f8b3c9693 0x18a426f4b4b81e2 0x126428b8548969b 0x8fc12585d0969f) (w 0x174410f897096a3 0xacc5694b538b96 0x2d561a2865095a7 0x2d5e020804509ad)) (q (w 0x2d6631683e311c9 0x2d6e07585290999 0x2d7634a86f707b9 0x47c08d8037018e) (w 0xef42614b5f9312 0x1bc4366868b018e 0xb8c4be803f07ba 0x14a45378b5f02ce))))))) (q (q (q (q (q (q (w 0xef607584ad123a 0x10a2330c2a90cc1 0x47a248c49b0922 0x14e25afc0eb02ea) (w 0x71a5b0c53d085e 0x1e6a5b1c6930d86 0x15825b2c76b0616 0x9e44104b6787a6)) (q (w 0x5ba5b5c9c116d3 0x11f43d54b6d8136 0x2dc63f682fa96df 0x1a625b9ca450841) (w 0x2dd603686998d0e 0x4e24d8c9b10345 0x17425bbc189010a 0x1c5c2fb4b7988fa))) (q (q (w 0x146c28984288e2f 0x23ce47788f296f7 0x2df617485f30abd 0xdbc1c387f70eb5) (w 0x18c408584d896ff 0x2c3451e4b81896e 0x81401181fe961b 0x18242c6856a9707)) (q (w 0x8dc0ac4b858c26 0x22742b742378472 0x24ae182892a970f 0x2e260838b570265) (w 0x181c084830905f1 0x644d84b8b8c2a 0x2825c6c2c90596 0x2e3e03c8961011e)))) (q (q (q (w 0x1bfa5c8c30f146d 0x2e4e1e783d1148a 0x2e560ba80eb0235 0x218a5cbc3031135) (w 0x2bc59e4b9989ca 0x148c28f86fc9737 0x1cdc0e5887c973b 0x21143374b9f85ea)) (q (w 0x2e8e1dc88709743 0x2a32565c62f1595 0x3c41734ba58a12 0x15a25d3c2a70c4a) (w 0xf725d4c56b009e 0xbea379c6fd0de6 0x2e409d4bab8212 0x6fc43c4bad8272))) (q (q (w 0x2ec62ff84de975f 0xb8a5d9c4830a7d 0x47a5dac1bf01d2 0x32408e4bb782e6) (w 0x2eee2cd88209773 0xbe25dec1bf03e5 0x199a4bcc2f712f2 0x17d45374bbf8c4e)) (q (w 0x3540984bc185d2 0x2f1607b84cc9787 0x4e251ec6271479 0x33c0074bc78212) (w 0x6240998bc981aa 0x2f3642784d89797 0x1b425e7c2b305ed 0xbda5e8c33b0682))))) (q (q (q (q (w 0x21c20b4bd38c02 0x2f5e1a2882097ab 0x7d25eac4e517a9 0x1a640354bd98342) (w 0xf6407f88f680d7 0x23de0c183a08d33 0x19325edc6b50d95 0xbd25eec6350a0a)) (q (w 0x19c0fa4bdf8212 0x2f8e4ad81ee97c3 0xfc254fc04f153d 0x16c44104be5809e) (w 0x2fa628488a497cf 0x46a024c04907e1 0xaa41644beb81c6 0x2fbe28289fa97db))) (q (q (w 0x21524dfc9bf090d 0x19c1ed4bf18192 0x2fce033840287b7 0x1a32250c4a10a89) (w 0xe725fac6cb037a 0x13bc3264bf784fe 0x6fc1714bf98c6a 0x2ff61b7866a97f7)) (q (w 0xe725ffc30305f9 0x300e1a28c0184f6 0x30162e8821f0b95 0x14fa603c2a90655) (w 0xd45e04c098a0e 0x1a525e0c0f1006e 0x10bc2e94c0b807e 0x303e2568b38981b)))) (q (q (q (w 0x157a59fc0d7167d 0x6f459e4c118bd6 0x30562f889da9827 0x149407e832f0e59) (w 0x7060e08b66865f 0x305e43c81e10591 0xeec2624c19873a 0x307611285d29837)) (q (w 0x1a3260fc4e5161d 0xddc5394c218196 0x15c077811c9847 0x309e01f81f2984b) (w 0x1742614c3dd006e 0x1faa615c45b089e 0xf45cd4c2d82fe 0x12b430e891d0996))) (q (q (w 0x30c6339895c985f 0x4640d382210745 0x174a619c1f303de 0xe7261ac4a30b32) (w 0xac61588325063e 0xc9637783bf1665 0x1432599c4f10bed 0x143236bc6d70e22)) (q (w 0x15c6134c37883e 0x309e5308695099e 0x30e628286350ca1 0x14e422685010df9) (w 0x187429e84cb16c2 0xdd44b54b61895a 0x7d411f81c89877 0x145c2144c3d83e2)))))) (q (q (q (q (q (w 0x7c2620c511187f 0x15c2678c43807e 0x2c7c5834c4581de 0x311e0c986810a32) (w 0x2bfa624c70d0a19 0x20843908aff8c6e 0x193a625c5050d92 0x8240e44c4d8c6e)) (q (w 0x30f45a081a703e6 0x313e3628c3c8413 0x1082628c0eb1239 0x298452789ef089e) (w 0x31224f7c4c901ca 0x21da624c6c91896 0x47422a806700ba 0x13d421980eb099e))) (q (q (w 0x12b430e84c10986 0xcf457f4c5398a2 0x1a545a08c4495ff 0x5b2613c6bb184e) (w 0x26c1b9839f0642 0x17da04dc2690d12 0xc742ac83218c76 0xe8c1d08c330562)) (q (w 0x1a4c5ae86b90136 0x23c402b80610d3e 0x2fcc3d1817516be 0x133c210850b085e) (w 0xafc06380c1184e 0x18ee25e861d095a 0x114c0338bb516b9 0x1e8c0ba8b5f06ee)))) (q (q (q (w 0x133c22a84ef0c76 0x31c06080eb18a2 0x18ee30e84ad18a6 0x1a4c35f86b90411) (w 0x29a438c4bf38d16 0xc742ac895b0bee 0xe8c1d08c330562 0x1a7c0308b5b0136)) (q (w 0x1ae4613817511e2 0x133c02b8b5d0d26 0x30406384ad0c3a 0x26e5af8067057e) (w 0x2d7404d81bf117d 0x1e8c5af806700ae 0x314c06080c70c76 0x187407584cf08aa))) (q (q (w 0x1f2a04dcc51095a 0xd74158c7bf188e 0x131c210850b0c77 0x2d6c15f8c270226) (w 0x31c05f84ad0c3a 0xe1c48c469f8182 0x1efc1ae83010326 0x2d040f949198f2a)) (q (w 0x79c40e4b4183e2 0x18ec40ec5d304da 0xdf42f9855f0b6a 0xef40df8bb505d2) (w 0xefc21684351232 0x1cc43778113098e 0xe4430e82bf184e 0x10821dec4ad097e))))) (q (q (q (q (w 0x12fc1de863b8772 0x115405f8b5b0d3e 0x31c0608c27099e 0x149430e84ad057e) (w 0x314462980eb0136 0x5c1fc8a4e8137 0x5c1fc8876877b 0x1a7e267811d08aa)) (q (w 0x130c21987db09ea 0x1dda5adc4ad0982 0x1b741a5409b8136 0x309e31582fe8dbb) (w 0x13d461289ef0d3d 0x12b426084c30866 0x311a34fcc510c3a 0x3243c349ef86ca))) (q (q (w 0x1a7e04d869f184b 0x30f204dc09b0f0d 0x1b1c22d86bf0aba 0x7c40fa823f1042) (w 0x17cc154821d1867 0x7d404d88b7059e 0x474219801d0992 0x130426184f5164a)) (q (w 0x1a7c00080c700ba 0x26e256861d18a2 0x1dda34fc1830a7d 0x19cc5444b258136) (w 0x1d643b1876b188b 0x314e1828932988f 0x1d6a62ac36712a5 0x315e3ac825d1496)))) (q (q (q (w 0xc3c06b835d12a5 0x1ac4360820898b3 0x210a62dc6c90dfa 0x2d0262ec0d7060a) (w 0x82216fc5f705be 0x154437f86b10d8a 0x10cc07a8a4e8d8b 0x13c462d4c5f807a)) (q (w 0x2fcc05986c50bee 0x1ae427882de8d8b 0x1a4c21082df8dfe 0xf3c36280f70d2a) (w 0x12b462f83c907f2 0x214a62dc03d0866 0xa943ca8853860a 0x1bfa630c4f10bee))) (q (q (w 0x313e0f88559189e 0x30f435f870f0a19 0x313c63086d707aa 0x6d401e80df095a) (w 0x743c38a4b03e2 0x10cc48e8c5b002e 0x1c3e256861d0996 0x1414410833d1891)) (q (w 0x313e19e8c4c9893 0x1afc38d8aff0d8d 0x9fc62483d5187a 0x7d40f8823f04e6) (w 0x1b1e2198017003a 0xf241fc83cf0d89 0x18743d186c718be 0x1b1e01e8433095a))))))))) (q (q (q (q (q (q (q (q (w 0x6fc527801d03e1 0x21c238dc3bd079e 0x1b1a57fc3bb0792 0x1304261870f1496) (w 0x2474256861d0996 0xb7a363cb250eca 0xeec57f86950d26 0x3dc38d83bd095a)) (q (w 0x2b2216fc433007a 0xc24471470f8612 0x1c6e48c87850efe 0x238e1da8afd0765) (w 0x247406f8a4b0e35 0x1b1e59287650d8e 0x24663d48c5d0f19 0x2b261ea81bb1041))) (q (q (w 0x1b1257ec3230bed 0xeec1e483f905be 0xf421984ad0faa 0x9f413f848485bf) (w 0x5c00e8a5b03ea 0x10cc36488770e0a 0x113452d46c58a02 0x19c44184c5b8d8a)) (q (w 0x1f243e58c5f8c7a 0xb7c62d87a298c3 0x2474256861d0996 0x31660c58c5885bf) (w 0x3162529c30914a5 0xb7c3b2878709fe 0x130426186c7164a 0x24643ae42df895a)))) (q (q (q (w 0xe041c282168d8f 0x29248cc2f9070b 0x640fa40a58026 0x644fc4c5b8026) (w 0xacc61788530026 0x1d7448e80df0f1a 0x19cc42b49f99496 0x214a42bc63d0f26)) (q (w 0x311c42b8c638566 0x64453c4c658c8e 0x1d8c39f876918cf 0x31ae631879a98d3) (w 0x100a636c1b518c5 0x1e3c4dfc3c9137e 0x1e640c686771032 0x142c2828c6d0f26))) (q (q (w 0x6d46328c6918d6 0x316c0f8827d04fe 0x13fc61780130032 0x132c48e80df097a) (w 0x1d22632c4ad0c3a 0x206633b881914f2 0x172a635c58915b5 0x1b2a636c44d08ae)) (q (w 0xd041674c6f84d6 0x8741674c71833e 0x6c5f94c73833e 0xfe41e78c3c97e7) (w 0x1b1e363878098eb 0x1b2c56486c11879 0x1f5443b4ac983e2 0x31643b547d58fae))))) (q (q (q (q (w 0x2c4c38a4c778f16 0x2c4e3ca87c70f92 0x9b40f9824b0b9d 0x31ee63a8a4e98f3) (w 0xe7263ec4990851 0xb04365868906f2 0x1c0c27885f70552 0x1a4c52783cf15fe)) (q (w 0x10cc25681a10d1a 0x1ac0fa42c1807a 0x1afc34487fd18ea 0x1a3434586930d96) (w 0x13cc5b64c7f807a 0xe6456486a1083e 0x8fc344827d0726 0x31fc00b81f103ea))) (q (q (w 0xb0416682cf0552 0xb0601e843318e2 0x1ea420fc62b14a5 0x2794589879b0ed6) (w 0xa9415486cb18f2 0x13c428285f70b3e 0xf3c57f83f70e06 0x1a4c1de8a4f0e52)) (q (w 0x6840cf86950d1a 0x1a8621984ff095a 0x10cc34586bf18f5 0x132c01e84c10986) (w 0x294e48e84ad0c3a 0x2b2436c85050695 0x7d4639823f0d22 0xaa4529801703e2)))) (q (q (q (w 0xb0435082cd059e 0x1304261843301be 0x12b430e84cb007a 0xf241df46a1923a) (w 0x1c3438886c90dd6 0x1c0a36cc4330a1a 0x1c461e483cf0df2 0x21dc37383d50aa1)) (q (w 0x19242fb8711077e 0xc82529c4330db2 0xc861e487110df2 0xb7c48e80f50d41) (w 0x5e41cd46a1964a 0x1b2c0f9837900d6 0xe6e349868d0d12 0x15641cd83730655))) (q (q (w 0x13cc2fb8b930e06 0x30c34984ad09e2 0xb1c162819f0196 0xe6e4ad839a9627) (w 0x17dc19d84f10e31 0xc2409a4b6d8592 0x9dc13686ca98f3 0x320621c859e98f7)) (q (w 0x320e28585050df9 0x31ba642c845184d 0x14643df427584ea 0x321e28c87ac98df) (w 0xb0c34482270735 0x1e8a644c6930552 0x1e543df87651242 0x2fb619f8bec9917)))))) (q (q (q (q (q (w 0x1b2a646c06b1879 0x2fca647c37306f2 0x1e025f9c3cf07f2 0x1c6c62b478193f2) (w 0x10bc0f584028e37 0x2c4c647850d073a 0x2914389819f058e 0xde40e449f9897a)) (q (w 0xb0c34481ef073a 0x27e45b68c578552 0x2e4c1e78a45095a 0x16d4608832a93f3) (w 0x1a240ad8b5d0657 0xe7c20d81e104d2 0x2c4c647850d073a 0x1a340cf82c5058e))) (q (q (w 0x1cc405780cb0d26 0x2c4e01e8a450e26 0xe8a5b6c41b186d 0x15640bc85f70586) (w 0x30de0fa81ef00d6 0x1a24647833b180d 0x13c42798c3704e6 0x2f8a279c6930d1a)) (q (w 0xb241a0833b0d12 0x143421d84391912 0x2db45ae869309e6 0x2c4c6478bf68877) (w 0x27e421d819f058e 0x1a4c346861d095a 0x1a2c35f8a450e26 0x10ee057803d0196)))) (q (q (q (w 0x16741ce8c4d0d11 0x315c16444f3991e 0xf5455a84f3033e 0x142c210844d08ae) (w 0x1a3421d83431872 0x1afc52287290d26 0x2bc01e80cb0d16 0x18e4344839c87ab)) (q (w 0xb1c2fb8aff191e 0xee463a819f058a 0x1a4c34684ad1726 0x10ee065868b0d7e) (w 0x78413f815b0655 0xe6c1ce839f041a 0x67c16282c7191e 0x31fa0adc0af0d1a))) (q (q (w 0x322416483410676 0x10d421b8b5d02b6 0x32c21d8a4f0836 0xf45228731015e) (w 0x187425683d5097e 0x91c124816e82b7 0x90c120816e83c3 0x322a0f0c1e103de)) (q (w 0x12b430e84cb02b6 0x56e3508b25123a 0x9f413f842f15a1 0x6462d8403187a) (w 0x2fcc25f8c2f0026 0x90e25683c9079e 0x65e273819710c5 0x1e143ac87830e86))))) (q (q (q (q (w 0x316c25f827d18ca 0x2c941218c2f0036 0x1a8405780df017e 0x12b430e84cb007a) (w 0xa1a121c15b123a 0x1c6c3c042498b96 0x247406f86a1164a 0x2cca0adc24302b6)) (q (w 0x130c2198aff0e06 0x187425682a70982 0x78c2014243879e 0x942195c879050f) (w 0x10cc527424d849a 0x1c62128c4c10986 0x206a1cdc4f10646 0x9421eac0cb0342))) (q (q (w 0xf5434984ad0486 0x10bc193832a8487 0x12f4278850d0e32 0x9040f9432b8e26) (w 0x18e44cc81b710f2 0x12fc1fc83b90842 0xa9c256819f0656 0xfe40fa432b8792)) (q (w 0xe6c1a584bf043a 0x12b419582c90646 0x18ec25f432b854e 0x17dc1958c830c6a) (w 0x1b6c25682a71726 0x292c0ad432b8792 0x106e2f7864c82b7 0x2c6a21dc3f714b5)))) (q (q (q (w 0x1d92279c4c3148a 0x18e63d1879518f2 0xf4256843b09e5 0x2c1425f443b8792) (w 0x10ee256843b09e7 0xaac1908afd0595 0x18ee256871115fe 0x141c58d8a450986)) (q (w 0x1a861e484ad0a02 0x5c405f80df0c71 0x12fc1fb853701fa 0xf421d86a10982) (w 0x12b448e861d0996 0x131c29683f509d2 0x10ec28484f28877 0x10ee256861d0996))) (q (q (w 0x1bac19d85510e2d 0x1f5c1df82cb0dce 0xb0436280030556 0x2474256861d0996) (w 0xb0625e85070a02 0xb0401e80f70485 0x12b430e84cb123a 0x2f62121c4bd0876)) (q (w 0x1c0a160ca4f077a 0xd2c19185f70faa 0x1bbc376819f0dc2 0xaac1df82cb059a) (w 0x8fc56443238006 0x31cc16681f10552 0xef416081a107aa 0x12f41218323149e))))))) (q (q (q (q (q (q (w 0x12b430e84cb007a 0x141c280843b123a 0x1a340be8b608487 0x132c01e80af0196) (w 0x130c48e84ad0c3a 0x722160c4ad0486 0xb1409f81ef03c2 0xc9c0b741e18552)) (q (w 0x7842fb87190652 0xb14106871683c3 0x1ac0f981f50392 0x1aac00381e102f6) (w 0x2bc34586bf0d1a 0x1ebc63587c6800f 0x32040da85cf0f92 0x1c64193820b10f2))) (q (q (w 0x1c0c00382a70bee 0x1f5c226845708b2 0x2bc3948693078e 0x1e30e84cb007a) (w 0xaa416282751919 0x1ae34586bf0d1a 0x5bc640817b0491 0xca4193820b041a)) (q (w 0x1ca403585f70e32 0x1a4c381868d0daa 0xc9c60b406b815e 0xa9c2fb87190736) (w 0x1164003870300d6 0x2c6c3eb844d08ae 0x32c52286930582 0x140412184c3015e)))) (q (q (q (w 0x12b430e84cb007a 0x14d2003c43b123a 0xf40658a4f085a 0x2bc21d861d0996) (w 0x12b425f891d0982 0x1e592815b000e 0x2914226842d0649 0x130425f85350196)) (q (w 0xf421d80070a12 0x12b430e891d0996 0x1f22003c15b164a 0x31843c3406b98be) (w 0x4c00c81f504fe 0x142427f8b25185e 0x5be00382df02b6 0x31dc0e4c8010f0d))) (q (q (w 0x2c9448e80fd0d8e 0x142427f816f000e 0xc3c3c3415b82b6 0x12fc00d8c2e82df) (w 0xb7c59281e1895a 0xb42003c15b000e 0x19c43e1415b861e 0xf4431d420d8ce6)) (q (w 0x92620083be8487 0x16fc2ea83590cb9 0x18ac0c68b1d0a92 0x1d943ca87c918de) (w 0x2bfa160c20d0f7e 0xb0216fc3b907a2 0x3ec52242c18a4a 0xee416f8421099e))))) (q (q (q (q (w 0x29aa191c0c3095a 0x14a4191432589ce 0xb043e543278a56 0x310a160cb25000e) (w 0xca607d84cf006e 0x14ac2948421148a 0x24843cc434b895a 0xe6e3b487c30f4e)) (q (w 0x25c42e9852f0dad 0x130c27a8c710866 0x10ee13f8c2b0982 0x10b4226c4350ba5) (w 0x32c615832710ee 0x10e460644598a52 0x116425f84f38dae 0x14be61584ad0a52))) (q (q (w 0x13ce61584ef09e5 0x1082297c27f0a5d 0x25c2226c965089a 0xe8c29985d3086a) (w 0x2914194819f058e 0x10ec13f8c2b089a 0x113628f861d095a 0x29141d182c70651)) (q (w 0x113425f8b1b0a62 0x12b421d827f1856 0x187421d852f0c3a 0xb061608007095a) (w 0x10ee31583871339 0x133a226c7950f46 0x14642a3452f81f6 0x19d433987a08a63)))) (q (q (q (w 0x14de2928c8a8a67 0xb042a8c007164a 0x173e15586948583 0x1c3426780f70d0d) (w 0x1436219850d0db2 0x133a31cc0f7016d 0x21dc346824301ee 0x10cc2868523173a)) (q (w 0xf5426084c309ea 0x12b41538aed0c3a 0x1436153872c8487 0xba431dc1bf16b9) (w 0x3f42958327099e 0x1aae06182a7095a 0x133c174832b0c75 0x291415384ad01fa))) (q (q (w 0x12fc5b680c30d1a 0x1c4c30e850d0d56 0xf540038243148a 0xb0425682a715da) (w 0xb062dc8bbe8487 0x90e00385250485 0xcae2108c2b0b39 0x1a1c34a82690e42)) (q (w 0xb3c0d08c710e46 0x26a231dc2cb0556 0x1be4410805b0d12 0x9a434846c590ee) (w 0xec2ce81f30e42 0x116c2678ab50066 0x1b163628455089e 0x17bc154864f0c76)))))) (q (q (q (q (q (w 0x31c416782cb0342 0x108231dc61d0686 0xaac34a86c78a56 0x108407a86948db3) (w 0x158c0f184008db7 0x78e37786ff077e 0x294c267852b0db5 0x142430e86d90596)) (q (w 0x130c27a84c10a16 0x9ac24346d9895a 0x6e420081f304da 0x20841e8805b0e0e) (w 0x1e820dcc8770d9a 0x212440c8793083e 0x31ec13a839b18d2 0x10040f983bf0dd2))) (q (q (w 0x133c06f80330076 0xaa40dc8455089e 0x1874194819f054a 0xefc37687028737) (w 0xcc01d84010ac6 0x17dc267844f08b6 0xcfc3248a530372 0xca40cf839b0596)) (q (w 0x142427f861d0db2 0x13d4260850b0c76 0x30ca0dcc4ad0986 0xaa41a3823f1592) (w 0xb3c0f881f50be6 0x40d08017059a 0x130c27a850b0372 0x6e6256861d0982)))) (q (q (q (w 0x12f432984350695 0xb0e16282c30bde 0x12fc1a5c50b0695 0x12b430e82c50586) (w 0x10d419542c38372 0x1a2461c8ae70caa 0xb16394834313a6 0x14da195c62b11d1)) (q (w 0x32c5228693058a 0x6e425e82c30186 0x195421a86c4858b 0x12b430e89d31872) (w 0x32c19388768737 0xb1c1cd8c8a890f 0x12f41628329033e 0x6e4065861d095a))) (q (q (w 0xe6e59280070486 0x16c393889f0b39 0x10d443b86f907a2 0xe6c291851f0caa) (w 0xb14194819f058e 0x90c0dc80cb097a 0x18742568b25000e 0xe6e52286c6858b)) (q (w 0x142c134827f1895 0xe740b383a28a6f 0x14ac29bc5370c77 0x9040c3816c8ca7) (w 0x18dc410813f04d6 0xe40f986fb0bee 0x133c01b803f07b2 0x108435786ad01f6))))) (q (q (q (q (w 0x142430e84ad1906 0x194c295850b09de 0xd2c0cf82c70736 0xb1425f84ef0a16) (w 0x18740dc80c30586 0x12b41218007164a 0x116c34a81e28073 0x133c36d80f7089e)) (q (w 0x142c3248a530bee 0x206c27a82cb0a12 0x18741ea84c10986 0x3ee25682a715da) (w 0x320a09fc1bf0ac5 0x3ec061868d0a56 0xf5425682a715da 0x5b435584be82db))) (q (q (w 0xf54121800701f6 0x12b41538aed0c3a 0xfe410440398072 0x2cc07dc4cf0c42) (w 0x1da2059c3bf0d2a 0x1b5a0b6c763163e 0x61e27a852b0866 0x21dc0dcc3d10a5d)) (q (w 0x1bb435c41e38002 0x10045a083bf0413 0x113c26780330076 0x133a121c00108aa) (w 0xf4402d8b410076 0x90c37c88770d72 0x14ac43882438002 0x1b0c07d42c38a52)))) (q (q (q (w 0x90c43b80af0d72 0x14ac00d82c30e7a 0x2bfc37940fb8a52 0x1cb426781bf055e) (w 0x12b407e852b117e 0x13d430e88bf037a 0x12b426084c30866 0x13040c384c2858b)) (q (w 0x170c58e4187895a 0x3dc4bd434b8c4e 0x9fc62d8b3c87a3 0x6c16f8b5c87b3) (w 0x12fc27f806a88b7 0x6fc1ec878708b6 0xddc45f83d1037a 0x12b430e80fd099e))) (q (q (w 0x66447383ae80d7 0x1d941af83d9861e 0x1e1c3df85330f46 0x2fc295852900d6) (w 0x2d02035c7cb030e 0x194e0de852f806e 0x3fc0de852f099d 0x1e1a297c6b30d16)) (q (w 0x31143df46ab8072 0x133a355c6ab0d5b 0x86c36946af9696 0xab435a89cd04ea) (w 0x2bb419486531852 0x14bc378845b05be 0x1aaa13ac01b095a 0xab42fb445b83be)))))))) (q (q (q (q (q (q (q (w 0x194e00d8b3c8a5f 0x1aae59b80a50199 0x77c003852508b5 0x1ace0528b3c88b7) (w 0x1b1635386b7034d 0x1b1e0ef8525000d 0x12fa366c223034d 0xcc5a046d98a12)) (q (w 0x1d6a36dc4cf0076 0x1542370c301061e 0x115436d455183be 0x1a8c35386c90d6e) (w 0x60028001019a 0x172c2db826d0ba5 0x77c04d8c8a8db7 0x66451c83d88dcf))) (q (q (w 0x1d9c1ecc67b061e 0x19ec33589170c4e 0x1e8c3c386eb8f7e 0x2c41e885f706de) (w 0x2fc39e82c30e06 0x1c01c86c70036 0x154407e81df0136 0x17da383c4ad0c3a)) (q (w 0xdbc37886eb0e02 0x1405883d107ba 0x1e8c294852b04ea 0x2fc00387070772) (w 0x18742a880fd099e 0x26c01c86c7095a 0x10b440e427583be 0x1b1c0358707086a)))) (q (q (q (w 0xe42a884bd000e 0x1e1a378c1df0136 0x77c01c86f104ea 0x17dc1b786ea84eb) (w 0x1bae05f80b107a2 0x100a297c6370a5d 0x1bc60098c5b1686 0x3343c386eb0f45)) (q (w 0x1bcc29786cf0de2 0x1c1435581bd036e 0x1cf436486a50df6 0x1ac267850b1906) (w 0xe430e80fd0a56 0x12fc27786c70136 0x1c256855104ea 0x2bc066406b83be))) (q (q (w 0x108443b86a90c42 0x1a6435942758036 0x25e2310c1bf166e 0xacc31583871212) (w 0x239c1ec866a8d33 0x1874310855087b3 0x1ac0ef809b0072 0x1ac58086e680d7)) (q (w 0x18e40b483d08aa3 0x31643d14169855e 0x12b426084ff03be 0x77c04d876500d6) (w 0xeec0b482c28c43 0x19ec2a384e70f06 0x18843c28759108e 0x130426184ff0a16))))) (q (q (q (q (w 0x18742568b010aa2 0x77c003809b0072 0x61a0b4c7a300d6 0x77c00381690a4a) (w 0x1b14066406b80d6 0x3a0b4c0050652 0x139c4828187949a 0x1e52194c18d0f5e)) (q (w 0x1d943df8329060a 0x2cf40568787017e 0x10d432a834502d2 0x1c30e80fb0772) (w 0x6c363809b0072 0x12b40ef806b097e 0x14dc139863a81f7 0x7bc2ac870282d3))) (q (q (w 0x192434481a70bee 0x1ad40b4833d068a 0x133c22a8c830df2 0x12b459e8b9b0162) (w 0x1ac04d80390c3a 0x142c0ef800709de 0x9fc2958c488653 0x316c29bc26904e6)) (q (w 0x142c00083290aa3 0x187425680fb09de 0x77c04d8039000e 0x304a000c6c700d6) (w 0x6c1bb88bf07a2 0xe430e84ad097e 0x40ef806b0136 0xca40de88be8137)))) (q (q (q (w 0x154404d800100d6 0x77c003809b0a16 0x133a000c6c700d6 0x3d437480b314a6) (w 0x1bf421086b90d86 0x90c295873d0586 0x14ac0b4409b8c3a 0x13d426180390136)) (q (w 0x13042858b01000e 0x77c03584ad0002 0x5c29b81f48073 0x142c2618b01003a) (w 0x1c03580010982 0xb1401c84ad03be 0x77c003800100d6 0x422d87ca8003))) (q (q (w 0x1e4e4875a8003 0x5b201cc9271741 0x2082035c7690cee 0x8dc2d4409b86f6) (w 0x5643ff865f088e 0x2e8449383568167 0x18ac31e88b505aa 0x18f430c80b281f7)) (q (w 0x139c29840b386d6 0x4592875682d3 0xd6c2fd898c82db 0xacc532832b0352) (w 0xd740c988168487 0x90e18682428587 0x744162c58b15b5 0x111e14488ee8653)))))) (q (q (q (q (q (w 0xe1c33d83b3075e 0x14c60c9845b860e 0x291429bc2a715d9 0xa444568a468aa3) (w 0x1062310c8e30512 0x188220cc08b0b1e 0x18dc1a446398cf6 0x19542e581e7048a)) (q (w 0x25042168c35181e 0x30426782df10ee 0x12fc00d876501d6 0x18ee15f861d095a) (w 0x19ec31d82c30f91 0x5b43df852b0a52 0x12b426085250f96 0x18dc21a8bba8c77))) (q (q (w 0x23bc3288655047a 0xa441c1423d8672 0x1d92344c3af076a 0x130431d86a5984a) (w 0x43bb463b895a 0x19ec0cc83d88d57 0x1ace29287be87b3 0xf6618980bf07b2)) (q (w 0x23543d98327097d 0x1e240c585250f86 0x2fc189861d095a 0x1b1e5738b8c8d8b) (w 0xed41d9838911dd 0x19e414e86e78316 0x1aac1ec83130d8a 0x14ac11e46c58c76)))) (q (q (q (w 0xce4458865109ee 0x1e2c3c2867b0d12 0x1fdc3c9423d8626 0xeac33d836f070e) (w 0x99c32a83390d12 0x12fc19184591282 0x14ac065861d095a 0xc8c25f44598a52)) (q (w 0x11643e288d50f6a 0x1874256852b0a52 0x14940c5823d0626 0x1aac05f83d90d8a) (w 0xe1c3ca423d8c76 0x8f611e888c8647 0x18ac1ecc8451279 0x8f611e87a288b3))) (q (q (w 0x18ee05f89ef0f09 0x1d94612835f0561 0x14942608647017e 0xac611e84ad098e) (w 0xb5437282b51029 0x1b1630c835f05a2 0x1b961c188150765 0x19d4344836306a6)) (q (w 0x1bc618986eb8316 0x8f611e82b10d56 0xed41d783811029 0x8f611e87a28563) (w 0xe0630482b50e75 0x17e458e85d5160d 0x152431e865b0cba 0x49c56585c68e03))))) (q (q (q (q (w 0x151c32e84610baa 0x17e440941278a92 0x1c16064875a8bab 0xae419b8af105ed) (w 0x1c1e3158b9f042e 0x1542386c0c90ec9 0xa9c3634551895a 0x1b1e1a185370186)) (q (w 0x1ebc042858f13d9 0x1c461db83b90e9e 0x1e6c389c3430ca9 0xdc26747178efe) (w 0x298408f871b8d2a 0x187425681830182 0x1d5e2f782c88e47 0x1dfe182830302d9))) (q (q (w 0x1a7c391842d0841 0x223425684bf0036 0x3ac38d8b5e8e47 0x1c6e30e84ad0182) (w 0xfe44e28c3b16b9 0x2d544e984bf1782 0xfe6256861d099e 0xddc35483d10199)) (q (w 0xb8a354c61d0842 0x1a8c01f869106ea 0x1bfa351c0cd167a 0x17dc1ba85590da2) (w 0x1e0605883d1166e 0x2d545a584cf0d46 0x133a354c6a909ee 0x3f445f83d11816)))) (q (q (q (w 0x1cb23c1c42106ee 0x9223eacc0f0bde 0x133c53081150dde 0x1aba3ffc455089e) (w 0x12fc00d86af88aa 0x204e44684ad0c3a 0x2d742ce83f70ba1 0x27144b587250496)) (q (w 0xe64171803f0d1a 0xfe61fc811f072a 0x2d2c26787810d46 0x13dc5fc8c3916aa) (w 0xafc3ca88130f06 0x223425684bf0036 0x1e0611e861d13a6 0x2fe461c8b5507f1))) (q (q (w 0x1e521fcc78309ee 0x1f2c11e87810faa 0x12b436384c089ef 0x29bc07883f88d8f) (w 0x18743ac88130182 0x12b426084bf0036 0x1aba1fcc23d13a6 0x44c354861d095a)) (q (w 0x43ca86c707f2 0x12b426084bf0036 0x8f430e84f713a6 0x10d43ea871687f3) (w 0x8f427b84bf07f2 0x139c58743f9895a 0x15662ac81c689ef 0x1aa619d83410d9d))))))) (q (q (q (q (q (q (w 0x10821fcc3f90f95 0x8f43ff86af8e36 0x12b430e84bf0036 0x172c3e446c7911a) (w 0x29945d086770b5a 0x18ac19c82d10352 0x303c3df86550c66 0x1d94363842d086a)) (q (w 0x223405f852502da 0x1dfc15984ad097e 0xb6c42246c787f2 0x25140e8800f05ee) (w 0x2b413a818d0f8e 0x14ac37e81e30d1a 0x149435587bf0c56 0x187425f801b017e))) (q (q (w 0xacc15f888d095a 0x1b1c08983f90efe 0x78e0c688d4815b 0xee43df87770f5e) (w 0x149400086c7015a 0x12b425f888d017e 0x2b629483f90efe 0x9d63b180c90f09)) (q (w 0x1e1a1fcc7570ca1 0x1bb412440ad815a 0x68c26786b90066 0x2b9c1648455089e) (w 0x30e41cd85ef090e 0x1c4c1a184350ca2 0x223425f801b015a 0x8f4000861d095a)))) (q (q (q (w 0x3c1aa87d8815b 0xca43e742498396 0x1ce2194c3c7079e 0x1f2a243c4e70116) (w 0x147c39140ad815a 0x1ab405646b98a46 0x1ae63b2823d0d72 0x1f22190c32110ed)) (q (w 0x6141cb85d30e22 0xc8421684350a7e 0x191c05883d106e2 0xafc5a584cf078e) (w 0x187444684bf0036 0xe5c11340b1895a 0xb54351853f0672 0x10b421a8437034a))) (q (q (w 0x1adc15282ad05c6 0x1a9c576803f10ee 0x2c4066865305be 0xafc0008b4b099e) (w 0x6c05f81130c32 0x2234256861d097e 0x147c35587950622 0x1ae4056823d0a46)) (q (w 0x14ac29487828163 0x6962738418819b 0x2c605680b10d59 0x186444680bf01f5) (w 0x2b4058877f0566 0x1da406487888163 0x19cc0c6816881f7 0x1e1a0b4c7750ee6))))) (q (q (q (q (w 0x8f405882278a1a 0x16b433543218f2a 0x21141ac8b148833 0x130413a80fb0a32) (w 0x12b4106895d071a 0x6443a144378c56 0x1d641ac8c2d0e02 0x1cfa28fc6730a32)) (q (w 0x1c040b881910fd6 0xe3428f80c906b2 0x1464339895d06de 0x10dc44680bf04ea) (w 0x2c43c344378c56 0x14a61ac87008a3f 0x5a418588d5190e 0x25741c68327031a))) (q (q (w 0x12fc28f87bf0ce6 0x149421b888d017e 0x430e84ad0c56 0xc8405880ad047a) (w 0x3c0e782f6815b 0x21fc5cb81a9108a 0x18ac159836b10f6 0x12b453740b18c32)) (q (w 0x2e5406386ae82d3 0x8f629580ad09de 0xc3433d81930c41 0x1e4c11e878d0643) (w 0x1a5211ec16d0eb6 0x47c4c480c71782 0xc9e07e861d0fde 0xfc34680c716b5)))) (q (q (q (w 0xc9c0b383d105c6 0xc9e07e861d02d2 0x9bc13c833d1041 0x1cfc1bb83a1073e) (w 0x5c40c981910eba 0x1d7426e8638886f 0x147e32585cc89bb 0x20844e6824b073a)) (q (w 0x1cb445f8c03055a 0x10dc03584dd06ee 0x8f407e83270ec6 0x5b427f8001098e) (w 0x142c29584210dfa 0x1ae3e580ad09de 0x1cc42db423d90ae 0x22fc38d82450ab6))) (q (q (w 0x14cc10685cb09e6 0x31c217843902d2 0x1b5c21984ad0986 0x2b432384ef0a56) (w 0xddc19c839e82d3 0x5a456e865b02ea 0x311c36b84330986 0x191c29284ef095a)) (q (w 0x13fc40086190c7a 0x1ac11e852b015a 0x19ec538406b8a4a 0x5a606b8abd06ba) (w 0xd14367420d8f46 0x142c39e839f0ffa 0x19dc2a4423d82f2 0xc4427f820c864f)))))) (q (q (q (q (q (w 0x70c6018820841b 0x10de01f86f30f66 0x4c1ce851f137d 0x2cec0e3884d139a) (w 0x13bc00083cf0776 0x2b464186c10a16 0x10da26ecad7007e 0x8f426e874914f2)) (q (w 0x22fc39680cd055a 0x2354106837715ae 0x13bc30e84ad01ae 0x1494355831101fa) (w 0x1cf43978795031a 0x1acc27f852b0a16 0x1ea2066c0ad00d6 0xc4406b81690166))) (q (q (w 0x235420187ae8167 0xfc59e80bf0026 0x22fc1e884c3099e 0x10bc21980b306ee) (w 0x13fc30e84ad0dae 0x63418880fd0226 0x1acc06687950d56 0x2b4277806b0a56)) (q (w 0xe4383406b8a4a 0xb442fd81a9108a 0xe631582b315a6 0xd9c1aa88451455) (w 0xe631582b30072 0x2ce35981930f45 0x6a40fe82670741 0x10417b836f108a)))) (q (q (q (w 0xacc3158111039e 0x3c0e782fb019b 0xe406980db0166 0xacc3bf862b0d56) (w 0xe60b884c700d6 0x1aac3d1867b0485 0x20a2059c6b300d6 0x5a61c6884506aa)) (q (w 0x4441aa80bb02a5 0x2ffc17b81cf0396 0x446159862b02d2 0xa4c06681790e7d) (w 0x10442281a903fa 0x3c0e782fb05ee 0x2fc06980db172a 0x131c01c80b30222))) (q (q (w 0x1aac315877f0566 0xe605684ff00d6 0x2ffc17b81010491 0x35c31582b302d2) (w 0x1dfc06b818d128a 0x3360e788528167 0x1ac35580b30071 0x1b9201cc7870d66)) (q (w 0x19ec344835106c2 0x34e339852880d7 0x180458e8359024e 0x18f4334838d15c2) (w 0x446185862b0ce6 0x1cd41be83470135 0x26e21085510fee 0x2d6a093c5ad16a5))))) (q (q (w 0x13ca106c61d01e2 0x116c3d1423d8506 0x92635881a28487 0x187406480eb16b5) (w 0x1e32141c7650072 0x1dc21a8c76f00d6 0x21241a844379242 0x10da1a8c8070a5a)) (w 0x63400083510486 0x121c6b30506 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034601),(3,8892199937772089688088),(15,66498889919009148279898245),(16,70124486754712069675851909),(18,8560262142083443769477),(20,9002857885867424759941),(21,8560262138234951344264),(22,815204864639705113),(28,57180980699188),(35,13825794191),(36,1035941177416278159),(53,1013416031379857568),(76,9298285040065083605182),(77,37782252668746483064299573),(82,468396903785209861),(83,7674638256168252850309),(86,57180980740183),(88,1139511873076895913),(89,68008829676898320328228951),(90,7932969250889076744342),(102,55315034770457620273873031),(105,9335065932171148787860),(125,1080962876816883733),(136,76472860116350999276552345),(147,591772819648252409409195065420),(159,35667370430758767548620841),(160,9224227824150620029075),(161,137453719216275),(168,8117549265121833009292),(173,7121289988698641997972),(180,7047484999105946919060),(182,92369178132567),(183,106115288473652),(195,65288783381669163501240452),(203,8301940140817106763921),(210,8892344063958235553945),(220,531472590289051655),(224,35667149065323534828773383),(228,139102986444852),(233,74357498236005667703169159),(234,74357830281905344559374511),(240,3468402264855359455253),(241,8301940157860812103828),(243,68725651152941),(260,2662693),(262,47832447000596),(263,175375997321260),(275,98961885503543),(283,1067474069577007252),(286,307043285734533586578026536977),(289,468426593887846454),(292,1747420847360221188),(294,292187097019033137788999819302),(296,3025590298257861427204),(302,106115154485398),(304,7047444454062500708488),(314,1008905282778824725),(321,83569863811159),(323,31435023117832311015792677),(344,77378373745326616365834400),(352,1153058959735447742),(353,9445818456957498335401),(354,1085494517078237350),(360,846777897163456660),(365,101167217877125),(367,3320805786572240232466),(369,34088551759894),(373,531470389453570070),(378,855785096552431766),(382,9076653869361651949718),(400,123708011618473),(401,12953575478),(402,9445818456958035034265),(403,1085491220020068512),(404,623994624332732947447216152647),(405,140754267152567),(407,53332152950839),(408,9261364506127960023208),(410,140753998667931),(420,2361457992901419450412),(421,139103724904623),(426,12685058222),(427,139100905971886),(428,16980091054),(448,9445872482010346725555),(449,12953575596),(450,106115691372716),(461,28715309021635663198593030),(478,2804224892711754342406),(481,13423386789),(482,15435898921),(488,531472588946726931),(490,30240126869509),(492,1153056760711798956),(493,807162900397201507375384698886),(508,563000534983155748),(519,9445859000902171279566),(524,17181425775),(525,68726725247027),(527,869295345343078550),(528,224306412503116),(541,16980123831),(547,106115557105833),(550,16979066934),(553,247720521641435143),(556,140753663090860),(579,8892344063958369771673),(580,123709689569481),(584,123709689569425),(585,131956831232073),(590,8892253978219376681096),(592,8302025743848065728657),(593,8389271629),(604,77380587593332631719485609),(619,118761685827734),(634,6376087572),(635,68009493705636830541693076),(646,47833118335029),(663,4612217497064990793783),(664,123708011634857),(667,391858251249393671),(680,1842020080041762837),(684,88859700516782703827542022),(690,1076488417469587590),(695,1071984270166769830),(699,4353940564784773193801),(706,4169292949822187552793),(725,77380550699847784445903020),(733,139104395632813),(743,1842001388075270148),(746,1112492474403037332),(747,9335160519309470924981),(749,9445818464106941382829),(784,9445602261634590777504),(797,626462344531005745713943838741),(802,74357940935341591244529842),(814,1153060608667254972),(816,32989308690457),(821,17181819070),(822,11275640973),(835,213856219611140),(836,9445602263833815359648),(837,216055242866692),(838,218254266122244),(839,50581091942420),(840,213858904293420),(841,222652312633348),(842,224851335888900),(843,75566866777478066511241399),(844,633894820470014517326682325152),(846,123615321494837635043082244),(847,436899746759057433),(848,2515310974021961094220107336818694),(850,12080840725),(852,1819489987679658030),(853,11275141207),(857,15033163863),(858,3252517),(861,3350821),(862,3186983),(864,3252519),(866,9334921797192333467796),(868,213861052039244),(869,217707194990636),(870,1315111018065862660),(871,222105241501740),(872,224854020571180),(873,33852284393686771224117264),(875,4575224926977527496780),(876,68725986967620),(877,906206264896267624863316426793),(878,4575080794195117850668),(880,869296445055221784),(881,75566645344482791060332711),(883,1153027619828400281),(884,3252549),(885,1139516820946231449),(888,139101174309017),(889,30830929165428868883472390),(890,3318087),(892,222657145061452),(893,26643054691),(894,217709342736460),(895,27381252195),(897,27112816739),(898,819738698689454101),(899,41542715774407843716907160904393891992),(900,8892199942722308931744),(901,3318097),(902,10200981525),(903,869295344537772182),(905,563009333223759925),(906,9445872506202152689814),(908,1837536825943212090),(910,13422633001),(911,18135842856281024290144260),(921,77380587633871627583455436),(922,32989040254996),(923,828762948696899734),(925,9445872511697831805110),(939,67623992074276),(959,833266548525039703),(1001,35738154885152),(1003,463924093772251215),(1005,64877494984726),(1006,779213455983067284),(1007,68726725247044),(1008,110511187443849),(1009,32989040255001),(1010,118761685926086),(1011,35667149065308140458000406),(1012,29139205824534),(1013,508942496181780497),(1014,1071984270166614182),(1015,391843406298685460),(1016,9445858996500903182510),(1017,17181819091),(1018,531458844581601302),(1019,47832917008437),(1020,118761685926038),(1021,99516071190662),(1022,4362461201),(1024,139102986444981),(1025,1013430876934512800),(1026,977365238222078024),(1028,833201119059836952),(1029,8523364151435908554902),(1030,1153060609204256956),(1031,1139544861244620988),(1032,837769048171552933),(1034,106115355779241),(1037,30240126828564),(1039,1153060608666992819),(1040,3320765255823988736044),(1041,132507191689388),(1042,1098981675520925843),(1043,968384434159108228),(1045,9076626847213796114495),(1046,855785096552530070),(1047,824242854582960260),(1048,1153060609606779061),(1049,1139543212782248119),(1050,105007722922016),(1051,833250047327371304),(1052,8560262140434176327816),(1053,105015844151461),(1054,9445872508950931939516),(1055,1153060609002676412),(1056,8781695141206178586793),(1057,1139511873076895892),(1058,12819292332),(1060,88520954478656),(1061,1153060607592603709),(1062,5839028244),(1063,950360688727212182),(1064,1139534415481462938),(1066,37387422310420),(1068,118207768879236),(1069,972883634532065416),(1070,7932928714643804045462),(1071,100615582834820),(1072,9445872482560236716185),(1074,6493974569610265034885),(1075,7969822186295728988181),(1076,7969822190145161461893),(1077,45633759518740),(1078,140754468913390),(1079,900803498021822473),(1081,2140029502323630850052),(1082,32989040255012),(1083,3320765255824928448516),(1084,531458844581601318),(1086,100617327853740),(1088,6644334612),(1089,76473634987712128990462130),(1090,9445818439364708327584),(1091,9445602264932790042685),(1092,4169401060404647960601),(1093,633898146676441616215547707565),(1094,6174728212),(1095,16845750444),(1096,563017031214440493),(1097,508960090515308561),(1098,563000535318700052),(1099,83015275585556),(1100,563017029805252677),(1101,9002857885867559002276),(1102,1040433780048076967),(1103,4169401049959085973512),(1104,30240126828569),(1105,130300517498972),(1106,563000535318700057),(1107,35667370430758767011749926),(1108,137455464202303),(1109,68726725246996),(1110,106115557138606),(1111,68725651431484),(1113,37386952409108),(1114,9002839869819446468756),(1115,29140413874201),(1116,900799097895395409),(1117,8117414157133011886213),(1118,53331817504836),(1120,1153060609338491070),(1121,238708374114467845),(1122,7674624750318179721352),(1123,7674638263316085088398),(1124,563000534983155732),(1125,9076653869361651695667),(1126,62870046267194771252543621),(1127,531460493849042982),(1128,563017031214342189),(1129,53199193175658590463164552),(1130,68009493773195773224362132),(1131,1153045213624377377),(1132,9445818464106941358256),(1133,3837251556495415623705),(1134,9445602261634590703761),(1135,131407143190700),(1136,5192891141994123632034088530215056),(1138,1108005919353659590),(1139,68009198656824039009681556),(1141,1126023616330735799),(1142,140753931919567),(1143,12953559214),(1144,218255809839129),(1145,9445746381770670342318),(1146,9076694401758298259591),(1147,436884902143983641),(1148,604180027954741832651149353093),(1149,1085473625417883808),(1150,9445602261634725052576),(1151,9445818456959042052256),(1152,1153045214363582624),(1153,4990042272347147856988088550359193),(1154,7969898764533436194949),(1155,846777897163456665),(1157,633897844407967109876635074720),(1158,8523251547150365376687),(1159,77378373745326616365760657),(1160,869295895434641574),(1161,74356280539203979342659716),(1162,846777897163235461),(1164,74356059178275094828253334),(1165,105014636109975),(1166,6308945942),(1167,1022420481855627428),(1169,16106987561),(1170,8523224525002509566087),(1171,9076874545743393079471),(1172,9445872480361213518005),(1173,9076622342514455814294),(1174,8523251547150365401238),(1175,137455463809135),(1176,132506654875825),(1177,828762948898226326),(1178,72846082459336082153635976),(1179,1108018015457779889),(1180,1153060608801169580),(1181,139101174472878),(1182,1153056760711856300),(1183,73751264213560905203613829),(1184,309519165997544756919897989124),(1185,131954817966121),(1187,9334876759545986883717),(1188,16107765865),(1189,1085491220020134095),(1190,900819985864597567),(1191,1085494518957400233),(1192,6493974569610130817105),(1193,66497856883338167914332308),(1194,373841655125557252),(1195,4169432588350818648072),(1196,131957301944485),(1197,31131979875570177766735876),(1198,140754468913342),(1199,752158315597078564),(1200,106115355779217),(1201,2089231806845254059076751080964100),(1202,1837530776884428881),(1203,531454995955236889),(1204,53332488708128),(1206,508942496047636512),(1207,531458844581601305),(1209,59929558360084),(1210,1842002486311985160),(1211,1153060609338515663),(1212,609136019573626447386241253544),(1214,531458844581371923),(1215,1841985993033531396),(1216,224852275568648),(1217,140754468659390),(1218,4575067281746565644332),(1219,6510305312),(1220,2147688467),(1221,9445602263833278414911),(1223,131957301944492),(1224,30238717452308),(1225,3837386691973973729321),(1226,132505581109372),(1227,77380587633871627382005948),(1229,7674750854956036792453),(1230,139104731275454),(1231,1067415241476603984),(1232,65893984345899656381866117),(1233,563003282486984729),(1234,62128917159968),(1235,66498963705999737238995084),(1237,68725986951200),(1238,68725651243067),(1239,37781330146876518817857561),(1240,1623493642813708484612),(1241,137454927143102),(1242,1139544861982597308),(1243,4132561614353581309996),(1244,64986478234348858208944182),(1245,75566645344482791060209831),(1246,1139543212782264511),(1248,33853243727977340482420752),(1249,139104731668718),(1251,139104395911358),(1252,132504104657077),(1253,118209782145156),(1254,30239858483222),(1255,4353679326866038972454),(1256,68725987065888),(1257,68725651284027),(1258,4353900032388126400519),(1259,1135039613288546406),(1260,22542136057861),(1261,35667149065323536439697440),(1262,860252403705200678),(1263,9445818460808339390640),(1264,1085494518219350166),(1265,200664764760108),(1266,141295566585920),(1267,140753663484094),(1268,1085494518957662409),(1269,74357203016034098152145046),(1272,108312969494662),(1273,68723839295520),(1274,135255903985854),(1275,139104395649205),(1277,6174761028),(1278,135256105033900),(1279,132504104681649),(1280,9261364504478491115668),(1281,1108003719926571031),(1282,74357498235999620187865238),(1283,1135007168165814326),(1284,981902929958609095),(1285,604171565363310549508228858004),(1286,15053052124237375684640),(1287,563012080190726176),(1288,1040450275608436886),(1289,9445872508401847296206),(1290,972895730502393991),(1291,1040450275608019076),(1292,8117490733720645304465),(1293,132503634845865),(1294,531460493849018393),(1295,33853944681730844303654916),(1296,277331515423079926740690706493),(1297,463906499438460975),(1298,4353895502396998729735),(1299,896273505820680260),(1300,53331683303456),(1302,609123927916993239555825434662),(1303,563017030878896181),(1304,1076486768202145926),(1305,9002857884217955917977),(1306,905307647540011140),(1307,65289410679069454651039877),(1309,9076770979996205768857),(1310,1139541563112169662),(1311,508960090515644448),(1312,7969822190145161535621),(1313,65289927250955564112724121),(1314,224853684822022),(1315,9445602263833815384224),(1316,9445818460806728720560),(1317,6308945975),(1318,7969822190145161560199),(1319,2804229396311381688324),(1320,7674638263316085088392),(1322,58337460022476083848773672),(1323,7121298997547969650848),(1324,1080956276592681000),(1325,53332153073729),(1326,6789122479188201316485),(1327,12147925126),(1329,161084493905996),(1330,1153022671958982828),(1331,4169459613797343305745),(1332,563000535318634528),(1334,9445818456958974894240),(1335,391858252256043033),(1337,34088551882774),(1338,62128917299217),(1339,9445818456959310553289),(1341,1044962122311262409),(1342,140754267545831),(1343,66498963782546636447826053),(1344,8302025743298712903840),(1345,140753663287486),(1346,139104060408001),(1347,9076838540037729075366),(1348,140754468741301),(1349,55616823422429918951276689),(1350,53332622934081),(1351,292768063391268881),(1352,8818075149170713051206),(1353,1153045214430625985),(1354,140751918489755),(1355,1108004270019068039),(1356,53330676531248),(1357,53330676473904),(1358,562985691240636441),(1359,9076770979996205637767),(1360,138003206561927),(1361,4501537032622733451317),(1362,8302025743848334500000),(1363,35738154885145),(1364,77380144857966262831538351),(1365,120960977617050),(1366,140751515803838),(1367,65289669010057028514816133),(1368,8781695141207319584934),(1369,1108005919353659527),(1370,4169459613797343305769),(1371,1040449724912705683),(1372,9076653871010986516646),(1373,128108541313065),(1375,70126220762165797121491079),(1376,1108005919353659542),(1377,1139534415212847287),(1378,70126220762173494038659208),(1379,65289410679057909309161607),(1381,8523224525002509721750),(1382,9445872506202152755387),(1383,68009493773195773224362134),(1386,8523251547150365376678),(1387,5839044630),(1388,1071984270166999238),(1391,68725986852924),(1392,77380587633871626241040558),(1393,120411020517574),(1394,1013428126947401881),(1395,563000534513369133),(1396,131957436235919),(1397,633901169285962898889598427296),(1399,963855542610223238),(1401,184665178586120209),(1402,139103724642494),(1403,139104396042430),(1404,1130538760830238870),(1405,9076870059187202670742),(1408,68725987008532),(1409,436899746289025041),(1411,77380587588822433680064660),(1412,554661821920362761248994148500),(1413,9445602264933327044669),(1414,9335160519309470974141),(1416,563003283762225172),(1419,9445818456958974501009),(1420,139104395829441),(1421,224306882388046),(1422,139104731644129),(1424,531458295094239270),(1425,35667149065299893718212646),(1427,9335151503865019818162),(1428,1139534415615705294),(1429,139103322218702),(1430,9445872511701321916641),(1431,6644531220),(1432,120410953269398),(1434,309509795678681557276859351044),(1435,531472588476825619),(1436,68727664689229),(1439,67707741920127233496916118),(1442,65289927187903518518485139),(1443,8523413684433733386406),(1444,1080973868241920017),(1445,3209981195393813356548),(1446,118211594469526),(1447,1153054010859167904),(1448,508963937866604583),(1451,118761685328007),(1452,1040451924943102153),(1454,30830486416546749686530052),(1455,47833118089224),(1456,1783478785061609504),(1457,30829305680793252013326340),(1458,9297992271997732044824),(1459,35667149065323534828748807),(1460,222852783929048799819505975313),(1461,18611017558423014092934938014148599854),(1463,7896107245602079424593),(1464,609138438975003848568770707606),(1465,3320765255823652986886),(1466,21762140573662811898560516),(1467,7969822195092963901585),(1468,4169459613798484222000),(1469,16980353230),(1470,35667370430758766541848598),(1471,7121303483549437304856),(1472,118761685704851),(1473,8560118009301034123397),(1474,8781690621112601616550),(1475,71939646596761015184359593),(1476,7969961801733610045575),(1477,7933050317332106633369),(1478,18135842874295424141901830),(1479,477901076598062975933941399685),(1480,65289410719601851297374341),(1482,47833118089236),(1484,64987179116064012466552977),(1485,1918569482702643314692),(1486,1783478785128718412),(1487,7010591510957923836054),(1488,1126035162746249388),(1489,27203708962205362278154244),(1490,68725987065921),(1491,391847256133115929),(1492,9076870068535266394247),(1493,74356870835014338048475289),(1494,7969822190145161552008),(1495,4353895506245625225257),(1496,1108020212937572502),(1497,508960090381090833),(1498,463904850170945561),(1499,13745371881480),(1500,29138736037896),(1501,309519165997544756920166334510),(1502,3837386668332997222408),(1503,1153058959534121150),(1504,4353823444801282973703),(1505,6789122479188201242757),(1506,4353854987594686193683),(1507,65289927187904618030112904),(1508,10268876934),(1509,7969682573058617966726),(1510,74356907868114624007422102),(1511,9076653869361651949734),(1512,1842007985816510510),(1513,9076901570639759335590),(1514,70125630574459423940616337),(1515,309512213530320782689804173358),(1517,161082346160172),(1518,8389492827),(1519,7932955736791659626649),(1520,3837251556495415607321),(1522,1035941177416278183),(1523,279808000370424894123485380652),(1524,563003284097769497),(1525,247715573369307155),(1526,68723436593188),(1527,8389353540),(1528,37387422310425),(1530,143617668984422448746939432964),(1531,508942496182009897),(1533,463904850170945558),(1534,17181818943),(1535,9076653868811761819798),(1536,508942496182009901),(1537,563012080190865453),(1538,508967238012370989),(1539,4501284810151336255514),(1540,53331683287072),(1543,68727664730189),(1544,4538430527368699109414),(1546,35667149065322985744359456),(1548,292173496603584993958035865641),(1549,50582433988613),(1550,4169432579004164341805),(1551,64987179156600257604927636),(1552,1787958190533656582),(1553,35737819324438),(1555,855784546461073558),(1558,508942496181723153),(1560,139104731537598),(1564,8389353532),(1567,123709890969806),(1568,15101305038),(1575,68726725025851),(1576,6308945945),(1577,824258249155092630),(1578,66497709295870381309296788),(1580,990898033041670297),(1581,468400752277233669),(1582,139100503318681),(1585,824258248752439446),(1587,132506252443793),(1590,508966138500735047),(1592,292763115857453076),(1597,1783487578738401321),(1598,1085491219885859022),(1600,1639378441399410732),(1601,217711691669582),(1602,824256599887757462),(1603,1139532215182164040),(1605,52780853542936),(1607,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076022,get4 s2076022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27cc3fe8b690745 0xd460bc850b0686 0x173a21bc4e70941 0xe6c26182cb0776) (w 0x108430e84ad0372 0x10dc3b9439b8a56 0x23543d744378e82 0xe6c21b830b017e)) (q (w 0x14ac1a8850b0686 0xd4600084ff09de 0x130c167801d10ed 0xd0c295839b06a2) (w 0x63427784ad0a16 0xe435982830486 0x34a1a8c795015a 0x1df4339895d071a))) (q (q (w 0x4443da40d38c56 0xca411e87d08737 0x1a2c34d80690222 0xe6c0dc83fd0806) (w 0x30c069830b11aa 0x10cc26180bf0196 0xd4429586d7085e 0x430e84ad0f2a)) (q (w 0x44c29684ef09fe 0x1acc1418243031a 0x1dc2034c0ad0072 0x34e3be876f0876) (w 0x142c277852b0135 0x26e01c8069015a 0x1c6435f85590bed 0x32c06185510d16)))) (q (q (q (w 0xdf41bd84330986 0x1fdc36b82e9099e 0x187404d852b01fa 0x14b405684ef0002) (w 0xa9c25685370d66 0x1d9201cc03900d2 0x295a034c03918a2 0xa44383409b8522)) (q (w 0x2b61c383ad0512 0x24720dcc61d0d41 0x90e3b2823d81e2 0x2c22141c4650cc9) (w 0x223405f853902e2 0x2e7a194c52d098e 0xca43554351908a 0x4404891d01be))) (q (q (w 0x29543b8439b8226 0x10de08988090ede 0xe1c1a8818b0135 0x247406f86eb0f36) (w 0x421b81131012 0x10de2d187148137 0x62429e84830e8d 0x26c3d1445b82e2)) (q (w 0xca204dc39b0a12 0xca6189891d01be 0x130c1cdc01d04a1 0x4c405f84dd9036) (w 0x1ed2279c3f50116 0x2cfc3c584f30d42 0x3fc378818b0996 0x131c48e80df01ee))))) (q (q (q (q (w 0xc4c296861d095a 0x26c35583290a12 0x26e3d1803900d2 0x293a07fc5090371) (w 0x2bc00d842d07ee 0xf44468535097e 0x2474256861d0996 0x6e60b48bfe815f)) (q (w 0x1e6c3c5862b01ae 0x1db2194c8370efa 0x1d12279c76f18ba 0x6243cc853d0906) (w 0x20c459f867102e2 0x18f429684c70162 0x10de33884368163 0x13cc06f80b10f0d))) (q (q (w 0x3f406f88370652 0x405784ff0a12 0x2c60348039123a 0x9c41cb81c710f1) (w 0x14243e543298ba2 0x224a1cbc039015e 0x10dc3e444f3830a 0x37c3ca830b06a2)) (q (w 0x2bc48e84ff01fa 0x1aac1cb80690072 0x6244628350872f 0x22c3ca830b0e9e) (w 0x2dda21bc53d08d6 0x1e3c27487490616 0x14b4263817d086e 0x247401e80ff01be)))) (q (q (q (w 0x2bc05884ad0996 0xe5c27986ab00d2 0x10de01c809b0c3a 0x1afc3eb84570651) (w 0x1a2c58d896516c2 0x13740658a450d1a 0x41cb843701ee 0x247401e80ff0a02)) (q (w 0x2c4256861d0996 0x26e01c809b015e 0x1302057c62b0371 0x2bc3ca40b1817e) (w 0x3fe48e80df02da 0xacc17d81cf14bd 0x5b407f87950c56 0x3fe01c891d01be))) (q (q (w 0xe407f8c510eb1 0x5b631a84f881ff 0x3fc3c3877f0f29 0x6e621a8a4e81ff) (w 0x3fe01c824301fd 0x1302121c23f05c9 0x786256811303c2 0x35c52580af0f25)) (q (w 0x3152057c7750622 0x1dbc49980d7031a 0xca405987948653 0xacc06640b38002) (w 0x441b80b2819b 0x2bc07e84ff01be 0x78448e80df0002 0xe404d80ff0f0e)))))) (q (q (q (q (q (w 0x2ce04d87be815f 0xaac00e82df04a1 0x12b416582cf0986 0x120453340ff9872) (w 0x26c0898c8a83c3 0xca601c8a4b00d2 0x12fa1cbc4e70a8d 0x12b41e482df1906)) (q (w 0xe7c13c8c8e85bf 0x1d0221bc1790746 0x2a2a0cbc773032e 0x13dc3c787490616) (w 0x37c21b8197031a 0x1a3416f80fd017e 0x30e407f80c30196 0x3fe01e80010686))) (q (q (w 0x65e3fe86a9086d 0x19cc28c82370e29 0x8dc0cb8754846f 0xc2c1a88131010a) (w 0x43bb818d0f2a 0x1a4c05f80ff01be 0x30c01e80cb0d1a 0x12b430e84cb01fa)) (q (w 0xe4194891d0166 0xb3a0cbc069015e 0x2b3c3da42378736 0xe5a16fc11316ca) (w 0x33c4d343978ce6 0xe5c088878e8737 0x12b426084ff05be 0x2b2c3e3411181be)))) (q (q (q (w 0x17dc15287950616 0x13c407a86930e06 0xf3c1e483bb0dae 0x10cc01e80df0222) (w 0x1aac25684c30982 0x187426580ff031a 0x2cc0348039123a 0xca425681970136)) (q (w 0xd044d84069815e 0x3dc40d82cb003a 0x65c2618069054e 0xca448e84cb007a) (w 0x430e84ad015e 0x16c42e840018072 0xf61598aca8073 0x1a61ba82710741))) (q (q (w 0xf4404dc247038d 0x1a0c16140af966e 0x3d6317892a8167 0x1a5207fc3bb1745) (w 0x1f2a088c0c1018e 0x123c2a441979086 0x2e0c0d981fe838f 0xb0e0c684f68367)) (q (w 0x78a16fc2210345 0x111c47e41e381ae 0x8ac42242b18562 0x7f631582f703fa) (w 0x2a32194c1851605 0xdac48343978a4a 0xf3e2c68abe8793 0xb4221bc18f0755))))) (q (q (q (q (w 0x2d72223c0d706aa 0x1dc1e74481807e 0xb4415a8810879f 0x142426044cb85aa) (w 0x13c60bb853889bb 0x13c2279c5991775 0x16b44cf44f18a4a 0x24145d6800e89ef)) (q (w 0x147e5a88b6289f3 0x11462e984510b99 0xac2294c26306b1 0x189c58e42b18326) (w 0x16fc2d5452b8b82 0xfbe2e083ee8a67 0x12022a8c01d10a9 0x133c3ed82e908aa))) (q (q (w 0x94c0ee44cf895a 0x156e13385d08ab3 0x16ae28585051041 0x2eca2dbc9e30b39) (w 0x1a3464741818302 0xac618382b08b9f 0x1aa2fbc1750fd1 0x23bc344406b8326)) (q (w 0x1b045ce46398316 0xe2414483b28ca7 0x21ca31cc18b0c72 0x237c3f64689838a) (w 0x68a350cad50572 0xd6440746a397b6 0x8dc42a46a78a32 0x1aae1b78886846f)))) (q (q (q (w 0x2b2356c2210db9 0x1b5a056c3070c7a 0x97c17a46af88ee 0xebc11783828d67) (w 0xd940c58861101a 0x1ae64198af68d6f 0xdbc1d781710fdd 0xa9c1658ba70672)) (q (w 0x26f440646bf8192 0x26f42ee46c195ee 0x1b1e49885b915ee 0x1dca36bc9230eed) (w 0x205410246e59286 0x1b5c2b986c68dd7 0x1bc62e18a3c8ddb 0x15aa31cc3130c71))) (q (q (w 0x18e437647018b86 0xf1431c87788e07 0x18e600087650e06 0x1c0e37683c50ef1) (w 0x18e2375c89d0dd5 0x22c37546398cea 0xa7443046eb8626 0x1d943bb87c90626)) (q (w 0x42be857513ca 0x1dda31cc6390c8e 0xe0c37847078626 0xf12378c93b06c6) (w 0x1bb600081df0dda 0x1f6a388c5a10851 0x131c056879501e2 0x1c563bb861d0226))))))) (q (q (q (q (q (q (w 0xb7e45082df0fc5 0x1c52056c0ad0f29 0x32431d47158dda 0xc5c35f463b8226) (w 0x191c3b680d30876 0x34e31c86ed0226 0x1afe31c85250e29 0x131c35f863b0419)) (q (w 0x44c26380ad0c72 0x2c2056c0d30c72 0xc3440086c509fe 0x1bb405684ad0eee) (w 0xc1c0e581b2815b 0x1f8c3c340b18f2a 0x1dea069c33906be 0x1dbc2ba89390b7e))) (q (q (w 0x205405841b38e06 0x15cc49d80d30366 0xd4c1b186ed0002 0x2b631c80ad06be) (w 0x1f24058c5750f8d 0x1e8c33a80ac81a7 0x85c44e8700815b 0x18bc5b841b38c4e)) (q (w 0x17ec0a284fc86a7 0x16fc49c46398bfe 0x203a31dc35906da 0x170c1ac46bf8a32) (w 0x1aa2362c36d1272 0x169c32e46ed8d26 0x29a2d3c359042e 0x16c44f47018922)))) (q (q (q (w 0x1c5613886a88e07 0xb2238bc5af17cd 0x35445d4719833e 0x1c8e02d81f28e37) (w 0xf2396c4e116b1 0x19cc4bb403d8606 0x1ce633b8b168e63 0xf4239ec625166d)) (q (w 0xc440f143d18c4a 0x75631781d483c7 0x2e823a0c57d1779 0x18b450247438c56) (w 0x1db63188bcc8eb3 0x4fa3b7c623175d 0xc34310413f8c46 0x1b1e33c86c68c43))) (q (q (w 0x18ea375c58d0dd5 0xacc1c0463b8ce2 0x1a6618086988703 0x1ada0b4c30302d1) (w 0x3a42fb46b78cea 0x1dc60e18b228bef 0x2ba3b9c6251781 0x116c4244005800a)) (q (w 0x116e4aa8b34815f 0x1dd630c836b1049 0x2e3a1dec0370779 0x188c3b84779832a) (w 0x1631280048ee3 0x133a057c18b015d 0x18c09044cf8c4a 0x19623bdc17f0c4b))))) (q (q (q (q (w 0x183c17f477d9216 0x265c40646038c06 0x1e062bc81ee8eff 0x6a430982b50365) (w 0x18641b583c91466 0x1e1602884128f07 0x1e40994789823e 0x29bc24082e28fab)) (q (w 0xf4425680c701e2 0x9ec13886d08903 0x132e1ab84ca8fb3 0x1dda3edc3c50eed) (w 0x296437247ef8e3a 0x19c453e46e59286 0x43ed87f78c7a 0x6ca3ffc0010dae))) (q (q (w 0xd42403ca1b1116 0xcbc3ca43518616 0x3ac25c876506a2 0x296c266846b01be) (w 0x187425687bf0a4a 0x433887ff0ae6 0x12e41ec432f815a 0x1f1c2bd87af093e)) (q (w 0x19c43ff85730c56 0x14343ca43518002 0x1fdc3c3835107b3 0x2d721a8c32f015a) (w 0x29bc08f85230ee6 0x31c0c1823d01e2 0x132a25cc4ad0182 0x15ec3e344cb8c32)))) (q (q (q (w 0x2a241a844cd8f5e 0x293a197c32f0cfa 0x48407780e5002e 0x130c26084330236) (w 0x44a483f5095a 0xc0c0cb40e58306 0x3243ca8787032f 0x155407284b9017e)) (q (w 0xfd43ff80ad0c8e 0xcbc00087651292 0x2b45ca876481cb 0x182c2fe865a86a3) (w 0x143610687948973 0x1e1c05f8647032d 0x30c20cbc7650192 0x1154240836f0c4e))) (q (q (w 0x65c3ca823d14de 0x1d9407287bf06a2 0x25241fa87ff095a 0x419780d30aaa) (w 0xb341528ad481cb 0x8a40ce8787108a 0x22c2b98ac5040a 0xcbc06981d11292)) (q (w 0x1ffc00080e50616 0xf44a3885e832f 0xcbc06987ff032e 0x1e520cbc0e50002) (w 0x2b40cb8227844e 0x34c2b98782832f 0x3940cb8311065e 0x6ca0cbc0010ffe)))))) (q (q (q (q (q (w 0x211456a86130572 0x80c102822903a2 0x34c2b981d10616 0xf6400089490116) (w 0x1e1c05687ff01ca 0x3f456b40ad865e 0x2e141e38ad50f2a 0x81441d8259170e)) (q (w 0x84410a81cd0406 0x2fc05683110996 0x34c072808b032e 0x1ffc00085731292) (w 0x15d43d840ad865e 0x19c09040e58f66 0x65e1b788ca81fb 0x7361cf87150741))) (q (q (w 0xb2a11ec255042d 0x86c1d142558552 0x10a212cc341059e 0xa9c50e432f8286) (w 0xf6631d883e86a3 0x2f12240c5ad03c1 0x118421444b38966 0x1bc4360443d887a)) (q (w 0xa9c0df82e88997 0x181c30a82f68d83 0xd8c1c18b0c8c0f 0x1dce241874e8e2b) (w 0x1e0e1088213071d 0xc92072c49301c9 0x37c41643258332 0x13243c44493854a)))) (q (q (q (w 0x1bd436144c9878e 0x1e642c0878e8d87 0x1e9c2ba87a48deb 0x122c24a84288f13) (w 0x12860c884a08917 0x744181862f179d 0x1ffe23285c68fef 0x180c26f825f0ace)) (q (w 0x18ac334866b0c1a 0x202e084880a8c07 0x85a407c4e109a9 0x190c0ea85691116) (w 0x24c45df860b0c82 0x20461c386790b72 0x18c4475860d101d 0x205e0c885489027))) (q (q (w 0x2a4a268c4d1109d 0x17fc26a48198d06 0x2096012800e903b 0x14ea414c86b0981) (w 0x6dc5fa453b8a4e 0x20de3468c829067 0x1672421c10905fd 0x61429e4847886a)) (q (w 0x213e3398a128a7b 0x8e411a8149005d 0x16a42028409001e 0x19742fc84d5152e) (w 0x2b0405d814b0cb6 0x17e42ff84fd0f72 0x18fc05684250e66 0x143c2a38543093e))))) (q (q (q (q (w 0x52605687b8805f 0x151a11cca9707e1 0x85a202c50f031a 0x2a5c08783f103aa) (w 0x168c2ec8ac109aa 0x12e432d865d0bf2 0x12d442881450296 0x50c2a18547084e)) (q (w 0xbc0a4850f0c7e 0x644254410f880a 0x1094213802f021e 0xbe28785470a86) (w 0x43e08f8a030801 0x51621080e112fd 0x52e2fa82ab046d 0x7560ba81730e8d))) (q (q (w 0x1972027c04f05fd 0x2f4a11bc5a306c6 0xf7c26a42ff8bf2 0x101623285de86c7) (w 0x2eda1b1c4e106c5 0x2b0c0a4406180c2 0x135430885708813 0x18a458e44b98c5a)) (q (w 0x10a42a5846109fb 0x145427181990d02 0x138c0cc85470a1e 0x17e440e45a98d02) (w 0x18fe314880e8bb3 0x1a062e083e915b1 0x46a399c59b1719 0x1b2a407c11f0026)))) (q (q (q (w 0x30c240eca6913a6 0x18f432f48538c52 0x1c661a3871890af 0x1304019801712a9) (w 0x217e08d8121098a 0x9be13782711381 0x21ca430c9cd0741 0x203c08f82ad006a)) (q (w 0x25f443082e705c6 0x2b43c848618c3e 0x21ae000879e90c7 0x167e36887290b3d) (w 0x21c631b863509e5 0x2092439c3430591 0x18b455b84e5153e 0x1fcc31f482587c6))) (q (q (w 0x21fe1a1839c90f7 0xe7a445c4e30a95 0x145c552488d82fa 0xa1636a82849127) (w 0x18a4233846915f5 0x4d460f83148dab 0x22c60618c20913b 0x14fa45dc4b10981)) (q (w 0x137a45fc53502ce 0x22bc26048c587e2 0x237e29385349197 0x1f7a445c67b1115) (w 0x137a471c3b90b32 0xb2a2b2c66f0aca 0x2832474c5ef0c92 0x142c4714905930e)))))))) (q (q (q (q (q (q (q (w 0x304063869291c7 0x24260338bb8920f 0x14d2485c1770fd1 0x160c00049178a12) (w 0x15a40e885949243 0x66440149398ae2 0x190c4038ad89007 0x16e42c5860b0c82)) (q (w 0xba403c67714fa 0x32c0d1493b8ce6 0xcec15482c90596 0x33608280cc9287) (w 0x251613e81790745 0x1600286530965 0x12ce05584630141 0xa344774653831e))) (q (q (w 0x1e0613f8780851b 0x24624a3c27f10fd 0x119426b487d90fa 0x18b41f484d492ab) (w 0x89410f83a292d7 0x2e405d814e92e3 0x25ee27d814692ef 0x21ca4bfc33f1065)) (q (w 0x161c5f04873854e 0x14e42278484931b 0x11bc35744858a7e 0x265e0bc8a8e8d5f) (w 0xe824ccc67713bd 0x128c29f499f991e 0x10fc21449a78a12 0x109428b8a7e9353)))) (q (q (q (w 0x26f606a81329363 0x199a132c265013d 0x1943a048e191c2 0x23be47783b080cb) (w 0x243a4dfc2ad1065 0x164a146c8fd051a 0xfc22c9c5e30b72 0x99247ecae31566)) (q (w 0x164346426588d2 0x18c451d446980be 0x14724e2c4e5121f 0x20cc17449cd884e) (w 0x29f24f1c5f50962 0x1fcc3f249ed8cf2 0x2fea4f7c46108be 0x275451249f986ee))) (q (q (w 0x130400d8876940b 0xbc426f4a0d897e 0x1d420842f18c2a 0x270e31489c28823) (w 0x642614a1b8b7a 0x22f200cc1a70776 0x19e42f141a78772 0x22f631489fc8777)) (q (w 0x18c415d810b05f5 0x2046317881093fb 0x103a50ec21d0741 0x19e44f3440f8c82) (w 0xe8c1bc8bd693cf 0x23de0c189f311ee 0x19a4570826310d9 0x6442a24a258c7a))))) (q (q (q (q (w 0x28ae2368a288a8b 0x26c2411c8230e85 0x28ce0c6800b01aa 0x18ac337860f05ed) (w 0xcb4115823c9473 0x22442f78718847b 0x31400a881a9123 0x39c2e748c39186)) (q (w 0x39c34645cf81c2 0x12d444140e181c2 0x28ee3218b469107 0x1cda492c1051249) (w 0x1d3245ac2b3116a 0xfac5434a5382f2 0x5b20ebc1d70c5e 0x20ea0b6c4af0a0a))) (q (q (w 0x10c441043eb8572 0xe8c1cf86550482 0x26a120ca6913a6 0x6ca1eec3dd0d86) (w 0x205a361c60b0c86 0x26c1744817894a 0x2a44337409b85ce 0x1de252ac6330bd6)) (q (w 0x62438d47798426 0xc9634183248e37 0xcaa445c1991115 0x18c4421432b8c82) (w 0xcc62fd83309087 0x169a265c6750995 0x2c4d845a78a36 0x26c63058a3a8017)))) (q (q (q (w 0x2df21eec03f07b9 0x18bc49c4a3b8c46 0x28163118a049273 0x2daa44ec4e51139) (w 0x95c04f426f84de 0x266252bc0ab0146 0xc4c0354a59893e 0x2189c0010dae)) (q (w 0xef456b4a5b8dae 0x12b42608433023a 0x14343b24a61909a 0xc22a88768a1b) (w 0xe56b8a61123a 0x1e2a286c3130a19 0x14323c5c76b0192 0x14c419083130d4a))) (q (q (w 0x1e8a189c0010dae 0xc4c46a830b044e 0x34a0f1ca5b03c6 0x3c1db841507ce) (w 0x2fc06780d5109a 0x139c000857303c6 0x78e0c68a5b0116 0xa113c0ad0f95)) (q (w 0x2134219814b01de 0x3244528c390596 0xfd43d187650686 0xe18981e3044e) (w 0x37c078803d0f29 0xdc37940ef81a6 0x13042198505023a 0x89c1fa84ad109a)))))) (q (q (q (q (q (w 0x247422a80d30aaa 0xc3c380ef15ae 0x452d81e30eca 0x2d7401b8b5e8643) (w 0x115419080c70182 0x15540778ad7123a 0x1e8c3b280d30f0e 0x296c0f183f50002)) (q (w 0x27ea001c0030626 0x141461c8bdd1442 0x29f2077c4ad083a 0x21820f1c6770c82) (w 0x144440c4313868a 0x10764228ab88643 0xa9c3f186ab05cd 0x2cc3ca878701e2))) (q (q (w 0xa743b281930562 0xc30e8683064a 0x1e12059c0010fb6 0x15cc426811d076e) (w 0x3c656b83c70002 0x104c0bf80890e9d 0xf1c3ed85730992 0x127c0b8832682ff)) (q (w 0xdc08884208563 0x141428582b1023e 0x5fc1db84bf09fe 0x2b5c48e845501e2) (w 0x1e8c001849f095a 0x405687cb0166 0x2fc16140b381d6 0xedc56b884d01be)))) (q (q (q (w 0x1d9424381a5078e 0x43ed80030166 0x223c129856a8167 0x29f4075c6270c16) (w 0x15cc2dc86771332 0x2cc001849f0002 0x16e433b85da81e3 0xc24f80b301e2)) (q (w 0x2001c0010ae6 0x201c3f740b3899a 0x3c60018001099a 0x25220bfc67b1525) (w 0xe001800101e2 0x1942078c5090ca1 0x28920d2c63509de 0x10a2129c6730bb2))) (q (q (w 0x11d460442b1891e 0x1a540888bea8587 0xc964ba805f00b2 0xc9e04b85a50891) (w 0x84c10a85c70e85 0x3408588c4842b 0xe1417b43b78c62 0xc3cf43858602)) (q (w 0x11264e781ee8827 0xb9a22ac107001d 0x56a18fc31f063a 0x2440aa448781b2) (w 0x133e2ab84ce8993 0x139e02e80c70239 0xe7a286c339107d 0xe8a298c34302f2))))) (q (q (q (q (w 0x93c2b146358686 0x27bc2a546a5848e 0x151c21f854a8d57 0x8e611c85d88de7) (w 0x26f23c2c5c3111d 0xc0c49f47ef8102 0x6fc3f348078566 0x282240cc61b0afa)) (q (w 0x1394508484d9126 0xf740d3800491ab 0x1cf41e88ad70aae 0x430e84ad01ee) (w 0x238457582a2800b 0xe1c1d983af0456 0xa8e320866881ef 0x921d7c67913bd))) (q (q (w 0xddc44640258912 0x364068891287a3 0x149c37c43dd8566 0x18762fd8a008aaf) (w 0x130425784b101fd 0x1394563473d898a 0xacc42e48e1820e 0x24fe011800e90bb)) (q (w 0x25d64708b45001d 0x26f6272830f1722 0x138c08184b70ff1 0x277e1bb8996939f) (w 0x27ee241817b0a7d 0x13e2497c92f0ba1 0x26aa27cc4e511c2 0x23c44cf4a018306)))) (q (q (q (w 0x16c40dd855e933f 0x28462fd86648377 0x2f2a11cc5ff0471 0x135c1f2c3e5010e) (w 0x273621189cc9443 0x1ca4210859d17b9 0x298613685aa94b7 0x1a32533c3e915c9)) (q (w 0xf8c3ac4a6b80a6 0xcae33d832a8eb3 0x1a5e10b888f0d2d 0x2f742e5846f0d91) (w 0x137c2b3866e94df 0x29e631e868494e3 0x108437e84691301 0x304432649819312))) (q (q (w 0xe842ce823f048a 0x27cc534882106f2 0x1c9e37c87270c36 0x2602510c4e51441) (w 0x26064c382c31456 0x14fa3eac0d50fa9 0x9142b142418482 0x1a941d08a7f847e)) (q (w 0x2e2c4e246a58c36 0x1ac14680f6950f 0x280c2b0406b8cf6 0x17d425585f105d2) (w 0xa361ba869081ef 0x280e27a801b077d 0x2a2600b801d03e9 0xc4a4c0c1771301))))))) (q (q (q (q (q (q (w 0xc4e55380e902ea 0x1faa031c063176d 0x103a3f5c37702f2 0x213426b440f884e) (w 0x1262338048909b 0x23ea224c1b70891 0x1e1a187c787061e 0xd7c3c34467915a)) (q (w 0x10ce2198898915b 0x2d1a44cc0e312c5 0xa5c1d8496387da 0x189c1514a8b86b6) (w 0x17fc18288b4951b 0x2a4600187b8951f 0x12b405684dd0f95 0x208413889b69527))) (q (q (w 0x26fe15789be952f 0x2c0254fc0c91621 0x211c2624aa58192 0x26b619f89ac954f) (w 0x1ab2559c4ab09b9 0xba4173831f048e 0x2ae621a8a1e8d5b 0x32c25f8ae70caa)) (q (w 0x142407888c90bda 0xc45274abd854e 0x3c2588435003a 0x206c26e88ab098a) (w 0x142405f80cf01aa 0x131400e8a1e949f 0x3a50fc81b1156 0x139455b83e30822)))) (q (q (q (w 0xba412386888823 0x1a26153861f0fea 0x1fbe3f78a350265 0x25d251ac6291581) (w 0x14945254975946e 0x20044ac82d0946f 0x217a1afc35f136a 0x14244e889a70a4e)) (q (w 0x1e1a400c1770192 0x30fc2a643018602 0x1a0c0c9890111fe 0x1536548849f09c2) (w 0x1f22341c0c90d1d 0xc3dd454d8a9a 0x24064e487868d1f 0xb3a2a6c54d0f5d))) (q (q (w 0x6bc24349598446 0x1ede00087b6890f 0x27263c389c90f91 0x1982525ca0909bd) (w 0x17bc51746618676 0x64c0354abf8596 0x24361c6890c80d7 0x53a016c02d0f0d)) (q (w 0x128c4104ac392f6 0x15bc21e8416958b 0x26fc1714417882a 0xa9c60c443d85ce) (w 0x2b1e22a8a16937f 0x634564cc410a8d 0x25fe1a3897e9597 0x285e5638103142d))))) (q (q (q (q (w 0xd745a28915030d 0x61e0c5885b01ae 0x216e06180cb12fd 0x105a28dc51b02a1) (w 0x1512020c0410096 0x142444444178936 0x15162e0886c8937 0x106a444cb490ea5)) (q (w 0xb9e173843d0b36 0x264248ac5e713c5 0xa0c11c497f82e2 0x1c5a11cc5fb0bb2) (w 0xa0e2e685d3085e 0x1b62217c18d0a95 0x6fc3c046d9895a 0xa361b8828c8f03))) (q (q (w 0x1e1a4f1c629081d 0x99c5bc435d86ba 0x1f94232886c958f 0x29ac37e47e58c52) (w 0x261c4c485271382 0x5dc4e889ab1302 0x18cc4514a6b901e 0x1172451c6650bbe)) (q (w 0x269c535445d8796 0x29ae0bb80e9023e 0x1fd2567cb730e79 0x282568c8bf02ca) (w 0x303c5064ad384ca 0x133c1744a0d895a 0x2b5c00d8a0d0bde 0x436c8a93000a)))) (q (q (q (w 0x1e1a002c61f0a12 0x3a403140298052 0x28362c48ab0899f 0xc4a52cc58914b1) (w 0x2aa4333431386ee 0x35c3c346678b7e 0x23f621388fc81af 0x8da15bc2b70f0d)) (q (w 0x86c3ab42378cfe 0xd044b883a3145e 0x222c33d89ee8cff 0xd9e1b387868eaf) (w 0x1e1a0d7c1af0f0d 0xb4c3c341a98352 0xb5e16b878685a7 0x1e1a16dc2db0f0d))) (q (q (w 0xb543c342fd85fa 0xd3e1a7878685ab 0x1e1a1adc35b0f0d 0xb443c342d985b2) (w 0x37615f80dc85a3 0x1e1a06dc0db0f0d 0x3643c340d181a2 0x186630c878681b3)) (q (w 0x1e1a186c30d0f0d 0x6b43c343118622 0xc0e1818786835b 0x1e1a182c3050f0d) (w 0xad43c342b38566 0xc5e15f8316856b 0x1e1a18ac2bf0629 0xda43c3436b86d6)))))) (q (q (q (q (q (w 0x20c6418878686d3 0x1e1a44dc89b0f0d 0x9743c3435586aa 0xd5e1ab878684bb) (w 0x1e1a494c9290f0d 0x23e43c349339266 0x247e48f878691f3 0x1e1a4b8c9b90f0d)) (q (w 0x27dc3c340b5816a 0x16ee2dd87869373 0x1e1a473c8e70f0d 0x254c3c345d78bae) (w 0x27be505878692a7 0x1e1a47dc8fb0f0d 0x2d143c340218042 0x282e5c8878693ef))) (q (q (w 0x1e1a495c92b0f0d 0x31743c34aa997fe 0x2b5e62987869563 0x1e1a56ccc590f0d) (w 0x297c3c34adb98c6 0x1b86370878694bf 0x1e1a13ac2bf04e9 0xe043c3492d925a)) (q (w 0x1e00387868703 0x1e1a34cc6990f0d 0x3d43c3403d807a 0x3ee15f80fa81eb) (w 0x1e1a310c6210f0d 0x5a43c34add98aa 0x17562ea878682d3 0x1e1a223c4470f0d)))) (q (q (q (w 0x1dd43c343c98792 0x1fde3fb87868eeb 0x22720adc15b0f0d 0x3343c3489d857e) (w 0xcc61988786819b 0x1e1a15fc2bf0f15 0xe143c3478b916a 0x217642e8786870b)) (q (w 0x1e1a30ec61d0f0d 0xf743c34807900e 0x22d64de878687bb 0x1e1a4bac9750f0d) (w 0x2a2c3c347fb8ff6 0x2a2e5478786937b 0x1e1a243c4870f0d 0x61c3c3435f86be))) (q (q (w 0x1e1e46e8786830f 0x5426185f5116d 0x138c47e4017802e 0xdec1be86ce916f) (w 0x154416748dd8d26 0x29e433545518196 0x15ba53cc6270cde 0x210430586111376)) (q (w 0x15be1f486810b82 0x1fda420c3770741 0x249c2e349bb82d2 0x122439689e28b8f) (w 0x30422a5c54b14da 0x2abc2084a6d8bca 0x246c337441187c6 0x29ec2e0858d0972))))) (q (q (q (q (w 0x1354308860d09ae 0x1a4a25cc3e30c5a 0x1b32316c8330e46 0x472366c59b17b6) (w 0x1444633491b817e 0xbf618282fc94f7 0x143e28785151411 0x2a3e17285f31325)) (q (w 0x2abe06c831105a1 0x1992570c195061d 0xba2575c6290c82 0x4245454aed854e) (w 0x182416b4a8b921e 0x25cc50f4af18bf2 0x281446e49739156 0x28162fa84b105ca))) (q (q (w 0x287e0df8623151d 0x287c1b78419027d 0x2b0e5618158951f 0xba257ec21306c2) (w 0x200a57fc1bd01f2 0x1e4a401c88b087e 0x2c060bc87eb1766 0x2c0658089fb0f41)) (q (w 0x1d427281070265 0x28bc21c859c9607 0xeb2582c3430ca2 0x1be2147c679051e) (w 0x14fc29c84750a42 0x92614682489613 0xa36065888d10ea 0x8f6460823d0bb9)))) (q (q (q (w 0x22361b580d705a9 0x21e2460c5f11409 0x92e30f824b049e 0x194457386370d45) (w 0x9b412585d08d47 0x2dbc29f4a058b06 0xade15b82d4961b 0x6842f981bb0e3d)) (q (w 0x6ee16782cb033e 0x13a01cc26d0071 0x18144fa404f809a 0x27d64e580b48c0b) (w 0x2a0a587ca630345 0xdc34a4a838cee 0xd9c0d782d89623 0xb6623f853c835f))) (q (q (w 0x1dea23fc4890a85 0x36c0ac44898192 0x11f448b453d811a 0x2c4e2278a5a922f) (w 0x243a58ac46f0b95 0x41c098490f89c6 0x9e41d0406f80de 0x28741cf4185830a)) (q (w 0x9be13788f6943b 0xd44e085750ac1 0x47c2f8803700a6 0x44443b80e1097e) (w 0x108437e885f018e 0x5f439340378c36 0x12dc08584de8aeb 0xee4531410b8c62))))))))) (q (q (q (q (q (q (q (q (w 0x131400e81a3095e 0xee606486830982 0xee43c803b0fe9 0x22541538ae70519) (w 0x149c2ba428d8686 0x22c439e46838a42 0x10b406388768e4f 0x217a47bc4bf0982)) (q (w 0xd62216c4c5085a 0x12542d0883f0cce 0x1abe23e86ae892b 0x13f442985290cb9) (w 0x12294c5190ce6 0x2a4c5a5891d0a46 0x19145944005844e 0x16e439d8a250aa6))) (q (q (w 0x13f44dc86190702 0x11fa291c6290e62 0x11fe27086731276 0x20f2322c5870e45) (w 0x1ab416545158a2a 0x1c8e15380e91036 0x20f63b285a90291 0xe4432380c90e45)) (q (w 0x20f60e4861f107a 0xb4249dc9910ec9 0x20f24e0c30d035a 0x18b4367483d8a32) (w 0x84423087f08c5b 0x263c32d47f18426 0x1384250465b8cb2 0x952531c75f131f)))) (q (q (q (w 0x2c5e19e89d3097a 0x2d9a584ca2b1611 0xaac0d081bb12b6 0xb3c2f485f30552) (w 0x2c420ddc57f0596 0xff620183fd0026 0x5022bfc5091155 0xe0c0d986c3057a)) (q (w 0x38c07686868283 0x2ee401a809a81c7 0x1ac435e80e315da 0x15b204dc61f05be) (w 0x1e42076c56b07de 0x2b2a0d9c7930006 0xf8c31f42bd89c6 0x26e153809a87df))) (q (q (w 0xd7e30c85d706bd 0x19a2103c2070eed 0x1874578867b11ce 0x664271813b0046) (w 0x1ee40b780d90f7e 0x6644fb800e8047 0x8c3df84e302de 0x2a3420740238f72)) (q (w 0x26d2207c629117a 0x186445681c9088a 0x17f430982d48bd3 0x138c5ab81388d7b) (w 0x8c08387bf0332 0xb52011c7b902de 0x2312361c5ff0c2a 0x6d42b589cd001a))))) (q (q (q (q (w 0x165456c8afd017a 0x4b411987dd03e2 0x61c1c18663033a 0xc3c35e83ab05a2) (w 0x62c06b835d0dce 0x191c296816f0c52 0x36133877700a2 0x4a400784b709b1)) (q (w 0x13940408629116a 0x8c3dc800d00ea 0x35c1ae815a801b 0x1ddc0fa819d017b) (w 0x3a006c00d00a2 0x20403a87db156e 0x1ee400687770e3a 0x1461c380b4801b))) (q (q (w 0x14fa05ac35b090d 0x22f2094c7c90ee6 0x5c40ca8129016a 0x1ee427285091416) (w 0x4a63dc88590046 0x344096c82709ad 0x1394094813701b2 0x4a600687b902de)) (q (w 0x10c448b846d136d 0x41c02841878a6a 0x1463fd87b90f2a 0xf1c1f689930f61) (w 0x1cf2218c62909be 0x41c21881870a4e 0x12bc2f884ab0062 0x1ee400782250982)))) (q (q (q (w 0x22ac26085ed0ca2 0x2fc028871d0046 0x8c28480d101b2 0x24ba018c1290eee) (w 0x1f244bd847d0662 0x9c133814f02b2 0xc3c1ae80bd0756 0x161c05a816f0706)) (q (w 0x41c3d7800f0eee 0x4c409d84d30206 0x22e4444405182de 0x228c11a8592816b) (w 0x19e41ad829905a2 0x11ac05a8629117a 0x1440b881950a7e 0x4a4018850902de))) (q (q (w 0x3601187b9001a 0x343e586190d6d 0x2ec22a400d82de 0xad432183370262) (w 0xe0c1d5881503f2 0x62c05e89c10352 0x1ee40b780d706ba 0x34415b400d801a)) (q (w 0xc6084892a8047 0x1462ff861505a5 0x136a05ec2b5066d 0x41c09b80450d86) (w 0x4a636c8226808b 0x61e2fd860f05a9 0x27040a081d3001d 0x34c4a486d70352)))))) (q (q (q (q (q (w 0x62c18780010ae6 0x5bc0ad86bd0baa 0x248c0004141801a 0x293449f813a82b7) (w 0x74e001800c82df 0x42b985331291 0x5041ad88ad001a 0x50431083a708ce)) (q (w 0x178455684a683f3 0x2b844ff85bf11b2 0xe0c23385730dca 0xd6c00681f90002) (w 0x74e0e98141069e 0x3437580d30001 0x1dda0fcc34f06b6 0x343e481f91242))) (q (q (w 0xade299846683f3 0x27fc1ad8573115a 0x340e981f90002 0x28ea006c141069e) (w 0xd740a041d3837e 0x19ec31086988283 0x50606b814083f3 0x27a039c0730eed)) (q (w 0xa5c3bc80ab08c6 0x27e03c81950422 0x27b20cac2030eed 0x80e21486810c16) (w 0x2f7a187c49d0851 0x20e421443318612 0xd3e0848ad6866f 0x194c05584fb1351)))) (q (q (q (w 0xe941d48159029e 0x138c3ab43a5811a 0xbdc0e58354874f 0x2b0a1d5c3030566) (w 0x84c1b3809112ee 0x223c04e84288863 0xeaa04ec7430c82 0x2abc09881fd05e6)) (q (w 0xacc06c81ad00fe 0x7f6182862b02e2 0x40455480d102d1 0x33431581fd001e) (w 0x4243dc40cd8eca 0x25e20fec0030eca 0x211448182f711a6 0x35c046843100f2))) (q (q (w 0x4040fe874d001e 0xc1431582b3020a 0x5f43b280cd02f2 0x35c098417982e2) (w 0x24ac56d81db0086 0x1d9418280cd02f2 0x562021c62b02e2 0xa8c21440cd94be)) (q (w 0x10e0ba804282f3 0xcd20fec1750ec9 0x254c0a782170a82 0xd5416d816f004e) (w 0x35c486800f088e 0xacc0fe8305124a 0x9e021862b02e2 0x17f44898021100d))))) (q (q (q (q (w 0xacc4a782c50b16 0x860e883030c56 0x13ac0eb86631591 0x244c1e7891f1272) (w 0x36c52f80d70352 0x840b4884506aa 0x9c18187f7121a 0x10c31581710566)) (q (w 0xd543ee82d08043 0x9e176838d108a 0xd544bb866d05a1 0x2e44dd82b3121a) (w 0x31042e0866e82d3 0x54e4f781530bf6 0x102c1f088930851 0x26c42b586770b2a))) (q (q (w 0x19bc302866b0c82 0x54c1b383550b86 0x26ec013816905de 0xacc01080b90176) (w 0x86021862b02e2 0x86010810903f9 0x9e0be81750ec5 0x1d9401081830f7d)) (q (w 0x2641c5897a8177 0x61c4a9866d029e 0x24344dd8355088e 0xc140808ab101ae) (w 0x5c41c882b30176 0x294a010c0210086 0x10fc46380bb82fa 0x273427d80470a3a)))) (q (q (q (w 0x111c56e883b0fba 0xf40b88ab101ae 0xc144968adb01ea 0x840fe8ad70426) (w 0x23b462040f58086 0x2b743c581350a82 0x2b5c182803d01ae 0x10c01081fd01ea)) (q (w 0xc3a5402182e2 0xdac30c86be807b 0x16ec42289c681eb 0x5a633e851482a7) (w 0x1e520b7c63d0efd 0x259451441d786ee 0x5f41a08bd11042 0xdcc4c3882083fb))) (q (q (w 0x14fc1cf847108f2 0xa8e13d827102fa 0x2c6c41086bb1285 0x1d6a162c5010a0e) (w 0x109428d42ed8d3e 0xbce33b854285df 0x1dda1d5c0bf1035 0x5043b243cf8b1e)) (q (w 0xbc630482f087c3 0x2972205c1890fa9 0x19dc0e344558312 0x118e5528226838f) (w 0x23f2243c6270a89 0x145c20b449d8c52 0x129e270854a882f 0x200a269c6191119))))))) (q (q (q (q (q (q (w 0x187c57644fb89c6 0xa3e1c4828e8a2b 0x1a28dc9d1044d 0xacc1c240078282) (w 0xede25b83b6870b 0x25d21eec30507b9 0x19dc22c451d89ca 0x150631488b68a67)) (q (w 0x104201dc61f0075 0x15e401c441189ca 0x15160ba88408073 0x89a04fc009013d) (w 0x18a412940ef81de 0x152e31187e684a7 0x21e21f2c4e507c9 0x6442a345798c3e))) (q (q (w 0x8e62fc82388a8f 0x3b22c7c343157d 0xe0c20740ed8c4e 0x82e1058942881f) (w 0x29c22c9c5e514a9 0x19c411e45d58c4e 0x148e3398522847b 0x5a10fc21f152d)) (q (w 0x179c07b4017818e 0x179652780d681ef 0x1dda148c2910eed 0xa543bb42938526) (w 0x6ae0d58776852b 0x1dda0d4c1a90eed 0xa6c3bb42898512 0xa7614e87768537)))) (q (q (q (w 0x1dda2c5c58b0eed 0xc1c3bb458d8b1a 0xc361868776860f 0x1dda14fc29f0eed) (w 0x7ec3bb428b8516 0x216042877683f7 0x1dda044c0890eed 0x1fc3bb408b8116)) (q (w 0x1ee03d877680ff 0x1dda03bc0770eed 0xc2c3bb41ad835a 0xc0e18187768617) (w 0x1dda0e5c1cb0eed 0x20c3bb41d183a2 0x7de0fb87768107 0x1dda0e7c1cf0eed))) (q (q (w 0x7fc3bb43118622 0x816102877683ff 0x762100c2010eed 0x77c0ed41d983be) (w 0x6c60ef81b083b7 0xa8218cc1df0631 0x77c2ca42a183be 0xc5e0ef83168b2b)) (q (w 0x21820efc1df0629 0xc561d0839f043a 0x812281c50312d1 0x7442b645e7853a) (w 0x18160e7800e8adb 0x105604583cf0829 0x14fa304c7070dcd 0x18bc2b6462189fe))))) (q (q (q (q (w 0x113c0d282408adb 0x194e29c81a58a7e 0x19b614f81911269 0x31408e80150599) (w 0xb3618385e6818b 0x179e185808b0329 0x18c6318830b1755 0x2aa071c0e30d59)) (q (w 0x19f6047829300f6 0x1c3c20f860f0ba9 0x159c57246999716 0x159e31780990cde) (w 0x15a42b881d90b15 0x76653e85b90c16 0x183c2fd80db035d 0x15a618683ac835f))) (q (q (w 0x1a6c23a847b00d9 0xd4088868b0842 0xa2c10b406d818e 0x14243894111852a) (w 0x18be0e78a4288eb 0x1cd229dc4710a75 0x77c045469b8686 0xf6234fc1350266)) (q (w 0xc1c48843d98ce2 0x16bc58a46b783a2 0x19ac3c286688d7f 0x2eb441781388d87) (w 0x1b5c039800e8daf 0x73c08682f48db3 0x1b9e1a08c008dcb 0x2212375c4090eb5)))) (q (q (q (w 0xe340ed470f8612 0x2adc15d89fd105a 0x2040458075001e 0x1d3203ac109026e) (w 0x20642481890fd6 0x1a7c389c0df1845 0xcda3abc7930722 0x26ca19bc4b915c6)) (q (w 0x264c2d685f313ba 0x4fe0df8623027e 0x18ba311c38713e9 0x3cc376462f904e) (w 0x11de23b859e8ddb 0x167e06c81ad05a1 0x4d409c80731791 0x81c2ac8194826b))) (q (q (w 0xbec1f58204832b 0x72c10b42fb85ea 0x1cdc42282b905ea 0xfae35f86fc8573) (w 0x812144c289042d 0x27a2acc1d10b16 0xaec20f408f811e 0x7400d881a813f)) (q (w 0x95619f8254803b 0x107204fc101013d 0xd14419441d8c56 0x117c2024773867a) (w 0x117e3148714880b 0x23740d080a51035 0xa9c0df876f0e32 0x1a2a052c0f301f2)))))) (q (q (q (q (q (w 0x1cac0b8880f08a6 0xdbc49b85b50762 0x16b422b824f055e 0x20640e982e905c6) (w 0x93e0df861b0b92 0x107443e804b03b5 0xa3c14e89ff0532 0xe1220ec387075a)) (q (w 0xe161ad84670396 0x195c1ab843f0ccd 0x186431e85a102de 0x1cec31c8a2482df) (w 0x185a22bc6290a26 0x10a425a83810aa6 0xc1c20e45a182de 0x16d658c87a2883b))) (q (q (w 0x101e51a84071661 0x10a445e8513046d 0x8de50d87a30b6a 0x144e0bb80c91321) (w 0x1dbc22645b58eba 0x6a41c146178f8e 0x195e57584288c73 0x199e1c383070dc9)) (q (w 0x1dc1e781cf0599 0x15a431c82d0859b 0x4ac15c468b861a 0x4bc5c0800e8257) (w 0x2642097c07300fe 0xc3416946e582ee 0xe0c01686150352 0x1864314895d0fca)))) (q (q (q (w 0xcb432d4715915a 0x229a196c38f0f06 0xf74545472b837e 0x1e8c41e844c8eef) (w 0x1dfe2f889d48ef3 0x10a439d84411599 0x16a4487802f0a86 0x28942ff885309c6)) (q (w 0xbe31484871656 0x1ee004807b15a5 0x3760a180dd160d 0x18f41d38ae50659) (w 0x176427e8b2b04c6 0x214c23f850f09c2 0x13043bf873c8287 0x11062bd8067023a))) (q (q (w 0x1504179894b18f9 0x123c21742f389c6 0x112c22083b88a1f 0x32441483471882) (w 0x21ea220c61b09fe 0x14442148a090b7a 0x28422bdca770a2e 0x176c07545a98bf2)) (q (w 0x17662dc899901d7 0x176e4f184fb0851 0x1f3c3b58bb50f35 0x1cee0cd87868bf3) (w 0x85c23382910759 0x19a433586430b86 0x23c2074467861a 0x13ec50b84290952))))) (q (q (q (q (w 0x23e1d384e31116 0x176a207c19b1379 0x64c5a7477f874e 0xe9c2a084288f07) (w 0x2a0c0bc44fb89f6 0x43a3c2c62902f3 0x12d43a2846b02e6 0x43e3148a7b0642)) (q (w 0x123c2de8abb0bc1 0x17863f98b4c8643 0xb8c1e385ad01be 0x1e1e0df8a8f0e56) (w 0x1d423eac19311dd 0x18e3d8876700c6 0xa741d788d90561 0xac62dc81e30b16))) (q (q (w 0x7642b8804b1699 0x182c2dc87f30c4e 0x16942ef404b94fa 0xfa421481d98932) (w 0x13c5a647db8096 0x169455d83ba8fbb 0x2a0c21484990a66 0x1d521ddc32b070e)) (q (w 0x183c2e347e5899e 0xc1c475866b07c6 0x171e31483871026 0x28fc37c816b0399) (w 0x5f451582c3130e 0xb2c0cb839e8fcf 0x14fc27f865f0672 0x1b8a0cbc0b50176)))) (q (q (q (w 0x3c5748049096e 0x73c149867d0152 0x1be445481cc8093 0x5f416189871456) (w 0x137c1e385608cfb 0x18442a78631036a 0x42430d86290c26 0xaec25b8b268a9f)) (q (w 0x1fde03f800e8dc7 0x8d410347fb80e6 0x2fc0cb822f845e 0x18a437187fb0262) (w 0xc2c08482b90c7a 0x1a9422582c4832f 0x137c31883c717ca 0x14fc0cb85ff0c02))) (q (q (w 0xae410c86290176 0x2d4072830b0212 0x11c05041978f46 0x81c10282330966) (w 0x1efa050c0850526 0x42415c80a1032e 0x120433e41978616 0x153c2c881968467)) (q (w 0x65e3ca868501ca 0x141c29381270cf9 0x5f429f8a3f09de 0x1e943e687b108fa) (w 0x191c07281970f82 0x49e31486850c7a 0x65e17d81ab0c09 0xa4c32f80b50c41)))))))) (q (q (q (q (q (q (q (w 0x1b8c0cb82070456 0xae411786290c7a 0x1f2433e87ae816b 0x2d430082f90cc6) (w 0xc2c08486290c7a 0x1a14072854f0f46 0x4bc0b885910f7e 0x6241198750816b)) (q (w 0x1f043d287cd0f62 0x18a43ca8127016a 0x524342863d01ca 0x6a444d40b58d0a) (w 0x24ac4998357024f 0xc4430c86290212 0x404068878a825f 0xc4447c86d881a3))) (q (q (w 0x364302422b8566 0xc44068878b15b6 0x3c0d682d6845f 0x8ac11781050246) (w 0xacc09784e901a2 0x2d430c83110f2a 0x20ac1cf40b58d0a 0x4be0bb853e81a3)) (q (w 0x8ae2e786930399 0x8be3d889810ecd 0x1eba119c90b0eb9 0x8aa16bc7651302) (w 0x48412c80e7002e 0x9d401389890236 0xb5c3d087c30ec6 0x1eaa05ac0b505f3)))) (q (q (q (w 0x120605682fb9302 0xc0c0e7810d10b9 0xc0c1b481268a9f 0x2e400743698c32) (w 0xd5c0e7802905aa 0xae442282f70396 0xc0c159861906d2 0x1a143ca862b016a)) (q (w 0x260c1b781cc816b 0x28ac16189870df2 0x1e3c3cc80b982fa 0x2ec2302c0b50f1a) (w 0x21b45098a2508ca 0x11f4314853f09fe 0x10a2310c79d0f4e 0x21414980910966))) (q (q (w 0x5ec3a3865f8b4e 0x8444f1862102e2 0x21452846218426 0x1ff421487530fe2) (w 0x261c51588210b4e 0x84c108863d0172 0x1d3a05cc2c30432 0x2e441081890ffa)) (q (w 0x278c16189871456 0x99c1cf833b0432 0x18a44ae836f0742 0x9c44c381fc8173) (w 0x2e419d87b3134a 0x25741b7839f0742 0x197c05d40b98c52 0x2e4109821102e2))))) (q (q (q (q (w 0xc2c08482b90c42 0x2e605a89e30c0a 0x1fec26881890091 0x78408584df0e9a) (w 0x21b42d6895508ca 0x84c2d384290fe2 0xc2c08482b90422 0x1eb43d087c30f26)) (q (w 0x39431489e30172 0x1260a4863d016a 0xdbc51586f90399 0x28fc29f84ef0c06) (w 0x90205cc2c308fa 0xd0c61c85091456 0xe8a05cc0b90fa2 0x1ecc1a185090546))) (q (q (w 0x28205cc0b90f6a 0x2e40b880bb0b22 0x1e8c18581090572 0x1efc02480b50f2a) (w 0x28600087b88093 0x196a024c04901ca 0x1e5405cc92906d2 0xc4405a863d0c32)) (q (w 0x6a422341e18092 0xc441a780310427 0x124018c7950c52 0xa8e00087908483) (w 0x42848b0d0f79 0xa8c01087bf09a3 0x7843e5824110d6 0xbe4024c0e50092)))) (q (q (q (w 0x18f430c80b883c3 0xce409340b98606 0x14e40d28a650472 0xc0c15987cb0a12) (w 0x1f6421041278042 0x49e05c81268483 0x1d74284847d025d 0x49c3d4879d0f4e)) (q (w 0x78427687bf0172 0x12605a80490f2a 0x843db80e509a1 0x2e402487cb10d6) (w 0x39405a879503c2 0x28ac5e884208093 0xa9c51183d1130e 0x1f9c61140b58586))) (q (q (w 0x7f205ac0b50f9a 0x26944c380b98676 0x1ec43d9839f1446 0xa9c16e80b5129a) (w 0x12f41fe40b582fa 0x544ab41278186 0x3cc097c69501fe 0x1cd440d86ad01f2)) (q (w 0x261c5158b1b024e 0x11f4153861f0a7e 0x30142d7842083c3 0x1a242808507024e) (w 0x11f40b1837b117e 0xbe639a80c30aa2 0x2c6c1fec5af08b9 0x5840b28a450a6a)))))) (q (q (q (q (q (w 0x1cd417c8a730076 0x87460e42f988fa 0xdec1be86dc843b 0x14040978b1a88bb) (w 0x4bc09388b2825f 0x14041fe8b1b01fe 0x5840b280f30a6a 0x87422e8a730076)) (q (w 0x4be23e81e105f2 0x2d602480b50f45 0x14fa0b0c5090519 0x245c0b2c61f15a2) (w 0x100a146c50908fa 0x130c00a84af0d5e 0x32c00e881b098a 0x1ac410586ca85f3))) (q (q (w 0x1b9c07986870d1a 0x233c1bb81c514e6 0xa9c17c8a230c3e 0xd0c0798b8c8417) (w 0x82c0e28a730dce 0x1e843e188cf06ee 0x187c05a87c10f5a 0x2d602480e5054e)) (q (w 0xd32105c5910409 0x1cc10581b51642 0x167c01186df001e 0x287413383390df2) (w 0xddc16189871456 0x187c0be8a9b07a2 0x8e3e586190622 0x14fc23e86830f99)))) (q (q (q (w 0x14240be8ba50586 0x2082011c0e50046 0xb9459085f313b6 0x9ec1cf820b036a) (w 0x26944c3806904ce 0x187c0be8a9b06ee 0x1fac3a4808501ca 0x8c3d987b10622)) (q (w 0x1efc3d180b50092 0xb7c07186b08047 0x135c07f8a2680e7 0xc7c0e280df01e6) (w 0x8bc13d89851642 0x187c54d83d11456 0x14fc51f84ef00d2 0x8c05a84ed08fa))) (q (q (w 0x1f2a05ac0e50092 0x8c05a87610902 0x8c01380e50002 0x38e4c08768816b) (w 0x1d9205ac023016a 0x29a4589420b8936 0xc944e88a010586 0x142410587690306)) (q (w 0x2d60248023016a 0x82e1bb80e90629 0x8c05a875f0306 0x9ec43040b58092) (w 0x60c54d837701d2 0x2d605a87a285bf 0x18345508a3109a9 0xc5631486690cd6))))) (q (q (q (q (w 0x9c3d0820b0ec5 0x12401180b50f42 0x186433885a08047 0x126314863d1436) (w 0x17fc3188be509bd 0xe7c19c8659103e 0xae42d189c706de 0x19c431e830b0212)) (q (w 0x1ee43ca8a1b0c52 0x142432940b58002 0xf463e5834d8686 0x26e443140b5816a) (w 0x1a0c3d843fd8092 0x2140c486d68807 0xc43a584e90546 0xce42cf84030652))) (q (q (w 0x14244d38539034a 0x2d418883fd0f96 0xc600080230b92 0x2d60d186b50e49) (w 0xc6266817d0061 0x8fc19d8a2b1041 0x15e41cf8a1d0742 0xca4277895d06de)) (q (w 0xb0e161867105b2 0xa7c0428189061d 0x19c416e874f08ae 0xa7e31482c31436) (w 0x20fc19c894d073d 0x286c14f84570852 0x43dc867105ba 0xa7c02487b8853f)))) (q (q (q (w 0x1dc43e3429f8002 0x296c36883750742 0x14fc29c89d3089e 0x1f2c28489a714d2) (w 0xc401185c9053e 0xa7e0b087ca8063 0xc6266817d0061 0x127421483d90f29)) (q (w 0xbec3b042c39436 0x1f8a161c0010586 0x10a433887650a1a 0xb0c3dc8a1b093a) (w 0xc400084ed0046 0x12740b784288587 0xb6633886291436 0x13b401182c30292))) (q (q (w 0x9c1e842c38062 0x288c12c889885f7 0xafc33087e91186 0xa9c1a6876b0f9e) (w 0x60c0b0876a861f 0xc417d430f861e 0x1a0c11742fb8586 0x142429c89a70b92)) (q (w 0x60c010875a8653 0x296a194c7cb0652 0x269c2e48765064a 0x14fc29c844f14d2) (w 0x31c55c43258a12 0x217c1e8cbef17ba 0xc943d8875f0aea 0x29a429f8539089e))))))) (q (q (q (q (q (q (w 0xc9628485c9134e 0xc941ecc1830ec9 0xb0c17d83290f96 0x1e8c26680310046) (w 0xc623688de8047 0xe7a0b2c1650a69 0x21cc1a1867f0492 0x8e01187be8493)) (q (w 0xc2c084818d0271 0x1fec271879b0587 0x42419642fb939e 0x13f411c85c512aa) (w 0x19cc31e884f10a6 0x1f2a192c4e305f6 0x8c19283298292 0x8e42e2832c864b))) (q (q (w 0x18f4427885309fa 0xb743e584e30ce6 0xc9601183250652 0x1e54196c30b178d) (w 0x273c3fd84e3031a 0x100e389813287fb 0x1a6c05f824902e2 0x273c27187fb07fa)) (q (w 0xc3dc83430aa2 0xb0a1fec3250046 0x20dc35142c389c6 0x10a412381c50896) (w 0x37c519851514e6 0x30c5c48133001e 0x154443a8735017e 0x120615387fb09c6)))) (q (q (q (w 0x68c38b8a6f0d61 0x206c282864b003a 0x12ac05f84c10986 0x1fec27187f90266) (w 0xcfc1a388e3139e 0x22c40d1881a8267 0x4434886cb0d62 0x29cc0078247038a)) (q (w 0x4cc06f81070a2a 0x6342408347067e 0x15043fd82c30f1a 0x104c3d287a7139e) (w 0x394011832507fa 0x146423085488267 0xc96339884f09fa 0x1d3c3b28c2d0f91))) (q (q (w 0x214c192836f0322 0xff601181330f96 0xf433985190a8d 0x13ac3b087cb0912) (w 0x4cc011800307fa 0x1ca42bb8b0487fb 0x68c35886bb0d92 0xb3c28582230be6)) (q (w 0x22942c788e90596 0x30e42a887650192 0x1742209c61b0686 0x1a4423782710b66) (w 0x88c0d186b10d92 0x324330858f059e 0x30e43e6876711c6 0xd0c2a884130686))))) (q (q (q (q (w 0xff6072813307fa 0x17cc4688577161d 0x30e416582cf0bde 0xdfa209c8e30aa2) (w 0x192c597420f841e 0xdfe30d85770d7e 0x29fc1fb88810abd 0x1c5c14185cb047e)) (q (w 0xee4282864b0b56 0x954209834706fe 0x3243bc87a911c6 0x1e943d3875d0c36) (w 0x394011813307fa 0x201464382528267 0x213c27e84650a5a 0x94e00187ab0f6a))) (q (q (w 0x30b43a481910649 0x1ecc3ce82530ebe 0x1eac3da885306de 0x12043c742538006) (w 0x15040c687fb065a 0x1eac2968805139e 0xfde1a187b10006 0x52c38b83d70ab9)) (q (w 0x142c11189410be6 0x2fc42c782cb059e 0x1d7c0648661114a 0x30e43d9855107ee) (w 0x1ec430d80e50686 0x8c099879d04a6 0x52e07a87ca8267 0x8a105c1750415)))) (q (q (q (w 0x4ea0a5c1330296 0x35c0c68b890fee 0x94e4e7831109c6 0x173a099c0230266) (w 0x48408d827b00be 0x17e0ba839f0746 0x173c3658469023d 0x27cc063837904f6)) (q (w 0x262402f839f0746 0x17e3b287c902ea 0x48408f80e7120d 0x1b3c063c98908d2) (w 0x9ee0ba8379191e 0x9c436780c70d95 0xd140ba827b0742 0x1d9402f87c9067a))) (q (q (w 0xc3dc814b0266 0xdfc39e405f8046 0x4ce1fd84c2818f 0x17e3d7805f0f45) (w 0xcb430a817101a1 0x138c1858109121e 0x34631489cf0ff6 0x14cc3b585a30a51)) (q (w 0x1644ea8bb88297 0xaac0d186b10d0e 0x32416582cf0be6 0x154430d80d10296) (w 0x9c63e385330432 0x138c11c8b2d0f95 0x1c4213dc6290cee 0x1dac398852908ae)))))) (q (q (q (q (q (w 0x9c43ca87e304f6 0x18a4011805f0cee 0x9c619484cd0f5e 0x286c2d18b2b0cb9) (w 0xccc428427b8cee 0x9ec2df8429042e 0x214c27e8a1b02d2 0xbcc2878c3e82d3)) (q (w 0x9ee33b84e30a82 0xaae19c81690f95 0xca4011805f04e2 0x185447a83f084e3) (w 0xc2c4878ae50a1e 0x2d458242f389c6 0x32445282cf11d2 0x1d9405ac3430aa2))) (q (q (w 0x1724299821905e6 0x8c138805f0cee 0x14c414242f38c52 0xe7401d821b1162) (w 0x2d3c3c2836f0437 0x1d9c511824902e2 0x2a7439a887504f6 0x15441798795054e)) (q (w 0xd0c02f86770b92 0x86a124c2710046 0x288c1bb88730686 0xd0c2e482a70e6a) (w 0x5e633b81788437 0xf404280910cd9 0x11640bc836f0a62 0x6343158677169e)))) (q (q (q (w 0x2d44ac858e807b 0x6cc01e87610192 0xd0c124868f0436 0x17c2e4852d04e2) (w 0x1f2a01ec0230006 0x148c3e540b58092 0x86e01e805f0046 0x926011827b00bd)) (q (w 0x10a42d280970475 0x24f433481a90c82 0x25e31486771506 0x2aac2df8335071d) (w 0x19dc25a851115d6 0xd9c04b423b8c52 0x25e14a839f06de 0x46c1f880df1699))) (q (q (w 0x17fc2d480bf0b7a 0x25c19c889b05a2 0xc0c2a786770eca 0x1e5429981a90042) (w 0x92401e805f0046 0x17e1248764807b 0x10a427f85bd1145 0xf4189805e812f)) (q (w 0x8e0118a910436 0x2cb201ecb2b1449 0x1e8a02fc6290cee 0x75431240238046) (w 0x32422088170e8e 0x9261488a468437 0x1c1c30483650316 0x159410342718cea))))) (q (q (w 0x20b40d582910c1e 0x2e2c00787fb0572 0xe1c333809f0212 0x1c1c31482710f36) (w 0x9c401141ab8046 0x1f3c09787b4850b 0x6ac14287c50fa2 0x8c0a080e50722)) (w 0x357 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,852055),(1,1843287),(2,240187571662362860725553397764),(3,1085473616692674584),(5,1013422626838839429),(6,1153027617747796020),(11,29138735931397),(12,10773267874351486959653),(14,37936842579973),(15,66498889919009148279898245),(16,100609676443681),(17,126457260539944),(18,70125999554385140944257157),(19,123155503390753),(20,9002857885867223064628),(21,8560262138234951344264),(22,436896446344929305),(23,9445872503453709426841),(24,53332488609865),(27,2089315997347170228828802908422169),(28,508963388110790697),(29,34088551882759),(30,9445872511701321785550),(32,574474001738252496559116836999),(33,1035928523971657761),(34,4990007617581981817374267178803252),(35,13825794191),(36,9335137995265496580148),(37,77380144826429519896690862),(39,9076694405056833142919),(40,950362887817560116),(47,1139544862318403799),(48,22541666271249),(49,8486403077404416065558),(50,3800358072196757004305),(52,508942495712141344),(53,9076879071883679957175),(54,16118715066326295502926085688616173577),(55,64986551926765506207555719),(57,168799661403948565330144459741396392419332),(58,65289927264466362994729108),(59,110510113611816),(61,72239811696543703319486504),(63,84121834528808),(64,8264866508682109386807),(65,110510113595432),(66,84122371432488),(68,110510650499112),(69,110511187370024),(71,633897844186700768679728521369),(75,5192905997880091110186815763906685),(76,9298285040065083605182),(77,3763383518155996602372),(78,8781569014026588004495),(79,106115154256019),(80,1753192),(82,37782769249625495042334743),(83,7674638256168252850309),(86,2072663),(87,725163660230246464),(88,15435964521),(89,15436677207),(90,8892366589652684996660),(92,279803768650377839462310125614),(93,123154966519841),(94,9224227824150619832372),(98,238718269719232517),(99,2535581006341209052566378309124102),(102,8117414157132474925108),(104,68010010277517434995310632),(105,16108011625),(107,10268876852),(108,84122639835188),(109,10000310324),(110,348491185633604363181751368900766885511221),(112,218254736023556),(113,1080947480969617481),(114,131956832010345),(117,633901169101698146527235145905),(118,70126220951341722898841734),(119,61578758774856),(120,68727664812092),(122,16980385844),(123,74356870474682381017473062),(125,1080947480969256981),(126,328785314934104084),(127,3320765254175459262470),(133,118210789040275),(135,328069590691546205291612957163634596978696),(136,132503634845736),(147,123616502397241915410391061),(148,6510272580),(149,65591014940166058457374760),(150,7969961824273397072004),(151,2515298596737557404660429396303925),(153,369339704564416521),(154,7969822190145161576488),(159,75565796294297009319764009),(160,12953264180),(161,77380587588825184271409305),(162,3320765255821773955076),(164,2072790),(165,72846082634989112474435608),(168,8117549265121833009292),(169,1139543211305787444),(173,16106840105),(176,4612122903329062166568),(178,436899746758975541),(180,1139543211977138364),(182,68725785714714),(183,9445872511701120294964),(188,1108018014585454782),(191,123709823779009),(192,508960090381033489),(194,436884902143959057),(195,1130506872912248884),(202,574473698252265853157117050920),(203,40878466845031459475914359228731555880),(210,37782510959200007860224032),(211,53331817504841),(212,95118829191208),(213,594280740356720102032320462888),(214,90718635196456),(215,138000320208948),(216,94569074032681),(217,117659958771766),(220,4021714505176212094980),(221,279805581411845898707698786324),(224,35667149065323534828773383),(227,1085491220020060320),(228,139102986444852),(229,100617059360808),(230,14905478154053499658272),(231,100616522227752),(232,127005875298344),(233,4058752127205888040982),(234,105562780213273),(235,12214345791),(236,77380144857960215316136109),(237,1035923583015108649),(239,864792845494951977),(240,2515298596737335935640205418471456),(241,132506655138011),(243,68725651152941),(251,128104313167912),(252,8486515689937706418228),(253,128105521225768),(254,2292152472783895260875244884631598),(255,8560118009300832780328),(256,8560081975006121230376),(257,72846340961482984128086209),(258,8560118009300832550952),(259,8560118009300698333224),(260,2662693),(261,4362526745),(262,47832447000596),(263,2361467000100808409132),(265,6789185540578301345832),(266,9224453027223007879351),(269,42540184482962838715406552446999633945),(270,508963937866719277),(271,32946549349754469469339697),(275,1015895),(277,18776663928321117592314124711709687812),(279,1035937875659374689),(281,7084234324778437484566),(283,139104395911232),(284,9445836474106330669256),(285,72846082653021105854865590),(286,76473634974207928319148221),(288,34155475169369098644045873),(289,4353710854812276760623),(292,77378373745326615963107368),(293,61026586763311),(294,292187097019033137788999819302),(295,348490022376449988908155027590536629526550),(296,3025590298257861427204),(297,1013428123926429736),(298,68723436593172),(300,292763115857379348),(302,106115154231348),(304,7047444454062500708488),(306,16040190086),(311,170159794620026805798817238171991186817049),(312,139101174177832),(314,1008889885857587221),(317,8892366595151787262105),(321,2292179711696996158189207577559084),(323,31435023117832311015792677),(324,869296994543566888),(325,132503030849576),(326,4612194978516494114869),(327,1085473625686343855),(328,106114751766568),(329,97318390079528),(333,106114751537192),(334,132504104607784),(335,9297595898051288277032),(336,8855301943827497320489),(337,117659958837302),(341,1085491219683835965),(344,9445818460258180800552),(345,12282388532),(346,12550823988),(347,5192920853160968250519298239725620),(348,828762948294066216),(350,1153045214095065241),(351,1134990677303009301),(352,1153058959735447742),(353,8302003207704765595688),(354,240188478024654652073356656680),(358,8892235973168259457064),(360,846777896022474804),(361,9002857885867223318580),(362,9002857885867223187508),(363,13423018081),(364,76473450457215499285102644),(365,101166680678452),(367,508960088569339929),(369,34088551759894),(371,2535593388461279037014535565393924),(373,531470389453570070),(374,55011733039563781911879734),(375,9334975827191507599500),(376,968382783818195111),(378,855785096552431766),(380,37480869840628659886923781),(381,76170628638912848150839336),(382,9076653868809882615860),(383,1103486374659940518),(384,106115288719412),(385,101717106917416),(386,101717107744820),(387,106115288719400),(389,101717107744808),(390,106115287646248),(391,623991298642706583036082167848),(392,101715093651496),(394,9445768912415271485630),(395,833265996822650921),(396,864792845495762985),(399,531458295094239254),(400,633898146381262179791556444201),(401,12953575478),(402,9335133491666540486816),(403,8892321549808993599661),(404,1753212),(405,123709756547255),(407,1126020866947776659),(408,7932969250889076621465),(411,70126220906306276448321672),(420,2361457992901419450412),(421,139103724904623),(422,563003284097769504),(423,968374536742576180),(424,531460493849042969),(425,71939646596753318401589398),(426,12685000756),(427,139100905914420),(428,16980091054),(429,106115557072948),(430,12953559092),(431,9335160492920587583540),(433,9076811512392852299977),(436,1139511322648936488),(437,16980090932),(447,309519165813135863527781146644),(448,1153060605714128948),(449,12953575596),(450,9076667382909312073768),(459,53332488675393),(461,544759510679549847462317564044),(466,636359517689497831742335156357),(467,1013428127551463577),(469,81917307691044),(471,8892375605649107067056),(475,8486470661089399333011),(476,27808171872003882517594137),(477,596756620472116792888850251817),(478,342312608973602825),(481,13423386789),(482,15435898921),(484,1139511871801598004),(487,132506789158952),(488,37783064343496824111439893),(490,30240126869509),(492,83569393803297),(493,807162900397201507375384698886),(494,9076694401206528942132),(496,12952436760),(498,7933005284631884513425),(501,980482667253390441907690766409),(503,1040455223410835657),(508,563000534983155748),(513,534838459649439157994536755253),(514,9445818463005751959728),(515,986406529921523862),(516,139103321989303),(517,972861642219069573),(519,77379554359468629777588276),(520,8523364150336397279385),(521,2535593388461684914926502661128212),(522,72845750530553640209555496),(523,123709555318929),(524,17181425775),(525,68726725247027),(526,633899657944387578000385171496),(527,869295345343078550),(528,224306412503116),(534,3394565744015475679252),(535,1153045214162190489),(536,6383294108466945335348),(537,68727664648261),(539,7121298999747529801873),(541,16980123831),(542,35665599322618872151064580),(547,828757999954894900),(548,35667148849124362691092516),(550,16979066934),(552,508966138500735024),(553,247720521641435143),(554,828746454143213701),(555,9445872496855968383158),(556,140753663090860),(557,37781809897345815706386436),(558,4575080795294830878764),(559,1139543211305869501),(561,53332152852505),(563,77380329293858161826365480),(570,563009333559304245),(571,307043285918933461223734624300),(575,1139534415548571849),(578,831929559901807477600748306448),(579,140754468790479),(581,132505782591689),(584,123709689569425),(585,855785096551489559),(586,77380587633872727162069193),(592,1013430876934578321),(593,8389271629),(595,1153045214095024288),(601,7637744768020833730696),(604,1040450275608486089),(612,8117414164280642846865),(613,1139544862318452929),(615,40135865606161),(617,1139511872741122100),(619,118761685827734),(622,68725986967572),(627,22541666271237),(632,53332488675353),(633,37783101318059662709833774),(634,6376087572),(635,1076490610653593680),(636,7933005276386017091720),(637,8486515702033475444889),(638,139104194666711),(641,68725987041312),(647,9445818456959042052249),(649,53330005368857),(650,30240126844950),(653,53332622893088),(654,7933005276386017091636),(655,2292169807571370176393482675994628),(660,139104060448983),(661,139103724904655),(663,4612217497064990793783),(667,391858251249393671),(669,508960090381475872),(670,8117414157132810461236),(672,8486515704233505390745),(674,35737819283481),(677,3837386676579804168214),(678,123708011053128),(679,968374534258720808),(680,4026966021),(683,1824011181775077452),(684,72846303856306410151280680),(685,797199263834374224),(691,5111786259963262684464281174728857),(692,77378373754336014173110312),(694,8560329705973257527336),(695,1044962121573064887),(698,20771459321537581091506372237920403521),(700,34088551882790),(701,1153054010859249865),(703,68726725287956),(706,4169292949822187552793),(709,132506789404712),(710,128108608430120),(711,563009331411722260),(713,9076653835821245063238),(714,131957033336873),(719,6936804518167793008680),(723,1153060606586601646),(724,17181876462),(725,4612104896077579534380),(730,7084234324778437500981),(731,4132561606655657492524),(733,139104395567156),(739,5192891137763694992189071203688488),(746,75566387090065758589608086),(747,9335160519309470924852),(748,77380513806356338425209040),(749,633897844149807280532712071321),(752,1153052360920580246),(754,5645374791625587884087),(755,70125113953016125653721128),(756,139101979811892),(763,35737819324441),(764,76170812957734247787380777),(769,9445813947860111515798),(771,950363987329343654),(772,1153027619291340840),(779,9335088364399861604393),(780,16980549684),(782,1130504672546816052),(785,968380035038740532),(790,17281444704722641977908873823422398468),(791,35893517101965026810166544732173402152),(792,7932924208294592192552),(794,562985691106377760),(796,869299742516346920),(797,139104395698359),(799,1013428127752855750),(802,328789163828887559),(811,1153052360920645836),(814,1153060608667254972),(816,35738087759897),(819,968380035038765096),(821,17181819070),(832,1044962122311327951),(836,255033179546553311831286497284),(837,77378373745322215969554472),(838,218254266122244),(839,126458938441830),(840,213858904293420),(841,222652312633348),(842,224851335888900),(843,73752998410183410258919596),(844,69823399051995723915796630),(845,562985691240636436),(846,123615321494837635043082244),(847,4381498184319708211448209474748469),(848,70126220789195642498285734),(851,139104597319854),(852,1819489987679658030),(853,9445746394417134690464),(854,307044795415910930987654357014),(857,8818399452329718177942),(858,3252517),(859,1040437629077045288),(860,1139543212782575799),(861,3350821),(862,1022420481855356980),(864,4353895502397200211990),(865,1153056760040767660),(866,1153060608331456695),(867,1139543212447031489),(869,217707194990636),(870,309519165997400627436425879556),(871,222105241501740),(872,224854020571180),(873,33852284393686771224117264),(874,968387732090044559),(877,906206264896267624863316426793),(878,4575080794195117850668),(880,869296436532379672),(882,53330005139476),(884,3252549),(885,9335065917326264549400),(886,160950643255229123010412724228),(888,139103724642493),(889,1153045214162165920),(890,1080973873946370102),(892,222657145061452),(893,26643054691),(894,217709342736460),(895,27381252195),(896,68010120926460533521105029),(897,4169401049959085973511),(898,819738698689454101),(899,106115288473640),(900,8892199942722308931744),(901,3318097),(902,10200981525),(903,9445818439364641030297),(905,83017490423861),(906,42540427849602116177448944234031120409),(907,34156250045217882449068076),(908,562979093835259945),(909,990895282383364229),(910,13422633001),(911,18135842856281024290144260),(913,37481054127915516148523028),(915,14647129168576954933254),(917,35667370430758767011749929),(918,1040455223679312073),(921,2535581007850779731441294495596550),(922,32989040254996),(923,828762948696899734),(924,1085491219684073617),(925,9445746381770670088244),(926,414374051570679814),(928,463901001410486280),(929,137454926880940),(939,37222765380158941023280742131372138549),(940,8560329699926144762006),(950,7969961814929762992278),(951,463904850171043881),(952,468430989786751023),(953,309504657116664303963546468356),(954,139100570148916),(955,74356907868122870344523828),(956,16980385856),(957,328798508603834385),(958,42540427933790804778581710232823988384),(959,77380107928443271549296793),(960,4169428067157797052452),(961,1153054010859167937),(963,633890284230819019452202803241),(964,1080990367291875392),(1001,35738154885152),(1002,9445746381771072995502),(1003,463924093772251215),(1005,348489191548199489154535333897286492471469),(1006,609131486839699677072982196359),(1007,68726725247044),(1008,110511187443849),(1009,32989040255001),(1010,9297807599670575685657),(1012,29139205824534),(1013,62126769496081),(1014,1071984270166614182),(1015,65289410570967669760229522),(1017,17181819091),(1018,531458844581601302),(1020,118761685926038),(1021,84122438541352),(1022,4362461201),(1023,1080995317645107374),(1024,68725986730009),(1028,833201119059836952),(1029,8523364151435908800665),(1030,1153060609204256956),(1032,1085495069048840375),(1033,8302003217603390611639),(1035,1153054010859290769),(1036,463909248217456662),(1037,30240126828564),(1038,14610384306913283522592),(1040,3320765255823988736044),(1041,1126032410477519020),(1042,574474001627545014367587459225),(1043,968384434159108228),(1046,855785096552530070),(1048,1153060609606778932),(1049,17531453724441157293981700),(1050,105007722922016),(1053,105015844151461),(1054,139103321989175),(1057,7932955736241568268441),(1058,12819292332),(1059,1639371844329447468),(1061,1153060607592603709),(1062,68010121106634758943932566),(1063,9335133491666540486862),(1065,139103322169534),(1066,37387422310420),(1067,1139544861982818492),(1068,118207768879236),(1069,37781182613461273590161429),(1074,6493974569610265034885),(1075,7969822186295728988181),(1076,7969822190145161461893),(1078,140754468913390),(1079,900803498021822473),(1080,4612240023311276949550),(1082,32989040255012),(1083,3320765255824928448516),(1084,531458844581601318),(1087,562985691710398512),(1089,76473634987712128990503090),(1091,9445602264932790042685),(1095,16845750444),(1096,4612194960922965811241),(1097,1013428677173125280),(1098,563000535318700052),(1099,83015275585556),(1102,4361215774716056541024262223462453),(1103,4169401049959085973512),(1104,30240126828569),(1105,633899657944423615042935562332),(1106,563000535318700057),(1110,139101174472756),(1111,68725651431484),(1112,218256615055366),(1113,37386952409108),(1117,6174179347),(1118,132505581133996),(1119,53332488618047),(1120,292185285143062833427497926660),(1124,563000534983155732),(1125,68725651243028),(1126,62870046267194771252543621),(1127,531460493849042982),(1128,563017031214342189),(1130,1040449724912705686),(1131,1153045213624377377),(1132,9445818464106941358256),(1133,3837251556495415623705),(1134,2324537475457372700676),(1136,7933005276386017091719),(1137,68727060668489),(1138,1108005919353659590),(1140,563017579627978772),(1141,1126023616330735799),(1144,218255809839129),(1145,9445746381770670342318),(1147,27808614634409443637919769),(1149,1085473625417711668),(1151,9445818456959042052256),(1152,132504104656948),(1154,1837530776884445216),(1156,328791912607850518),(1157,53329870921750),(1159,1013428127752708249),(1162,25087350827038277195972612),(1163,563012082338611273),(1164,74356059178275094828253334),(1165,81915294171144),(1166,6308945942),(1167,1022420481855488052),(1168,7584014377),(1171,9076874545743393079471),(1173,9076622339214444511284),(1176,132506654875825),(1177,828762948294066228),(1181,83566574960660),(1182,1153056760711856300),(1186,35738154770449),(1187,4612194960923569856553),(1188,16107765865),(1192,6493974569610130817105),(1195,4169432588350818648072),(1197,31131979875570177766735876),(1199,752158315597078564),(1200,106115355779217),(1201,69823804979442337566736519),(1203,531454995955236889),(1205,1040450275608510671),(1206,508942496047636512),(1207,531458844581601305),(1208,64986477977637079157751860),(1209,309518863138819477317527896084),(1213,121508518387858),(1214,531458844581371923),(1215,88514377228308),(1216,6510157849),(1219,6510305312),(1220,2147688467),(1221,9445602263833278414911),(1222,328789163828871193),(1223,1013430876867469457),(1224,30238717452308),(1226,132505581109372),(1227,35738288988177),(1229,7674750854956036792453),(1230,139104731275454),(1231,2398292926556363030553),(1232,65893984345899656381866117),(1233,563003282486984729),(1234,62128917159968),(1235,68725986926624),(1237,68725986951200),(1238,68725651234869),(1239,37781330146876518817857561),(1241,137454927143102),(1243,4132561614353581309996),(1247,35665710034617308832768041),(1249,139104396099799),(1250,968389382095954073),(1251,139104395911358),(1252,106115153920052),(1253,118209782145156),(1254,138553499295951),(1255,123709487784083),(1256,68725987065888),(1257,68725651284027),(1259,1135039613288546406),(1260,22542136057861),(1263,35737819226129),(1264,1085494518219350166),(1265,1153053461439013079),(1266,141295566585920),(1267,132506654875838),(1268,1085494518957662409),(1269,74357203016034098152145046),(1270,137455128600769),(1272,108312969494662),(1273,68723839295520),(1276,463906499438387222),(1277,62128917282833),(1278,968375087236694163),(1280,563003285104500761),(1281,11953918051761269571653),(1282,4169324478868675223593),(1283,1135007168165814326),(1284,981902929958609095),(1286,8892402627247341117606),(1287,563012080190726176),(1290,972895730502393991),(1291,1040450275608043652),(1292,8117490733720645304465),(1293,139104395911375),(1295,3837386676580274069545),(1296,968384431072133265),(1297,463906499438460975),(1300,53331683303456),(1301,53331616145440),(1302,609123927916993239555825434662),(1303,563017030878896181),(1305,123708816695429),(1306,120411020517526),(1307,6510272567),(1308,1071961177268347046),(1310,1139541563112169662),(1312,7969822190145161535621),(1314,224853684822022),(1316,9445818460806728720560),(1317,74356981655105213906362518),(1323,62871743399174749788635270),(1324,1085494518890438832),(1325,15053106175678301700140),(1327,10000318516),(1328,309519165407194892369003905065),(1329,68010194889072815779676184),(1330,1153022671958982828),(1331,8523409190181364228249),(1332,563000535318634528),(1333,563011532582477849),(1334,554003234286264358),(1337,34088551882774),(1338,62128917299217),(1339,9445818456959310553289),(1340,8855509139100525920446),(1341,132506252435601),(1342,140754267545831),(1343,4353900032386247565359),(1344,8302025743298712903840),(1345,132506252337342),(1346,139104060408001),(1347,7933005281335832928409),(1348,468412297619251205),(1351,9445201396730083860521),(1352,1843414),(1353,6510272532),(1354,140751918489755),(1356,53330676531248),(1357,53330676473904),(1359,563003283762225177),(1361,4501537032622733451317),(1363,13429734148748377161748),(1365,120960977617050),(1369,116006866133012),(1370,4169459613797343305769),(1371,1040449724912705683),(1372,4132561604457372418052),(1373,128108541313065),(1374,37783064370518422949650485),(1376,1108005919353659542),(1378,37782252641724884092043308),(1379,6530656369331193782345),(1381,1153045214162174105),(1383,27808614616392296013668358),(1386,8523251547150365376678),(1391,68725986852924),(1393,120411020517574),(1394,1013428126947401881),(1395,563000534513369133),(1396,131957436235919),(1397,140753462059223),(1399,963855542610223238),(1401,184665178586120209),(1402,139103724642494),(1403,139104396042430),(1404,1130538760830238870),(1405,9076870059187202670742),(1407,531454995955261447),(1408,8265006136213476442129),(1409,7933005263191407755399),(1412,1824011181573611552),(1413,9445602264933327044669),(1419,562987890935029813),(1421,224306882388046),(1422,139104731644129),(1429,139103322218702),(1432,120410953269398),(1436,68727664689229),(1446,118211594469526),(1447,1153054010859167904),(1465,3320765255823652986886),(1466,21762140573662811898560516),(1469,16980353230),(1471,7121303483549437304856),(1472,118761685704851),(1476,7969961801733610045575),(1478,18135842874295424141901830),(1484,64987179116064012466552977),(1485,1918569482702643314692),(1490,68725987065921),(1492,9076870068535266394247),(1498,463904850170945561),(1500,29138736037896),(1505,6789122479188201242757),(1508,10268876934),(1514,70125630574459423940616337),(1518,8389492827),(1524,563003284097769497),(1526,68723436593188),(1527,8389353540),(1531,508942496182009897),(1534,17181818943),(1537,563012080190865453),(1538,508967238012370989),(1539,4501284810151336255514),(1546,35667149065322985744359456),(1549,50582433988613),(1555,855784546461073558),(1564,8389353532),(1568,15101305038),(1575,68726725025851),(1581,468400752277233669),(1590,508966138500735047),(1592,292763115857453076),(1597,1783487578738401321),(1598,1085491219885859022),(1600,1639378441399410732),(1601,217711691669582),(1602,824256599887757462),(1607,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42400787fb1785 0x62c3838667013e 0x2b9c19f86d0850b 0x17cc2f585b10ca2) (w 0x100401a85610ac6 0x1bf4210872707a6 0x245c47180310a42 0x1e4c3cc850908fa)) (q (w 0xd60a082850c36 0x1e5a14ac2850f1d 0x39414a8035050a 0x3e40e2854a806b) (w 0x1ccc1f5428587a6 0x30e439a80c31162 0xa343df4295854e 0x70c46042f38282))) (q (q (w 0x296c19f86cf034e 0x32c5228b8d0d26 0xc4573873d0186 0xbcc15387c30a12) (w 0x3940a0861f050a 0x2344a841a7806a 0x40c539800f117e 0x214037813101be)) (q (w 0x62c4fd87490536 0x1eb43e485090bca 0x1be0a080350e0e 0x69c3e0828d0f99) (w 0x5040d5803500de 0x10ec3b540358046 0x10ec3da406f9302 0x8c3ca87bf00de)))) (q (q (q (w 0x4bc071406f806a 0x3a435688a0810b 0xa9c04287630fc6 0x26043df40858c3e) (w 0x2161c8808507c2 0x1fa4418871516f5 0x5dc33a863d01d2 0x2143d687b50ebe)) (q (w 0x1f02042c0e5098e 0x1bc04280e3845e 0x1be01a84ed0046 0xb42042c8010ec9) (w 0x26043b2412f94be 0x261c01b41318f7e 0x5dc29d853f134e 0x1eb43e4875f0a12))) (q (q (w 0xd403780e30262 0x19e414e8608806b 0x81a037c023006a 0x1072071c2b9032e) (w 0x18a43b5875b08be 0xb643e541318cf2 0x4c64c08130832f 0x65c0d3c5130ec9)) (q (w 0x26443c741318262 0xb640648177083a 0x4c43da875f08be 0xc52098c6790c52) (w 0x1d920cbc6790646 0x4c40cb85c914d6 0x8c01a806f09da 0x1bac3b540358f7e))))) (q (q (q (q (w 0xe443bc879a80df 0x65e183806a8263 0x1d6a0d5c6290262 0x8be1c8880900d6) (w 0x5fc38b846b0b95 0xee427f85050c96 0x238c209834706fe 0x32412a861b0f32)) (q (w 0x1e5a16cc629032e 0x6ac11782d9032e 0x19ec3bf80e50c52 0xd7412483b48357) (w 0x8be186867b0326 0x187c03941ab8356 0xbe445087e3054e 0x1cec3f240738ed6))) (q (q (w 0x1f443b58073061a 0x20f433d877f0722 0x190c148828880e7 0x1312124c6690762) (w 0x22c400e837f0b56 0x3cc0e186cb0d1a 0x9241b787f510f2 0xa5419c8347067e)) (q (w 0x1da44718767050a 0x70e33d81930c3e 0x926124836f12dd 0x1f8c064833912fe) (w 0x187c33d81c3050b 0x18a40d58073045e 0xd433d877f01ca 0x64c12440738046)))) (q (q (q (w 0x65c3c787e30672 0x1d7c30d822f0cf6 0x18a43bf80730f62 0x1ce01a80230cf6) (w 0x1f52072c45f02d1 0xa7433d8795070e 0xd403988bd0422 0x13ec3b240738046)) (q (w 0x18a4039861f050a 0x1ce01180350cf6 0xd4039822f0045 0xd62d689b28047) (w 0x255c00a80131035 0x183426a4013803a 0x65e0c5886880e7 0x8e01180b30f71))) (q (q (w 0x286c22b84950851 0x3a059c63d0ce2 0x1d406780d50c5e 0x6ae01184e50616) (w 0x35409641c38f2a 0x1394091812d819e 0x48c38981368247 0x3012124c4f909ca)) (q (w 0xa264d988210b5a 0x29cc1b7837d06f6 0x18f4091813701be 0x149c24185090f52) (w 0x1d1c4d2898713f6 0x5c427287a7015e 0x924057c4f90312 0x269405c839e8247)))))) (q (q (q (q (q (w 0x4b205cc377130e 0x1ea092c4e5024a 0x26cc23585ad0ab6 0x2f52096c3df14ae) (w 0x10a44d0848d03f6 0x234177812d15c6 0x2c0c31e84e50116 0x37c44e412d8206)) (q (w 0x48c1bb8a73024a 0x8c0e182dd0116 0x141c293828883f7 0x2c042418a750a02) (w 0x8c31e812d0e8e 0x22c445d412d8f4e 0x142457386cb0d12 0x714008812d0f52))) (q (q (w 0x3c1b7837d06f6 0x37c0818a730a2a 0x7ec092889d1606 0x70c09182a705ba) (w 0x2e2096c0230116 0x7ee0b882a71446 0x13142618c150589 0x1b2c34988b1003a)) (q (w 0xe7c079833b0d52 0xddc0c28a730076 0x187c51181fb0ea6 0x6243d18171054e) (w 0x227200ec1c3025a 0x1e9416e812d8e26 0x5c403480b8830b 0x1e943e68125030a)))) (q (q (q (w 0x8c0458123003a 0x494470401d8386 0x1f0c04087571792 0x8c272801d0f42) (w 0x2ca00ec1c305ba 0xeac34f40818c52 0x6d410080df033a 0xddc467826714e6)) (q (w 0x187c16e808b1536 0x22c440d40b389ca 0x80419d819d0d96 0x9e401d839f036a) (w 0x2a6c1bb88cf04ce 0x2cc0b881890eaa 0x22c0b087cf1446 0x25ca059c2a70c3e))) (q (q (w 0x2dca05cc2a715ce 0x14e44c380f9089e 0x1a7c0b889a70a7e 0x30c065868901be) (w 0x2b9c19f80b9017e 0x1ea43d28509157a 0x13941fa80810166 0xf3c2e482a705ba)) (q (w 0x1efc00e81c30046 0x20414f87a2803b 0x70c00e80d305ba 0x28a200ec7bf0046) (w 0x9041d140b388e2 0x7341bc837303fa 0x261c4d280b30df2 0x2dd43fe86ce81f3))))) (q (q (q (q (w 0x96407380170d26 0x19843f489890242 0x3e43b480fb0247 0x6161fa8027024b) (w 0x48437e801701c1 0x5dc4c380b3134a 0x3863ae80c90466 0x7401181850f4e)) (q (w 0x168c22c41858f7e 0x19c450d8b7b0cba 0x1d6c3b581c38c76 0x7340648122839b) (w 0x1e8c1fa8027069a 0x7401181850f7e 0x4960be81248247 0x49416e8081061d))) (q (q (w 0x142405c408187ea 0x8c04085b4824b 0x1e841a887628103 0x74091861f0102) (w 0x2063398142803b 0xbec1a180d10f29 0x19dc21740d18102 0x13840688123893e)) (q (w 0x1d5406f8a2081a3 0x1f441bb87eb14e6 0x4b20a1c0810d36 0x50c05f82dd031a) (w 0x74270812301a2 0x146423f40d18046 0xefc10481a2825b 0xb3c42a850b0446)))) (q (q (q (w 0xd0c452858f0aa2 0xfd43b287cb0192 0x19dc2bd412d825a 0x74068812c8287) (w 0x12c405b40d18046 0x209c09e80110d12 0x2b044728aab01be 0x18a45408429096a)) (q (w 0xd8a05bc2a709c2 0x13fc62084c10956 0x9541a380b7025b 0x138444986290e6a) (w 0x320c6368592816f 0x22c4468859b15ce 0xdbc1bd81c50d12 0x227406f8a730a2a))) (q (q (w 0x2dc05f80c30196 0x634161878d054e 0x1e243d380810f52 0x273c04587a50c52) (w 0x8c00e84e10246 0x75408d40b781a2 0x2a042148ac101be 0x138444986290942)) (q (w 0x3c00882508247 0xfd43c68a151702 0x37c3fc84ab1322 0x48408d898900a6) (w 0x1284091874702e2 0x3242708629025a 0x8c06880b70eba 0x5f407c401d803a))))))) (q (q (q (q (q (q (w 0x2de06980a080a7 0x11d43eb843510ed 0x89c25680ef0252 0xd0c19440d18f72) (w 0x17241fa80d081f3 0x1efc3e380f90aa2 0x34600e8023016e 0x342091c4b11545)) (q (w 0x763d1801d1522 0x1dd42cf8045001d 0x11618880d706d6 0xbdc01481cb06ad) (w 0xda439b88451396 0x186431482b30606 0x1f2c00e879501a3 0xce40d4812e827b))) (q (q (w 0x142429c81a514ca 0x1efc01083030566 0x191c34287950a9e 0x4be2e4801d027a) (w 0x3463e880d10f31 0x34209ec3811105 0x2d6097801d016a 0x113c25185210ae9)) (q (w 0x1424010853f0a72 0x6163e1879901a3 0x40c0ca81ad001d 0x4da083c311020e) (w 0xc440cac10701ae 0x15d20d1c08b09ca 0x128c534842d07a2 0xbb40c189d1089e)))) (q (q (q (w 0x1e4c50381a30eb6 0xaa0d1c64707ea 0x22c272807507ba 0x1efa015c3030c52) (w 0x6141e781a301a2 0x4bc00e8023016a 0x27cc227826e80eb 0x26ac4e889a7130e)) (q (w 0xac01087cf0ece 0x1f343cb83cf0092 0x8c1fa80750f82 0x1d63d1812f003a) (w 0x8c27280450f95 0x1d92022c629003a 0x1d402280b58416 0x283c3688904808b))) (q (q (w 0xc4428e817100d2 0x2fba068c50913a6 0x113c37488211406 0x14e4507853f103a) (w 0x14244e98069134a 0x3441fa806987b2 0x7401180450f7e 0x1243e4404580ea)) (q (w 0x13d44db40d18f96 0x14fc534857f089e 0x5c405f89a70a72 0xc440838139026e) (w 0x142416e808b09ca 0x82c3e483cf0eca 0x8c02287bf01a2 0x2843d18075003a))))) (q (q (q (q (w 0x18a43bb8ae4808b 0x1d92068c79500eb 0x41e00e804504a6 0x4be282864b0505) (w 0x2f742288ac50ba5 0x1d0c4938354826f 0x297c16d861d05a2 0x2e0400781ad0566)) (q (w 0x18a43ca854f0606 0x8c083820b09c2 0x2843d1801d008a 0x112083c0d3008b) (w 0xac0ca40b18162 0x1d9404584e50622 0x7401180450ae6 0x1e5453587be8057))) (q (q (w 0x149c01b41858f96 0x269c4c38ba51402 0x1efc3e587c70a12 0xfd402481850042) (w 0x7402280b101a6 0x1372015c02b0046 0x1e8a01bc509115e 0x50c069402b8056)) (q (w 0xae0158023008a 0x4a4549801b0009 0x1efc3ca87b901de 0x24ca002c5c907ea) (w 0xc0c315892b0426 0x111c14582068093 0x414080800f035a 0x126181808b0092)))) (q (q (q (w 0xbdc05e81cf15dd 0x6a442282b91046 0x10b405f818705a2 0x26ac0d2844f0672) (w 0x1424024876513a2 0xacc18180210f7e 0x5243e580050c56 0x1142b9801d0046)) (q (w 0x2a443d181070056 0x216409a40058056 0x1c1c045818b032e 0x1ee4011800509ca) (w 0x1daa00ec0d30002 0x261c0a2402b82ee 0x1160bb87e90166 0x743ca81a70f7d))) (q (q (w 0x1262b980a0803b 0x1ee4058c193094d 0x8c00e867b0006 0xa6c21b401d800a) (w 0x3be21d87ca817b 0x60419c80bd0e9d 0xe1c0778509153e 0x6ac3df8765060e)) (q (w 0x3be00e80050f92 0x19ec40983df0b8d 0x74002802301de 0x81a00ec0d30142) (w 0x1e5a044c29b0112 0x1df2069c61b0c3e 0x22b430c835f029a 0x19d431e85e90392)))))) (q (q (q (q (q (w 0xe0c05e40ef8c52 0xb443a781058352 0x6043ca86e5017e 0xc341ae87cb0a12) (w 0x1400e87c907c2 0x7418680ef0f7e 0x36c16840ef800a 0x3bc1c28623035a)) (q (w 0x18a4002801d061a 0x76002801d045e 0x2da06dc2210ca9 0x124c08d401d803a) (w 0x219c17440b78596 0x8140ce81b51036 0xa9c04584e5040e 0x34c14e83cf0eca))) (q (q (w 0x34c383876481a7 0x1400e80230f2a 0x3be304875a81a7 0x1d8c5bf8b0b1579) (w 0x41e3dc82270c12 0x41c3838a370ec5 0xfd406987b901de 0x19e414e80230b92)) (q (w 0x772069c005003a 0xa3c10381ff00ee 0x8da03bc29d079e 0x4943e540ef8722) (w 0x3242e483f501de 0x7401187950f7e 0x6ca077c0d3000a 0x3bc3dc8463041a)))) (q (q (q (w 0x38a069c0d30192 0x18ac045809f0212 0xa741e78765060e 0x8c4095841481c7) (w 0x22c04f820713e2 0xe1c1d982cd079e 0x1d94183829d0cf2 0xf3c52480e307e6)) (q (w 0x18ac20e8023059a 0x34c00e829d0cf2 0x32405b409f800a 0xecc19c8171013e) (w 0x18ac1c38307083a 0x7433c829d01a6 0x8c1fa854d000a 0x27e002801d0b92))) (q (q (w 0xa742b4863900ed 0x17244e4830d0cf2 0x22b433c82b680ef 0xf3c14e807706b6) (w 0x8c002801d013e 0x1f2402987a2800b 0x3a4062401d8f7e 0xa8a011c09b054e)) (q (w 0x252405040778dea 0x1efc02987c8813f 0x3165f48328816f 0x100a017c673005d) (w 0x1fec3ca818d01aa 0x1d944e784e3142e 0x1e52069c01d000a 0x1ee43d180d30bee))))) (q (q (q (q (w 0x8aa069c01d0006 0x48408d825900b2 0x16606481751312 0x42418587fb0271) (w 0x1d940c689cf09c6 0x424185876c81c7 0x1ec06e40ef89c6 0x64404882930852)) (q (w 0x21143a786c50b4e 0x14ac1a58b2b0716 0x19cc31e885309fa 0x16203dc1d101de) (w 0x1ec3e583430aa2 0x1407180c90ef6 0x1ebc3e4801d01a6 0x7400187b90f46))) (q (q (w 0x22c272833680b3 0x1d9403dc3e30b1a 0x48400b809a81a7 0x3243ca87bf0306) (w 0x1d6200bc55501a6 0x9c3b280c9112e 0x1ec2c6801703a2 0x5e00280590f46)) (q (w 0x14dc06180cb0371 0x12b4549812908ea 0x1efc3ca87b9044e 0x9e00b805907ea) (w 0x81411488450d41 0x1634045830b0bce 0x164013876503a2 0x3143df4027800a)))) (q (q (q (w 0x5e3d18017004e 0x9425b8041001d 0x1cb41f183ef09ae 0x1642c687b909c2) (w 0x5e00b8003000a 0x960e887ed0c61 0x9e2dc89c30f95 0x5843df4041800a)) (q (w 0x1e54012876480b3 0x162c2dc804100b2 0x2032012c005002e 0x189c33886b9047a) (w 0x17f43e580418b72 0x189c3ca81d10ad6 0x1554011858b0b72 0x8c5f487be8047))) (q (q (w 0x1e8c0028017004a 0x2094571848a8047 0x16e4506858b09ca 0x964f4861107c6) (w 0xe2c3fd81110ab1 0xc2c1a98ad50202 0x16e42c581d10fda 0x142444a87950e1a)) (q (w 0x1efc02c8329000a 0x1e8c01180170652 0x17643408c7c8047 0x78c33b8a7d0c16) (w 0x162c0118a9100b3 0x1d9200bc005002e 0xcc417a80df1216 0x1e541c3830703a2)))))))) (q (q (q (q (q (q (q (w 0x2f2011c017000a 0x5cc3a682cb0672 0x1d8c13a80df0236 0x1adc19882f5054a) (w 0x1e4c1c3830703a2 0x8e00b80050046 0x28f41d685ad158d 0x147a045c6750de2)) (q (w 0x782009c01308fa 0x187c174857902c6 0x3cc009409b854e 0xdbc2bc803b14e6) (w 0x1da407d86e48027 0x1554009808a8077 0x8c00287cb0b02 0x22e3e480170e0e))) (q (q (w 0x142aa801315e9 0x8c3e58581002e 0x4e011808b0076 0x1ed428982710ebd) (w 0x4e01180170026 0x4c011828d0f91 0x15b2009c7bf0f5e 0x1e54011c6b70c26)) (q (w 0x5c009858d07c6 0x4c03d81a7000a 0x5ac29c4013800a 0x4c3df403b82c6) (w 0x8c02680ec8027 0xc1c0e8838705ea 0x1dc02486b70c26 0x812024c017000a)))) (q (q (q (w 0x3c34b80830522 0xaec3f683e70b86 0x8c17f86070c26 0xe1c18381d10d6e) (w 0x14024858d0f2a 0x1ee2011c013002e 0x8c3df8049946e 0x2bac10140138026)) (q (w 0x27b2011c5b90cf2 0x1f2c284864d0c66 0x1efc2ee86c70b2e 0xa7433c85b90b16) (w 0x4e00b80050026 0x19ec158807b011d 0x1adc30788ea809b 0x20e1c8844c80ef))) (q (q (w 0x4c54880770f29 0x1d9203bc005002e 0x19ec03b861f050a 0x4c548804d0c4e) (w 0x3a009c005002e 0xad40d481f712c6 0x1dd41e4859f0d7a 0xc441b580d709a6)) (q (w 0x85c2e18ba8802f 0x1af415a81a9001e 0x134c3ba83c90b3e 0xc44313836b01ae) (w 0x3c16d8844809b 0x7444fe854f15aa 0x143ca82b30606 0x5bc32b40778026))))) (q (q (q (q (w 0x1f2a045ca1b0ce2 0x5e0028013002e 0x5c00280130099 0xb7c3b240178f96) (w 0x1e8c3e48077002e 0x5f429f40178f7e 0x1f2428487af08fa 0x1ec03487c8809b)) (q (w 0x1e8c002804d07ea 0x5e3df801700ee 0x1362dc808b0f95 0x106c12140698c4e) (w 0x269c534821f0d9e 0x261c54d8b091456 0x274c3d7817d06ee 0x29aa03dc5090c3e))) (q (q (w 0x943b2408b8b92 0x1e8c034808b00f6 0x1400b80770026 0x9619480178f7e) (w 0x5c28483970f71 0x5e3df87a3004a 0x1f2a012c2b30d6d 0x50416b40698392)) (q (w 0x1a203dc013002e 0x414044406989fe 0xc343aa835d0113 0x5c444b8b308117) (w 0x1df42438429017e 0x17a4456861906be 0x60404586750c7a 0xc3431383e100d2)))) (q (q (q (w 0x141f1858d0026 0x1a600b807b0f92 0x47c47b806d05d5 0x262429d853f0236) (w 0x1d940bb898701d2 0x1a428487950c3e 0x50403d83f50f92 0x140098017004a)) (q (w 0x162c46c802280d3 0x8e14e86790b72 0x5c01180690f7d 0xc340444023800a) (w 0x8c04f406986ba 0x1a40c0874a80db 0x89c1f081c909fe 0x13c43b240698f96))) (q (q (w 0x1f2403485090f72 0x5c0a0806d0b1a 0x1efc01180050026 0x1f2c23589aa8047) (w 0x23ec2eb83af02e2 0x8c14e858b0f7e 0x143138017061a 0x14ac01e40178026)) (q (w 0x8e31386730c32 0xce40b887d30f45 0x36403f859f0276 0xf618884e3142e) (w 0x1dc01e80b50f45 0x1ee400b8013000a 0x1ee201ec0170006 0x24ec3ca406980b2)))))) (q (q (q (q (q (w 0x1a2c1da80bf02e2 0x119c1c1829106b6 0x50418680250cf6 0x189c0098017007a) (w 0x1acc3a14005800a 0xbc2009c211071a 0xbd441689b30ffe 0x2ad423b85cc802f)) (q (w 0xdbc1bc89b30b5a 0x25b41d083410676 0x9613f863d0c8e 0x19a2009c013002d) (w 0xdbc06f83c715f2 0x18a43b786c1151e 0x1ca409382ca802f 0x83c64082a9063a))) (q (q (w 0x172c6028039117e 0x19bc3ce85ad08fa 0x160c31e8647133a 0x1c0a01cc62906de) (w 0x185c002403d87a6 0xe600280b70072 0x1160bb89d90089 0x1b63ca843b01c1)) (q (w 0xd643a1825f1909 0x2f2404a815706da 0xf7c10a814716f6 0x285430a800f1412) (w 0x18f44e284d71702 0x1e3408484e5146a 0x2dc01c808301c2 0x1e5c21d87a48073)))) (q (q (q (w 0x5a01cc0b70072 0x1ee433a861f0b06 0xe400e87c7015a 0x1f2400280ad0f72) (w 0xc42908ace803b 0x142448b88e3007a 0x136c05f8ab28073 0x1e7427283e51732)) (q (w 0x27ec3a381890072 0x18a428480e10212 0x1e943cf878d0f52 0x14490801d016e) (w 0x1401c87ca807b 0x2a1a01cc01d0f5e 0xe401e8795070e 0x1e6c400875a80ef))) (q (q (w 0x1dac4d2804480f7 0x1034054402b8056 0x11651a84071662 0x1144e5807d10c9) (w 0x854337896115d2 0x63c1c386290c82 0x11c1d48a38808b 0xe1c05180ab15d2)) (q (w 0x42c2068b80808f 0x1c603e8071001e 0x295c023810d0c05 0x1142148093092e) (w 0x2462022c18f070e 0x2a430a80910752 0x180c36a8a4b0146 0x108c0c783870c52))))) (q (q (q (q (w 0x272023c48d084e 0x266c051829715d2 0x123402389cb011a 0x63c03880450846) (w 0x142440089fb0e7e 0xe403b807b0056 0xe601e8005003a 0xc2420f860f0025)) (q (w 0x24843dc40138212 0xe4023c005008b 0x4e1c380128073 0x1f3c00988010ecd) (w 0xf401c87970f76 0x4e0028921003a 0x2084522819f1035 0x26944c385391636))) (q (q (w 0xdf40b1816b0166 0x2bfc3b786c106f6 0x54201cc61f054e 0xe9452b89e3139a) (w 0x13e4081800f011a 0x17940438b991606 0x1ec423587510316 0x1424146816513f6)) (q (w 0xe43e787a50ece 0x1400e80b70a26 0xf1c09f401d8026 0x18a426c84d70c1a) (w 0x1c606188ba807b 0x4c00e80390f75 0x1efc3e480051242 0xdfc530812e8027)))) (q (q (q (w 0x15f447488d10376 0x31c464401d84aa 0x15f448480e7003a 0xe60b98af2803b) (w 0x20411c82630d4d 0x18a43398b1d10a6 0x1de00987cb09c6 0x10a4620898f0a81)) (q (w 0x4dc20b84f30896 0x30e41b983790e8a 0xd0c4488947128a 0x1f6271878d04fe) (w 0x19bc613825f03b5 0x251c3d1404f809e 0x183430a804f06de 0x1f4572890f0212))) (q (q (w 0x1dc009857d0c52 0x19ec2ed404f800a 0x13e009804f074e 0x16b42e685970a51) (w 0x267a03bc629163a 0xafc03ec17518e2 0x15f413f80770ed6 0x1de43d44077800a)) (q (w 0x1de027801300ee 0x2ad4620846f14c5 0x166427987170896 0xde40ba81370e7e) (w 0x25b413f894506e6 0xd0c44889471872 0x138409684a080ff 0xe400e87470f3a))))))) (q (q (q (q (q (q (w 0x1dc03f875d0192 0x4c002857d0c52 0x4c40094077809e 0x272c57480a680ff) (w 0x19ac0cd849112c2 0xe1c3aa86430c06 0xe403f840911d6 0x278c002806f0192)) (q (w 0x1e3a01cc0130cf6 0x1d6c00e8193094e 0x1d9200ec67b0e0a 0x1c02037c86f1772) (w 0x1ba03fc19b12c2 0x272c574807f0162 0x190c301866b01be 0x19ec4f188eb070e))) (q (q (w 0x1402780770026 0x13c03b8039003a 0x1daa00ec013000a 0x29201cc7a90416) (w 0xe430d86c10afa 0x19cc33d803d09c6 0x74360801701be 0x142be861b0026)) (q (w 0xe606f803c803b 0x763e3801d0f91 0x4e00e8a910025 0x7633986ab109d) (w 0x13cc438833f180d 0x227c01f81f304da 0x1cbc39386db00b6 0x14840af86f90dfa)))) (q (q (q (w 0x245c4718031117e 0xfe2c1847d0a7e 0x17fc30085d5184d 0xd64027c59710ae) (w 0x17042e185cd16f6 0x2fdc1b78a790b5a 0x9fc21d863d0b06 0xe540124077800a)) (q (w 0x13c2e640258b06 0x10ec31e8a790b5a 0x51c1f68b30809f 0x5640aa8bc9019e) (w 0x13c1c588450122 0x16542b7404f8212 0x5c405d804f16f6 0x1dc19c80250742))) (q (q (w 0x1e5408485830026 0x1eb2012c00504fe 0x10ec3d1802500a6 0x1e5408488d50f2a) (w 0x62450c40258026 0x1de1c38698809f 0x180a012c0250f95 0xe444a3868506de)) (q (w 0x142401f40818c8e 0x1de0848076807f 0x1dc3ce803f0f41 0x4242aa88d50102) (w 0x1de458871e807f 0x11bc02d83cd0801 0x1e5401f802480b7 0x1efa012c0050026))))) (q (q (q (q (w 0x12f4143403f80a6 0x20615387350592 0xcbc59883ed001d 0xe6c02740838852) (w 0x20c027c4250126 0x21e0ef874708aa 0x19d454284f710d9 0x18f42c18627010e)) (q (w 0x1a3437e844b01be 0x1b7418d831f01e6 0x141c0408339043a 0x59450284ff0a02) (w 0x11f404d817102f6 0xb7400982f903c2 0xa9c2c18aff007e 0x21e012861f000a))) (q (q (w 0xdbc4ce81df015d 0x235406f87e114e6 0x189c04387af156e 0xb7400285830026) (w 0x20a043c03f004a 0x13c041c4290c82 0x3cc34686fd0896 0x1c6c539831b10b2)) (q (w 0xce410e845d0dba 0x13fc28085070102 0x5ec0b28a050eaa 0xbe40f0847d0136) (w 0x187c153858315fe 0x542027c7a90316 0x35404a8411087e 0x12e450b84290782)))) (q (q (q (w 0xf8c2728ab715c6 0x1ea40c5804f0f6a 0x940098005010e 0x11e422d403f807e) (w 0x2bfc146816508e2 0x1c41ea82a70c3e 0x18dc078404f8a12 0x13c01f4081867e)) (q (w 0x14ba012c005004a 0x291425d86cb0dfe 0xfe30f873500ee 0x1b2c37d81230d19) (w 0x187c01f833f0c92 0x9b41be824c807f 0xa9c30f81b70496 0x1a344d686ca809f))) (q (q (w 0x2bfc027803f00e2 0xa9c38c83d50c3e 0x9601287be807f 0x14029806d0055) (w 0x1efc0128085004a 0xac01281a68057 0x26fa012c7c90f7e 0xddc0db8a730dda)) (q (w 0x187c1538aff119e 0x28d451984288057 0x138c027ca670212 0x664253808e80a7) (w 0xac3cd406d8cf6 0xae00887a900a6 0x14e0ef8a410e89 0x183430a85671085)))))) (q (q (q (q (q (w 0xdbc0b88053121e 0x138c4a3896d128a 0x14e002802b0686 0x138c029804f0f19) (w 0x1554002802b007e 0xbc2718a1700da 0x1732015c0250026 0xbe13f8bf71096)) (q (w 0x1e8c475883d0f29 0x2cac2d6836f005e 0x18f429584fd10a6 0x160c01280130ce6) (w 0x9fc03e402f800a 0x37c48487b4809f 0xe1c306860307de 0x1c8a029c67b11d6))) (q (q (w 0x1ea4029879b0c3e 0xbc3b582bf009e 0xac00280250026 0x263c02d875e805f) (w 0x1dc279844b1882 0x323c0ba873f026e 0x251461c837906e6 0x22442a8887f12da)) (q (w 0x941a1827f0b06 0x13e017802b000a 0x434132807f00dd 0x19ac1f780df1396) (w 0xe1c30686430c06 0x1e8c33d88eb0656 0x1401280130f2a 0xbc01f804f0056)))) (q (q (q (w 0x1f2400280130aaa 0x1ef2012c0470027 0x4c012802b82b6 0x75c1d04013800a) (w 0x20b2012c27f02fa 0xc140108109106a 0x1413f80250566 0xd2012c7bf0026)) (q (w 0x6fc17181d306de 0x50401287a2805f 0xb43df40258026 0x940098765098e) (w 0xabc1284025800a 0x15c08b811905d2 0x186c3a0858500ba 0x2e6c26e4035837e))) (q (q (w 0x543668136807f 0x1cac3c087410b62 0xcf42c18c0304fe 0xf6a00ac61b17ee) (w 0x74c08f86f70b5e 0x262407486951032 0x11e2c189d908a6 0x1c5a01ac2770069)) (q (w 0x17bc0e9816d1672 0x3a40b3837b02ba 0x160c30d8bb512ce 0x36a01ac035037e) (w 0x160c4c6862d0d9a 0x1ad400c81f0809f 0x9dc63d8833122a 0xb9c1bd837d009e))))) (q (q (q (q (w 0x4740ac80c109fe 0x139c30f80671236 0x342027c58301d2 0x14e009802509c6) (w 0x170432183331365 0x3340a78c4112f6 0x10a2004c08d0012 0x15e306864112d6)) (q (w 0xd542e182611365 0x273c03c808d0012 0x138c519805701b2 0x1cb425c84288013) (w 0x76011801c80b7 0xa043d280650f39 0x37c205405d93be 0x300c00a843d0ea2))) (q (q (w 0x196008861f06ee 0x12cc46682570541 0x1e404684310922 0x1943d28747007a) (w 0x5042a0842900ba 0x2e240078a330b06 0x1764e784e301ae 0xbc1e3860d0c7d)) (q (w 0x1fac032406d9032 0x1fbc06f806d0f4a 0x3c0a0858300ba 0x273c27180d71712) (w 0x1964ef87a280bb 0x7c26b83e91881 0x2fdc21e833901be 0x4427183771806)))) (q (q (q (w 0x4403287468023 0x187c0a0805d0012 0x743e5800500a6 0x4c06b8b89001e) (w 0x2601289cf09c6 0x4601e80df00d9 0x26012818d0011 0x25b41d08345191d)) (q (w 0x1d9413f817511e2 0x7e3d187cb003b 0x9419280050012 0xf40fc8794807b) (w 0x213201ec013004a 0x1b840354053946a 0x13fc264405d8eb6 0x2a5433484c10706))) (q (q (w 0x2d343a2860d0956 0x297c07e83ed02e6 0xd7433d8629017e 0x110c0ac406584ba) (w 0x1b6620817f0106 0x1be2e083e90bc1 0x5fc005853d0951 0x1940378c4100da)) (q (w 0xd7433d825d0f1e 0x1961c186c28017 0x1d14033891b0861 0x1aa036c0df0f1e) (w 0x184032806d0602 0x19ec02e800b01be 0x18a43e5801d0f46 0xf40118009000a))))))))) (q (q (q (q (q (q (q (q (w 0x16a005c013004a 0x2c00ec4e11126 0x1d9a005c025007a 0x15141bb87cb002a) (w 0x3dc01a401584fe 0x1e9401ac1bf008e 0x160c263875d0f52 0xdbc20c81d2807b)) (q (w 0x11e16e85f90f9e 0x16e03387410f8d 0x9dc1d8836f0879 0xd7430f805b04ce) (w 0x16c01a87b080b7 0x1d9407484e7008e 0x4c00a803d0cf6 0x160c0058629098e))) (q (q (w 0x240128325000a 0xd60048764802b 0x11e3b389f90eb9 0x18a4023820b0079) (w 0x129c029867b01be 0x24192801509c2 0x5600280250016 0x2fc55a813303e9)) (q (w 0xb4c16a85ad033a 0x183430a84ab1366 0x257c2b8403d84fe 0xf41698663033a) (w 0x17fc13f86290c2a 0x246c1f680df169a 0x160c48f82d114be 0x9fc4c6819d00ce)))) (q (q (q (w 0x26cc48d861c807b 0x2fdc2e1836f05c2 0x67401e833906aa 0x4c03388db131a) (w 0x9fc00a85830016 0x1445a6403d800a 0x297c48d83ed01be 0x170c5fe404785a2)) (q (w 0x11c19c835517ee 0x19c4c6803d033a 0x54009827f0f5e 0x2c16e80090632) (w 0xd63d18035000a 0x139c21e822d1315 0xd7430f80e9009e 0xf633d87cb0432))) (q (q (w 0x1d2421e836f081d 0xf4074806109ce 0x19ec03282190eca 0x187c0048629006a) (w 0x5401180050016 0x9400e8013004a 0x3d400f400b802a 0x1400980250012)) (q (w 0x1f2400580250326 0x15f401c802e8013 0x2c1e380728017 0x2e2be8629151e) (w 0x42009c4e300e9 0x112008c57d09c2 0x306a00ac0050012 0x7646d877318b6))))) (q (q (q (q (w 0x1400480150055 0x32c54488b28013 0x2bdc3e540158342 0x7e0028009078a) (w 0x1ee2011c1530f89 0x1f2c1138009138e 0x16ec1a7402586de 0x1ee401687cb0eca)) (q (w 0x8c0028009044e 0x172411387b912e2 0x5f431a40238012 0x2e9428185568057) (w 0xe8c1a286cf134e 0x1844405402f82fa 0xd638e876513d2 0x941b98379005d))) (q (q (w 0x62c387402f8f7e 0xe63d287670cf2 0x67c55c8031136d 0x30e432a83f9086a) (w 0xf6284855115be 0x12bc018864501fd 0x15fc26e84c51572 0x91c0f781a1058e)) (q (w 0xf41a3833f041e 0x1e8a018c50900e2 0x200401c40459022 0x15cc2be8045008f) (w 0x172400287950062 0x5043ad40318012 0x1460bb89a2809f 0x22027c04f0f19)))) (q (q (q (w 0x42417e40539202 0x14402780530eba 0xc4029c629000a 0x279c3d1403186de) (w 0x94017803080b7 0x24740b1851a8063 0x1efc01887b90a4a 0x1764ca80088063)) (q (w 0x142456f88470ca9 0xf5401988dc80c3 0x196153871900e2 0x161c55e82c70171) (w 0x145403281f303da 0x20403887191066 0x19628483d5054e 0x1a4435d80190891))) (q (q (w 0x18dc39087291572 0x19544578c5b0bde 0x232c3288adf00c2 0xd2200cc61f0a12) (w 0x15fa035c31d06fa 0x62036c509154e 0x316c262401980d6 0x19400c406f9512)) (q (w 0x1bbc239869c8033 0x22fc1fd83bf10ee 0x6f4039c50900a2 0x10d411181ef03ea) (w 0x1bc56f8c390caa 0x128c03940758a12 0x1f7c0de8509117e 0x8940f781f517ba)))))) (q (q (q (q (q (w 0x142403780750442 0x6c55c40198032 0x142401b8adf0caa 0x6c032806a8037) (w 0x3200dc0190b0e 0x363d287670cf2 0x342dc8a0d0e39 0x14401d82e9036a)) (q (w 0xdc2f780bf001b 0x187c28480090ca2 0x2201bc0050afa 0x15f430f8509001a) (w 0x15fc20d80bf000a 0x6c2848037044a 0x242e480650032 0x940178031000a))) (q (q (w 0x16da006c0310092 0x66328864f0a16 0x1f2a006c00d0f7d 0x1ee4006836f10a6) (w 0x1d9200dc00d0006 0x13fc2a184e311e2 0x16dc00c864d072a 0x17241b98379191e)) (q (w 0x1942012c4990856 0x12017c3a311ae 0x10a4319801b004a 0x19dc31486690c82) (w 0x24006836f1506 0x96548800c8037 0xb0452c858901d5 0xc624f86770b72)))) (q (q (q (w 0xeea00dc01b0049 0x1ea42a6829907ea 0x242e480050f36 0xde3c1875c804b) (w 0x1c94271817111e2 0x13fc2ce85430a92 0x10ac2e486510c9e 0x19dc01b40518932)) (q (w 0x15343d140378012 0x1e54487803700ce 0xc74107824703e6 0x10a4319860d00a2) (w 0x9454186690c82 0x18a449e866b0b72 0x1ee41b788530cee 0x6c00180090b92))) (q (q (w 0xc9a00dc005001a 0x138c18c82d30786 0x193427f854314ee 0x126421585c90b6e) (w 0xb7401783390686 0x10a43e584990722 0x17ec30786330c82 0x18a4429893d0cd2)) (q (w 0x140048a830cee 0xdbc1b883750f72 0x2aec00887c6805f 0x143d182990bc6) (w 0x169424c866b0b72 0x2a0c33486410852 0xc3dc8629127a 0xbc008c0090cee))))) (q (q (q (q (w 0xdbc00680030036 0xbe02c83c48037 0x1462b98009000a 0x14434780310f55) (w 0x24002857d0b0e 0x19dc314893c8063 0x6c10c87b900a3 0xdbc00680030062)) (q (w 0x2a643df400d8012 0x840be87928037 0x3400d40318686 0x10cc1de85608037) (w 0x130426285ed0be2 0x7bc0f98a2d058e 0x1c400a808112b6 0x1e8a00ac61b0a12))) (q (q (w 0x11c3cb40598036 0x244f38005002a 0x18a402c87bf00a6 0xfa00ac01b00ba) (w 0x1d040df803301ee 0x52019c50900de 0x37c57d403f9536 0x287c17185ad078e)) (q (w 0x16631481bf0e56 0x19aa01fc03f0f7d 0x27944e3805913ae 0x187c00280090b92) (w 0x204038883280cb 0x1d9a035c5090af2 0x143d28141005a 0x1bc035805b00e7)))) (q (q (q (w 0x2402c87bf0a12 0x19430f80050002 0x560068015007e 0xfe1ea806b0f7d) (w 0x1e940a080e90ecd 0x18f453e861680b3 0x242e489e5000a 0xe1c3d440238046)) (q (w 0x8e011805b8f36 0x19600a800d0036 0xc61d080310739 0x1e8a03ac3230f45) (w 0xc403a4079870e 0x5600a800d00ca 0x1f3a018c7bf1536 0x196002876f0c2e))) (q (q (w 0x1942dc886d0f95 0x242e489e50c52 0x270c2d6872a80cb 0xb41f087cb0f4a) (w 0x134004861f000a 0x18a4000800900ca 0x45407b84dc809b 0xce3a081bf0066)) (q (w 0x19e40a087f313d5 0x16e44f087a30c52 0x18a4004803300b2 0x37c002800d009a) (w 0x142401f806f087a 0x187c002800d009a 0x1ee43df8031002a 0x8c02e40158002))))))) (q (q (q (q (q (q (w 0xfe2018c0010f72 0x67c0188509068e 0x340188053000a 0x6c00087b90f7e) (w 0xe0c3d14031802a 0x5410c80310067 0x1343dc40318036 0xa9c38c403f8002)) (q (w 0x1944112864c809b 0x22f404c807280cb 0xcc32380090f72 0x17bc31982e5037e) (w 0xfc284804d00ca 0x6c00a8219001a 0xc430f80050002 0x1ce40a540158f7e))) (q (q (w 0x1e6c4cb81750eaa 0xe841ce833902d2 0x1400a800d0012 0xce01083a08063) (w 0xc600080310f71 0xb4a026c62902f1 0x190c45183191076 0x16a427f84e30c1e)) (q (w 0x16f40e388ff0cca 0x13411d8429091e 0x5c40108339169e 0x2433b83a1073a) (w 0x21fc3148391000a 0x8600680150062 0x21fc01080330365 0x54296800d0062)))) (q (q (q (w 0x34155839c8043 0x132018c0150012 0x72032c677169e 0x10a44be81c709fe) (w 0x1ec45a7823b0ece 0x129c16e839104f6 0x15a00ec0650cee 0x101421440578de6)) (q (w 0x8440ec82350096 0xa4169883b0362 0x190c02b84e30632 0x78c53e85a90c1e) (w 0x19400e86770b72 0x19dc3c3803110fe 0x5c416e83910012 0x187c1ce83390742))) (q (q (w 0x3400280150042 0x16e4012401d8142 0x19dc4e380510cd6 0x3943d140218012) (w 0x9402d8020804b 0x86c3ce40218012 0x16e43d280258286 0xdc3c186770cd6)) (q (w 0x1345418021057a 0x13a018c0090cee 0x1f7201bc1130026 0x6bc1db800f1396) (w 0x16e40288a830286 0x19a4307860d0cd6 0xc43c686290cee 0x7400480010f72))))) (q (q (q (q (w 0x19dc0268783002a 0x2400a80010f72 0x138c2878aca801f 0x943ae404b8cee) (w 0x23ca012c6770f4a 0xe2414c804d862e 0x12c01283870706 0x8400280090cee)) (q (w 0x24c41c4804c8043 0x8402587a3070e 0x8600280090cee 0xc84033810f0851) (w 0x19dc0a187830f1e 0x7403a40258532 0x1c3ae400f801e 0x16e43e34007806e))) (q (q (w 0x43dc87870cd6 0x2433b80050c3e 0x25bc0258766806f 0x10f427387668097) (w 0x86402580590282 0x1400487a50706 0x743d1404b8c3e 0x24c41c487da809b)) (q (w 0x16e40f1804d0706 0x187c3c380370096 0x743dc800f05ba 0x1400080150cee) (w 0xf14007c00d0012 0x17f40204015800a 0x2438e87cb13d2 0xd200ec0050ae6)))) (q (q (q (w 0x1efc00e802b005a 0x242638795002a 0xe7200ec005001e 0x1e52015c00d01f2) (w 0x3400e802b0066 0x2724023801e803b 0x1e5402287a5070e 0x15cc00485c90f7e)) (q (w 0x3c00e80050afa 0x106c59c85b6803b 0x216c26587ca803f 0x21d440d87a30bfa) (w 0x21e40da81e50ad6 0x140078573001a 0x189c00d801d0c3e 0x3600480150b72))) (q (q (w 0xae3d1802d07c1 0xce0248005098e 0x743df801b001a 0xc0348014801b) (w 0x240078573001a 0x7ac1e583fe801b 0x2c5c5f68439136e 0x30e41398c4f13a6)) (q (w 0x17ac0e0400f8686 0x3c365801900ee 0xd0c2a8827304d2 0x12142368a5a801f) (w 0x1841cc89a70a7e 0x1a44368870b0e42 0x5628489d30d9e 0x1ec01e818b110d)))))) (q (q (q (q (q (w 0x242e4878d0cf2 0x14323800d04ce 0x256c02a81f08033 0x32c16388b10072) (w 0x1c8403680610192 0x172436586910da6 0x340f380710012 0x6e2848005135a)) (q (w 0x2a7c3288a6d0071 0xef40f8401d8a12 0x137459c84bf058e 0x157c5368a7f0be2) (w 0x8fc28480710c36 0x63c3844035848a 0xce401a87510f4a 0x8fc122826b003a))) (q (q (w 0x99c00480190036 0x1be200cc005001a 0x269c29f898708e6 0xd436786d302f6) (w 0x242e48797007a 0x144d6800d03ce 0xd401e401d8a12 0x741c3801b0f4a)) (q (w 0x242e480050032 0x70c3e54019801a 0x10a200dc0090f2a 0x286c30c816f027a) (w 0x5200ec7cb0ce2 0x56139826904fa 0x1724002801b0f7e 0x8a01ac00d0012)))) (q (q (q (w 0x14a011c05d06de 0x64016804f00f2 0x8c3df8001000a 0xf1400087b9006a) (w 0x5c3e34019800a 0x1f2a00bc0050c3e 0x5e00480170ce2 0x243148553003a)) (q (w 0x400c87b90722 0xfc1b78994803b 0x2400e87b90032 0x145200ec7bf0002) (w 0x1ac41980238076 0x79c1ea808100e2 0x54006402d8a12 0xd600280090b92))) (q (q (w 0x1b4423d847314b5 0x79c1bd88bf0da6 0xab400f40378a12 0xb9200fc5ef0bea) (w 0x6fc3b8801f006e 0x7e30f850903ce 0x1e940a08a6b0ecd 0xd400f80090b92)) (q (w 0x3400485c9005a 0x6400e87bf000a 0x2200cc005078a 0x761948019004e) (w 0x1e543d1838713cd 0x3400e80150032 0x6600485c9000a 0x6401680150055))))) (q (q (q (q (w 0x3400485c9000a 0x63df801d0002 0xcc30f802310f1 0x742848019002a) (w 0x40f480090b92 0x63df8005001a 0x562dc84fd0f95 0x4001801b0f71)) (q (w 0x17c00b86188033 0x1f2c00c80010012 0x560048001002a 0x5400bc573005d) (w 0xca400280010012 0x16e40f187da802b 0x205a00cc2110cee 0x1d24190801b9882))) (q (q (w 0x19dc0068267000a 0x3a00ec0010012 0x6c3a8400f8c36 0x1724190801d001e) (w 0x9f4004867704ce 0x540028001001a 0x3e00080090286 0x205c53d8517012d)) (q (w 0x19dc3a2801b894a 0x9f400e401f8c52 0x1d9200ec00d000a 0x7c0098043135e) (w 0x541338009001e 0x34139826904fa 0x26ba007c001000a 0x1e54487876502ea)))) (q (q (q (w 0x5433b85b90fe6 0x34002827304d2 0x5c00780090002 0x3e0048001000a) (w 0x1ce4271800b0ea1 0x4e00280090cee 0xe4c1e585ab1459 0x1e1c547836f06e2)) (q (w 0x9cc1348767037e 0x19dc105861f0c52 0x3c00980150012 0x4006800504fa) (w 0x40048143003a 0xb4c01481b08027 0x15240c683390632 0x165c2228a2f0c9e))) (q (q (w 0xfa421484990bbe 0x18cc447825b0ae2 0x16a4335860b0c1e 0x16e40f18a7d0032) (w 0x2433b82670026 0x340028391002a 0x3c16e80010c52 0x140008009002e)) (q (w 0xc2007c0011522 0x9445e40138042 0x1400980070f1a 0x400780030f72) (w 0x24043d140078012 0xc3dc8013000e 0x1e0048001001e 0x2c18a836f0095)))))))) (q (q (q (w 0x3c3dc80050cee 0x2e00080030012 0x64c1b0898b0f0d 0x19dc3ae8767117a) (w 0x1d1c1ae824e8027 0x3a4314867700c6 0x187c00584e30026 0x3c00187b9000e)) (q (w 0x2400682670002 0x133c484801b000a 0x34133801301d2 0x187c31480150cee) (w 0x1c1fa800b09c6 0x2400787b9000a 0x42005c0010006 0x19dc3d8878706de))) (q (q (w 0xc004800f0f72 0x1c30f80050002 0x243dc81430016 0x22f2003c0010006) (w 0x16e433583870032 0x3413387a30cee 0xc004800f0f72 0xf1400340018002)) (w 0x50002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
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
  have u79 := (R u15 Z724 15)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076022 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1038,(R (R Z1843 u44 44) u164 164),(R u121 Z2934 121)⟩,⟨Z182,Z1201,Z2030,Z3306⟩,⟨Z541,Z1421,(R u42 Z2330 42),Z3668⟩,⟨Z795,Z1580,(R u60 Z2664 60),Z4035⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1081 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3013 57)⟩,⟨Z400,Z1230,Z2055,Z3388⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1455 21),(R u15 Z2386 15),Z3810⟩,⟨Z897,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2793,Z4070⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),(R u101 Z1934 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u42 Z463 42),Z1293,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3501⟩,⟨(R u78 Z650 78),Z1511,Z2473,Z3900⟩,⟨Z946,Z1751,(R u127 Z2849 127),Z4134⟩⟩,⟨⟨Z158,(R u85 Z1169 85),(R u101 Z1987 101),Z3210⟩,⟨(R u15 Z513 15),Z1358,Z2254,Z3604⟩,⟨(R u15 Z729 15),(R u78 Z1540 78),(R Z2618 u179 179),Z3930⟩,⟨Z990,Z1797,Z2910,Z990⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1044 21),Z1851,(R u121 Z2938 121)⟩,⟨Z186,Z1213,Z2042,Z3318⟩,⟨Z548,Z1426,(R u42 Z2341 42),Z3691⟩,⟨(R u78 Z814 78),(R u127 Z1588 127),Z2679,Z4046⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1103 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z404,(R u57 Z1242 57),Z2060,Z3420⟩,⟨Z596,(R u21 Z1467 21),(R u15 Z2395 15),Z3817⟩,⟨Z920,Z1650,(R (R Z2802 u114 114) u117 117),Z4077⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1141 21),Z1957,Z3168⟩,⟨(R u42 Z475 42),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,Z3519⟩,⟨(R u78 Z698 78),(R Z1521 u14 14),(R Z2485 u111 111),Z3906⟩,⟨(R Z962 u17 17),Z1770,Z2859,(R (R Z4144 u50 50) u114 114)⟩⟩,⟨⟨Z162,Z1187,(R u101 Z2000 101),(R u127 (R Z3260 u111 111) 127)⟩,⟨(R u15 Z518 15),(R (R Z1365 u28 28) u155 155),(R (R Z2270 u106 106) u124 124),Z3635⟩,⟨(R u15 Z740 15),Z1544,Z2641,Z3936⟩,⟨Z996,Z1808,(R u57 Z2922 57),Z996⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1060 85),Z1866,(R u121 Z2942 121)⟩,⟨(R u78 Z287 78),Z1219,Z2046,Z3323⟩,⟨(R Z560 u79 79),Z1434,(R u78 Z2359 78),Z3746⟩,⟨(R u78 Z818 78),Z1606,(R (R Z2694 u114 114) u124 124),Z4055⟩⟩,⟨⟨Z88,(R u85 Z1107 85),(R u37 Z1908 37),(R u121 Z3041 121)⟩,⟨(R u1 Z414 1),(R Z1256 u17 17),(R u57 (R u42 Z2074 42) 57),Z3488⟩,⟨Z612,(R u85 Z1482 85),Z2439,Z3825⟩,⟨(R (R Z932 u81 81) u114 114),Z1656,Z2813,Z4107⟩⟩,⟨⟨Z141,(R Z1154 u151 151),(R u37 Z1961 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z488,Z1335,Z2200,Z3525⟩,⟨(R u78 Z719 78),(R u78 Z1529 78),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3911⟩,⟨Z971,Z1774,(R (R Z2884 u64 64) u184 184),Z4163⟩⟩,⟨⟨Z174,Z1191,Z2019,(R u127 Z3292 127)⟩,⟨Z522,Z1381,(R u37 Z2284 37),Z3644⟩,⟨Z777,Z1554,Z2646,Z4019⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1814 u97 97),(R u57 Z2926 57),(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1076,Z1870,(R u121 Z2979 121)⟩,⟨Z300,Z1223,Z2051,Z3351⟩,⟨Z576,(R Z1445 u124 124),(R u78 Z2371 78),Z3767⟩,⟨Z822,Z1620,Z2767,Z4061⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1112 85),(R u37 Z1913 37),(R u57 Z3124 57)⟩,⟨(R u65 Z434 65),(R u121 Z1274 121),(R u121 Z2109 121),Z3495⟩,⟨Z616,Z1500,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3870⟩,⟨Z942,(R u42 Z1723 42),(R u127 Z2837 127),(R (R Z4125 u50 50) u114 114)⟩⟩,⟨⟨Z150,(R u85 Z1159 85),(R u37 Z1971 37),Z3206⟩,⟨Z499,Z1339,(R Z2219 u111 111),Z3598⟩,⟨(R u78 Z723 78),(R u78 Z1536 78),Z2610,Z3923⟩,⟨(R Z983 u81 81),Z1785,Z2897,(R Z983 u81 81)⟩⟩,⟨⟨Z178,Z1196,Z2025,(R u127 Z3299 127)⟩,⟨(R u15 Z529 15),Z1390,(R Z2299 u173 173),Z3661⟩,⟨(R u15 Z785 15),(R u15 Z1561 15),Z2654,Z4027⟩,⟨Z1027,Z1822,(R u121 Z2930 121),Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1039,(R (R Z1844 u44 44) u164 164),(R u121 Z2935 121)⟩,⟨Z183,Z1202,Z2031,Z3310⟩,⟨Z542,Z1422,Z2332,Z3670⟩,⟨Z796,(R u127 Z1583 127),(R u60 Z2665 60),Z4038⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1083 21),(R u101 Z1889 101),(R u57 Z3014 57)⟩,⟨Z401,Z1231,Z2056,Z3412⟩,⟨Z592,(R u21 Z1456 21),Z2387,Z3811⟩,⟨(R (R Z906 u17 17) u50 50),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2794,(R (R Z4071 u50 50) u114 114)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1132 21),(R u101 Z1935 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u42 Z469 42),Z1294,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3505⟩,⟨(R u78 Z651 78),Z1513,(R Z2482 u111 111),Z3901⟩,⟨Z954,(R (R (R Z1762 u97 97) u106 106) u114 114),(R u127 Z2850 127),Z4137⟩⟩,⟨⟨Z159,(R u85 Z1170 85),(R u101 Z1988 101),(R u127 Z3246 127)⟩,⟨Z515,(R (R Z1362 u28 28) u155 155),Z2256,Z3610⟩,⟨(R u15 Z730 15),Z1541,(R Z2619 u179 179),Z3931⟩,⟨Z992,Z1799,Z2911,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1046 21),Z1852,(R u121 Z2939 121)⟩,⟨Z187,Z1215,Z2043,Z3319⟩,⟨Z554,Z1428,(R u42 Z2346 42),Z3694⟩,⟨(R u78 Z815 78),(R u127 Z1592 127),Z2680,Z4048⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1104 85),Z1905,(R u127 (R u121 Z3038 121) 127)⟩,⟨Z405,(R u57 Z1245 57),Z2064,Z3445⟩,⟨Z598,(R Z1470 u157 157),(R u15 Z2400 15),Z3820⟩,⟨Z921,Z1653,(R (R Z2804 u114 114) u117 117),Z4104⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1142 21),Z1958,Z3178⟩,⟨(R u42 Z479 42),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2191 u44 44) u171 171),Z3521⟩,⟨(R u78 Z700 78),(R Z1524 u14 14),(R Z2486 u111 111),Z3908⟩,⟨Z967,Z1771,(R (R Z2880 u64 64) u184 184),(R (R Z4146 u50 50) u114 114)⟩⟩,⟨⟨Z163,Z1188,Z2011,(R u127 (R Z3261 u111 111) 127)⟩,⟨(R u15 Z519 15),(R (R Z1366 u28 28) u155 155),(R (R Z2273 u106 106) u124 124),Z3637⟩,⟨(R u15 Z743 15),(R u78 Z1545 78),Z2642,Z3938⟩,⟨Z1001,Z1810,(R u57 Z2923 57),Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1062 85),Z1867,(R u121 Z2943 121)⟩,⟨(R u78 Z288 78),Z1220,Z2048,Z3325⟩,⟨Z565,Z1437,(R u78 Z2365 78),Z3749⟩,⟨(R u78 Z819 78),Z1608,(R (R Z2697 u114 114) u124 124),Z4056⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1108 85),(R u37 Z1910 37),Z3105⟩,⟨(R u1 Z420 1),(R u121 Z1265 121),(R u57 Z2080 57),Z3489⟩,⟨Z613,(R u85 Z1487 85),Z2444,Z3854⟩,⟨(R (R Z934 u81 81) u114 114),Z1657,Z2816,Z4110⟩⟩,⟨⟨Z146,(R u85 Z1156 85),(R u37 Z1962 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u78 Z491 78),Z1336,Z2206,Z3545⟩,⟨(R u78 Z720 78),Z1530,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3914⟩,⟨Z972,Z1775,(R (R Z2885 u64 64) u184 184),Z972⟩⟩,⟨⟨Z175,Z1193,Z2020,(R u127 Z3293 127)⟩,⟨(R u15 Z524 15),Z1384,(R u37 Z2285 37),Z3645⟩,⟨(R u15 Z782 15),(R u15 Z1556 15),Z2647,Z4022⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1817 u97 97),(R u57 Z2927 57),(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1077 21),(R u37 Z1873 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z323 u5 5),Z1225,Z2052,Z3352⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1447,(R u78 Z2375 78),Z3769⟩,⟨Z823,(R (R Z1627 u28 28) u160 160),Z2768,Z4063⟩⟩,⟨⟨(R u1 Z102 1),Z1128,(R u37 Z1914 37),(R (R Z3129 u53 53) u63 63)⟩,⟨(R u65 Z443 65),(R u121 Z1277 121),(R u42 Z2124 42),Z3496⟩,⟨Z617,Z1501,(R (R Z2459 u64 64) u176 176),Z3871⟩,⟨Z943,(R u42 Z1727 42),Z2839,Z4126⟩⟩,⟨⟨Z151,(R u85 Z1166 85),(R u37 Z1972 37),Z3207⟩,⟨(R u78 Z502 78),Z1340,Z2220,Z3601⟩,⟨(R u15 Z725 15),Z1537,Z2613,Z3924⟩,⟨(R Z985 u81 81),(R Z1787 u33 33),Z2906,(R Z985 u81 81)⟩⟩,⟨⟨Z179,Z1197,Z2026,(R u127 Z3300 127)⟩,⟨(R u15 Z530 15),Z1391,(R u101 Z2311 101),Z3663⟩,⟨(R u15 Z786 15),(R u15 Z1565 15),(R u60 Z2655 60),Z4030⟩,⟨Z1033,Z1831,(R u121 Z2931 121),Z1033⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1040,Z1845,(R u121 Z2936 121)⟩,⟨Z184,Z1205,Z2034,(R Z3316 u124 124)⟩,⟨Z546,Z1423,(R u42 Z2335 42),Z3689⟩,⟨Z797,Z1584,Z2666,Z4041⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1085 21),(R u101 Z1891 101),(R u57 Z3015 57)⟩,⟨Z402,Z1235,Z2057,Z3415⟩,⟨Z594,(R u21 Z1458 21),(R u15 Z2389 15),Z3813⟩,⟨(R (R Z907 u17 17) u50 50),Z1645,Z2795,Z4072⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1133 21),(R u101 Z1939 101),(R u121 Z3150 121)⟩,⟨Z473,Z1296,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3506⟩,⟨(R u78 Z654 78),Z1515,(R Z2483 u111 111),Z3902⟩,⟨Z956,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u127 Z2852 127),Z4139⟩⟩,⟨⟨Z160,(R u85 Z1171 85),(R u101 Z1996 101),(R u127 (R Z3258 u111 111) 127)⟩,⟨Z516,(R (R Z1363 u28 28) u155 155),Z2258,Z3613⟩,⟨(R u15 Z731 15),(R u78 Z1542 78),Z2626,(R (R Z3932 u50 50) u114 114)⟩,⟨Z993,Z1800,(R u57 Z2919 57),Z993⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1050 21),Z1853,(R u121 Z2940 121)⟩,⟨(R u78 Z284 78),Z1216,Z2044,Z3321⟩,⟨Z558,Z1431,(R Z2353 u14 14),Z3742⟩,⟨(R u78 Z816 78),(R u127 Z1597 127),Z2683,Z4050⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1105 85),(R u37 Z1906 37),(R u121 Z3039 121)⟩,⟨Z406,(R u57 Z1248 57),(R u57 (R u42 Z2067 42) 57),Z3449⟩,⟨Z600,(R u85 Z1475 85),Z2435,Z3823⟩,⟨Z923,Z1654,Z2806,Z4105⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1143 21),(R u37 Z1959 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z480 u14 14),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2193 u44 44) u171 171),Z3522⟩,⟨(R u78 Z710 78),(R Z1525 u14 14),Z2487,Z3909⟩,⟨Z969,Z1772,(R (R Z2881 u64 64) u184 184),Z4150⟩⟩,⟨⟨Z164,Z1189,Z2016,(R u127 (R Z3262 u111 111) 127)⟩,⟨Z520,Z1373,(R (R Z2275 u106 106) u124 124),Z3639⟩,⟨(R (R u15 Z745 15) u143 143),(R u78 Z1546 78),Z2644,Z4017⟩,⟨(R (R Z1010 u28 28) u148 148),Z1811,(R u57 Z2924 57),(R (R Z1010 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1066 85),Z1868,(R u121 Z2944 121)⟩,⟨(R u78 Z291 78),Z1221,Z2049,Z3327⟩,⟨Z567,(R Z1442 u124 124),Z2369,Z3756⟩,⟨Z820,Z1609,(R (R Z2699 u114 114) u124 124),(R (R Z4057 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1109 85),(R u37 Z1911 37),(R u57 Z3111 57)⟩,⟨(R u1 Z421 1),(R u121 Z1268 121),(R u121 Z2102 121),Z3491⟩,⟨Z614,(R u85 Z1493 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨Z936,Z1658,(R (R Z2830 u53 53) u63 63),Z4112⟩⟩,⟨⟨Z147,(R u85 Z1157 85),(R u37 Z1969 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z496 78),Z1337,(R Z2217 u111 111),Z3547⟩,⟨(R u78 Z721 78),(R u78 Z1532 78),Z2594,Z3916⟩,⟨Z980,Z1782,Z2888,Z980⟩⟩,⟨⟨Z176,Z1194,Z2022,(R u127 Z3294 127)⟩,⟨(R u15 Z525 15),Z1388,(R u37 Z2287 37),Z3649⟩,⟨(R u15 Z783 15),Z1558,(R u60 Z2652 60),Z4025⟩,⟨(R (R Z1015 u28 28) u148 148),Z1818,(R u57 Z2928 57),(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1078 21),(R u37 Z1875 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z336,Z1226,Z2053,Z3359⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1449 21),(R Z2376 u106 106),Z3773⟩,⟨Z883,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2776 u50 50) u53 53),Z4067⟩⟩,⟨⟨(R u1 Z103 1),Z1129,(R u101 Z1932 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u65 Z450 65),(R u121 Z1280 121),(R u42 Z2135 42),Z3498⟩,⟨Z618,Z1504,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3872⟩,⟨Z944,(R u42 Z1730 42),(R u127 Z2840 127),Z4129⟩⟩,⟨⟨Z155,(R u85 Z1167 85),(R Z1983 u167 167),Z3208⟩,⟨(R Z509 u106 106),Z1341,(R Z2221 u111 111),Z3602⟩,⟨(R u15 Z727 15),(R u78 Z1538 78),(R Z2615 u179 179),Z3925⟩,⟨(R Z988 u81 81),(R Z1788 u33 33),Z2907,(R Z988 u81 81)⟩⟩,⟨⟨Z180,Z1199,Z2028,Z3304⟩,⟨(R u15 Z531 15),Z1392,(R Z2325 u111 111),Z3665⟩,⟨(R u15 Z787 15),(R u15 Z1570 15),(R u60 Z2656 60),Z4032⟩,⟨Z1036,(R (R Z1839 u44 44) u164 164),(R u121 Z2932 121),Z1036⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1041,Z1849,(R u121 Z2937 121)⟩,⟨Z185,Z1206,Z2035,Z3317⟩,⟨Z547,Z1425,(R u42 Z2340 42),Z3690⟩,⟨(R Z803 u14 14),(R u127 Z1586 127),(R u60 Z2667 60),(R (R Z4042 u50 50) u114 114)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1102 u150 150),(R u101 Z1895 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z403,(R u57 Z1239 57),Z2059,Z3417⟩,⟨Z595,(R u21 Z1462 21),(R u15 Z2391 15),Z3816⟩,⟨(R (R Z908 u17 17) u50 50),Z1646,Z2799,Z4075⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),(R u101 Z1941 101),Z3158⟩,⟨(R u42 Z474 42),Z1305,Z2170,Z3517⟩,⟨(R (R Z670 u69 69) u79 79),Z1518,(R Z2484 u111 111),Z3903⟩,⟨(R Z959 u17 17),Z1765,(R Z2855 u117 117),(R (R Z4141 u50 50) u114 114)⟩⟩,⟨⟨Z161,Z1182,(R u101 Z1997 101),(R u127 Z3259 127)⟩,⟨(R u15 Z517 15),(R (R Z1364 u28 28) u155 155),Z2267,Z3632⟩,⟨(R u15 Z734 15),(R u78 Z1543 78),Z2639,Z3933⟩,⟨Z995,Z1801,(R u57 Z2921 57),Z995⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1865,(R u121 Z2941 121)⟩,⟨Z285,Z1217,Z2045,Z3322⟩,⟨(R Z559 u79 79),Z1432,Z2358,Z3743⟩,⟨(R u78 Z817 78),(R Z1600 u79 79),Z2692,Z4053⟩⟩,⟨⟨Z87,(R u85 Z1106 85),(R u37 Z1907 37),(R u121 Z3040 121)⟩,⟨(R u1 Z408 1),(R u57 Z1251 57),(R u57 (R u42 Z2070 42) 57),Z3475⟩,⟨Z609,(R u85 Z1481 85),Z2437,Z3824⟩,⟨Z926,Z1655,Z2812,(R (R Z4106 u50 50) u114 114)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1144 21),(R u37 Z1960 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z486 78),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2194 u44 44) u171 171),Z3524⟩,⟨(R u78 Z718 78),Z1527,Z2488,(R (R Z3910 u50 50) u114 114)⟩,⟨Z970,Z1773,(R Z2882 u184 184),Z4152⟩⟩,⟨⟨Z172,Z1190,Z2017,(R u127 (R Z3263 u111 111) 127)⟩,⟨Z521,Z1375,(R u37 Z2278 37),Z3641⟩,⟨(R (R u15 Z748 15) u143 143),Z1553,Z2645,Z4018⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1813 u97 97),(R u57 Z2925 57),(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1869,(R u121 Z2945 121)⟩,⟨(R u78 Z293 78),Z1222,Z2050,Z3328⟩,⟨Z570,(R Z1444 u124 124),(R u78 Z2370 78),Z3765⟩,⟨Z821,Z1614,Z2753,Z4058⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1111 85),(R u37 Z1912 37),(R u57 Z3112 57)⟩,⟨(R Z429 u137 137),(R u121 Z1271 121),(R u121 Z2106 121),Z3493⟩,⟨Z615,Z1496,(R (R Z2457 u44 44) u176 176),Z3868⟩,⟨Z941,Z1712,(R (R Z2832 u53 53) u63 63),Z4124⟩⟩,⟨⟨Z149,(R u85 Z1158 85),(R u37 Z1970 37),Z3205⟩,⟨(R u78 Z497 78),Z1338,(R Z2218 u111 111),Z3560⟩,⟨(R u78 Z722 78),Z1533,Z2604,Z3922⟩,⟨Z982,Z1784,Z2889,Z982⟩⟩,⟨⟨Z177,Z1195,Z2023,(R u127 Z3298 127)⟩,⟨Z528,Z1389,(R u37 Z2290 37),Z3651⟩,⟨(R u15 Z784 15),(R u15 Z1559 15),Z2653,(R (R Z4026 u50 50) u114 114)⟩,⟨Z1019,Z1819,(R (R (R u57 Z2929 57) u58 58) u185 185),Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1080 21),(R u37 Z1879 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z352 u69 69) u79 79),Z1227,Z2054,Z3385⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1452 21),Z2383,Z3774⟩,⟨Z894,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2778 u50 50) u53 53),Z4069⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1130 21),(R u101 Z1933 101),(R u121 Z3137 121)⟩,⟨Z459,Z1288,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3500⟩,⟨(R (R Z643 u5 5) u14 14),Z1507,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3895⟩,⟨Z945,(R (R Z1735 u33 33) u50 50),(R u127 Z2841 127),(R (R Z4133 u50 50) u114 114)⟩⟩,⟨⟨Z156,(R u85 Z1168 85),(R u101 Z1985 101),Z3209⟩,⟨Z512,Z1355,(R Z2222 u111 111),Z3603⟩,⟨(R u15 Z728 15),Z1539,(R Z2616 u179 179),Z3928⟩,⟨Z989,Z1796,Z2909,Z989⟩⟩,⟨⟨Z181,Z1200,Z2029,Z3305⟩,⟨Z532,Z1393,Z2329,Z3666⟩,⟨Z794,(R Z1575 u63 63),Z2657,Z4034⟩,⟨Z1037,(R (R Z1842 u44 44) u164 164),(R u121 Z2933 121),Z1037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
