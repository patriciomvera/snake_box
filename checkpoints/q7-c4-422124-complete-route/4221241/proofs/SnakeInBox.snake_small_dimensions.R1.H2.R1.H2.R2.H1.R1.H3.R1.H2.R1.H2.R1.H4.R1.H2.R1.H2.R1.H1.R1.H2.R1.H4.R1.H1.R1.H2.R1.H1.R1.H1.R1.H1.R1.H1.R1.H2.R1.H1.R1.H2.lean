import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2752312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683683) (lf 57349) (lf 57349)) (lf 1925293) (lf 62128917192721) (lf 3416479)) (node (node (lf 86321394720901) (lf 819286) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 122610177917086) (lf 3326271)) (node (lf 87421443301511) (lf 4228309039) (lf 876643) (lf 3424613)) (node (lf 53328528744465) (lf 44535120453641) (lf 2023651) (lf 139647641436176))) (node (node (node (lf 2483200005) (lf 12080144436) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 2785348) (lf 3211543)) (node (node (lf 7674638247921714299016) (lf 17046683748) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34638307680295) (lf 57731139018789) (lf 3342663)) (node (lf 10268876937) (lf 1144019321196298414) (lf 1957999) (lf 3211631)) (node (lf 29140078370853) (lf 745551) (lf 2023641) (lf 15771828248))) (node (node (node (lf 11208417415) (lf 12214632502) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 14832853203) (lf 3309863)) (node (lf 1946329107) (lf 1384601) (lf 13208337187768711561254) (lf 3342673)) (node (lf 121506840682651) (lf 1613893) (lf 8855513644349823500462) (lf 3252619)) (node (lf 56628540153895) (lf 12249124497688531337228) (lf 1144052309766652090) (lf 98966650126366))) (node (node (node (lf 79790579942186610048679940) (lf 876611) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703081) (lf 53332690034719) (lf 3227955)) (node (lf 1237015) (lf 499771) (lf 57731273269289) (lf 3490139)) (node (lf 7010483411371519295630) (lf 56630687948871) (lf 141303419314353) (lf 3506559)) (node (lf 57727649128487) (lf 16040730831) (lf 9445881521099197104318) (lf 12215148598)))) (node (node (node (node (lf 1204357) (lf 11274838056) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 132505178595473) (lf 3514795)) (node (node (lf 87420906365063) (lf 16107044950) (lf 87420906365063) (lf 87420906365063)) (lf 6863008549520194945170) (lf 193520556818464) (lf 3440961)) (node (lf 1253401) (lf 8523341871) (lf 1925347) (lf 3408231)) (node (lf 88521357631633) (lf 12101532526851584983048) (lf 1859763) (lf 10939990040))) (node (node (node (lf 7231862348606289805445) (lf 12080382004) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 22817570836) (lf 3424537)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 1396149973036711958) (lf 13134550210374361710628) (lf 3457353)) (node (lf 10404224882845128286226) (lf 175926021685296) (lf 69826572574799) (lf 3375473)) (node (lf 55528088969221) (lf 1794253) (lf 2105561) (lf 92369446043676))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 16846151899) (lf 3457321)) (node (lf 29138736029701) (lf 8254890043) (lf 131407143297191) (lf 3473749)) (node (lf 8117288054694580748428) (lf 4899512325) (lf 62129856716849) (lf 3375485)) (node (lf 56628540137479) (lf 14832738501) (lf 25502367804) (lf 10603986974))) (node (node (node (lf 110510650499207) (lf 16107724912) (lf 110510650499207) (lf 110510650499207)) (lf 132503030849681) (lf 69825498701903) (lf 3391797)) (node (lf 17044108140551) (lf 4094009373) (lf 62129453998121) (lf 3342687)) (node (lf 8191210140627843072142) (lf 98531217785703672605851654) (lf 9445818464107209818288) (lf 86871082516496)) (node (lf 10920688686960707141640) (lf 13893165199) (lf 17249059056) (lf 13423108168)))) (node (node (node (node (lf 1597575) (lf 11275075624) (lf 1597575) (lf 1597575)) (lf 3020201997) (lf 132505178546321) (lf 3408135)) (node (node (lf 1187857) (lf 876640) (lf 1187857) (lf 1187857)) (lf 1387141674136125476) (lf 1859683) (lf 3547567)) (node (lf 1261025489527685140) (lf 69823216672799) (lf 62129722662989) (lf 3539303)) (node (lf 319523) (lf 114912455614601) (lf 2089207) (lf 10201096216))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 188022797295638) (lf 3244315)) (node (node (lf 10403094675) (lf 17047576702) (lf 10403094675) (lf 10403094675)) (lf 12819292327) (lf 57731273482279) (lf 3244363)) (node (lf 120407194837147) (lf 175925887369248) (lf 110621361578709332567638062) (lf 3482023)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 1040507) (lf 10469687324))) (node (node (node (lf 40134925950983) (lf 704579) (lf 40134925950983) (lf 40134925950983)) (lf 62125695688745) (lf 9224371956933029675162) (lf 3195179)) (node (lf 3557007381) (lf 12685107355) (lf 9076843046387410583718) (lf 3408215)) (node (lf 52231030431771) (lf 112713432342661) (lf 13577312605488510992432) (lf 3473789)) (node (lf 127005875314855) (lf 5436465223) (lf 1720444884832075838) (lf 15771877406))) (node (node (node (lf 110511187370117) (lf 13422559304) (lf 110511187370117) (lf 110511187370117)) (lf 797232803100295312) (lf 52232909938719) (lf 3522869)) (node (lf 47832447000599) (lf 4094074909) (lf 15638257865) (lf 3473761)) (node (lf 2214846489) (lf 1035941177416278210) (lf 1007667) (lf 100065222246416)) (node (lf 10920940892388331913224) (lf 53331750412361) (lf 3219847) (lf 1335392)))) (node (node (node (node (lf 1089541) (lf 15771959336) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 1080978823360086160) (lf 3293453)) (node (node (lf 114908697043081) (lf 15435874404) (lf 114908697043081) (lf 114908697043081)) (lf 1387141674136010772) (lf 59930162520133) (lf 3342661)) (node (lf 10268893333) (lf 140200551866527) (lf 7315693613) (lf 3178861)) (node (lf 1368227) (lf 8560262138234951729288) (lf 17114783927) (lf 10201333784))) (node (node (node (lf 79187223900077411688054791) (lf 13087719478) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12819243183) (lf 1794139) (lf 3227941)) (node (lf 1220629) (lf 1499305) (lf 56631493189671) (lf 3178833)) (node (lf 33537051025429) (lf 811075) (lf 140203907735727) (lf 3391859)) (node (lf 30239724216359) (lf 5436448837) (lf 8523833403) (lf 131951865233436))) (node (node (node (lf 22541666230281) (lf 819267) (lf 22541666230281) (lf 22541666230281)) (lf 62125695672361) (lf 14832730268) (lf 3326251)) (node (lf 99516339626131) (lf 9224227824150620029082) (lf 57731273498697) (lf 3539287)) (node (lf 122606218076303) (lf 56630151028807) (lf 141303419363565) (lf 3383707)) (node (lf 8486285992611741450374) (lf 7449731143) (lf 140203773386943) (lf 11275624488))) (node (node (node (lf 6198790635083801870468) (lf 15772221512) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3959857203) (lf 105785658223678075989245982) (lf 3473719)) (node (lf 47832446984199) (lf 1564735) (lf 15638012073) (lf 3228003)) (node (lf 2214830105) (lf 44535120453701) (lf 2007267) (lf 9664495632)) (node (lf 385069) (lf 62128917192781) (lf 3293443) (lf 15436374118))))) (node (node (node (node (node (lf 155655) (lf 17046986878) (lf 155655) (lf 155655)) (lf 1532079) (lf 101553901283135817486237712) (lf 3449251)) (node (node (lf 95118293082253) (lf 15435874390) (lf 95118293082253) (lf 95118293082253)) (lf 12148170899) (lf 139652943691934) (lf 3350935)) (node (lf 100615985504407) (lf 4228309023) (lf 1007723) (lf 3457381)) (node (lf 6509830169) (lf 57729796874309) (lf 2056419) (lf 85772107743256))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 2785300) (lf 3277079)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307680279) (lf 59930162274341) (lf 3375433)) (node (lf 14563942553) (lf 4228358193) (lf 69826572574823) (lf 3244399)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 2105589) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 16846135515) (lf 3375401)) (node (lf 3556941843) (lf 100067639099544) (lf 13208364209916567142438) (lf 3375445)) (node (lf 121506572181645) (lf 5167980613) (lf 9372026984762365821102) (lf 3449251)) (node (lf 56627600613383) (lf 14027432133) (lf 8255283261) (lf 100066161770526))) (node (node (node (lf 79791760533807327459983364) (lf 1925187) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7583703057) (lf 53332690001999) (lf 3277107)) (node (lf 17044108140563) (lf 4094124085) (lf 62129454227529) (lf 3211615)) (node (lf 8191075032088930599054) (lf 56630151012359) (lf 9445818464107210014928) (lf 3539327)) (node (lf 57727112241161) (lf 14027448463) (lf 9445881518900173848766) (lf 548899)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 132505178579145) (lf 3547567)) (node (node (lf 96217938927759) (lf 17046683734) (lf 96217938927759) (lf 96217938927759)) (lf 1482805) (lf 1585320401457250336) (lf 3473729)) (node (lf 18143619768341) (lf 8523341855) (lf 2056427) (lf 3424615)) (node (lf 88521357598865) (lf 12101532530700077023240) (lf 1728691) (lf 92369177608216))) (node (node (node (lf 1105927) (lf 12080414772) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 52232641372183) (lf 3473689)) (node (node (lf 1543675923) (lf 16107044971) (lf 1543675923) (lf 1543675923)) (lf 1396146124410372118) (lf 13134568226422339960868) (lf 3490121)) (node (lf 10404369013426501148690) (lf 175926021685280) (lf 69826438291535) (lf 3408241)) (node (lf 55528894341157) (lf 1695939) (lf 1908953) (lf 98966515908636))) (node (node (node (lf 13745036271623) (lf 139650191573046) (lf 13745036271623) (lf 13745036271623)) (lf 8781505959783715618958) (lf 14967070875) (lf 3506473)) (node (lf 1677893637) (lf 4228341811) (lf 9076870068535266394310) (lf 3490133)) (node (lf 8117414157133615939732) (lf 6778626117) (lf 62129722695761) (lf 3391869)) (node (lf 88858040197222780681601030) (lf 13758931085) (lf 25502253116) (lf 10604019742))) (node (node (node (lf 110511187370119) (lf 17046683715) (lf 110511187370119) (lf 110511187370119)) (lf 132503030833321) (lf 53332689936415) (lf 3424565)) (node (lf 47830836387863) (lf 499757) (lf 13282128667113555558440) (lf 3375457)) (node (lf 8191210140077751713934) (lf 98531217821735768159698950) (lf 9445818464106941382832) (lf 9663963152)) (node (lf 10920940892388331929636) (lf 16040714383) (lf 3162371) (lf 704547)))) (node (node (node (node (lf 1335443) (lf 11275108392) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 1080978823360118984) (lf 3178761)) (node (node (lf 44533509398537) (lf 1925216) (lf 44533509398537) (lf 44533509398537)) (lf 1387141674136125460) (lf 6913040483) (lf 3178821)) (node (lf 1261021641035644936) (lf 96114251522628260181950494) (lf 7584194637) (lf 3211625)) (node (lf 417827) (lf 8560262142083443769540) (lf 2023655) (lf 13087473688))) (node (node (node (lf 2617434119) (lf 131953475846196) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 188022327394326) (lf 3293467)) (node (node (lf 10403111059) (lf 139654083887216) (lf 10403111059) (lf 10403111059)) (lf 9076653868811560468630) (lf 61029942616135) (lf 3293515)) (node (lf 120407060603027) (lf 1597507) (lf 110621361574202983892762670) (lf 3506545)) (node (lf 88255274414894044026257412) (lf 1925339) (lf 1007707) (lf 10469769244))) (node (node (node (lf 22541129293829) (lf 1597526) (lf 22541129293829) (lf 22541129293829)) (lf 3288719377) (lf 14832845004) (lf 3244331)) (node (lf 3556941829) (lf 12819325107) (lf 9076870068535266164902) (lf 3424599)) (node (lf 52231030431767) (lf 112163408068740) (lf 13577312605488510795824) (lf 3506557)) (node (lf 127005875364007) (lf 6376005711) (lf 1720444884831944766) (lf 131951999451166))) (node (node (node (lf 92919001391241) (lf 13422592072) (lf 92919001391241) (lf 92919001391241)) (lf 1080961229026328744) (lf 69825364418639) (lf 3359031)) (node (lf 47832446984211) (lf 103916399665309) (lf 15638257833) (lf 3490145)) (node (lf 53328528793625) (lf 927851487757353094) (lf 811059) (lf 109960827043856)) (node (lf 11879653543) (lf 62128917192783) (lf 3227907) (lf 819235)))) (node (node (node (node (lf 1409359877) (lf 131952670539816) (lf 1409359877) (lf 1409359877)) (lf 11879686285) (lf 1080978823225868432) (lf 3326221)) (node (node (lf 114910844559501) (lf 876644) (lf 114910844559501) (lf 114910844559501)) (lf 12685058213) (lf 55531981545509) (lf 3211591)) (node (lf 10805780631) (lf 105015642808479) (lf 110016382146554406048989228) (lf 3244397)) (node (lf 1466531) (lf 8560262142083443769480) (lf 16577781943) (lf 10201366552))) (node (node (node (lf 11208302727) (lf 109963377180726) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 8255168603) (lf 3309861)) (node (lf 15944596496403) (lf 1499289) (lf 61029808136231) (lf 3211601)) (node (lf 10478020867438799962132) (lf 1614019) (lf 140203773452495) (lf 3424627)) (node (lf 25841275035655) (lf 7315529805) (lf 17114816731) (lf 139648446742556))) (node (node (node (lf 40133852274697) (lf 1597540) (lf 40133852274697) (lf 40133852274697)) (lf 3288702993) (lf 1826911) (lf 3178801)) (node (lf 86321931657349) (lf 1548349) (lf 57731273498665) (lf 3359067)) (node (lf 105014031999119) (lf 56630687899719) (lf 141303419363537) (lf 3408255)) (node (lf 1384489) (lf 7449862223) (lf 9445881521099734106334) (lf 12080021539))) (node (node (node (lf 15944059559941) (lf 131954818023496) (lf 15944059559941) (lf 15944059559941)) (lf 3959873587) (lf 140202699612319) (lf 3506487)) (node (lf 84022336846697872777953286) (lf 4228341815) (lf 1925227) (lf 3342691)) (node (lf 2214830097) (lf 57729259987013) (lf 2007251) (lf 126453501706256)) (node (lf 483373) (lf 53331750395921) (lf 3318163) (lf 1335403))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 132505178595529) (lf 3457285)) (node (node (lf 112710479126669) (lf 876630) (lf 112710479126669) (lf 112710479126669)) (lf 12282388627) (lf 53332689952801) (lf 3375425)) (node (lf 100615985488019) (lf 8523341879) (lf 1941739) (lf 3539301)) (node (lf 6509830161) (lf 12101532530700077023300) (lf 2056371) (lf 86871619387416))) (node (node (node (lf 78582687194285503361908741) (lf 109963242962996) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906218125) (lf 22817570836) (lf 3375385)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34638307581975) (lf 13134568226422340206660) (lf 3408201)) (node (lf 14563877001) (lf 4228358177) (lf 62129856897103) (lf 3285391)) (node (lf 29139809902597) (lf 1695949) (lf 2007257) (lf 139648178307096))) (node (node (node (lf 13356032135) (lf 12214689846) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 14832853147) (lf 3408169)) (node (lf 15944596496389) (lf 4228358203) (lf 128108608413863) (lf 3391829)) (node (lf 121508719730829) (lf 55530505183301) (lf 1974385) (lf 3187075)) (node (lf 30239724199943) (lf 14832771277) (lf 25502367852) (lf 109961766567966))) (node (node (node (lf 79791760605864921497911300) (lf 1597547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494582086001678942224) (lf 69825498701911) (lf 3309875)) (node (lf 30238247673875) (lf 4094074925) (lf 62129454227497) (lf 3293535)) (node (lf 8191210140627843104918) (lf 56630687883271) (lf 9445818464107210014896) (lf 83572547584016)) (node (lf 57727112224777) (lf 14966972615) (lf 9408965512754617893054) (lf 1335363)))) (node (node (node (node (lf 1597573) (lf 109962437656616) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 114912724066449) (lf 3358983)) (node (node (lf 113810124972175) (lf 819296) (lf 113810124972175) (lf 113810124972175)) (lf 33538661834773) (lf 1585320401457250336) (lf 3506497)) (node (lf 13745439023113) (lf 69823216705591) (lf 1941613) (lf 3457383)) (node (lf 88521223381137) (lf 12101532530700077006856) (lf 9224480056518695862450) (lf 98966247473176))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 188022797295686) (lf 3490073)) (node (node (lf 1812111379) (lf 16108052592) (lf 1812111379) (lf 1812111379)) (lf 1396149973036613654) (lf 1892455) (lf 3162443)) (node (lf 87421711769747) (lf 1441185969645944864) (lf 69826438291503) (lf 3441009)) (node (lf 55528894275589) (lf 1794255) (lf 1153056760913527000) (lf 100066027552796))) (node (node (node (lf 22541666164743) (lf 13422362691) (lf 22541666164743) (lf 22541666164743)) (lf 1450033) (lf 14698569883) (lf 3522857)) (node (lf 3556974613) (lf 4228341787) (lf 9076870068535266394278) (lf 3539285)) (node (lf 8117414157133615890572) (lf 6778560517) (lf 62129722695729) (lf 3416479)) (node (lf 88859811084653856798556166) (lf 14832738445) (lf 2089087) (lf 126454441230366))) (node (node (node (lf 84122371432581) (lf 17047249022) (lf 84122371432581) (lf 84122371432581)) (lf 132503030833297) (lf 69825498701855) (lf 3473717)) (node (lf 30238247673863) (lf 499741) (lf 16175145191) (lf 3408225)) (node (lf 1318945) (lf 127007486189767) (lf 9445818463007429755056) (lf 92368640737296)) (node (lf 10920940888539839889416) (lf 8781650092566125265038) (lf 3187075) (lf 1335382)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 941365585509941392) (lf 3211529)) (node (node (lf 114908697059469) (lf 16107044960) (lf 114908697059469) (lf 114908697059469)) (lf 1387137825643986964) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 1261025489527685128) (lf 105015911309471) (lf 7584194605) (lf 3228009)) (node (lf 811043) (lf 7969930299079227113608) (lf 2023607) (lf 109961363914776))) (node (node (node (lf 4764917767) (lf 139650057355316) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 14564270233) (lf 3440925)) (node (lf 14161240211) (lf 12282405017) (lf 57731273252903) (lf 3342667)) (node (lf 981886983818403986) (lf 565315) (lf 140203907735783) (lf 3539313)) (node (lf 810742502202319010) (lf 1053962173398220994) (lf 1007675) (lf 10469802012))) (node (node (node (lf 22541666164741) (lf 786499) (lf 22541666164741) (lf 22541666164741)) (lf 7583703087) (lf 14832844956) (lf 3260715)) (node (lf 83417800140907063963435012) (lf 12819325083) (lf 1908841) (lf 3473751)) (node (lf 88521357582479) (lf 1630279) (lf 13577312605488242360368) (lf 3539325)) (node (lf 6715398561535624495238) (lf 7449747535) (lf 1720444884026638398) (lf 139648580960286))) (node (node (node (lf 110511187435657) (lf 126457259802696) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 69825364418591) (lf 3408183)) (node (lf 47830836371463) (lf 103915996946589) (lf 16175145161) (lf 3514795)) (node (lf 2214846481) (lf 1035941177349128326) (lf 203417839222834) (lf 9664380944)) (node (lf 15637815465) (lf 53331750412305) (lf 3252619) (lf 1335396)))) (node (node (node (node (lf 4630585349) (lf 139649252048936) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 14698569875) (lf 3178773)) (node (node (lf 6493974569610265067656) (lf 1925220) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9002857884217955877012) (lf 59930430971973) (lf 3227975)) (node (lf 10268893321) (lf 140200551833759) (lf 132507057627309) (lf 3309933)) (node (lf 1859747) (lf 8560262142083443753096) (lf 2105591) (lf 126454038577176))) (node (node (node (lf 13355786375) (lf 12214517814) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 1558312547588464666) (lf 3211559)) (node (lf 29138736029715) (lf 1482921) (lf 13208364209916567371846) (lf 3244369)) (node (lf 10478020867438799962124) (lf 1630403) (lf 140203773452463) (lf 3506547)) (node (lf 56628003282983) (lf 5436448781) (lf 17114816699) (lf 10603487262))) (node (node (node (lf 40134926016521) (lf 15435874371) (lf 40134926016521) (lf 40134926016521)) (lf 7583703085) (lf 53332690034775) (lf 3211569)) (node (lf 99516339658901) (lf 4094124085) (lf 62129454243913) (lf 3391835)) (node (lf 122608365592727) (lf 47833655336967) (lf 141303419363505) (lf 3441023)) (node (lf 26940786663461) (lf 14027448519) (lf 9445881521099734106302) (lf 12080930868))) (node (node (node (lf 9887652997286160605188) (lf 139651399532616) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 3691405331) (lf 140202699514015) (lf 3522871)) (node (lf 84023517546408279781031942) (lf 4228341791) (lf 893035) (lf 3375461)) (node (lf 6509830173) (lf 40136939708425) (lf 2007219) (lf 15771762704)) (node (lf 10994736881380318609442) (lf 62128917192777) (lf 3326211) (lf 16107044899))))) (node (node (node (node (node (lf 1106053) (lf 100066832859176) (lf 1106053) (lf 1106053)) (lf 1053944579064430754) (lf 114912858284177) (lf 3482023)) (node (node (lf 918828891648401540) (lf 1925206) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550824083) (lf 193520556818512) (lf 3408193)) (node (lf 100615985488007) (lf 4228243487) (lf 1958123) (lf 3359079)) (node (lf 88521357631641) (lf 12101424440460528091144) (lf 1859795) (lf 10200834072))) (node (node (node (lf 13221568645) (lf 12080300084) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 22817570836) (lf 3408153)) (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396149973036711974) (lf 13134568226422340206628) (lf 3424585)) (node (lf 7969714099905612644488) (lf 4228259873) (lf 62129856897071) (lf 3342703)) (node (lf 55528894308389) (lf 1679555) (lf 2105577) (lf 86871887822876))) (node (node (node (lf 7305658333200028598407) (lf 15772074038) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 14967070931) (lf 3424553)) (node (lf 1946361877) (lf 4094124083) (lf 127008828350631) (lf 3424597)) (node (lf 6936696433977169445004) (lf 6778593349) (lf 62129856946257) (lf 3219847)) (node (lf 56628540203047) (lf 15906513101) (lf 208915397443644) (lf 10603905054))) (node (node (node (lf 84122371432583) (lf 16107044931) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849705) (lf 53332690001951) (lf 3375413)) (node (lf 47830433718291) (lf 499765) (lf 57731139051561) (lf 3318163)) (node (lf 8191210140627843104910) (lf 98530627489893313900199942) (lf 8892402629997261095088) (lf 85771570872336)) (node (lf 57727649128457) (lf 16040714439) (lf 17249067249) (lf 13422362659)))) (node (node (node (node (lf 1335431) (lf 11274993704) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 132505178579089) (lf 3383707)) (node (node (lf 927837190414786694) (lf 15435874400) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 193520556703776) (lf 3522881)) (node (lf 18143619751945) (lf 69823216672815) (lf 7584194661) (lf 3506535)) (node (lf 303139) (lf 119311039013063) (lf 2007221) (lf 100065759117336))) (node (node (node (lf 2617319431) (lf 12080472116) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 1540282755446259734) (lf 3522841)) (node (node (lf 10134659219) (lf 17046683755) (lf 10134659219) (lf 10134659219)) (lf 12819292339) (lf 57731273482311) (lf 3195211)) (node (lf 102815008792731) (lf 175926021586976) (lf 110620845065368920025317422) (lf 3457393)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 2056315) (lf 109961632350236))) (node (node (node (lf 40133852209159) (lf 13423370312) (lf 40133852209159) (lf 40133852209159)) (lf 3288719401) (lf 16846119067) (lf 3162411)) (node (lf 1946329093) (lf 12819341499) (lf 8781695141208057757862) (lf 3359063)) (node (lf 1302559) (lf 97926681079912863791333380) (lf 13577312605488510992464) (lf 3441021)) (node (lf 127005338443943) (lf 15906480269) (lf 1720444884832075870) (lf 10604077086))) (node (node (node (lf 110510650499205) (lf 13422477384) (lf 110510650499205) (lf 110510650499205)) (lf 132503030800529) (lf 69825364451415) (lf 3506485)) (node (lf 47830433718279) (lf 4094074925) (lf 132506789404873) (lf 3440993)) (node (lf 2214846493) (lf 127007083520135) (lf 1007715) (lf 98965710602256)) (node (lf 10920940892388331929608) (lf 1712209) (lf 3195139) (lf 786467)))) (node (node (node (node (lf 873787397950718084) (lf 11275165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 1080978823360118928) (lf 3326217)) (node (node (lf 114909770817679) (lf 17046683744) (lf 114909770817679) (lf 114909770817679)) (lf 11363464594523139899412) (lf 1053968771877191842) (lf 3293509)) (node (lf 1261025489527668744) (lf 140200551866551) (lf 7315693645) (lf 3342697)) (node (lf 1351843) (lf 8560226109437932765320) (lf 17114783975) (lf 10201251864))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 14564262040) (lf 3522845)) (node (lf 7748434236364146507923) (lf 1499317) (lf 61029808365639) (lf 3457357)) (node (lf 1286173) (lf 581699) (lf 140203907735759) (lf 3359091)) (node (lf 1368103) (lf 1679437) (lf 8523833435) (lf 126454307012636))) (node (node (node (lf 40133852209157) (lf 1597536) (lf 40133852209157) (lf 40133852209157)) (lf 3288703017) (lf 121510666272924) (lf 3309867)) (node (lf 86321931657363) (lf 16845889723) (lf 62129454243941) (lf 3490135)) (node (lf 105014032031887) (lf 47834058006599) (lf 13577312604388730732592) (lf 3359103)) (node (lf 8486322024707362447522) (lf 6375989319) (lf 141304358985951) (lf 11274616867))) (node (node (node (lf 110512261177481) (lf 13422649416) (lf 110512261177481) (lf 110512261177481)) (lf 3691421747) (lf 105785658228184424664121374) (lf 3424567)) (node (lf 47832447049751) (lf 103916332548268) (lf 16175145129) (lf 3539297)) (node (lf 6509830175) (lf 1646665) (lf 2056437) (lf 9664462864)) (node (lf 8560081976655523119240) (lf 53331750395977) (lf 3260675) (lf 15435874339)))) (node (node (node (node (lf 2483134469) (lf 100067638165556) (lf 2483134469) (lf 2483134469)) (lf 12684992677) (lf 119860928987282) (lf 3227925)) (node (node (lf 7674566190327676371080) (lf 16107044964) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1499191) (lf 59930430971941) (lf 3293511)) (node (lf 14563877015) (lf 140200551768223) (lf 130307833036972) (lf 3342701)) (node (lf 1351717) (lf 745549) (lf 2023657) (lf 10201423896))) (node (node (node (lf 11208351879) (lf 12214599734) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 14967087323) (lf 3227943)) (node (lf 1677893651) (lf 1482905) (lf 13208364209916567371814) (lf 3293521)) (node (lf 10478020867438799912972) (lf 1859779) (lf 140203773255855) (lf 3539315)) (node (lf 30239321546759) (lf 7315497029) (lf 16846119099) (lf 92369580261406))) (node (node (node (lf 40134926082057) (lf 15436636262) (lf 40134926082057) (lf 40134926082057)) (lf 3288670225) (lf 69825498701915) (lf 3244337)) (node (lf 99516339626117) (lf 4094124061) (lf 62129454243881) (lf 3440987)) (node (lf 122608365592719) (lf 56629748359175) (lf 141303419314385) (lf 3473791)) (node (lf 22542605918217) (lf 14966989007) (lf 9445881521099733975230) (lf 12214255651))) (node (node (node (lf 9887797121270329483268) (lf 786518) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 92484965266054652776169490) (lf 139652943790286) (lf 3277119)) (node (lf 87421443301523) (lf 8523341883) (lf 909419) (lf 3391845)) (node (lf 2214797329) (lf 57729796874311) (lf 2056439) (lf 131951059927056)) (node (lf 1433773) (lf 53331750363153) (lf 3350935) (lf 16107462768))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d60b783030655 0x10b245bc35b0859 0x1245cc36108c6 0xe8a45dc0f301f2) (w 0x123c24483f908ba 0x18a43a186ee917b 0x23062d885d2917f 0x1b2421043118622)) (q (w 0x12ac303c7030c0e 0x230e287834709c6 0x23160358071002d 0x10ba37fc74d0dfd) (w 0x454312860f0d9e 0x2326233842e918f 0x232e13b80cd0525 0x1a8c466c7590d9d))) (q (q (w 0x23463ac8672919f 0x1d343a548d38c4a 0x171446bc6ed11ab 0x15400248d98912) (w 0x10fc1da48db809a 0x23760a3814b079a 0x174246fc0f10221 0x233431248e18a46)) (q (w 0x174c2b882a891c7 0x18243ae867b11cb 0x239e36986d70c06 0x23a614382850641) (w 0x1d24475c7590ead 0x4b406c814691db 0x3fc080801691df 0x23ce07b843291e3)))) (q (q (q (w 0x171447ac8d50e55 0x3ac46448f78a9e 0x23e624984bc9193 0x23ee3cc843510e1) (w 0x23f636787590d85 0x1aba47fc74d0d0d 0x1d6437549018e8e 0x15d2482c7571207)) (q (w 0x1b5239bc60f0e6e 0x199a483c70d0e62 0x1d34362490991a2 0x1b3a486c6ed1217) (w 0x243e21689039206 0x1bca488c60f0ccd 0x245634689138dea 0x1b1a48bc8ff0cd1))) (q (q (w 0x109c31a89198e86 0xb044024427827e 0xc142e94635857e 0x24763ac86849237) (w 0x1a1207dc62101f5 0x61c0b0462191a2 0x248621a8824923f 0xa9a491c18702c5)) (q (w 0x1d6439449258ce6 0x1aca494c707124f 0x7f41d186570dce 0x7f42ff86589257) (w 0x24b60c381268cb3 0xe6a497c1870f7d 0x19a2498c3990786 0x1bd433749338e9a))))) (q (q (q (q (w 0x24d621282950d96 0x1b2249bc43510dd 0x12a421287030e62 0x24ee486848e9273) (w 0xcc249ec50f0f35 0x1bd4365493f922e 0x250e3ac87069283 0x16dc2e949458dfa)) (q (w 0x251e32b81fc8b6f 0x1d5a4a4c2c11021 0x252e2e88927924e 0x253620e813308a1) (w 0x1f1a4a7c31d02d1 0x25463f6885311e2 0x1d3a4a9c6210655 0x24fc14c49558e86))) (q (q (w 0x172a4abc1a704c2 0x16c42e449598a1e 0x257603a812692b7 0x6140bb877512a2) (w 0x179c445495182da 0x984182895f9112 0x17224b0c3310656 0x222c30185b10e9e)) (q (w 0xb9c14885dd0cd6 0x7540d38277047e 0xaec2d1880f107a 0x209c2bb81990582) (w 0x257a335c8810b1e 0x17242e585b10a1e 0xa9c468874892bf 0x258e2d883050b92)))) (q (q (q (w 0x25963c682b70f1d 0x259415d82bf103d 0x25a618282a692cf 0x25ae06d80d7002d) (w 0xcac47fc8ff0e95 0x258e173896292db 0x19a44b7c74d0c89 0x139414881eb0cd3)) (q (w 0x1a224b8c1a704c2 0x11fa4b9c6470e86 0x5841f289758896 0x5dc3c2497782d2) (w 0x182436b842c92f3 0x11944bdc2a70cf6 0x1d0c369497d860a 0x10b44c0c75d12ff))) (q (q (w 0x25f42b8891b1307 0x1d0c353497d88ca 0xe2c4c2c6ef0d4f 0x1d0c33b4987891a) (w 0xa9c4c4c75d0cef 0x1d042f9498b8ba6 0x263e0028653131b 0x1ac2323c7430c8d)) (q (w 0x26361d18005131a 0x264630787490b89 0x123c4c9c8d70b91 0x265e13b8290932b) (w 0x1ac24ccc74b0b8d 0x1194216499b8e82 0x10841a3879a933b 0x10b4367860f0d86)))))) (q (q (q (q (q (w 0x1d34352499f88ca 0x10841c289a18d8a 0xff43cd834709c6 0x267c3d285e70f46) (w 0x9dc153499f86aa 0x269648285d29347 0x269e185846d091a 0x5a40b182d50641)) (q (w 0x17f62ff85fc85ab 0x1082141c283016d 0x259a2ffc6010d8a 0x121a4d4c29f05ce) (w 0x12224d5c7611226 0x267c3cb49ad8dda 0x10b44668748933f 0x26c637a86d6935f))) (q (q (w 0x25ec3c749b38cf6 0x172c2b889a9064a 0x1d24244893d0b8a 0x10b24bdc3550dd6) (w 0x25ee4bd860f0d9e 0x8d419649b586aa 0x15442ab8533090a 0x1a4c390834f09ca)) (q (w 0x1ab435785ed0be2 0x16ec1da83b70746 0xc743c585e504c2 0x164c25681d11352) (w 0x17343c8879f0f42 0xe8c1a5879a8be3 0x22ec2f985f50d62 0x24f42f8878f0866)))) (q (q (q (w 0x1b1c21084230046 0x180c36786870e56 0x1d2c3a7860f0c02 0x13241aa833d0e92) (w 0xdb43c8879f0f0e 0x1e1422e84630f46 0x17c63ca879708ce 0x8fc45dc2bd03a9)) (q (w 0xb9c4d485e50f1a 0x6642e285cb0b5e 0x17a44da85f1127a 0x164c2648045036e) (w 0x267e4cf87970f46 0x26a627281a703d5 0x2302226c44d0b19 0x1d7424485c9064a))) (q (q (w 0x180c4dac6eb0e92 0x10b436786d30c1e 0x26e623289b78b62 0x1e5c4cf85e70f4a) (w 0x2b4094499f86aa 0x1e944db87969377 0x267c22d83550bce 0x26f60d388c2936f)) (q (w 0x25ea4dfc3051345 0x1e5c4cf845b036e 0x25ee1aa89b70f46 0x108a4cfc3051315) (w 0x12642ba49b781a2 0x17142118421051a 0x1b0c3cd85b10b92 0x1ce4367860f0e92))))) (q (q (q (q (w 0x119421686d10c02 0x25f44b3449986aa 0x12660db83550932 0x12a246bc8d7091d) (w 0x1e5a4e0c1a709ce 0x17c224cc7a50932 0x183c367842d08b6 0x1e8c28785cb0e92)) (q (w 0xddc1c7856b0f36 0x1e341738797086e 0x12641aa82bd03e6 0x13142c985ad0992) (w 0x26bc2e445f192f6 0x177422d85af0f2e 0xb9c16182b10bc6 0x26424d7c28b06aa))) (q (q (w 0x10b43d186cf127a 0xdcc3cb838f0ad6 0x177422d83e50b5e 0x75411f82370bc6) (w 0x1140cc8355067a 0xa7c4d78966927b 0x132424c85f1127a 0x25ec26285930b5a)) (q (w 0x182433d89a28be3 0x1e5c17c842d0dae 0x6dc1aa81d10f1e 0x177422d858f0f1a) (w 0x164c2f885770bb6 0x24f6264897b0932 0x264624489150655 0xc743c282e702ee)))) (q (q (q (w 0xbe411f893d03aa 0x176c2ee878d08b6 0x164c2f885770b1e 0x25ec26480450332) (w 0x243c24444998932 0xaf441381830be3 0x754487c45b06aa 0x24f60228199047e)) (q (w 0x180437681830911 0x116c21186c512f7 0x20f249ec93d019a 0xa4a4d7c277085a) (w 0x1b3c33789af05ce 0x1b0c365860f0c12 0x21224d7c0cd0846 0x22224e1c8410a1e))) (q (q (w 0x10b44e2c8810a1e 0x1804367874b0b8a 0x122437586ed0c1e 0x75411b856b0306) (w 0x10dc1c789af121e 0x17742bb85af0b5a 0x164c1aa845b127a 0x132426280450332)) (q (w 0x25b42e4490f8932 0x25b60c182e7127b 0x245c19549af9066 0xb9c4e4c293138f) (w 0x20ac06682770306 0x1b1c06684229397 0x123a4e6c74f0c06 0x273441349cf87fa))))))) (q (q (q (q (q (q (w 0x171428789ca939b 0x25b440f49cd939a 0x14741da496d939a 0xcf42b5856507ba) (w 0x207c07882ac93a3 0x19cc3638423019a 0x1d243a7860f0c06 0x143c4e589c293a7)) (q (w 0x26bc4b689d30b8a 0x81c15e81f313a2 0x16f417c823f03aa 0x178c28585af0b76) (w 0x6642c9890f0bb6 0x13242628045036e 0xb9c415490f8932 0x25b62e285c90a1e))) (q (q (w 0x25ee4b6897b0e95 0x12224d7c51d0ac5 0x60c17389939326 0xe3c4bd89af1066) (w 0xed42d68207086e 0x15dc2d785bb0b7a 0x177422d83e50a16 0xcf415882b70bc6)) (q (w 0x8742b1497b8332 0x240c244421d8ad6 0x255a464c1731192 0x26be06682e70306) (w 0x164c48781d312f5 0x243e24c84c9098a 0x147a4bdc261065d 0x7524e5c563043a)))) (q (q (q (w 0x81a4e9c23703e6 0x7cc13949d58b7a 0x27664d982aa93af 0x276e0788277085e) (w 0x26624eec5150b8d 0x235431349998c02 0x192c37a86aa93bf 0x27860f7838b0d57)) (q (w 0x278e13084e907fa 0x20ca317c60b0c5d 0x2796286850f0aca 0x1eaa4f3c3470841) (w 0xfbc24749e9818e 0x20cc300856b0dda 0xc142e289cd0e96 0x27942d8818312fa))) (q (q (w 0xaf40f9881f106a 0x132426281b706aa 0x1d3a0f9c82b03a2 0x1b2c21149cd9232) (w 0x27ae33789e58c12 0x1d4a465c2e71196 0x27b62e489e593ca 0x27c606689ef85ce)) (q (w 0x17cc00249f38b62 0x183c49249f58bea 0x27cc465884a924b 0x74415e81f3019a) (w 0x232e0d388a083e7 0x207417389eb0532 0x1264066890f03e6 0x108c47e899c8533))))) (q (q (q (q (w 0xa642d889ee93e7 0x158a14cc499019a 0xf1c28f49ef87de 0x209a4fbc5650ad6) (w 0x27124fcc3551372 0x6dc4e1835512fa 0x7fc102823713ee 0xa644fc82b703aa)) (q (w 0x66424c890f03e6 0x27ee26284c9008a 0x25f4182897b101d 0x119441e88890306) (w 0x1a1c37681830912 0x27ec2e2874b0c02 0x7fc102823713ee 0x16c44fc82b703aa))) (q (q (w 0x1140db819906aa 0x243c0f982990992 0xaaa4bdc4c50932 0x19ec4fcc5c50ae2) (w 0x143c30786090e92 0x10cc45986cf0dae 0x7fc11b80f113ee 0xadc0ea884b1116)) (q (w 0x25ec45888351142 0x1140db819906aa 0x243c0f982990992 0x4520f9c4c50932) (w 0x1b1c210429980b2 0x20aa487c74f0c06 0x1c9a4bdc825068e 0xbac17089fb8cb2)))) (q (q (q (w 0xfbc286856693fb 0x1d3c4ffc48f0b8a 0x1b1c30086030dda 0x1d244ff4a018d8a) (w 0xefc2e249ff8dd6 0x27fc126832e9407 0x182c32649ff8d0a 0x19f6305867c8c9b)) (q (w 0x7f2305c60b0ce1 0x26142474671931e 0x263e4f58292930b 0xb9c0668a058ae2) (w 0x281e40289f193e2 0x1712504c65303f9 0x1b0c21149e593ca 0x28362b889e49417))) (q (q (w 0x227a507c56f0949 0x1ac41d14a1189ce 0xbd417982069427 0x285647f85ca85e7) (w 0x1bc4397c7310e5d 0x28662478557142f 0x179250dc45b0bc9 0x138c1c24a1d847e)) (q (w 0x4c42284a1f868e 0x278a510c5bb08f6 0x1bfc3524a2380be 0xa6c10f81b4944b) (w 0xa6e13089a8836b 0xa524d4c6ff0c89 0x1cc43544a27819a 0x27a606689e88d53)))))) (q (q (q (q (q (w 0xcba514c0810299 0x242c3134a2b8d12 0x17b42f58004945b 0x17b639886488bd7) (w 0x238c2194a2f8c56 0x28c64ec843291c7 0x28d60788a3384ee 0x209a513c60b144d)) (q (w 0x8544954a3793e2 0xc042e285c909fa 0xee40c9857104f6 0xab419a846308ba) (w 0x1084244848f0556 0x1b0c37587490cf6 0x1b3c36b860f0c12 0x28e60c180f10866))) (q (q (w 0x45402485a90739 0x17d42f9800501de 0x2fc06588bd0d62 0xd0441d842307e6) (w 0x123c21083ef07fa 0x180c31386ed0d8e 0x20dc3a5874f0c02 0x17c245ec8450fbe)) (q (w 0x75411f85e508b6 0x22f42e285af057a 0x164c40f88491386 0x132426280450332) (w 0xd540db8a390306 0x119c46448bd8bce 0x275628589d49193 0x172424485af1435)))) (q (q (q (w 0x1804304874b0de6 0x182619886870d1a 0xe250dc74b12d9 0x32c00288db01de) (w 0x180c3638423017e 0xcbc119896d0e9e 0x286c30086110d0e 0x17ec2f9865703fa)) (q (w 0xe8c35886b30bea 0x16bc2dd83b5076e 0x116c231845d0bca 0x182417582e10be2) (w 0xc74511882506da 0x20cc3e0880504c2 0x208441787db1062 0x179c45e81d1056e))) (q (q (w 0x13240db8593067a 0x17ee0c183551192 0x17ec41a82b71095 0x17ee0db83551472) (w 0x18462118a2d0221 0x17ea32bca2d0845 0x17922fdc3551372 0x27c42fd48bd88f6)) (q (w 0x23264f884988bf7 0xc144b488d113fd 0x209a4b4c88b0bd2 0x7cc2fd88c9057a) (w 0xa8c197496d8932 0x189c34382610222 0x1b1450086011112 0x27fe0c185710846))))) (q (q (q (q (w 0x44408b80e511b5 0x1d2c4e285c49403 0x17cc50086270c02 0xb840fe86530bea) (w 0x2224130860905d6 0x1fac42889690bce 0x26b2500c183110a 0x1b142f2860108b6)) (q (w 0x16bc2d884231116 0x8dc0c189ff1402 0x7544078227047e 0x6642c9883d12da) (w 0x13242628045036e 0x25b624c81f30bf6 0x1b1630086c50845 0x232441382b712d9))) (q (q (w 0x25b624c81f30bf6 0x220245dc1991175 0x26b63a5895f92be 0x27124ffc3410841) (w 0x27e41f7850d0ace 0x180c33986ef091e 0x45431286290c1e 0x17cc46d800501da)) (q (w 0xb840fe86530bea 0x21443a589ad05d6 0x159e0c188850fd6 0x14301c0ed0229) (w 0x194c2fa85f311b6 0x258417582e103fa 0x159c30086270d0e 0x8dc0e7880f0306)))) (q (q (q (w 0xadc41e88bb044e 0x209c4b680bf0196 0x21443f588851192 0x131402281b70bf6) (w 0x7ce0f984990992 0x183c24cc6cf0865 0x17d621186c30acf 0x1a242fdc7430c51)) (q (w 0x18a618182ac8c03 0x27ea329c19913a5 0x174c11a852f05fe 0x247436748bb8b9e) (w 0x236e1f7839c9193 0x24f248ec0f10931 0x17924b0c5b1060a 0x19cc155496d863a))) (q (q (w 0x3844bb460f8c1e 0x19ce15382ab05f2 0xa4c4e2c5710b91 0x10bc481848c93a7) (w 0x175c224847e885f 0x5040b4444987ca 0x3840b4414182d6 0x203c232881c8baf)) (q (w 0x280609680b693f3 0x275410383190bc9 0x1d4c33789d29447 0x28e648a848e93a7) (w 0x163251dc06d013d 0x1744f1441f883e 0x24dc4448775147b 0x9dc4cf4a3f901e)))))))) (q (q (q (q (q (q (q (w 0x29063ac8642933f 0x268c33983030fa9 0x5a43ea467384ee 0x10cc22d846701c2) (w 0x19ec37a86d7085a 0x19ce44583550ce6 0x163249dc93b136d 0x263a05ac135016a)) (q (w 0x58a09ac2f101a2 0x5dc4c940b18162 0x271c1484a4385ce 0x29161738177138f) (w 0x290e23685b11485 0x7ca523c50f0b89 0x9dc4b44a498576 0x8fc0b4816d107a))) (q (q (w 0x6dc16081d50482 0x29243e380450332 0x1324262845b08ca 0x20f24b4c5b103e6) (w 0x267e2d881b7133e 0x15d4297819513f5 0xb8c14683d5046a 0x230427e82150a8e)) (q (w 0x17142e484870b9e 0x1d24375875d0e7a 0x1b5c3ac87430dea 0x26744f986cf0da6) (w 0x10d41b946d38b62 0x1b4c15d899e8daf 0x7cc1aa84ad12d2 0x2d62e080b492d3)))) (q (q (q (w 0x2d605a844f0899 0x1f0c226c27712c5 0x4c42e0841e889f 0x3fc0b38289016a) (w 0x80c120823f089e 0xaec160811b03aa 0x2d61458199036e 0x2d208dc4650da5)) (q (w 0x131c022833d0b26 0x2d64b485a303e6 0xa24160820303a9 0x111c08180ff0b1a) (w 0xf94224847f0906 0x752144c0450332 0x1f44081841f8582 0x25a414480b5040a))) (q (q (w 0x131c02285930332 0x290c2d1828b03e6 0xc0c4658a44816b 0x4d43dd428984ee) (w 0x6dc3394449830e 0x112411f82411096 0x207413b82890faa 0xaec160884b03aa)) (q (w 0x2d40f980450332 0xa264818486816b 0x17c2224c46711e6 0x113e1aa846702ee) (w 0xe741a0890f12bd 0x24dc437877500ea 0x123c1f783fd0802 0x26b43a686ed0907))))) (q (q (q (q (w 0x113c44482e702ee 0x2d42f381f3098a 0xe8c48086e2889f 0x90404e44c788f2) (w 0xaec160865303aa 0x21bc4a880750102 0x1ec40b68199126e 0x168e0c2877502fa)) (q (w 0x22022e0c0811475 0x25ac2d183fd143e 0x1bb4241817d0f62 0xb9c4d6874d0d4a) (w 0xcf41aa81991112 0xb4417b4483808a 0x5340a4821905a3 0x8dc4eb45a38146))) (q (q (w 0xc5c2f246738bce 0x66410185bd03aa 0x1f2c4de87be862f 0xc5c17b814b025a) (w 0x20c33980a500e6 0x25ac2e080170b46 0x1ea218bc28b0332 0x168e024807313c6)) (q (w 0x27c11b821b1445 0x1e9c10dc5a3014a 0x5b40cc81b7062e 0xc7420f45a382fa) (w 0x16f60cc8045047e 0x3840818a330ee1 0x168c3b485bd02d2 0xf941ee83e908a6)))) (q (q (q (w 0xdcc1d783a5075a 0xcf41aa81b706ee 0x5b42f38483008a 0x175c24c45a3830a) (w 0x1d240ea87590482 0x16bc2e482bb0582 0xd542de81990bca 0x23a2dec2e7008a)) (q (w 0x4b4462408f8482 0xbdc07088dd024e 0x9dc0ff82031462 0xb0415d877103aa) (w 0x25ac1b684350b7a 0x1df43b487670ee6 0xd542c98199036e 0x7cc2648045067a))) (q (q (w 0x6140be816d0516 0x1e9c4b5814a8baf 0x179423d843f0896 0x29420683b50b76) (w 0x8dc120823f05ee 0x6640ff8203040a 0xaec20f444b80ea 0x114369c1990ce7)) (q (w 0xdb422586d28ee7 0x1324022833d0b26 0x58a369c28b03e6 0x170400b88f1025a) (w 0x1df61f283dd07d2 0x1b4c1b987c50f5e 0xcf40cc85a30bae 0x113c24184c9008a)))))) (q (q (q (q (q (w 0x13140f980b50bce 0x168e0be816d0b26 0x1dca2ebc33d0ef9 0x1dfc2eb83730896) (w 0x6142d187b90fa6 0x164c0cc816d02fa 0x7cc2648045067a 0x113c05a85e70516)) (q (w 0x1b2c37a89d28b47 0x1b4c3bec9b701a2 0x172c28787ca8da7 0x26dc36387430e9e) (w 0x62c0c687d30f4e 0x24ea363c1f30da6 0x1f4c3e287a707fa 0x1df2369c18b031a))) (q (q (w 0x175c3e9477d85ce 0xc5c3e247d18f72 0x11419e81990bae 0xc5e1f483dd07ca) (w 0xc5c3d3821b0f5d 0x114c369877d0fa2 0xeb41f283dd07d2 0x1b1c1b983af074a)) (q (w 0xcf41aa8199036e 0x179c22784c9008a 0xb9c2c981f3016a 0x1a34198421b8b46) (w 0xc5e24786f30dea 0x206c2ebc25f0661 0x1bcc37a868d0582 0x116c50e46c7891e)))) (q (q (q (w 0x17242d7842d0ee6 0x1bd43ac87530d9e 0x1b3e1aa86f30dd6 0xbe418e89a31091) (w 0x1d4c2e485af0bca 0x28c2369c2e70cf6 0xaec424827701f2 0x108c01180c3000a)) (q (w 0x1b4c37a86cb0842 0xe8c35887410be6 0x1b3c244845b08ba 0x1dfc36383fb07ea) (w 0x22ac3e987fd10ce 0x17ce1738355036e 0x1da43b381870b79 0x1224247845b0802))) (q (q (w 0x16f636586f3136e 0xcb44d182630ee1 0x1da2358c2f9063a 0xbe4358832d04c6) (w 0x16bc2f8845b0bca 0x1a3433d87530b92 0x86c2f985bd0dea 0xd540db82e70b46)) (q (w 0x179c22784830992 0x164c26281f3016a 0x86e4d98432816b 0x19242e387310ea1) (w 0xb9c4b8829b0ae2 0x62c052429b8a1e 0x11243b780490f82 0xf741fe8a3d13c6))))) (q (q (q (q (w 0xcf41aa8373104a 0x61c3d5432d904e 0x182423382ed0f82 0x286a227c16d0be2) (w 0x116c3a685e50b5e 0x61424785f10dda 0x5f430444838802 0x112422545a385da)) (q (w 0x1d405283ef0b46 0xdb422784830ede 0x179c4198261065a 0x90411f897d106a) (w 0x18d4329882703aa 0xaec4b382bf0582 0xd542c98199036e 0x4242648045067a))) (q (q (w 0x291a05ac0b503e6 0x1bcc37a882b0ea6 0x1140cc841e865b 0x249c2a8441f83e6) (w 0x1b5c2d644498b9e 0x17742f1857707ca 0x26e451f444b867a 0x15ac0918125014a)) (q (w 0xd5421a837307ba 0x26e43354123867a 0xd540db81230b5a 0x8dc0e780450482) (w 0x7cc05a8a49083e 0x48e2c984c50992 0x27dc450829b1165 0x48c40e82bf106a)))) (q (q (q (w 0x8dc11f81cf0896 0x292420f81ff040a 0x164c0db81f3016a 0x2d626484c5008a) (w 0x225c225823f0ce5 0x2232091c0450332 0x1d643a48125948e 0x15ac07888950932)) (q (w 0xe3c3cc883f10fe 0x16bc1f285ad06e6 0x8fc2ee85e30aee 0xcf41aa819903aa) (w 0x22320f9c0450ca6 0x1d643a485c70a1e 0x20a407882e70932 0xd543cc883f10fe))) (q (q (w 0x16ec4ea89d1112a 0x107e0cc850b0b5e 0xab2225c9090525 0x20a2227c32f0c42) (w 0x1e6441f887f13b6 0x6dc20f85db08b6 0xaf4022865306aa 0x132405a81f3039e)) (q (w 0x22320e7c593098a 0x20a444a81f38536 0xdcc1c7821d1022 0x15dc4ea83e50b5a) (w 0xac415b85dd0bc6 0x6dc0e781d103a6 0x11419e85930332 0x225c05a84c9098a))))))) (q (q (q (q (q (q (w 0x132426285930246 0x2d444b4123816a 0xd1c48785ca839f 0x7ce0f9882883a7) (w 0x179c44a81b7057e 0xdce09181cf016a 0x7ce44a81b703e5 0x7ca1c7c64d03d5)) (q (w 0x2d409181cf0bce 0x15c409241f3856e 0x24743ac87491462 0x1e641aa887f01e2) (w 0x22540f9883f06e6 0x48c0e781b70bce 0x112c1554123816a 0x6dc1738277019a))) (q (q (w 0x48c40881d1107e 0xaf441441cf816a 0x20fc07881cf03e7 0x2d4091881103a2) (w 0x73c4a48798839f 0x2d443f8123016a 0x11d418585d28247 0x7462b984a6839f)) (q (w 0xc2e2b583c70ac9 0x1eb21b9c94b0aa1 0x22c05243c7818e 0x107e29185ce87cb) (w 0x1c02225c9a10719 0x12ac2e3848392aa 0x131648384328933 0x25bc3a544c98986)))) (q (q (q (w 0x14ac296892a8aef 0x15443a1872c8a57 0x17d22d1c4bf0e16 0x143c2d145bd86b6) (w 0xc422f9c4930a46 0x2514253431188ea 0x18263a187008beb 0x188643c84f51159)) (q (w 0x1c32324c9110ead 0x2904383466b8e62 0x1ac628785c68ce7 0xb62363c7310e05) (w 0x260421842d9825e 0x22241ad887a8d97 0x11d436583108d9f 0xf4268431181ee))) (q (q (w 0x171447a855688eb 0x1b4e2c185dc8d97 0x13322fec5fd0009 0x3dc3e946d78b2e) (w 0x124c25f46f39092 0x1a3e348868e8e03 0x1c0e1ad84930981 0xfb210bc21704e5)) (q (w 0x1d0c3854707811a 0x1c361a080288e17 0x1eb2396c5b10ba1 0x14e44ea474b85da) (w 0x177a3abc5e30bbe 0x16bc154876785f2 0x266c34a47698ae2 0x144c34ac34f0746))))) (q (q (q (q (w 0xc642ef47738a1e 0x178a3d3c9d5040e 0x23a2f0c5e10afe 0x6640eb408f807e) (w 0xdd619e837483af 0xdc22a0c5070a81 0xcfc24b4371867a 0xd4e19d8352892f)) (q (w 0x7620eac19903a9 0x141c2a141d98332 0x147e282851e8a87 0x146a0dac1970369) (w 0x6440e5451b89fa 0x7360c881cc8397 0xd3a13fc19304fd 0xcdc1b3434f866a))) (q (q (w 0xdae19b836a86cf 0x6ba1b4c33706d1 0x13fc29841af831e 0x14ce27f85328a63) (w 0x1252297c4ff0a5d 0x63c0d844958a02 0x6ce0c781b28363 0x1c0a2e0c18d0b81)) (q (w 0x3dc31445e389b2 0x17ce26b85f28c53 0x14aa381c4fd0ee5 0x17e4002452b89fe) (w 0x17be2f780048bf3 0x92002c5f70009 0x183401c40258c0a 0x17de32781fc8073)))) (q (q (q (w 0x7f2302c65103f9 0x198413f41fd8caa 0x193e331827e8c1b 0xe8a13fc66504fd) (w 0x1abc1d146518d5a 0x198635983a28cab 0xf021d1c6b50745 0x1b6c21e43c18d6e)) (q (w 0x199636e843c8cc7 0x10f2356c6e10879 0x1be424a443d8dbe 0x125637d84948d5f) (w 0x15d2359c7390ae9 0x1cfc2ba46b58e76 0x15d639e85748d6f 0x198a01cc7590071))) (q (q (w 0x1d3433246638eb2 0x1ace3a686b28ccb 0xf02012c7310049 0x1d0c35a43c18e62) (w 0x18b637a862c8d6b 0x18da356c6f50d59 0x1d142fb46378d22 0x19463a286508bef)) (q (w 0x18122f7c7470bdd 0x1d1c32a46058e8e 0x187e3a0861e8cab 0x18fa31cc7410c71) (w 0x1d0434e463f8e82 0x1a763a087148d23 0x1aba306c7410c19 0x1c9400246af8e82)))))) (q (q (q (q (q (w 0x7f639281fc800b 0x18ca30cc6e70c31 0x1b9c34b46338dce 0x1a7e373869e8d2f) (w 0x1b9235fc6e70d7d 0x1b9c2fc46db8dce 0x198637386608bf3 0x185a340c6830d01)) (q (w 0x1a0c30d46178d06 0xeae1d580168c37 0x5a19dc33b002d 0xccc00b468390ca) (w 0xcf619e80168667 0x5a19fc33f002d 0xec400b43a7874e 0x1b7640580168763))) (q (q (w 0x5a36fc85b002d 0x21b400b46e1909e 0x1b9e43480168dcb 0x5a37ac853002d) (w 0x217c00b46f99072 0x1c563c980168df7 0x5a392c857002d 0x541da40179046)) (q (w 0x3600683b4802b 0x125a008c0110769 0x1fec34143b5833a 0xcce3f28332892f) (w 0x125219fc19d067d 0x6543574495832a 0x1abe3ec86dc8d07 0x1b8236ec7f50dbd)))) (q (q (q (w 0x200c37246df8fd2 0x1b963ff86e68dc3 0x1be2373c7ed0de9 0x1fe437d46f58fc2) (w 0x1bee3c487148df3 0x5a38ac7f10e49 0x5dc4d340178fba 0x1c0e19a87028e4b)) (q (w 0x182c30481d10521 0x143c2e387550e9e 0xaa20e8c1a709ca 0xefc49547318cfa) (w 0x129c25484fd041e 0x20941ad882c8e73 0x20cc291882c8e77 0x22841a3887c8e7b))) (q (q (w 0xb9c17687aa8e7f 0xd3403d84268e83 0x109e473843080f7 0x19b43a1c6c7094d) (w 0x13940e882910ade 0x7442b8850f034e 0x1d160c189ce83a3 0x143c3a3ca150661)) (q (w 0x15bc2e2474d84c2 0x1d6637f88d5094e 0xcbc2a882350cb1 0x16cc347872f0746) (w 0xe323b9c6cd0d92 0x28b4214479387fa 0x1f1606387af822e 0x7c23e8c9850719))))) (q (q (q (q (w 0x286437b84a30c9a 0x9840c187450fa2 0x28623f2c3fd00be 0x45a288c51107f2) (w 0x1dcc39b47e98cae 0x13945058a0d0846 0x27b23b9c50f04c2 0x70c33847fb940a)) (q (w 0x3944fa480b837a 0x148c0e084be9047 0x117c2db48398926 0xfcc1fc83a28b6f) (w 0x214e0e08700909f 0xb6242bc4610911 0xa940f742818502 0x984198485b822a))) (q (q (w 0x13f427f855090bf 0x6440c781ea90cb 0x1934317885a90d3 0x3f4002862290b7) (w 0x7bc06580bf0066 0x21a43178117022a 0x3b42fe40fd8c9a 0x45c08a80cb017e)) (q (w 0x39405f81108c47 0x15402685fc90db 0x188e4368623118b 0x16dc465c9050911) (w 0x39415445b788be 0x6e432c85fd04f6 0x7bc0d481a3037e 0x9f415448dd83e2)))) (q (q (q (w 0x2372479c0e511e3 0x1222462c8f3118a 0x38c08848dd88be 0x1b1437640e3817e) (w 0x67c14e49018912 0x2ec08849118172 0x704260491d81ca 0x17e249bc493124f)) (q (w 0x128c2ab40bb8176 0x17c1fe838d03e2 0x252e0df82aa9293 0x2546040806f014d) (w 0x255624985230979 0x4524afc3f9091d 0x1fca4b1c04d01d2 0x25a60c78195094e))) (q (q (w 0x452411c0ed1045 0x23ac472496b80be 0x216428784a491cb 0x171a4b7c3350672) (w 0x213a4b8c4fd0a06 0x123c2d982c90cb2 0x1712164c5cb0b8a 0xb2616489818a06)) (q (w 0x168a4c2c5b50b91 0xcd4210499b837a 0x45401981ec933f 0x269e326862f009a) (w 0x12aa32dc5f70cb5 0x194435c44ab8046 0x140425346518806 0xb2c3068a088d73))))))))) (q (q (q (q (q (q (q (q (w 0x18362b984c08597 0xa9a4d6c1a903d9 0x13f44c049b38456 0x6440c781ec9303) (w 0x26f610685ca936f 0x26124e8c34b0bfd 0xd426049d385c2 0x8b4114870093af)) (q (w 0x1540658116845b 0xe601c862493b7 0x197a4ebc03313ad 0x124c25249f393ea) (w 0x12ae0d484aa93ef 0xe861d0839f0805 0x27ee28184ff0b9d 0x11a424683d50b9d))) (q (q (w 0x1ae627e86b887ab 0xcaa502c2ff0655 0x45a50ac2e105fa 0x18bc02689a71222) (w 0x180e02686029223 0x3400a80110db9 0x26f610789bc934f 0x286e0d4805503e1)) (q (w 0x287608b8a2f03e1 0x100c05f89f50d79 0x267c02680590846 0x288e1dc85fe943f) (w 0xcba519c4690ba5 0x16e42e84a3b860e 0x28fe1dc8420947b 0x215c4b180e31319)))) (q (q (q (w 0x1c7428d498d93b6 0x38c3384a418cc2 0x18bc50a89db12c6 0x291612b824f0d1e) (w 0x274c51f83d31255 0x1d54247848910ae 0x93c52286cd0dee 0xbac3384a4584ae)) (q (w 0x258c07183071493 0xcbc1988a1513b6 0x122437b868f0c5e 0x123c1dd892a9497) (w 0x16c417583d50b8a 0x22fc08a43d591ba 0x293e17c85dc949b 0x251a502c2e11409))) (q (q (w 0x1b9a528c24f04ae 0x221c00a800d0022 0x274c47f8a1494a7 0x295e49584c714ab) (w 0xb3423c86db14a1 0x18dc195813d02a2 0xef42e587550d1e 0xbb41e9839f0a2e)) (q (w 0xbac1838a56827b 0x17ec3448331065e 0x18120a8c4c7131a 0x246435d874f13a6) (w 0x15402c8a1f0806 0xe7e33f8312859b 0x131e4e988ff1409 0x19fe197897303dd))))) (q (q (q (q (w 0x17e409580c50275 0x172452885b30c66 0x22d4301891d13a6 0x1a3c317863711aa) (w 0x4ae17686f70dda 0xa9450489ad13e9 0x180c08a82fb01ca 0x1a3c317864d0656)) (q (w 0x11e209dc5c90eaa 0xcbc31183030dd2 0x5444e886870c4e 0x19fa0a8c48f07a6) (w 0x9223cc1b90602 0xef40d480550956 0x180c24789f50772 0x18bc304891311e6))) (q (q (w 0x1d3c3a887530cfa 0x24ac28b85c50eaa 0x9612782571412 0x171446285170745) (w 0x1a2446888d50c8e 0x9419786850d0e 0xc142d8846908be 0x232c48d4025898e)) (q (w 0x45a255c025077b 0x18bc4ed46db8c02 0x22d646888e48dd3 0x7b2339c67303dd) (w 0x124c0e084a91352 0x239606587ae918b 0x136c42983d90981 0xc2a48ec1c10926)))) (q (q (q (w 0x251a277c4ef0a6a 0x1a841b34973861e 0x250c311891d0982 0x124c37b86eb0c5e) (w 0x1c24260498d8382 0x124c32883671446 0xe8636083a10d42 0x17f431180bf0cad)) (q (w 0x55405043a18742 0x18bc30140a1814e 0x292a0aac6f7131a 0x11b62368657948a) (w 0x2354210849d0b89 0x79c19786871216 0x23020f3c5b1060a 0x79c01288cb9196))) (q (q (w 0x136c1d04025860a 0xf4c24441e78382 0x136c4c6848f03ce 0xe8646988f283cf) (w 0x284c1d189f50c46 0x1b6e36d832e8c47 0x258c07189db13e9 0xbac28c849892c7)) (q (w 0x198c37544998346 0x18cc22f88dd0252 0xfc41fb89471256 0x1ebc3e88499017e) (w 0x198e3e284e70b62 0x93c07e86cd0841 0x3f627384c70cc6 0x264a331ca2d0841)))))) (q (q (q (q (q (w 0x160c26647c58b62 0x13b42f385350bb6 0x176c2c184ca91bb 0x13b446e8535016a) (w 0x19f438848dd8bce 0x148413a8701054e 0x1d5a4c6c5db0b1a 0x26b617a82f3063e)) (q (w 0x11e249ec2ed1279 0x234c1564479849e 0x117c50948d3822a 0xe8408a445f88d2) (w 0x262a1d0c82313ea 0x117c50485b904f6 0x3b41a6834b0742 0xd2c31143a191a6))) (q (q (w 0x145c311498b869a 0x1ebc48785c50196 0x234c076898b0b62 0x16cc24c45b78b6e) (w 0x17e42fe89470746 0xfc41fb80bf0196 0xd1c27387d10f5e 0x1ebe41181148c47)) (q (w 0x4ea3e8c3470cc5 0x11e431182e10b6a 0x2494321413b89ce 0x26dc4d484a8921f) (w 0x4ea4c5c18f032a 0xd1c4c5862303f6 0x1cdc361413b89ce 0x1f443d78a088c47)))) (q (q (q (w 0x1ebe1a384e71316 0x13023e8c9150911 0x136c24981c10ce6 0x26a62748a109317) (w 0x26de0f78a2f0229 0x191c353872f1291 0xcba4a4c6890d16 0xfec2474a0590b6)) (q (w 0x142c2ed88b09423 0x1bfc2524a1f8a0e 0x12ae2d884aa9447 0x22b400a80110dc9) (w 0xfcc4fe85329497 0x15440e081b90e9a 0xab44b488650aae 0x1a2c46886ff0e5e))) (q (q (w 0x143c19786850d0e 0xaa24b4c4e504c2 0x122a4fec68511a2 0xe7252bc557142e) (w 0x171252cc40d06a2 0xd0446d4a5b8b66 0xbac28a874691b7 0x4f416687e894bb)) (q (w 0x4ac244848f07a6 0x4ae063824f04ae 0xe6209ec0690735 0x22d2166c93106a6) (w 0x90c0ea48b5860a 0x28aa498c4d10996 0x4540f08a2b8bf6 0xc1401284ab11a6))))) (q (q (q (q (w 0x29660378a5894bf 0xe4a1dac5090769 0xe4a013c39b004e 0x1a141974a6186a6) (w 0x150245ac305116a 0x244c2444a63848e 0xd44206839494cb 0x14843804a6780de)) (q (w 0x1c040ee855094d3 0x173a535c72f094e 0x173a482c489120a 0x8ec10b4a6d8b62) (w 0xc642ee423b813e 0x9b413489d5040e 0x1d9e3b3898c94df 0x1cd24c6c109086d))) (q (q (w 0x143c197855710b6 0x20f41fe82611292 0x16b42f382b71112 0x17c0c1858f131a) (w 0x1644440886f09ce 0x16142c587669293 0x9a404580a28b17 0x14e418f85dc8ecf)) (q (w 0x1ebc17d88d2931b 0x231400080ed0346 0x11e40e083470276 0x221442882b7107a) (w 0x21bc273805f0306 0x22044a484ed1106 0x222427387e48277 0x4ee440886f0276)))) (q (q (q (w 0x1ebe0c184e70955 0x60c1a3846d01f9 0x221442887eb00be 0x4ec445888110de) (w 0x221442887eb0f5e 0x4ec445888110de 0x1dcc2b789e481fb 0x11b615b883c8277)) (q (w 0x1184346891302a1 0xc0c32b8a45065e 0x60c44288510fd6 0x29bc2b541518b9a) (w 0x14d40f3888288c3 0x1643ba841108c2 0x1fb44438055009a 0xddc44288510fd6))) (q (q (w 0x93450246578a8a 0x294c37b84ef0d1e 0x116c23e847b0912 0x179c2c8818311ba) (w 0x24444ed81e68ee7 0x26b442987110c5e 0x4ac2b587b10a42 0x1fb4443824d04be)) (q (w 0x116c2a285cd110a 0x55424783ef0912 0x4ae0c187eb10a2 0x216c2f0871114d1) (w 0x79e0e0867f05f2 0x116c0f3858b0255 0xed40e081550912 0x21443f587731106))))))) (q (q (q (q (q (q (w 0x5443e3865706ee 0x11b42c885e70b1e 0x4ae440818301fa 0x180c4e983011491) (w 0xcbc19889db10da 0x1a3c31788d5049a 0x294c37b86ed09de 0x116c23e847b0912)) (q (w 0x4ac26d888311ba 0x1fac2f381510f8e 0x3f40c1888510a2 0x4ae2c8888108da) (w 0x282209dc50f0275 0x4344fa89690602 0x154026813b017e 0x14443a682eb05c2))) (q (q (w 0x9842878a1907e6 0x171209dc4e50306 0x208c2d9811513be 0x1fa4504892b0196) (w 0x28641f9813b08f2 0x1d3417082eb0a22 0x222427282610a1e 0x21443f585cd0256)) (q (w 0x22042368183110a 0xe8447285f88257 0x93c12b81e114a2 0x16da0a8c3050306) (w 0x28cc4ad83d50372 0x1a3447588d51226 0x54419786850d0e 0x131c25580e501da)))) (q (q (q (w 0x16c40c18a5f004a 0x1fac095888b060a 0x2204236888510a2 0x7bc2bb82c8804b) (w 0x17cc293813b02aa 0x124c0e082eb0b46 0x220c130850f0e9a 0x135427a84f11112)) (q (w 0x221442887eb004a 0x11b407e83770306 0x179c2d640259102 0xf5c24640ed8b22) (w 0x4ae1298a3a81fb 0x45209dc0c70845 0x8b419741518702 0xd1428b84a482ab))) (q (q (w 0x79e1b5838483c3 0x146c1a786970e39 0xd1630384a48593 0x9921b5c34b0841) (w 0x71c15343818cb6 0x72415543a18602 0x11b6390853087ab 0x122212dc25b0661)) (q (w 0x32c214415382a6 0x48c2664479869a 0x48e2c885cd0996 0x1152255c2e70b8d) (w 0x1d6a22ac4590752 0x16c422444598d66 0x16c41b944498a46 0x40435743738a1e))))) (q (q (q (q (w 0xec23a44c781fe 0x13be1ad898688eb 0x144624489030861 0x15de48589e71025) (w 0x1fa2c5c4010aad 0x100450c407f8c36 0x285c24745b784c6 0xfbc1cb45f38aaa)) (q (w 0x17ac349834e8c0f 0x195e46b85ca8c37 0x133232dc083014d 0x279a05ac4cb016a) (w 0x204c33fc8b711fa 0x20741ad89b88d27 0x1a5e2c98591102a 0x121c2b783830981))) (q (q (w 0x17fc33586eb0b92 0x1b4436a88cd11aa 0x15a21c1c35b116e 0x122238ec50d07de) (w 0x241c2604721934a 0x1dd61a389388ee7 0x129a214c3470851 0x14423d7c49309ae)) (q (w 0x26f419847b188ba 0xa9a3f4c2eb0fcb 0x10ca3f6c1910326 0xb9c0e8482381e2) (w 0x1b44485899e90b7 0x22160c1811090db 0x178246bc3371045 0xcdc49348e58a72)))) (q (q (q (w 0x11f42f049038672 0x9c53049118a6e 0x2526278885c9273 0x25721c7c38f0e09) (w 0x13d4076495d8316 0x26962c985ac92d3 0x9340fb49bd89e2 0xa4419881b7033e)) (q (w 0x1a3c13b82e7146a 0x18bc08a80490c16 0x3c419b88230db2 0x277e4fe832a83ef) (w 0xcba4fec1770911 0x136c2544a0584be 0x208442c8809034e 0x237442e82bf0582))) (q (q (w 0x21762c88339066a 0x16b250bc5b11235 0x240a519c59309da 0x1292481c96f128a) (w 0x216c41045c38b86 0x28d616082bf1012 0x202415e81f71041 0x1b4437f896f09ca)) (q (w 0x28d43c881831046 0x10b20fbc33710b2 0x208a436c33710da 0xb32467c389119e) (w 0xdbc2d6857908ea 0x11d62c9800709e2 0x25ba51ac5830245 0x21642718385144a)))))) (q (q (q (q (q (w 0x25be1fe8335066e 0x177a02dc05b0229 0x28962c885db14c6 0x13e443389031011) (w 0x1e42481c4d509ea 0x233436388d710ba 0x116c4cf86c30d92 0x119450b485d90da)) (q (w 0x107e2d8841e90db 0x19d24cfc2770525 0xbac4ee4a458d66 0x292618282a893bb) (w 0xa42481c9031291 0x240c0fb494985ce 0x21320fbc855106e 0x214442a81f712de))) (q (q (w 0x21744dc886a83ef 0x7dc4338855066e 0x239a0fbc83710a2 0x15aa41bc465060a) (w 0x1f8c1c0484d880a 0x5f4195438190c2 0x214623384888fc7 0x2da42ec2bb03ed)) (q (w 0x16644b641338266 0x239e173832a90c3 0xbcc140c3190501 0x9b4134820713aa) (w 0xbec05586709207 0x25b615383a10556 0xe741f3803d06e9 0x77c1c443e78726)))) (q (q (q (w 0x134a4b7c5e306b6 0x72a52fc5350b2e 0x72e25e84c10462 0x2412383c4070e0d) (w 0x60c4bc49058b62 0x30c06985fc92f3 0x4400a86fa94c3 0x2c2531c7a1001a)) (q (w 0x3c421840b1815e 0xb3c1034a69919a 0x22b40068a4a94df 0x24b6080892c9497) (w 0x18e407c894b0361 0x29c64a38a090bf2 0x1502109c2130b95 0xa42124c24907d6))) (q (q (w 0x235449982ef0426 0x7fc10182f68427 0xbde1e8836883ff 0x25f21e8c4650861) (w 0x164c40087f706b6 0x25221f5c1910b22 0x121a2a0c18f0326 0x14d43fe894987fa)) (q (w 0x177422d88b70fee 0xfac4df88010bbe 0x16bc3f682f90322 0x1cdc35a89b487d7) (w 0x64c2d887eb08ca 0x1cc3eb49b5832a 0x1ce13182610ed6 0x1f6c173893f0a81))))) (q (q (q (q (w 0x7a433485408ed7 0xafc16087db0fae 0x1fca334c18f0322 0x10d4461c7e71186) (w 0x1240398668927f 0x26d440085e70ffa 0x19a60c7893e80e7 0x49c0b682bf0ed5)) (q (w 0xb043eb46698cd2 0x1ff4039866904c2 0x2e44da88010bce 0xafc3ed40738fde) (w 0x19d449985410cd3 0x1f7c0c981910556 0x19ba3b5c0e10206 0x5dc233854114ca))) (q (q (w 0x1dac3de87eb0fde 0x264a039c0730cd2 0x1314260466985da 0x16412f86da898b) (w 0x6441ad84c08db7 0x16cc39b476b832a 0x24fe1a384a88f7b 0x26d60ca818f0dfe)) (q (w 0x1e1a434c26110d1 0x3c41554a65857e 0x1c14326886894e7 0x1fcc434c50f094e) (w 0x13e427a87d70ffa 0x29d626a8195031e 0x21a60ca818f10d1 0x1dac4dac9b50e11)))) (q (q (q (w 0x21a43fe84ed0fee 0x29d43f384d50fe6 0x17d43b548698fd6 0x1ff43f987f70a1e) (w 0x21a43eb84f709e6 0x63c26a8a750fce 0x29ca2fac7eb032a 0x173a3b5c1930322)) (q (w 0x181a434c5b108ca 0x45424783410092 0x18b448983550842 0x19d433d8a311216) (w 0x644078876b0306 0xadc3ef8a650326 0x17d62fa87ef0fd6 0x45402f82bd0fad))) (q (q (w 0x1dac0c1867b0c5a 0x1f9c15f878701e2 0x1f7c3f587ef0bea 0xffc24745f5856e) (w 0x1dae0b988508c0f 0x2002426c5371099 0x1fca428c591137e 0x182c3aa85cb0a1e)) (q (w 0x17d43ed82e70a82 0x121c1f783e694cb 0x1f9c29a845b086a 0xfac2ee85df0682) (w 0x250448985af0842 0x19bc03988cd0e6e 0x15044c788010cce 0x1fb417c82e7137e)))))))) (q (q (q (q (q (q (q (w 0x1f6c0ca81930322 0x1ce53287fd0bea 0x1ca0cac5350245 0x17d43ed819110a2) (w 0x26d42f140738fde 0x13b43f387f30fee 0xfae26a819109ea 0x13e43f9829b0fad)) (q (w 0x230c2fa87db0322 0x63c03983eb0ffa 0x17d42a087da80e7 0x1ce03986751266) (w 0x1ce03982bb0fbd 0xa5c2fa82e70fb5 0x64c21186cd0c16 0x17d43ed80cd031e))) (q (q (w 0xe4a039c0730f0e 0x63e1a0835507de 0x1c420c8c9130e1d 0x13b40ca41938c16) (w 0xa6e1aa8398832b 0x1e42039c0730fd5 0xce434143eb90ba 0xce619c84948a83)) (q (w 0x237224ac8d707d5 0x164c05a45f58b2e 0x1a0e26f8838816b 0x4aa3c3c4d712a9) (w 0x5f449e412b82ea 0x1b6e0bf86da82eb 0x231203dc0cf00f5 0x97452e479189b6)))) (q (q (q (w 0x106c1d284188faf 0x133c2c084d28833 0x133e26d88528837 0x2ee03980c50175) (w 0xb1405589d70ce1 0x7ac14a82910456 0x193430589a30556 0x1cc0e082770cfa)) (q (w 0x7ac1068290818b 0x9dc326860b018a 0x243c0f540c58382 0x70426d822d046a) (w 0x2ac2fc420d899e 0x12a4155802313ae 0x24cc37f88d1052a 0x7dc13b86450c86))) (q (q (w 0x136c0d38493053e 0xa52116c0730382 0x9dc30580c50036 0x1ada062c29f03ee) (w 0x31438287390b66 0x251c11681ed03d6 0x136c48e829f03ee 0x9dc10684930382)) (q (w 0x1cc26784ff034e 0x8342da86b6841b 0x31438284a7041e 0x7b40f584cf09fe) (w 0x31624981c109b6 0xb14504852b0a81 0x23042e78215046a 0x19943b089810b8a))))) (q (q (q (q (w 0x1b444d888d50d66 0x9f407980ad0862 0x2b6039829f03ee 0x85411a82c51411) (w 0x26042e288c10b9e 0x1b444d888d50ec2 0x17ac1ae80f90866 0xa7c0fb861d0c3e)) (q (w 0xb144b9422d80e6 0x26042e288c1042a 0x1b444d888d50ec2 0x85450444d380e6) (w 0x1d6c3a489fb0b8a 0xb1418786b30e6e 0x1ab22a0c0730546 0xa341d180d50272))) (q (q (w 0x1d8446a86b31302 0xce42a085d30eb6 0x134c216835706b6 0x3c44fa85f90bfa) (w 0x8b414f81f701f2 0x4e4094422d80e6 0x146c2948661087a 0xb1418785f70e32)) (q (w 0x171446085cf042a 0x23543b086331302 0x1b444d8897f09a6 0x7dc056822d0862) (w 0xd241a38311053e 0x1cda056c0730686 0x3cc15185fd0672 0x10c4460835d06b6)))) (q (q (q (w 0x7dc46688eb085a 0x108a09cc073053e 0x1d2436185c9015a 0x2b61a383490272) (w 0x1c9c19c850f0a5d 0xc3c10a85750cb2 0xd5c1ad82a3058a 0x173c4fd85c50b92)) (q (w 0x1d4c21684311182 0x1b0c4a088cd11d6 0x2b603980ad0842 0xd1c09cc44b0841) (w 0xa36039861a845b 0x1aa4363896f0951 0x279c36186c91286 0x93438e42a38926))) (q (q (w 0x1b1c0f8838b094e 0x177a187c5ed0d52 0x15c44f6443d863a 0x9941c089f28897) (w 0xd6c25e438180e6 0x44a294c49309a7 0x22744d3452f81e2 0x195437184768a83)) (q (w 0x16061ad843288ef 0x173e079827d0555 0x23544858a030841 0x17ac30e80d48ba7) (w 0x14f42f240d580e6 0x3cc07c80d48bef 0xbac2e4461b81e2 0x96e0bf825a8c3b)))))) (q (q (q (q (q (w 0x52c122822114dd 0x9160b289230292 0x11c607584710861 0x24aa30fc6a106d1) (w 0x19c6039846f08e6 0x1ab607581710229 0x14aa35bc0731175 0x1cc405452b80e6)) (q (w 0x17ae03985ea8dc7 0x17ba002c0730009 0x1cc2fe45ef80e6 0x1c6603989f48bfb) (w 0x251a2fcc0730bf1 0x1cc32c471d80e6 0x1ce60398a088cb3 0x7f2302c0730c09))) (q (q (w 0x1cc49541fd80e6 0xb2e03982ca8ec3 0x258a3edc07314a1 0x1cc4b647df80e6) (w 0x1fae0398a608fcf 0x732039c07314e1 0x1c72320c5f90c82 0x1fac1d147ed8bf2)) (q (w 0x17ae2f586128fdf 0x17e431d406580ca 0xff42aa46138362 0x1fde23289008fe7) (w 0x1c523fec45d1201 0x224c00a800d0022 0x202e2fe83a29003 0xcac19882fb0fb5)))) (q (q (q (w 0xfc41ab83849073 0xaac2b984be90a3 0xa52429c67d1286 0x88c0a64295834e) (w 0x84309485d844a 0x3ea309c2910526 0x2ac06a40fb8bde 0x118c22e8a129177)) (q (w 0x23161a1880a9187 0x9dc46bc0f10551 0x243e23288c091bb 0x141c26680450995) (w 0x1a441b440458a12 0x1194056491d9426 0x7044d140ad8b62 0x24f62d888e09257))) (q (q (w 0x1d821b9c52306e5 0x16442ee49478a2a 0x85410649559162 0x9dc4958291061a) (w 0x190c4a188d11266 0x69c32286ff094e 0x129a10ac4db0926 0x8540f5438f871e)) (q (w 0x258e1ad8384842b 0x20c24b6c5970bb9 0x17f430f496f804a 0x25ce07984308c3f) (w 0x13cc4c7c0b51125 0x263a4d3c5090a0e 0x8044d3827309da 0x263e28482050a0e))))) (q (q (q (q (w 0x269e21080230c35 0x11940c180f11169 0x36c06b833c916b 0x20c24dac18d024e) (w 0x1e824f6c9f1057a 0x20c24f9c9ed0582 0x245c19449f593e2 0xdce26b8372922f)) (q (w 0xb0c44988b50049 0x206414f824d0f42 0x7040d382148587 0xafc161421589b6) (w 0x93444e82151062 0x85640c898f114a 0xaec15b89f50f41 0x8564f98215108e))) (q (q (w 0xb0e443846509dd 0x18a277c2eb0ec1 0x3e421945eb8bd6 0x22dc4434a0386ca) (w 0x23344c788a508b6 0x116c24386eb1413 0x141c28585910bb6 0x14142f3856307de)) (q (w 0x158c20888790a0e 0x85445888930bce 0x8044f9827104e6 0x85628282050a0e) (w 0xecc1d7831d0901 0x142c2c885db0bba 0xafc41842718a0e 0xebe12681eb034e)))) (q (q (q (w 0x60c1978a090d09 0xeba1d9c2f9049a 0x211c50481c10c86 0x22741d987a104e2) (w 0x142c2c885dd0bb6 0x13544c788a50a0e 0x60c1974271842a 0x15141388620875f)) (q (w 0x81410081db04e6 0x7d440c4271842a 0x9ca138c21504e2 0x854138856103ea) (w 0xa9a0fac201040a 0x7d444942718c1a 0xc3c36a842c83eb 0x1e84418805f034e))) (q (q (w 0x135428382bb056e 0x227424985611032 0x9cc2a2862106b6 0x229410a82050402) (w 0x7044be430f931e 0xecc18788468767 0x22941ad889308ca 0x20640fa88b1131e)) (q (w 0x80413985450c42 0x8064438215040a 0x250c39487f31125 0x21e426a824d09a6) (w 0x148c44e849309f2 0x85410084f7115a 0x263c45281f51162 0x196439341f5910e))))))) (q (q (q (q (q (w 0x85629387608403 0xcc2187c8c3090d 0x1384151428f851e 0x60c06689568547) (w 0x159445682e71126 0x20c4282850703ea 0x206415d87a1056e 0x7521d9c89d0572)) (q (w 0x1162c984cd008a 0x69c3d789450419 0x81428380448ac3 0xb8c2b040458a12) (w 0x74628781d105de 0x2552102c95311b9 0x141c28582f9060a 0x20c40e8889c8ac3))) (q (q (w 0x3c401241d19032 0xcbc34288d1055a 0x224c306c2610306 0x7040e882bf0f42) (w 0x27cc40c8045114a 0x7d42b288ad0ac2 0xecc42385050a0e 0xece41b8430808b)) (q (w 0x22c22b0c46501e2 0x704456844d0bce 0x211c40c883103a2 0x229415d82c1057e) (w 0x1142848507016a 0xaa4055861283a3 0x72413b892b0526 0xb9c4df89dd0d62)))) (q (q (q (w 0x1d8c305867d0b62 0xc1449e875b11aa 0x7460e888928c27 0x295a1d9c4650765) (w 0x179432c845b109e 0x18343d882f90602 0x70407882eb05c2 0x2064012874d04c2)) (q (w 0x142c15b82bd108e 0x60c2ce886309f6 0x135c0e887a11126 0x14242838123114a) (w 0x1142f388ad0a1e 0x22740e887a113ea 0x20642b08024808b 0x1e8415b82bd108e))) (q (q (w 0x27d402288b103a2 0x11644981d10f42 0x1d444a1860914d5 0x48e24987490e9e) (w 0x23820e8c465090d 0x1d7c35885510646 0x250c33588d50e52 0x16c4291850f0e12)) (q (w 0x13ee3e883308647 0x25ba284c45b14ad 0x1ab22cec89d135e 0x109a300c32f0c02) (w 0x279a213c30501e2 0x1d7e2e2860d939a 0x9434788e71061 0x261c246835b0dee))))) (q (q (q (q (w 0x287c22d84d50306 0xfbc27688a505f2 0x17740fa85050ad2 0x142c2d3859f1162) (w 0x2064310805f0a0e 0x224c02288ad09ee 0x1fce48482908fa3 0x69c17382771256)) (q (w 0xafc4238831106f 0x22743e887a10576 0x13dc2768819114a 0x22c42ee82f9115a) (w 0x142c02285a70b3e 0xadc42347d18a0e 0x167442d883114d2 0x1a1450f845b113a))) (q (q (w 0x27b440c8261065e 0x177417c81830fa2 0x1142d3859f1162 0x21e644985070a16) (w 0x2274443c1a70521 0x238619486871266 0x20c413082e704ee 0xb0415f88471032)) (q (w 0x1f4443c87a10576 0x142c45885dd05f2 0x1142cf85a70a0e 0x13540c182c28a17) (w 0x169c283856907de 0x1e8402f81f50a0a 0x13dc40c84ed114a 0x142c0228621115a)))) (q (q (q (w 0x184c41841f59126 0xae415e88a5108e 0x142c022886309e6 0x22d42ce42c383ea) (w 0xadc423889304c2 0x1e8444e885b1062 0x7d416188190a16 0x24ac0d387f283eb)) (q (w 0x206427688a5113a 0xb9c28583050582 0xafc4188277008a 0x1160fa82bb108e) (w 0x114456826111c1 0x20c418282e704ee 0xb0415f88471032 0x11628581f50576))) (w 0xa9a0fac2790521 0x17e43ed427984f6 0x68c12b81f08587 0xa0b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,810728206269186100),(18,815204864639705113),(19,8560262142083443769477),(28,84929621543246900267909127),(34,235),(45,10330505461644010897425),(50,178283314408939000453610389508),(57,28317776298909169624835092882556359134184931999748),(61,3726512536461103996933),(63,15089778950056423038980),(71,113260906021007),(80,62870636590030026458628232),(86,572010484829069367),(88,8191075032088595030158),(90,1071984270166999137),(93,14942159953224739758086),(98,7261835529744121302002566739337252),(106,163423802254450952530827460612),(113,1261025489930362899),(118,1148552061573202136),(125,163424406791147737239764647940),(126,12986944721041146568736),(141,4685932415216370892853),(145,943344466148634024904693162025),(146,208915397484640),(149,175925014814737),(153,66196437058138960729112723),(154,3557179421),(156,468418346611146760),(157,22817251353),(158,70125667467947571359654023),(160,67103537305263849730130062),(168,84627796074365790785314838),(169,12986944711692143288343),(170,886461786031288140784453672992),(186,67076719362077),(199,8560262138227098968133),(200,2941281),(201,2941237),(202,140203907670242),(215,10773132750418941878276),(216,10773348923201055662084),(217,10773348927599370608644),(218,12684951717),(229,7261830578286269596025549368918022),(230,10847144907794660253702),(231,1720444884831887391),(232,1585336894333050960),(233,59380406493244),(234,819750800968704134),(235,1035927981531660455),(236,1035923583082487942),(240,13134550210374361784393),(243,54504960150234700186573878032471719942),(249,11342184500),(250,1387141674538803236),(251,1491011),(254,1806001728584532012),(255,12685050031),(256,1652879341253935148),(258,26296424243129542303285273),(262,886396201694690895436865437737),(265,229251731570733),(266,18777597050402363529304283675741339692),(267,1080961229026295973),(269,170979897163798),(270,9445818464106941382829),(278,468429891953041416),(285,4868293341433909987079714912698504),(290,318541185977412686956187226029941211709588),(292,131957436235919),(301,1441184869127495697),(312,886458763716739087169086742566),(316,1396149973305188390),(319,14905230450026009223186),(320,77078245219249011094184093),(321,7748447747163028619411),(324,188572754493520),(326,247610980104290664207699984388),(327,11806154924345126027285),(330,11363649242107862130708),(332,10330361346455935041553),(333,8560262138234817019975),(337,3800484190580187365417),(353,262463237744567271133242507268),(356,277331515718200808123054522372),(357,262462330902642123870004674578),(358,8560262138234951237764),(360,103915929829531),(362,628940642055360348704992313486),(364,75564874335441879278280861),(377,8633927506343123763357),(379,12027736547755672788998),(389,9445818464106941358256),(391,980554900497293905711885549634),(392,69824827285535),(395,436893148346974240),(401,13245334264205521248357),(406,1589869632696492084),(409,80273342496835),(412,224307217989731),(413,887298196832829572),(414,896305396087570564),(415,124804368744580),(418,486445941139456068),(423,11953940561512800755716),(425,13691822212),(435,12027664488512367419398),(436,12027736546106405347334),(437,22817841229),(440,126457663258823),(441,4685981958111746310192),(442,126457663250566),(448,18610368442077862137924355328336510980),(449,31133418946813199529771046),(455,267426484283635801780595769380),(463,120897230824728158263427102),(464,1396172513025081391),(465,15053020595190753755202),(467,923326993851793540),(469,932334193106534532),(471,1441205211233648665),(472,986377388634980484),(473,572010484828921878),(474,1884387),(478,4686022487209387941920),(480,15680218895398507937804),(483,819740897712480277),(488,1540300898059345942),(490,11437445226701466550279),(498,62870636662092569238446216),(499,72241878047170969931948228),(501,548888),(524,131955422724240),(525,1071984270166769830),(527,1720444884228038750),(531,572008835561480217),(532,186923755315220),(535,29319919505397767626555414),(542,77380661420849020725026975),(548,38387564223371075929227312),(549,4026949652),(550,69822679785510),(551,2287643989510319243286),(554,1810588),(556,210564664803378),(559,119688342092277903713206338),(560,348491517859476152316911272690107876106385),(566,14462814868921438027822),(568,1540281106178498585),(570,1153048512697016455),(571,2555846082366163931527589801771038),(572,186923754921989),(577,3121509),(586,188022327369783),(587,80273342496875),(588,4501473983876278100009),(597,208915397443637),(610,31435871780660139646042134),(611,6198822165229935296552),(612,33249297426088228964057110),(615,13208364209366676987945),(617,108202919607636519910301769),(631,262470492037476332793393266734),(637,436900844928368672),(642,10920940921525658525704),(644,552155413660648863493387583520),(648,436900846740176918),(653,13429734148748914294828),(655,15906472108),(660,108202919607636520111628361),(661,314470321470415540720478142508),(663,10330568524683177787400),(664,13503584177088541343790),(665,13503584176538181550126),(672,119860593524836),(673,1144046262788145326),(688,572010484828921881),(691,227054990180374),(698,235303676428338),(699,229259449278504),(704,1540287703248609302),(709,111225344855152483302244369),(721,279807698323500495343442067494),(731,4169450606599229145105),(734,463918595274096660),(736,7674552683927042113669),(737,107598936313174022259507261),(743,1396163716931960851),(745,27985395789),(747,1441184868859117585),(752,1153061708313116862),(753,13208332683068834390054),(757,178283313818643190094904737796),(758,3481897),(759,1769950938648330244),(760,436900846740488224),(761,34156213156237183216386080),(762,1148550411634589793),(763,77078245480481981489201327),(764,1823994134176776196),(765,3449113),(766,1842008532686258180),(767,3416132),(768,26296424189073700914667528),(769,10330424401798990340103),(770,1769972931565568044),(771,1585320400047570961),(772,3449189),(773,3547445),(774,25569304649),(775,1860016886029533206),(776,17593863946260),(779,3350793),(780,3318029),(781,215421516141055859897210675204),(782,25502367789),(783,252563344724350999821138575364),(785,187474920620082),(788,1396163716931960863),(790,3514649),(791,3547417),(793,3318043),(794,10268082216),(795,3547421),(796,3252517),(799,3252519),(800,252559716987521837668862312452),(803,3449129),(804,3137845),(806,3547433),(807,14757656497436332810258),(808,2271892346101135253292025345753104),(809,100067437764742),(810,14499618272979467206722),(811,486442091439161376),(812,1842030525603495980),(813,62870636653085369849487496),(816,14942340130748496445506),(817,2302020),(818,1878068121131769882),(820,549492487161643037),(821,3481959),(824,2576128491667288936085707345477676),(825,13245230645675735433224),(827,3449143),(830,3547447),(831,463926293265309769),(832,3350847),(833,108203546837467422882455593),(839,3547457),(840,3252551),(841,6198569931210914078760),(842,2150183033198643116711202311913476),(843,9113448230482069757992),(846,3252585),(847,3318087),(851,3449161),(852,3481929),(853,2695465),(854,1261055726500126728),(855,756685010740740136),(856,1711434936194211900),(857,229256362475570),(858,231455385731122),(859,7748194942241286634894017040072748),(860,1603340298196131876),(863,3318097),(866,3416084),(867,3481957),(869,4501514520123631337520),(871,1080973869248733255),(873,9445881518900173889726),(875,9408911461862038323366),(877,279245718563225617),(878,80273342496868),(879,900800198816596040),(880,1143994578694602878),(881,2150190453584585897409895756611588),(882,1080944183911415920),(883,80273342496854),(884,1950081180787482629),(889,8855256897381701705751),(890,819735405523927094),(892,1035908187637710950),(893,684627416702812184),(895,3416421),(896,13208364209916567396390),(897,34156176199688195116933124),(899,71939277553794800009076881),(901,3449191),(902,6051198665896525602885),(906,80273342496864),(908,1787965337157812228),(910,1819512527466643500),(912,4686022487209387999264),(914,572024229395562527),(918,210015244632126),(919,3481969),(920,1950092727203282966),(923,227057339220018),(924,1783483730447679532),(925,8486403092793753395252),(926,8855473082259450224692),(927,139651399532613),(928,12080873533),(929,15680218908594258329636),(930,1585329197751541785),(931,59377654824992),(933,100066027610166),(934,508962287256936480),(939,633902378211998707192077582498),(940,1878060425221546020),(943,67077457879113),(944,262470492037476332793191841836),(947,72845455265533977341075596),(948,767600205018338591858888204310),(949,1585320400987086873),(953,12654934865557425012774),(954,3837377684774920159252),(958,434205),(963,13208440776058035019846),(968,31133566403654604560826376),(969,99136086640987943144554504),(979,5192928282312435154891671529078943),(983,13134590746619634556964),(984,436899197472735254),(990,227055728549938),(994,572010485298724896),(1003,7583670304),(1005,1819512527466668073),(1007,119996218070693340481052697),(1009,1441205211233746973),(1010,1711543784288133152),(1011,421967749342159458715783104809592705564676),(1012,208928684482592),(1013,1842008535035191302),(1014,262463237744553761983627837444),(1015,262470492037476332792856092678),(1019,572010484828733460),(1021,4026966036),(1022,436899197472735252),(1024,119860593524832),(1029,262470492037476332790507159556),(1041,1540278906014588953),(1051,3800484176835083935785),(1052,122113314174699270299787296),(1062,77380661380308926490812592),(1063,123314603042287727034376258),(1064,99135754568063921825587268),(1065,1072180899670766655730818007062),(1067,1585320401255530527),(1069,62129185398825),(1070,8744747577974843482260),(1071,1441214007192395808),(1072,9408965508355497320607),(1074,1657386792460812336),(1076,1720444884026662999),(1078,1720444883154165815),(1090,1261061223655587860),(1091,11363649245956354228265),(1115,1540287703718486089),(1116,1540287703919812687),(1117,163423802254450953630540414980),(1118,77078245480485829578571935),(1119,2892057),(1120,210015244501054),(1121,119687567288493311217205314),(1122,2150158270770895451292580360273924),(1123,28412966809682178847457288),(1124,2810177),(1125,572010485298741280),(1126,3383639),(1127,257517825001475639486164705288),(1128,3383607),(1129,18740379517029239962648584),(1130,3416445),(1131,11437373172956055093273),(1132,549498534677430304),(1133,8560262138230790037573),(1134,11437373172956055117849),(1135,10330568524683647590420),(1137,154487222747158),(1138,9445881516150320775343),(1140,1144019320726470803),(1141,3383679),(1142,3137917),(1143,56826191963905616159858828),(1144,1396149973036482579),(1145,1396149973036507155),(1146,3121521),(1147,4501514521223411597392),(1148,13208364209916567396422),(1149,119303454654488),(1150,2810197),(1151,3121473),(1152,53332622442516),(1153,5172611206758950477435745191829649),(1154,572017632325910560),(1155,2941271),(1157,3416405),(1158,2892117),(1159,1720444883154165822),(1160,9445881516149314142367),(1161,3514721),(1162,2892097),(1163,169878707732528),(1164,3449173),(1165,1720444884831944759),(1166,2150187984958800258232302042628102),(1167,57429843203460139597349006),(1168,977380085454143540),(1169,67101249760377172994998414),(1170,1860020734655873062),(1171,108202698242201285109932073),(1172,3023207),(1174,65287861030954679141466247),(1175,6198831174628346757150),(1176,609136625549358428175966994566),(1177,3416373),(1178,306273915075067924),(1179,108202698242202934377373737),(1180,8560262142083645120710),(1181,436893147877081117),(1183,13134550210374361751588),(1184,3514709),(1185,3383655),(1187,2292182188181057955849465059819566),(1188,1585329197751713865),(1189,11437229051169969717255),(1190,9224371956933029240979),(1191,77077212179048040338997390),(1192,62871559003799854209179781),(1196,208914793406524),(1197,25502408764),(1198,65289410566464070132859025),(1199,1585329197751574560),(1200,69823015346208),(1201,99135754595085519656919108),(1202,83566508015640),(1203,3624304664),(1204,1148552061573071049),(1205,10330505466592283009046),(1206,9445881521099197178046),(1208,25502244924),(1209,1540282755446136851),(1210,139652943691931),(1211,76774132205442189797539982),(1212,86871619936289),(1213,109963242938420),(1215,3449175),(1216,3113067),(1217,210562785665094),(1218,25501859899),(1220,3137847),(1221,31133566412661804285370376),(1222,77380661420849022000029855),(1224,436900845062684704),(1225,549492487161872416),(1226,549492486222348320),(1227,1387141674270367780),(1228,229256362557500),(1229,2292184664666116057853477416984617),(1230,1540300898059345990),(1231,1387141674270367764),(1232,2793801),(1233,1396149973036736550),(1234,1153055660596584664),(1235,841825523285853149414302081045),(1236,131948442361897),(1237,210562987049040),(1238,348491517859476151107542537548082288255133),(1240,3514711),(1241,11437229051170506792998),(1242,4381493223491685054086858595696774),(1243,257506036793998641153001570312),(1244,69825498636358),(1245,10404224882845128286229),(1246,1153055660529352905),(1248,107598124629397786098835497),(1249,131953610039350),(1250,25501859891),(1251,2287666510258040504352),(1252,2287666510258040471572),(1253,77380144857965164930662604),(1254,3121493),(1255,1585329197751541792),(1256,27985223757),(1257,3113019),(1258,1148555905367113890),(1259,13208337187768711176199),(1260,1544764912113598486),(1261,1261030437799796741),(1262,208915397484589),(1263,2287666511357552099350),(1264,257515709381291302889053274120),(1265,34155733401264832295256072),(1266,8188166164),(1267,22817841225),(1268,98966515687445),(1269,2531348),(1271,9445818464107210014801),(1272,434201),(1275,13134568226422474448964),(1276,1144006670839177256),(1277,210015244607582),(1278,193520556818463),(1279,2785477),(1280,63475173286816934754680979),(1281,1540287703248461831),(1282,1441185968370745361),(1283,98967321116697),(1285,3375124),(1286,7248175124),(1287,13134635782615975370820),(1288,1585320400316006417),(1289,14610298737421724516418),(1290,175925820129311),(1291,210015244501047),(1292,34156139369260888378179616),(1293,89464348029139843910148101),(1294,257506036793989633953746812936),(1296,9408830389920510238877),(1297,15385071003414905503812),(1298,77380661420845722727334094),(1299,1950087779065298969),(1300,66497856775238581375606917),(1301,154485544845344),(1302,2793753),(1303,2433305),(1304,3210048751039303434262),(1305,1153055661200564440),(1306,1148555909662572775),(1307,12080300057),(1308,176478126473248),(1309,1441178272192004127),(1310,1720444884026376251),(1311,22817677389),(1312,2271899778577775274351287710793772),(1313,69825498357791),(1314,170982246203442),(1315,208915397484645),(1316,1396185707164614678),(1317,1080983771162443888),(1318,1589788262325731336),(1319,9445881521099734106175),(1321,119860593524822),(1322,3959685151),(1324,8560262140434175893637),(1325,25502253147),(1327,9408924972660920205478),(1329,981897982155882520),(1331,7969916788280344584325),(1332,1860038328989442073),(1334,210015244632158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752312,get4 s2752312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a60d4834d0951 0xe32283c3f7091d 0x6fc38c438d80be 0x3bc2fe450b8e72) (w 0x974194459d81ce 0x95438e459f85d6 0x184e01887188bbb 0x1c72310c0311045)) (q (w 0x24b217fc30905fe 0x11741d147a180ce 0x1fce07c87188fa3 0x206619481dd1345) (w 0x20c61178235097d 0x4ae09583f50ec1 0x1c62423c1851409 0xdc0f7486381a6))) (q (q (w 0x15521b4c3690062 0x1921edc3db07a6 0x3e42fe48798062 0x17f41b284329127) (w 0xf64536489d8b3a 0xdd2452c473085a 0xe5c05283e90112 0xfa628c85c6872f)) (q (w 0x171a456c03703d9 0x153c45548b18b6a 0x9fe2fc827e916b 0x1c021f4c2eb07d1) (w 0xb8445841dd83ba 0xd241ab880a8e03 0x6c01081f09163 0x140c280873691c3)))) (q (q (q (w 0x2426044804691cf 0x7d2495c5990565 0xc1c39c41f585c6 0x15c42e2492d85fa) (w 0x24ac01f81d8927b 0x17842c285390a6a 0x22c22ccc5990bbe 0x5a2458c34306ba)) (q (w 0x1666081831d0b32 0x7b2456c0311159 0x22b42198033005a 0xe8c1df855683db) (w 0x70426148ad909e 0x23c607988f09257 0xbca103c045040d 0x1144e542f3808a))) (q (q (w 0x1e9e02287a6928b 0x42006c0450019 0x11400a4011808a 0x254e02289ac802b) (w 0x240a230c04508c1 0x1141224903808a 0x91613d8736808b 0x2ae1f580ab01f5)) (q (w 0x5a122c5b50489 0x9842ab4955801a 0x25be180871c92af 0x25f600680150de9) (w 0x13261b281c90991 0x25524c3c8fd0b01 0x1aba4aac0150022 0x230a4c7c00d002a))))) (q (q (q (q (w 0x26343d349ad8696 0x239618f88e4931b 0x72a4d7c31f040d 0xb9c2e541cb93ae) (w 0x272e2b88290937f 0x17224ebc2ed0f51 0xd7421949cb9396 0x27ce124816893db)) (q (w 0x27a43c180d10f19 0x27d6066879a93d3 0xa6c2194a059056 0x17da08fc0e1023e) (w 0x27b214dc597063e 0x24bc3d4459781f2 0x24be02581148bef 0x99e133826b040d))) (q (q (w 0xc5618d8315040d 0x1e3a055c0d30155 0x4b4022431b878e 0x36406f86fa878f) (w 0x16cc33249ed8f06 0x11ec23e88008ccb 0xb940d582909003 0xb96008898e8357)) (q (w 0x15524bec01112f9 0x8bc0e645558a4e 0x12224c7c5cf11e2 0xf1a085c4650216) (w 0xd2446243c781fe 0x2fc06585fc918b 0xf1e00983c69413 0x10c2483c9070b01)))) (q (q (q (w 0x42e4d889130216 0x144250fc1830a21 0x9240b34a5182ee 0x1ac647a86b08493) (w 0xa0610389d50501 0x27562128a2d11bd 0x60c4118151091d 0x614303415181e2)) (q (w 0x295e3b988228c0f 0x3dc528c46714a1 0x29860e3876094bb 0x16024c3c98713cd) (w 0x18342e44a658da2 0x1d4c5078a468c1b 0x283e36489410d8e 0x22e41d18a030bf9))) (q (q (w 0x1b7407f87ca94d7 0x29be38c88c294db 0xe941ee83530739 0x25044f34353859a) (w 0x243648689e694e3 0x14a41c2852113dd 0x28241d149ef86b6 0x1cc62b9873094e7)) (q (w 0x208c53ac0370c3d 0x1bf433e88cd055a 0xaa253bc0f10e0a 0x129c2b987590cea) (w 0x3c405f80cb14ee 0x31c0bc89d494ef 0x9ec22c8a3c93ab 0x257c3e844598b72)))))) (q (q (q (q (q (w 0x1f464668a6a8b73 0x1dca51ec6210229 0x1dce44e83650392 0x144253cc361085d) (w 0x144c4a3417382e6 0x3fe07f8016928f 0x18bc46686ed02a1 0x54636686c31216)) (q (w 0x283e2878a0f0841 0x5ca3b9c4930ee5 0x6bc53b417388ce 0x279c47e8596835f) (w 0x15bc3a985c491fb 0xd2c21083451282 0x742124a778a2e 0x45253dc113003b))) (q (q (w 0x9541974a2b9456 0x5444f3882a94fb 0x76c31a878d03e6 0x54615e82b9103e) (w 0x20cc28787d7035d 0x1c643b9882d0bea 0x29dc46183a30c72 0x118c22d83b3106a)) (q (w 0x32c05f851108ba 0x20ac0c180f10c22 0x18d43c6815103ee 0xae415e881f03b6) (w 0x29dc3b0415183e6 0x118c419882b0fae 0x60c078851108ba 0x1c7426485f8835f)))) (q (q (q (w 0x178441682090a42 0x6bc2f385f50eae 0x116c30880bf0196 0xbe417d83010a22) (w 0x60c41a859102a2 0x1e3407881f30766 0x18d415e87dd103e 0x5460ed82b903ee)) (q (w 0x19d20d7c3470689 0x260c50b41f38bfe 0x26fa264c47306ae 0x256a2f0c9410ea6) (w 0x189c08947738eaa 0x1a9442883a29307 0x23f42ff85b30fd6 0x23f653b83470c1a))) (q (q (w 0x17fc14884a3137d 0x9dc173893311aa 0x29fe0c28402942f 0x1fac24484870d82) (w 0x29ac50188b908ba 0x29d2540c0d30186 0x10cc21882ab07ae 0x10b417b848694eb)) (q (w 0x9dc53a42f79186 0x2a1623389fc9507 0x1e622dbc1850b6d 0x2a1e160815113e2) (w 0x1fac38c884f061d 0x16cc5358a8301f2 0x182c148849b0e6e 0x283c4df87550e92))))) (q (q (q (q (w 0x1e942f387a30a1e 0x30c06988fd10da 0x19d436886ed0eb6 0x1e3c13b8a170ff6) (w 0x27c41f582e70572 0x27c43cd8a7702a2 0xc3e0a882c1150e 0x26fa24dc2770269)) (q (w 0x19d446a85ff0e06 0x1fec06980c31506 0x10c422e846305ce 0x283e1a38a0e950f) (w 0xa261fe8289116d 0x2a260c08401091d 0x23b64ad88ed10d9 0x17bc38c869b05ed))) (q (q (w 0x2a0454182f781f2 0x29dc33a86d10dda 0x1fec06980c3142e 0x1a641a7469b85ce) (w 0x34c3f585130a1e 0x23542ff8423137e 0x294437680f51216 0x15b2540c46713fa)) (q (w 0x3c43084a838816 0x2a3616087989517 0x23f617388fd0ff5 0x212442184f713dd) (w 0x1434352870911fa 0xd1c50781d30bfe 0x54417381f7061e 0x13de1608794861f)))) (q (q (q (w 0x1d22187ca8d061e 0x34c2e58a6b0f7a 0x1fec28786d10186 0x1a6c50b849314ee) (w 0x1e643c7879d04ee 0x7dc18783770582 0x1e3a187c15105ce 0x5440fb88fd0582)) (q (w 0x2a1a27bca8d09ee 0x1bb406180d305ee 0x285c53b87fb0da2 0xb043cc878f0d36) (w 0xc3c25684f706ee 0xbde0a882e703ee 0x27c417b82c10f35 0x202a17bc2b902a2))) (q (q (w 0xcba187c36506c2 0x10b227bc18504c6 0xd94518469b86aa 0xc043f647bd8392) (w 0x98c2c548fd85f6 0x162e17d896e84c7 0x3123ddc0d10f75 0x276421840c59286)) (q (w 0x1ef607c87bc92df 0x27660df835d1461 0x16b24f7c3551461 0x283e2c984f1086a) (w 0x312486c90d090d 0x129c38286fd0c9a 0x31613b8493034e 0x231214cc1810531))))))) (q (q (q (q (q (q (w 0x10d440648c5866a 0x6fc4b74a178f16 0x4436f4a6b81f2 0xf9236fc015001a) (w 0xc644d7426984d2 0x21f450787a487cb 0x283e15d8848935f 0x7b253bc3f50919)) (q (w 0x1db20f6c6450da2 0x1b82543c0e112ba 0x49c038806b1402 0x25743c04a01830e) (w 0xb923c0c0e1030a 0x13408a4a8f88f6 0x238435587929523 0x149410a46ab8036))) (q (q (w 0x40c4f98860842b 0x6841484793863a 0x238606d8a2890c3 0x27624f9c72f12ad) (w 0xfac06a49d981f2 0xa3619a828c81ab 0x17aa191c4d70645 0xfac07d45eb87d6)) (q (w 0x22ee1f588ba81f7 0xa0230fc3370c3d 0x334055428185e6 0x1a5619a86948157) (w 0x22c248ec3371239 0x13f44a348b1866e 0xc3e19b830e928f 0x11210ac4ff0429)))) (q (q (q (w 0xc4c74045830e 0x31626d80c4931f 0x48a186c30d08b1 0x27ec35b412389be) (w 0xcd619a88ac88b3 0x29d208ec11d023d 0x1364294411f892a 0xa8e1a382a2892b)) (q (w 0x5ca1e3c0d7078d 0x219419a417381d6 0x14a602f852e866b 0x14be27484e1114d) (w 0x1ade16082b90f1d 0x15fe2bf85850565 0x59a03ec07d0781 0x14ec38343c18116))) (q (q (w 0x137c0f5458588fa 0x22b60bc81108e0f 0x592100c2010a65 0x60c3c145338262) (w 0x15cc51849fb82fa 0x28aa514c0f114ae 0x13da515c05902fe 0x13de0c284011472)) (q (w 0x3dc21888c9065d 0x232623381770606 0xab252bc06d024d 0x1eec41a49899312) (w 0x19f433582708f77 0x28f2138c6d90daa 0x1a2453ac8cd0bf6 0xd9407d4a938d0a))))) (q (q (q (q (w 0xacc17c85d481f7 0x134420d85890a42 0x2674218835501c2 0x11942cd88cd11d6) (w 0x200c29a86d68b37 0x3fa2eac199033a 0xf6430f40ff8202 0x5a41ef80a487b3)) (q (w 0x7f41cf46d7811a 0xe7e11c820683fb 0xb7e16f82e90e39 0x263a174c253075d) (w 0x263e39c85f90c7e 0x2a424cec0310c3d 0x6840394a9181de 0xa3c0f84073834e))) (q (q (w 0x21ec272887283e3 0x6840f4428f9352 0xe36274838c9353 0xa7c0fb827700e5) (w 0x10cc231899c80e7 0x19340f8499d8862 0xea424041f18d1e 0x8c3554481874a)) (q (w 0x22404f46ab89d2 0x252e07c894a813f 0x221a48bc917110d 0x25d40b44a9584ee) (w 0x1b5e04586d702c2 0xa623e8c45d0fa1 0x6543fc497581e2 0xec1cd4a97833a)))) (q (q (q (w 0x1fb613d87ec9533 0x2a6e0e0835b1451 0x14bc43d84df10e9 0x2a6e2708a9a8a5f) (w 0x2a761fb83f10745 0x20e254fc3f71185 0x93c1974aa185be 0x2a84552c3011547)) (q (w 0x2a8e1848aa29543 0x9ca19bc3370859 0x9742c542738432 0x1e42553c3310656) (w 0x1672029c1a900a6 0x25cc449479180aa 0xd448e4337866e 0xb92449c42d0862))) (q (q (w 0x29f2203c40d080e 0x198455382df0602 0x1fce07987f294fb 0x228a554c02f0e31) (w 0x22d2555c4ff092a 0x11b245ac4fd09fe 0x12542f186550462 0xb7c55342319556)) (q (w 0x17e43f983d485bf 0xf5617d858b0e72 0x5e445680bb05bd 0x3bc1b285668177) (w 0x11b648384c085bf 0x6b430282dd0521 0x6ac0e686410c7a 0x268c47882a901f2)))))) (q (q (q (q (q (w 0x6b613b867d0c16 0x114a0e6c3470bfd 0xff445a42dd888a 0x139c3ba44959156) (w 0x1d44255463d834e 0x13f40d386b90d8e 0x12ac41746b98a06 0x1dd627884ca8957)) (q (w 0xa42285c1b90a15 0x9dc33e860b00e6 0x22d61df851a915b 0x180618181710c01) (w 0x241e28784e50aa1 0x24d60d283491269 0x27da190c2470641 0xd1c4fb4aab8dfe))) (q (q (w 0x32c00e8116955b 0x1bb448586f70c5e 0x258e26e8962803b 0x6e08a801b0221) (w 0x28a60e483651451 0x17ec479801b0bf9 0x2abe342868911a2 0x1bac08a80930919)) (q (w 0x24e0788a690c4a 0xab400d8aa90229 0x1bdc33e862f11e6 0x24c23183a31422) (w 0xb8412987390cb2 0x1ec4195832f05d6 0xbc405409381e2 0x118c00d81151422)))) (q (q (q (w 0x17ec48988f3055a 0x1a2434688d114d2 0x3c43d880930d0a 0x1fa44e987388127) (w 0x1c2c0ee84a6891b 0x11243ad875d0dfe 0x143c249841f0a46 0x1dbc03a882483bb)) (q (w 0xbbe1778860883f 0x2642224c6490ba1 0x1fd20b7c16f08ce 0x1f62324c7ff10b6) (w 0xaec37a470b8582 0x202e007800b0026 0x14644cb81930419 0x69c41b82fb05ce))) (q (q (w 0x3c00b8193818a 0x1abc37a80130016 0x3c15f82c10576 0x265a41bc0130016) (w 0x69c17385b10892 0xc1429082c10d5e 0x13b4401880b099a 0x20dc3fc8a970b26)) (q (w 0xafc00b819d0332 0x1fd4009800b001e 0x67617383288333 0xafc00b81990c91) (w 0x3c00580130f12 0x218a0ccc7890e16 0x136c0ee44498186 0x1336066842883bb))))) (q (q (q (q (w 0x1d0a324c3430841 0x4c373470b8ade 0x1f723a1c00f0016 0x1f623c4c2e7056e) (w 0x1b743c4874d0572 0x1e26007800b0026 0x1f6415e89f1002d 0x2c0c186dd0e9a)) (q (w 0x2a2a3fcc013001e 0x163c14e87430172 0x1fe416d82e70fba 0x65c0cd87890dea) (w 0x3c00580130306 0x1ac42a841978332 0x143c26b85230b62 0x65e0cb87f08337))) (q (q (w 0x2a9c14ec2eb0b15 0x9dc17389de8d63 0x1e2628985c48e87 0x23cc154804f0fd9) (w 0x17ec33b81150036 0x2fc06585f88cef 0x132c12185428fdb 0x13c4498424389a2)) (q (w 0x1fe604181468a87 0x108c4f2870b0d91 0x200e42d86dc8e17 0xe4c1cc8077082d) (w 0x20de4f886fa9017 0xe9c1d886df086a 0x202a430c1970756 0x200c357886109f2)))) (q (q (q (w 0x1b7c19e833b0a8a 0x65c1d383ab0762 0xcec15e80168677 0x1be427884d09007) (w 0x218619f81b70382 0x68c267834b0429 0x1bfc3ac866b094a 0x143c19986750cf2)) (q (w 0x68c0d483d48cf3 0xa9c1308301071e 0x294c19984970b9e 0x150c37c86af10c2) (w 0x1b7c401829f0b22 0xcf41d383ab0762 0x16d433c833f032e 0x143c2b8856f0b66))) (q (q (w 0x150c37c86af0dba 0x1b7c401829f0b22 0xcf41d383ab0762 0x1c721eac33f032e) (w 0x6a42e785f9048a 0x130425383650346 0x19f44a186090a4e 0x1d543a4874f0246)) (q (w 0x1be41ea8493148e 0x125c2c888610a86 0x200c357833d0666 0xcfc36f86dd0a1e) (w 0xe9c1d58a53053e 0x150a1eac1970762 0x1a0c37c86798b26 0x16c452387491286)))))))) (q (q (q (q (q (q (q (w 0xcf414f83d50dc2 0x1b7c36e88030d5e 0x65c1d383ab0762 0xadc37a433d867e) (w 0xcee19d8017067a 0x1abc19d84e50a81 0xe9c1d583b11006 0x138c2a0433b832e)) (q (w 0x65c1d383ab0762 0x143c2a0433d8676 0x14a45168428867f 0xcfc3af86dc87ab) (w 0x65c1d883a70756 0x15bc1a244298676 0xcfc36e83470852 0xe9c1d8833b067a))) (q (q (w 0x258a19ec1970756 0x2ea19fc4211342 0x6ba05dc68f0c5e 0xd162e281af8ade) (w 0x556249883102a9 0x217a1d5c069013d 0x24e21d8c5cb11fe 0xa5a214c4f106da)) (q (w 0x221a14bc9eb0896 0x112e49988d5138a 0x272a294c1850bad 0x231a2ebc93311aa) (w 0xe3a36fc46306ae 0x1c1a1c7c1c10926 0xb9c4e346e184c2 0x1d6651c85288e0f)))) (q (q (q (w 0xd6c51843ff87fe 0x9840ce48038382 0x118c1f8842e9063 0x2bc059814690c3) (w 0x2ce1eb891c815f 0x10c421983db06d1 0x3bc497826486d3 0x1c7430285f90cba)) (q (w 0x1816198832b0456 0x123c24483d30805 0xf1e0c383c68cbb 0xb460a482d10299) (w 0x5ee176817b0661 0x24222e1c56f0b85 0x2244bb86d7046e 0x1b5e3a083b0846f))) (q (q (w 0x19843b087db1475 0x123c42b83f707e2 0x1a3437b89d30fd2 0x189c316862f11aa) (w 0x171430e851a90c7 0xfc450989e70b66 0x242c38d83f707fa 0x24b4197451b91aa)) (q (w 0x1bdc34787e90c3b 0x274c3ed851b091e 0x215c54e451b91aa 0x17f428d86ed091e) (w 0x276c4b580e90bf2 0x60c43187df01c6 0x17f60b988268a37 0xa34251849d03d5))))) (q (q (q (q (w 0x108446a85d30b8a 0x128414648639216 0x4341db81ef03d2 0x11ec23e843112aa) (w 0x218c2d785df08b6 0xc2417c822f106a 0x1934466848d065e 0x60c37b86eb0d1e)) (q (w 0x1fb43ed80bf0842 0x20bc410890b0846 0x230a246c8d513a6 0x12342478489147e) (w 0x16a42d088271522 0x276c1bb882f1042 0x20aa246c90b0306 0x1c6424645a193a2))) (q (q (w 0x17f421187c1017e 0x276c41088271522 0x18bc246c90b0306 0x147454145a98dee) (w 0x16a62d486ec8a3b 0x115e1d283ad08ad 0x1dba2fec4650f89 0x107c3c647c580ee)) (q (w 0xe72431c1850306 0xf8421447c58f8a 0x90e3ba8243074a 0x10fc1ef83c512a9) (w 0x1dd645f896a87c3 0x16c448d82bb103d 0x20ac151882c917f 0x18d43418966918f)))) (q (q (q (w 0x15bc51146838212 0x143c2a788f70e56 0x6a40658a1c8a9f 0x28cc2bc819491ef) (w 0x246e271882a91ff 0xcb2497c7f31185 0x1b4c05a432d8b62 0x214c3a446d38b22)) (q (w 0x9ec28548538eaa 0x6be0d7875e92c7 0x25de3c689e90c21 0x96627482590aad) (w 0xe8a4d0c287016d 0x13c38c446b88d6 0xd445d405780ae 0x108421684310046))) (q (q (w 0x1bac48588cd0846 0x22ee23284870dda 0x10be21784670f81 0x207a124c2490bc9) (w 0x3ac07887c1063a 0x23543b485c481d7 0x10cc36c86d10cfa 0xc740c1842e938b)) (q (w 0x16444e2881f12ce 0x26d4075878c885f 0x11d422a842f01c2 0x104c20b850f0722) (w 0x1f7447f882b1066 0x20a41e283e107de 0x94c32c439186aa 0xe8c19789d30fd2)))))) (q (q (q (q (q (w 0x94e34788d513a2 0x17c437b86ed08c6 0x20ac4e2c185091e 0x28941b884110ede) (w 0x20bc41083550722 0x10e41d6882907de 0x110c2c885df05f2 0x20121b8c82707c2)) (q (w 0x209426c82a305ee 0x28944e2876f0822 0xfbc4178821105a 0xbe421c83ad1052) (w 0xf8422185910bbe 0x2716160878c8723 0xac440f854301e2 0x11d42d6857909a2))) (q (q (w 0x143c217854389e2 0xe4447f88330826 0xeb441483c507de 0xf8422185910bbe) (w 0x7ca217c82706e2 0x207c40582ad0682 0x13440db82b103aa 0x11d427885430af2)) (q (w 0xf1447f8413137a 0x1bb20f9c2f90b22 0x61424786f704a6 0x28941b084110ede) (w 0x10bc0f9882d0e76 0x20a41f7882f1042 0x91c17c8439075a 0x110c2c885df0bb6)))) (q (q (q (w 0x20ac1b8882707c2 0xae446b881e83e7 0x19f446a8805127a 0x123c37b86ed0b52) (w 0x143c21a878d0306 0xf141f788330826 0x60c04942479052 0x1e3440f876f0127)) (q (w 0x1cec49082af0822 0xed41c8835b0b1a 0x208412385f5105a 0x11041d68829105e) (w 0x110c2c885df05f2 0x209c0f985a507c2 0xc142e841f39056 0x20142d485ac848f))) (q (q (w 0xacc27a82b90afa 0x5ac04b808f082a 0xbe41e880e102ca 0x233447585951182) (w 0x1bac40f88330f82 0x122c213832d0e4a 0xfbc0c1882708ca 0xeb441483c507c2)) (q (w 0x7cc41a85b1088a 0x1e3423288be84a7 0x119424586eb11d6 0x22ec41342af904e) (w 0x20d412982af02fa 0x114c41483ef03e6 0x22e43b041f3878a 0x10e44e884db02aa))))) (q (q (q (q (w 0x114c4e987e91056 0x94e46a882f1042 0x20ac157c50f12ad 0xfbc26a855f1066) (w 0x94c40242b183e6 0x1bac46689430572 0x123c37686f70d1e 0x20a440f818307de)) (q (w 0x23c0b54253878a 0x166c07082f90f82 0x211c22285b1039e 0x1dbc4aa88350532) (w 0xf8420884050bea 0x1bdc317868f078a 0x1cbc15886eb11d6 0x60c1f7848f0de2))) (q (q (w 0x1394157408f9052 0x20b404788331056 0x207c15c880504a6 0xfbc24786f10e5e) (w 0x253a047c8290306 0x17a41f184570312 0x73e1e284130832 0x5061f1814108ad)) (q (w 0x11140b5809702c9 0xbe40a08955082a 0x179c41a84651182 0x1ab407087c1039e) (w 0xf141f0805f12d6 0x23ac37b862f03e6 0x60c1f7848f0dd6 0x114a04bc8251052)))) (q (q (q (w 0xae44024141875a 0x207c047809702d7 0x26ac436408f92ce 0x1c342a7409788ca) (w 0x148441581b509ca 0x9cc04e815b0bca 0x464040814703fe 0x4660c4883301fe)) (q (w 0x35c06d80890675 0x6d60c481271246 0x6d416081190c69 0x60c431878d086a) (w 0xddc2f388330b22 0x2541f281668233 0x172c16d81470106 0x186c28884630e06))) (q (q (w 0x108421180230172 0x123c376890b11aa 0x29743e081890232 0xf843ee8821026e) (w 0x20cc22284430872 0x179c2098377082e 0x23c4aa8097106a 0x20a41e281f307de)) (q (w 0x209c1e2814108aa 0x2560118694811f 0x109204bc4210846 0x4660d983490042) (w 0x25a04fc067013d 0x1464530409788ba 0x27dc0f089d30982 0x1bac37f88d51286))))))) (q (q (q (q (q (q (w 0x6ce24984d90dda 0x16a0dacaab0e55 0xc1c277405b8302 0x60c50a83af0662) (w 0x73e18288468303 0x6d626b81b50aa1 0x7861678219073d 0x8c20f9c40d0755)) (q (w 0x5f433441ff895a 0x94e19e86e48463 0xa20cbc1970ffd 0x37c12942af81be) (w 0x4d43dc42b181b2 0x5ee12f817a826b 0x172c11583bb0ec1 0x1fa44e983310656))) (q (q (w 0xca410785c68457 0x86c156420f85d6 0x4bc0b3421b81e2 0xcb654b81968567) (w 0x23fa0cbc5d5032d 0x634470433b8bce 0xe461d2842886e3 0x28aa1cfc35710c1)) (q (w 0xbb40b743b584be 0xe3e26d838e82df 0x18421e8c0d31269 0x6141ff43e1818e) (w 0xffe02a88f687c7 0x8aa121c5930485 0x260404a422b9302 0x12aa04ac4210846)))) (q (q (q (w 0x2134531441589fa 0xbac12d44198f4a 0x9fc47383a284b7 0x3bc07380f10b3a) (w 0x10962d985c884ff 0x10a60c180f10a21 0x9dc109858b1321 0x8c30d85f905ce)) (q (w 0x3e4079890b0842 0x122448085110dda 0x53410f8028885f 0xf0e1e283c305a2) (w 0x7aa222c5b1148d 0xb1415444539366 0x2a6c43842c5858e 0x51c1a882dc858f))) (q (q (w 0x37c04082af029a 0x7ce04281f2855f 0x3c441180b30861 0x15406589828167) (w 0xd4648e861f0ba6 0x23542e9820f0ec1 0x208c36c86d10d1e 0x6e40e081bf06a2)) (q (w 0x109c156847308de 0x1f7a1a8c0f1060a 0x115623b8a1302e2 0x1f6c41c829d065d) (w 0x1a3c54888df0fda 0x32c089429d8c5e 0x83c285405580aa 0x9f413d85710542))))) (q (q (q (q (w 0x7dc18282a9055a 0x7840b34457853e 0x2c6058812d028e 0x11d60c187750e89) (w 0x22da245c1870a65 0x704270835b04e2 0xe4c1e4893884e3 0x1640bf89b68957)) (q (w 0x1b342b98a268983 0x3340d384cd0c7a 0x19f43478818899b 0x167437486cc89ab) (w 0x1184240894489b3 0x25ac05f899c89df 0x3c402a8885022a 0x4c412445338306))) (q (q (w 0x3e426242498b76 0x64424744c586ca 0x179c29a86d28323 0x16ec23d85de8a87) (w 0x60c0668a8a8a9f 0x157e3478a7c8aa3 0x21fa11bc47d046d 0x13362668827004a)) (q (w 0x27f4508885708d5 0x3a4504868d1226 0x6141da86db108e 0x13401c8a9081d3) (w 0xe60658a090b3a 0xe421184d90c21 0x1f6c1d7822f0466 0x60c1d186610ec2)))) (q (q (q (w 0x10f201cc45d08c6 0x179c2c8881f0b5e 0x20cc14e88350b8a 0x1f0422d84650776) (w 0x1224247895f13a6 0x250437687530ed6 0x208441786cd1216 0xd2c50242338306)) (q (w 0x42411984230842 0xcec4194233904e 0x20941a7848d120e 0x279c08c81e88777) (w 0x22e441683bb00be 0x233439786651426 0x1bb437586f10252 0x20d41838235045e))) (q (q (w 0x230c55183af0912 0x18ec38e87db0c62 0x28243f687190d32 0x18bc32687e91522) (w 0x60c410882f0d1e 0x2fc06384210466 0x209c4e984230196 0x8d448380968233)) (q (w 0x1fa41d784750ec2 0x18b42fa868d1066 0x16743ed8a91105a 0xe8c3308719113a) (w 0x118c22e88c3106a 0x1cd4244845b08ca 0x274c08c86d90dee 0x8cc0c18821105e)))))) (q (q (q (q (q (w 0x209c21180cb017e 0x2a4453784888233 0x1d543a9862f1226 0x108c05f80cb0232) (w 0x209c0c18821105e 0x282408841198466 0x118c22e842b0746 0x2a4424489d30072)) (q (w 0x18bc37687530fd2 0x1b3448589410d1e 0x208441782330232 0x45a01cc8270306) (w 0x1d1a088c1110f22 0x45e12b82eb0a32 0x46624484630b71 0x10ec2108a47069d))) (q (q (w 0x123c4af89cf109e 0x208441789db0912 0x235448586990306 0x244c34485fb0d0e) (w 0xf3c28f41298d1a 0x85426941e9844a 0x13c405a8828844b 0x8d61fe88288467)) (q (w 0x12442908233104a 0x20b425389070aae 0x1d440cd86090e5e 0x27740d182eb0e9e) (w 0x66e2d8850f09ca 0x8ce3d5817d0dad 0x1caa09ec36f0279 0x143c2728557039a)))) (q (q (q (w 0x7361308825046a 0x20a20ddc1bb136d 0xd3e3c682358072 0x3842ff86d10865) (w 0x26d441383550682 0x107c09e839b073a 0x20a420082330ede 0x1f741f7834f086a)) (q (w 0x73427883770a1e 0xdc407f434f905a 0xe7409387c1011e 0x218c0bb876f0172) (w 0x28642db842302da 0x155c395890b06ee 0x172c16d85c30682 0x10d441486cb0466))) (q (q (w 0x235437f81cd09e2 0x139413085570e56 0x60c24740ff8a1e 0x8ce3ef861c839b) (w 0x20a21b8c7df1259 0x244c07f878d039a 0x9841a785570e66 0x3fe416850f09ca)) (q (w 0x10c21a7ca5b1239 0x23342d985b504fe 0x241c29386588777 0x16d42d984e5066a) (w 0x19ac4938966879f 0xd5408480ff0926 0x98c20f8341072a 0xff4490882507de))))) (q (q (q (q (w 0x20a4272850f12ae 0x172c17583ce872b 0x20bc1ca8751148e 0x255c1f9826101fe) (w 0xe5641484e50a1e 0x7bc0d4803100c5 0x124c0e0838f124e 0x296c1d1861712ce)) (q (w 0x1b1c32689430ea2 0xe544fb87050dfa 0x98c1f983f907fa 0x1394410882f12ae) (w 0x20a4130810901fe 0x293c15342638a1e 0x291c49e85a70b5e 0xdf441289210732))) (q (q (w 0x7bc29083550092 0x70426789270b22 0xd043418967106a 0x1bfc46a894313ee) (w 0x1cac394867d0c9a 0x42413082630e6a 0x3fc249850f09ca 0xee452d876084c7)) (q (w 0x6f425f437d8e02 0x1e2433041bd8a4e 0x48c17f8a5b07ae 0x1e1c39e837303ba) (w 0x208441785b10336 0x3fc256850f0a8a 0x149c1be412384c2 0x255c48381a30a4a)))) (q (q (q (w 0x1bfc46a87290f5e 0x143c27287091286 0x215c19a419b84c2 0x1d443a9872f1226) (w 0x213a0eec18304c2 0x85219ac50f14b6 0x296c1fc874d05d6 0xdce28787010306)) (q (w 0x1e3413081831431 0xc8c091437d87fa 0x3f41b3412381fe 0x196434f83350232) (w 0x168c0de81c30e3a 0x1d3417582e111f2 0x244c39588d50306 0x124c0da819b0e66))) (q (q (w 0x20bc41084e50a1e 0x1e34130890701fe 0x1fb207ec82904c6 0x7740fe89e50c06) (w 0x182439789f7079e 0x1d543a787510c5e 0x60c130850f09ca 0x17920cdc71d0cb2)) (q (w 0xdcc52385af0a12 0x4a41d782f90336 0x148429285270cb2 0xb84175859101fa) (w 0x20bc41481830e9a 0x98c3c682611042 0x20d4272850f01fe 0xdf441440fd8246))))))))) (q (q (q (q (q (q (q (q (w 0x1394287826301fa 0x3fe28b875e81fb 0x48e41980fd1055 0x3c446988790435) (w 0x9ac28e89548253 0x179c48887570a9e 0x66e27c85910fba 0x1bac31788cd1479)) (q (w 0x19643f681190dee 0x66c41987d70b16 0x20d417c82fb0602 0x184411a88050ac2) (w 0x10bc22d81730f82 0x207c078818307c2 0x29320dac821105e 0x196438c8119005e))) (q (q (w 0x9ec4ef41bd8e72 0x159c34241c385c2 0x7141d7861f03bb 0x4a40de8255038e) (w 0x1f5c23180bf0196 0x24c1f0842f0c22 0x6f607881830386 0x9ae4898aaf0231)) (q (w 0xebc227868d038a 0xc8e0c180f104aa 0x9ae078826b0d19 0x46437786770379) (w 0x70c11a859f0cb2 0x207c19180f10306 0x9aa0dec82f1042 0x6f4342868914ea)))) (q (q (q (w 0x3c4410882f0306 0x3c454941bd903e 0xbc018821a866b 0x10ca1b3c0f1022a) (w 0x234446682ad006e 0xd9e07883670c4a 0x1c7438c87ed14f5 0x9ec150820f0e72)) (q (w 0x71c25886b304fa 0xa8646a890b0392 0x1f121b9c7ed0e39 0x120c556437d87de) (w 0x2fc3714345868a 0x19944dd8900872b 0xbac17f852b0c66 0x1c8448286ed05c2))) (q (q (w 0x16c424489930462 0x1d8c34781ce85ff 0x48e27a8122839f 0xdf20a0c3a50281) (w 0x13e41a081cd1512 0xdf64148235100a 0x3c41e7c2b9103d 0x20a40c18049022a)) (q (w 0xd5441183ce887b 0x201427c83410732 0x10f44668827046a 0xdf437b86eb0c5e) (w 0xdf611a8805104e 0xe5a1e7c23502d5 0x1dc13784110312 0x20d43e0876f0676))))) (q (q (q (q (w 0x158452e809312ee 0xf3c40f81b501e2 0x20bc27c837d1066 0x20a40c181091042) (w 0x8d44028341104e 0xe340b5407792f6 0x60c4e786ef0d4e 0x20cc41483fd00ee)) (q (w 0x1984175807c82d7 0x235435885cb0c32 0x1bb4378868f0176 0x251c1fe89cf0dee) (w 0x6c02d830105f6 0x17ec0c18115009e 0x1ec41cf8821105e 0x13e414818301e2))) (q (q (w 0x6f402786ef0e89 0x209c414816b103e 0x6f2027c83300ee 0x16e4138829036a) (w 0xae402788251066 0x192027c235100a 0x24c2b3811506ca 0x1b3436181b50c5e)) (q (w 0x261c21080cb104a 0xcec4168611017e 0x207c0788561106a 0x20a40c18821105e) (w 0x76c0278077104e 0x2012027c2b91056 0x13e414804f0072 0x6444934077938a)))) (q (q (q (w 0xe641ce835507de 0x173c25485f880fb 0x1a1c33a86c71542 0xd0421085ff0d92) (w 0x136c0e084c500fa 0xcec41689670926 0x1d040be85fd106a 0x13c410882f0f56)) (q (w 0x20cc09188271052 0x162c423407d81fa 0x173c28c85eb0bf2 0x7042528a030952) (w 0xcec416849309b6 0x23ac363886d106a 0x1b24347867d119a 0x20bc21086cd0d86))) (q (q (w 0x20a41bb804f1042 0x20ac07e8833104e 0x3b205dc077100a 0x255441a8a210af6) (w 0x23c1ee840b1372 0x3b61cc839d06aa 0x29743e080bb0682 0x20cc09188271052)) (q (w 0x2014415807d01fa 0x13c4b3804900ee 0x2ee48d815080ef 0x259a0b5c2631055) (w 0x5ac3c64191809e 0x2ec40241b5809e 0x2094413882f036a 0x231c31a40bb80ee)))))) (q (q (q (q (q (w 0x20d405d88330676 0x209c4148191015a 0x1dc412804f0f1a 0x5f4176831680ef) (w 0x1e340b586348177 0x3b44144191809e 0x21a076c123104e 0x102c0a581490442)) (q (w 0x11941de4087811e 0x20b419d88350b62 0x21c1c983551316 0x1c400b825f025a) (w 0x1ac090841f00ea 0x1f040c380ed10c6 0x259c03b882914ba 0x18d44128123104e))) (q (q (w 0x20cc415804f0f1a 0x73c43640878322 0x12a416181ee811f 0x124c26d8a030b9e) (w 0x20d419d882d0382 0x1b1c3a9886d13a6 0x19f432688cd11d6 0x1b3436186c91282)) (q (w 0x20ac04383410842 0x209c4148821105e 0x259c3c6863500ee 0x1eac0c88833009e) (w 0x250c2f1882a810f 0x20b40e088270d46 0x1e3431a89670676 0x25ec1c440ed809e)))) (q (q (q (w 0x20b439d84e101da 0x1dc41380ed8676 0x20cc027878d0c6a 0x48604383770322) (w 0x20a409080ad1069 0x21c0278967104e 0x3b60768834810f 0x1f42090c16b1065)) (q (w 0x1a1c27d80a913a2 0x1ec00b882d0d0a 0x1c419d817b04be 0x1f4419806b083e) (w 0x17f4415883501fa 0x209c410882f06ee 0x18d4176817d026e 0x1e34414808712ce))) (q (q (w 0x17f40764017809e 0x5c41281911066 0x21c0be82ed0c6a 0x209c027878d00ee) (w 0x13e2d580179052 0xf9424383ef0439 0x14d42a186ed08b6 0x20b4419890b0bea)) (q (w 0x20ac15180fd13ce 0x29743e088250fba 0x13e0278829104e 0x259c02785e70241) (w 0x2b44b3404f8212 0x209c4148109104a 0x10841bd842c80d7 0x1bb4375890b119a))))) (q (q (q (q (w 0x13c31a4071890e 0x5a027c06b106a 0x1bb4283406b886e 0x13c03540778ba6) (w 0x1ae24189f6809f 0x164440f85611069 0x1e3441388290b2a 0x1ee00b804f086a)) (q (w 0x11944dc84b31209 0x1cdc2d083ba80fb 0x235400289d30c9e 0x1bb437580cb017e) (w 0x208424489010852 0x12bc1b083650306 0x1e3401c880502a2 0x13c4138829086a))) (q (q (w 0x1772002c82f002e 0x1cbc21185530fda 0x1bb437882eb1216 0xfe4289895f0cae) (w 0x282430840878306 0x11740c180870746 0xfe448c8096810f 0xb844e989950e9e)) (q (w 0x60c26b80870b6a 0x32c05f8128810f 0xc7440f86110126 0x21c419819b05f2) (w 0x12cc002845b0856 0x20841b28361096a 0x1f441a81730f82 0x20bc01c880502a2)))) (q (q (q (w 0x209c21a878d0306 0x20a400b804f06ee 0x18bc3b482a0800b 0x1b4410d868f0cfa) (w 0xc74219881f0db2 0x179c0cd82f901d6 0x5cc3e0807b1042 0x20140a8807d106a)) (q (w 0x17c422d882f0072 0x10d43c68183000a 0x20a400b804f104e 0x20cc26b882a800b) (w 0xe44028151000a 0x209c41484350f1a 0x164178017009e 0x13c21a805b0f19))) (q (q (w 0x116c2fa405b802e 0x10a4419883500f7 0x1e3440f805b0ac2 0x13c4138829086a) (w 0xae4002882d002e 0x10d43c68039100a 0x164148017009e 0x1ce200bc3e908b1)) (q (w 0x36c52b4039849e 0xbb4115848e809f 0x1f651f865080b7 0x522043c51504b1) (w 0xb1439c4097825a 0x3ae4798057021a 0x6e433e864d08a5 0x53c0808a6c81db))))))) (q (q (q (q (q (q (w 0x150411b86dc81fb 0x4bc098812d040e 0x6243fa891f02d2 0x406042808301fa) (w 0xf94420886d1141 0xfb2086c7f5062a 0x26c1f640998132 0x26e450853f0496)) (q (w 0x1201ec03d0131 0x4864f88099856e 0x220422d84291082 0xaec3cd4123911a) (w 0x19c36e412f8246 0x6240b08101025a 0x204091879b01fa 0x111c06b89a08203))) (q (q (w 0x5642a082070dba 0x1fd4046808b0112 0x1e6c07e80850106 0x186a091c0810246) (w 0x21042e4843105ce 0x116c09b8859025e 0x1fd41f288a10b62 0x8c3ae897f11aa)) (q (w 0x1d6c48584230842 0x20c0918101021a 0xb62080c881111a 0x16fc4a68287028a) (w 0x2242a082070dba 0x20c3fa808d0116 0x4360808081010a 0x220444683b30135)))) (q (q (q (w 0x41c02180411082 0x81c07085410dba 0xacc0b48131025a 0x6243fa810d02ce) (w 0x40404080850106 0x1e6c2b088808083 0x11c021c88d01fa 0x8e401e80a507ba)) (q (w 0x21041038321047e 0x1fd41f288a1062a 0x80c02182d4807b 0x228418a8841007a) (w 0x58a01ec7f507ca 0x150409880438086 0x2040428189007a 0x228418a88410202))) (q (q (w 0x1fd4041804107ca 0x1b740968042807b 0x4040408189007a 0xf9445083151082) (w 0xf63fa80830082 0xb4c05b814308a1 0x81c36e841d05ae 0x22c04481570a82)) (q (w 0x10401e815b011a 0x20c04280810202 0x27c43cd403d8fea 0x14021c0d70083) (w 0x290204dc0d9008f 0x2202052c76104aa 0x256c3a488eb121e 0x245424340d785f2))))) (q (q (q (q (w 0x227c13083fd033a 0x230c13888990bea 0x216444d89d90e32 0x13544cb410184ee) (w 0x192436681078c16 0x4363fd80d30202 0x434439843512b9 0x1e6c44082c11026)) (q (w 0x228418e884113e2 0xbcc002888d01ae 0x57c04d814705b6 0xf40c487f50116) (w 0x35e17c812d0152 0x28c1e283df0a81 0x51c0a481e1087e 0x35c0b1809b0fea))) (q (q (w 0x26e096803d0312 0xbd446888dd0009 0x228408a83e50c4a 0x12444683b30306) (w 0x2c44208881013a 0x57408280af0f36 0x26c07080fd02b6 0xf40c487f505f2)) (q (w 0x116c1e082f28137 0x1fd42a88429000a 0x2104440888d0312 0x4b407e81050f36) (w 0xbec15440af8136 0x1b640dc867d115a 0x2c613b843112de 0x1084216837b0519)))) (q (q (q (w 0x1b3436c864503d6 0xa9445682130342 0xbec18083270b16 0x34c058827714d6) (w 0xde414640d78ff6 0x1bdc210842d090e 0x35c08386cd0db2 0x34c4098a6b0bf2)) (q (w 0x226c21787fb0582 0x1e6c054813710b2 0x220413b888d13e2 0xaec42040a988b6) (w 0x27c43cd80a901af 0xb6c21f8541076e 0xbcc002808d02ca 0x62409681610116))) (q (q (w 0x10c0a440a98fea 0x22c17980050152 0x6243fa80af02c2 0x10e04d812d007a) (w 0x10c4778047028d 0x10e01e8189025a 0x224a023c27d12c5 0xefc164409b914a)) (q (w 0x2be3f984328153 0x25207ec2850265 0x118c289890b11aa 0x13ec1d8868708ba) (w 0x1bb204ac26110be 0x1e8a082c4890bae 0x138c0d7410d93e2 0x27c400241238a1e)))))) (q (q (q (q (q (w 0x4ce15e8004825f 0x4bc35b414393e2 0x1ff413f412f857a 0x23620a2ca0b0c22) (w 0x6ea0a8c5b308ba 0x1d842ce8a09009a 0xfcc0a28151109e 0xffc50c82e107f2)) (q (w 0x60c42d81170e9a 0x21140fb878f04c2 0x259a0a2c50f09ca 0x20fa0abc10910b6) (w 0x210441e8157028a 0x51609788071092 0x19620abc85b0009 0x216c3da415985d6))) (q (q (w 0x27f422586ec82b7 0x19ba0aec46705ce 0x58643d815f94e2 0xadc15d810d0009) (w 0x216c3cd4165828a 0x4bc4f8878a82d7 0xadc00282bb02f7 0x3340024187828a)) (q (w 0x216c42c40cd856e 0x44408c4191800a 0x1a2434685fb1226 0x216c173889b10be) (w 0xadc0c88183000a 0x44442d88808223 0xadc0028165019a 0x61c0b58187028a)))) (q (q (q (w 0xadc00282bb02ca 0x9400240cd828a 0x204415b81568223 0x5140b280cd111a) (w 0xaec3cc40cd825e 0x20fc04c89f1107e 0x14d42c1896c825f 0x11944864145832a)) (q (w 0x1aa434881e682cb 0x1b24234845f00a2 0x3fc210890d0272 0x5942d8834709ce) (w 0x20f4232845882cb 0x59436183f111d6 0x12b42d884990842 0x21140fb80cd0a8a))) (q (q (w 0x21041a3812f09ce 0x259c36389c082cb 0x10dc21081090d92 0x212c19d81950922) (w 0x2104066834702ca 0x1adc403416586ee 0x594403814302ca 0x1014205897c8287)) (q (w 0x5ae1aa89b882cb 0x23ac3a988a5002d 0x10843618941119a 0xd0400bc4650b62) (w 0x59442084ad0726 0x151441e85f51096 0x13b409781431076 0x17d4425816b019a))))) (q (q (q (q (w 0x61e066812f107a 0x241407380ef07b1 0x5c0c18511069a 0x20ec21a878f1372) (w 0x23ac04d40e788ca 0xfbc0e886eb119a 0x5c1aa834b1272 0x20ec42088451372)) (q (w 0x10e41d4801788ca 0x17d442580e7030e 0x50c42084ed095a 0x20f409780cd0a8a) (w 0xcec1c8847e8137 0xa042404187819a 0x8744a2831b0472 0x150c48080050ad6))) (q (q (w 0x60c4f885e70a6a 0x10d4073878f1096 0x13b42568165030e 0x50c41d88410fc2) (w 0x20f409780cd0a8a 0x1dc20b2c09b08b6 0x1f0c403841101d2 0x1415e894505f2)) (q (w 0x179c29a854308f6 0x39c3c7884b13e2 0x7dc27684ad086a 0x50c41d8841108a) (w 0x20f409780cd0a8a 0x26e0b283a90136 0x26c19d80171095 0x20f40b284390752)))) (q (q (q (w 0x13b42a284ad0286 0xae400bc12f019a 0xb9c2eb875a8137 0x1e6c3cb81a710d2) (w 0x27c43d282bb0f16 0x5c15b80050576 0x2d429081950136 0x334276812f0af2)) (q (w 0x5c15b8a3681cf 0x3a600b82bb0f2e 0x5c15d8377086d 0x50e06680e71466) (w 0x334276831d0a85 0x187a0b2c017025e 0x46c4528431006a 0x1d6c0b289af08ca))) (q (q (w 0x1e1406180d30da2 0x50c0ae87fb0bae 0x1e2c3cd81a705ce 0xadc002812f095a) (w 0x5c07382bb0136 0xadc00289f101d2 0x27fc1c9409b802e 0x3a64f8811081cf)) (q (w 0xadc00b41118f2e 0x10c401a80aa8237 0xd652189b90846 0xd2055c2bb0f2d) (w 0x233448c80ab08ca 0x27c42e487490e9e 0x5c09785b105ce 0x5a01ac11b000a)))))))) (q (q (q (q (q (q (w 0xaec3d240ab8242 0x179c01a80170156 0x1e9200bc0cd0136 0x14160803593e2) (w 0x48c43e409b857a 0x228427684f11166 0x287c54f822c8157 0x2fc1ae8719112e)) (q (w 0x139c1ea88cf0196 0xa7c0fb88a10e7e 0x21f402f80f1115e 0x5c445809b103a) (w 0xa72066c2bf0f4a 0xa7c0fb818313a6 0x1b4446a86d9115e 0x5c090c8970237))) (q (q (w 0x50e04d881d1116 0x1344265855b1531 0x208c1aa82430cf2 0x5c14f85930286) (w 0x2ac4d2888b0136 0x14cc1a086628287 0x12b42ad88970726 0x222c04d881d002e)) (q (w 0x24f20b2c5e90156 0x19843ed81ef093a 0x17b44ce811f0842 0x23544e888d1048a) (w 0x18ac06580bf1216 0x117430886270c4a 0x6dc44b81830a66 0x10c41eb81650836)))) (q (q (q (w 0x22bc14f81f7095a 0x222c078809b103a 0xd541bb80ab002e 0x26c40e80170242) (w 0x228405589a51116 0x1e9406681430922 0x10ca055c58f057e 0x3c405580cd8242)) (q (w 0x222c00b82bf0f4a 0x2072055c09b103a 0x222c078809b019a 0x28fc3b040cd802e) (w 0xc0417d87e9039a 0x234c48588d50dee 0x189c31781bf066a 0x2fc299861f133a))) (q (q (w 0x1ec408d83d70196 0x225c0c184290c22 0xa7c0fb84ad06ee 0x3c404d881d115e) (w 0x33421b80171116 0x1e92055c0ab0212 0x12055c0ab057e 0x228201ac0ab006a)) (q (w 0x27ac00b8277052a 0x26c40e80ab000a 0xbbc0768738819b 0x279c0af81f50d9a) (w 0x228413b84e7034e 0x7dc43e89d90892 0xa7c04d881d115e 0x5c055800504ee))))) (q (q (q (q (w 0x108208dc88b019a 0xd544a0842d135a 0x175c49c866f0da2 0x17a4173855b110e) (w 0xa7c45781f7137a 0x10d4278801704ee 0xd408d88a1034e 0x1404d881d1116)) (q (w 0x38450041218156 0x19d436887d5023e 0x50e17385d714ba 0x15f42bd837704ee) (w 0x5c25680b50242 0x10d427880d30186 0x1eec08d88a1034e 0x222c01a80cd0172))) (q (q (w 0x2ac002809b103a 0x16242c381428243 0x30c00b8277095a 0x69c21a837701a6) (w 0x2e43dd811b1142 0x20744458035019a 0x50e05580050136 0x10bc05887810fa9)) (q (w 0x22bc0fb8a5d05ce 0x5c14f809b103a 0x34c06180d10172 0x222c0558005019a) (w 0x230c01a811b086a 0x22bc0fb8121076e 0x50c4458017053e 0x6fc4f78930806b)))) (q (q (q (w 0xd422487f30056 0x164c08d84f10286 0x26c40e888b03ee 0x34c00b8277053e) (w 0xd60558005019a 0x3b412282ef0e39 0x24fc38286fd0c16 0x26e0d384e704ee)) (q (w 0x16a01ac035112d 0x88c28f40ab884a 0x157411e82728163 0x1722066c6530836) (w 0x1f6c1d740ed8ade 0x48651a85e48237 0x82c32c81190c09 0x1a1414889710662))) (q (q (w 0x24cc46a862d1226 0x60c33a867b11a2 0x50e17380c9017a 0xbc01b88e30229) (w 0xbec0a182ab0c82 0x7dc17382050602 0x9dc0c180f1053e 0x48201bc0c9017a)) (q (w 0x2f62c9853b08fa 0x5c0ed84ad006d 0x326173899e806f 0xdc44286271266) (w 0xc8a01bc01701e2 0x7dc08c86590602 0x1f92090c183053e 0x189c31688d50d1a)))))) (q (q (q (q (q (w 0xbec090414385d6 0x1a3419a826b1226 0x57e0c1829f03ee 0x1920b2c2fb0385) (w 0x24c19588f101d6 0x57c14f81f70646 0x18bc08a86210036 0x1bac46686f70cfa)) (q (w 0x3c40c181650242 0xc044c7858a80cb 0x45400d862100ca 0x1bac33e862f119a) (w 0xa7c0fb81210dee 0x3ae078818302ca 0x147201bc0370265 0xc641f28a6304ce))) (q (q (w 0x150c3c2847b08fa 0x10dc3d18a5d0bea 0x13cc256832d002e 0x57e16087a30676) (w 0x57c2f382c10f45 0x143c28980a482bf 0x29612e85cb13a6 0x277c4e480210fe5)) (q (w 0x9dc14f81f70e0e 0x8a40d6418785ce 0x842fc41918652 0xa4c0d5858b01f2) (w 0x268c15585cf0522 0xa7c0fb867d0c16 0x230c038402184ee 0x175c0d888730c72)))) (q (q (q (w 0x1fec069829f03ee 0x118c4a3419b85ce 0x1bb40ce84870602 0x15342a5819b0d0e) (w 0x16cc28a850f0a26 0x17244e985cb05ee 0x76c14f81f71302 0x1124461419b85ce)) (q (w 0x19242cb8071033b 0x1084250887307fa 0x239c48c829105ee 0x1d243a7860b119a) (w 0xd40af819b0eaa 0x9dc17387fb11da 0x1c600b829f03ee 0x242c1d989a70845))) (q (q (w 0x21b4476875b05ce 0x10820cdc29f03ee 0x182c48c82910942 0x143c4df87550e9e) (w 0x233408f41ab85ce 0x47e3aa87490cfa 0x196446181c512dd 0x274c4df85150a26)) (q (w 0x1a742f780f9023e 0x6ac27587130e2e 0x1fec1bb80c301a6 0x1413b82e700e2) (w 0x66c01a815f057a 0xa7c0fb84ad026e 0x1e7c17b81db002e 0x1c654682c10f2e))))) (q (w 0x1c43c1849b0265 0x802038c0170582 0xab20afc3050602 0xa7c0fb82a9008e) (w 0x5c1828034835b 0x36b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1474612),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,1892406),(13,1261025489527685125),(14,194065949990917),(16,1072088114281993254781722206246),(18,815204864639705113),(19,8560262142083443769477),(26,17047543934),(27,1040424429165404185),(28,14610298719827592052777),(30,716158662146629732),(32,10201366581),(33,5866771761404971090020),(34,4503239674595318867594980774559892),(35,262463237633895815541051154436),(39,65287897924442826694860933),(41,31133566403654604560670725),(42,1261030437330010117),(43,14647043593583743614985),(45,7708187255892936311700969947922461),(50,18777495616066587827415591961506291733),(53,14056905430107952029764),(56,15503532056),(57,421967749017621098016838501415330152333316),(59,549492486021128224),(61,1148550411633565791),(62,6896296595850222867879039292948496),(63,15089778950056423038980),(67,13577312588993487282217),(71,4685909891718528180241),(73,262472607989657013525521047569),(74,279804675603046510910249443360),(75,66496823753066854013362316),(76,1499188),(77,1000287592003490745580299657257),(79,62870046294220767264604295),(80,62870636590030026458628232),(82,940868585922408232675791306801),(84,33853944789817235360546820),(85,7708187255892936257651176947056669),(86,572010484829069367),(87,119998505561550017840734212),(88,15906472125),(89,56826647007790112698937377454725210118),(90,1071984270166999137),(93,53331683049501),(94,9408884439712907378847),(98,3984960646211910934569),(100,169328482099220),(102,5213153742139479560080417606664326),(106,15717068780756244143063044),(107,10268475446),(113,1261025489930362899),(115,12544830923997261144262),(116,53332085645337),(117,18777495628449011457155634968911880213),(118,25502179388),(125,2089303612203383391475212316983300),(126,66196437080656958865965203),(127,67076987920457),(128,23295157863807367580622039445303382871644039168004),(130,3579091721653531738144),(131,15975159623998408925225),(133,129661980063564547953467413),(134,131951596798005),(136,83569393975337),(139,55528357437472),(140,1010265461698437987236072407072),(141,1000352269719303059331501858841),(142,103371717771632283179212887),(143,7727850625056093804590249659219972),(144,7139687986974379765154589547266073),(145,7584129097),(146,208915397484640),(148,970180428425143947740758533454492117403566084),(149,435579043897361968613270922093486078681105),(151,786486),(153,1384500),(154,1080949679992512562),(156,468418346611146760),(157,22817251353),(158,70126220906302428157190279),(160,1810639),(161,18857959456),(162,1153061708514517182),(168,486442092177580064),(169,12986944711692143288343),(170,108210667240147478122979360),(171,98963630628905),(172,1842030525804920878),(173,702623667833872412),(174,3726679199885497278495),(175,274854729019061315146927759404),(176,1391744239675506789),(178,32439284269078),(181,109409930584151),(183,436896996771749917),(185,53332152672281),(186,67076719362077),(189,83566508023848),(192,53171270007002193323556708664186495001),(195,14647106641781517099040),(199,8560262138227098968133),(200,39555456323795998403752824171376449187611891007527),(201,463926290647785513),(202,140203907670242),(203,127558852305022),(204,1335320),(205,572010484828921884),(206,2150175607069896720337866548486150),(213,508964489031753778),(214,767554863178799545422083964932),(215,59380608049225),(216,10773348923201055662084),(217,480496316452647540813367583825217324597303),(218,17047543871),(229,7261830578286269596025549368918039),(230,193520556703769),(233,59380406493244),(234,819750800968704134),(235,1035927981531660455),(236,1035923583082487942),(238,176477455302678),(240,105016045478050),(244,1941645),(246,15348159491519101042695),(248,1072087508048020365558646218760),(249,61964864567030738534408327),(251,1491011),(254,311992928758686608703401328670),(255,487305287043602413890328299680920874065986),(259,102266259734690),(262,886396201694690895436865437737),(263,1711543788449021997),(265,229251731570733),(266,279808000370424893023302664236),(267,1080961229026295973),(269,3210048754887929675801),(270,9445818464106941382829),(274,3991987215448883082576913226881419789734461484),(280,67076719624221),(281,53174799168548894759480859303428218905),(285,4868293341433909987079714912698504),(290,227055728287799),(291,1720444884832075831),(292,42374132432687432042684275709155991709),(297,131951194325124),(301,175924880547857),(308,72845455265533977341075592),(313,1080967826297438376),(316,1396149973305188390),(320,77075699505508196780597405),(321,7748447747163028619411),(324,4169428084752600719433),(326,30225949719762040749342724),(327,131954817966121),(331,32988905898004),(332,10330613552982870114321),(333,9408965504507206557855),(334,8782545827966073602262370340831257),(337,463926292795433001),(343,4077229850498701648477168241541253),(344,1080963426908545158),(355,60450091442404039577640985),(357,262462330902642123870004674578),(358,8560262138234951237764),(360,66497561681378247422673036),(366,14832730267),(367,1860043276791521287),(370,981897982156013608),(372,11806353090425982754833),(375,1387137825644060713),(377,851279847053607069),(383,2576128494085509591266731273486366),(389,9445818464106941358256),(390,572017632392732727),(391,262474421489161483201370275844),(392,69824827285535),(397,819740904289386517),(409,80273342496835),(410,11843201538727830822919),(411,123625283051928447866822660),(412,224307217989731),(413,140203907670232),(414,80273342496881),(415,4169428079254102941764),(418,486445941273698377),(423,7707583076476418110140600786935814),(424,3456788389487519510238759801049755354552016914),(425,8560262141533687447684),(435,3210012722241076404231),(436,4103802676979627203144477487239457544532729878),(437,22817841229),(440,5679337152260396730899103500984345),(441,262463237744553761984097722374),(442,126457663250566),(448,18610368442077862137924355328336510980),(449,31133418946813199529771046),(455,32644797613767974040444964),(458,17614360195764927671581866038632030212),(464,1396172513025081391),(465,15053020595190753755202),(467,923326993851793540),(469,62871558931741709610090631),(471,1441205211233648665),(472,508966135547633696),(473,572010484828921878),(474,279245718563242001),(481,4239531216986871672426098831982725),(483,8191345248066774179987),(488,328791913211961349),(490,30528587007531224242790420),(493,13577312602189103489072),(496,17594132406294),(497,436889300056219665),(498,1148522919883980959),(499,72241878047170969931948228),(501,548888),(515,8043721778971679006760),(522,208919289872491),(524,42540184500301860198256344425569435672),(525,1071984270166769830),(530,25502113852),(531,572008835561480217),(532,436900846740365337),(535,262472608248006008348652863516),(546,208915733028965),(548,1787965339506745350),(550,69822679785510),(551,2287643989510319243286),(554,381137188442557822693906634339236505264153),(555,7708108024709214375016174016708612),(560,42540468488705584999613937695572877457),(566,257522661627167865631792218134),(568,1540281106178498585),(570,4169401049957139685398),(571,2555846082366163931527589801771038),(572,186923754921989),(576,14966956190),(581,67103463518287554891948182),(586,13577884560991651110985),(587,80273342496875),(589,3691421725),(596,13134550210374361489413),(597,8560284664480096919750),(608,31433842382079911780335633),(610,31435871780660138639409159),(611,6198822165229935296552),(612,572004986734059575),(614,454910846263697433),(615,13208364209366676987945),(631,42540468488705584999613945944997118097),(635,62128917037073),(637,436900844928368672),(642,10920940921525658525704),(643,1585320400316342304),(645,2150098843603716459575852614696964),(648,436900846740176918),(653,32040113216937032216207385),(654,77380144830927622167199917),(660,1441205211099373585),(663,1080990367828746281),(664,13503584177088541343790),(665,846835615442145820106281000985),(672,119860593524836),(673,9408924972660920139873),(679,9445881518898898518175),(682,111225344837137533896097839),(687,71946757446614276297152795970059370525),(688,572010484828921881),(691,227054990180374),(698,235303676428338),(699,229259449278504),(703,1130507972356915350),(704,1540287703248609302),(706,77077544328550300773507217),(709,1819512527802261548),(715,1540278906215915527),(716,5192928280800834982871931223793817),(719,175929444253741),(721,279807698323500495343442067494),(731,508966138500882449),(734,463918595274096660),(736,7674552683927042113669),(743,1396163716931960851),(745,27985395789),(747,229252201357348),(752,22885007413),(758,3481897),(759,1769950938648330244),(760,436900846740488224),(761,34156213156237183216386080),(762,1148550411634589793),(763,6198831172421740118044),(764,1823994134176776196),(765,3449113),(766,572010484828962848),(767,3416132),(768,3209981193195327004680),(769,10330424401798990340103),(771,193520556646417),(773,3547445),(774,67076987887676),(775,1860016886029533206),(776,17593863946260),(777,14647034586384019038212),(783,30830486416546749686530052),(784,12617964789823162097671),(785,187474920620082),(788,1396163716931960863),(790,3514649),(791,3547417),(794,10268082216),(795,3547421),(796,3252517),(799,3252519),(803,3449129),(804,22817644617),(806,3547433),(810,14499618272979467206722),(811,486442091439161376),(813,62870636653085369849487496),(814,871611341558262905840727228432),(816,14942340130748496445506),(821,3481959),(824,2576128491667288936085707345477676),(825,13245230645675735433224),(830,3547447),(831,463926293265309769),(832,3350847),(839,3547457),(841,6198569931210914078760),(842,262473514794756239832910438404),(843,9113448230482069757992),(845,188029843783767),(853,34155733401252737667211269),(855,756685010740740136),(858,231455385731122),(860,481942341511716905),(863,3318097),(866,3416084),(871,1080973869248733255),(873,77380661366798129219223649),(878,80273342496868),(879,240186664672854735527751106568),(880,10920981455021548027940),(881,2150190453584585897409895756611588),(883,80273342496854),(889,8855256897381701705751),(890,819735405523927094),(892,1035908187637710950),(893,684627416702812184),(895,3416421),(896,25502253115),(897,34156176199688195116933124),(899,279252317310844960),(901,486445941138948116),(906,80273342496864),(908,1787965337157812228),(918,210015244632126),(919,3481969),(920,1950113068638199830),(923,227057339220018),(924,1783483730447679532),(929,279253417023766550),(933,100066027610166),(934,508962287256936480),(940,3579028671257943212049),(944,262470492037476332793191841836),(947,72845455265533977341075596),(948,767600205018338591858888204310),(953,28992069692),(958,434205),(969,5172633491494854327295388845072537),(976,65287861030954679141539975),(979,633902378211913112409670434975),(984,436899197472735254),(990,463918594066366471),(1003,7583670304),(1005,1819512527466668073),(1007,119996218070693340481052697),(1009,1441205211233746973),(1011,421967749342159458715783104809592705564676),(1012,208928684482592),(1013,1842008535035191302),(1014,1823994134646661126),(1015,262470492037476332792856092678),(1017,14647106643980540108804),(1019,572010484828733460),(1020,56825896815999337094086801),(1021,4026966036),(1022,436899197472735252),(1024,1148540514217484384),(1025,31133049917338539434254358),(1041,1540278906014588953),(1048,1441214007326711849),(1051,684627416702812213),(1052,122113314174699270299787296),(1059,1441205211233591313),(1062,77380661380308926490812592),(1063,123314603042287727034376258),(1064,99135754568063921825587268),(1065,115154243070420634778779670),(1067,1585320401255530527),(1069,62129185398825),(1070,8744747577974843482260),(1071,1441214007192395808),(1074,1657386792460812336),(1078,1720444883154165815),(1090,1261061223655587860),(1091,11363649245956354228265),(1102,1012738319093439244299231444996),(1110,589386673542727774707744133008072867201028),(1112,32039855025574245369946130),(1114,13429734148748914237484),(1115,1540287703718486089),(1116,1540287703919812687),(1118,77078245480485829578571935),(1121,119687567288493311217205314),(1122,32039854985041848588976134),(1124,436896996302127135),(1125,572010485298741280),(1126,3383639),(1128,3383607),(1130,3416445),(1133,8560262138230790037573),(1135,10330568524683647590420),(1138,9445881516150320652447),(1139,27716837426),(1140,1144019320726470803),(1141,3383679),(1142,572010484828962871),(1143,56826191963905616159858828),(1144,1396163717401862163),(1145,1396149973036507155),(1146,3121521),(1149,119303454654488),(1150,262463237929061735117369688068),(1152,53332622442516),(1153,631422264494694302494345109649),(1154,572017632325910560),(1156,59847953106111429574983815),(1157,3416405),(1158,454916894987255881),(1160,9445881516149314142367),(1161,3514721),(1163,30527664611779644701933609),(1166,262474119257666047147497807878),(1170,1860020734655873062),(1171,108202698242201285109932073),(1172,3023207),(1173,108202919607636518030991401),(1174,1783483730783207455),(1175,2150175607069896720337866682720260),(1177,3416373),(1179,108202698242202934377373737),(1180,8560262142083645120710),(1181,436893147877081117),(1184,3514709),(1185,3383655),(1186,9445818464106941382860),(1187,34156176199688194714189870),(1188,1585329197751713865),(1189,11437373169107428777991),(1192,62871559003799854209179781),(1193,42540468488705584409124457709483319453),(1195,13577312604388730732585),(1196,208914793406524),(1198,65289410566464070132859025),(1199,1585329197751574560),(1200,69823015346208),(1202,83566508015640),(1203,3624304664),(1204,1148552061573071049),(1205,10330505466592283009046),(1209,1540282755446136851),(1210,84628386433217748785111057),(1212,86871619936289),(1216,3113067),(1218,25501859899),(1219,463926292795432982),(1220,1724912745834659862),(1222,5192928283521803781958850932129951),(1224,436900845062684704),(1225,549492487161872416),(1228,229256362557500),(1229,2292184664666116057853477416984617),(1230,6936836653536546685960891316379652),(1233,1396149973036736550),(1236,89462466222551896017911816),(1238,980480551374920169679061819458),(1240,3514711),(1244,69825498636358),(1246,1153055660529352905),(1247,25502253109),(1249,131953610039350),(1253,1711537187218432036),(1254,3121493),(1256,27985223757),(1257,3113019),(1258,391850554667802649),(1259,92369446215720),(1260,3210062261838185570311),(1263,2287666511357552099350),(1264,257515709381291302889053274120),(1265,34155733401264832295256072),(1267,22817841225),(1269,2531348),(1270,6678405983748827086872),(1272,434201),(1273,15680241428791619616809),(1274,83569595031573),(1276,1144006670839177256),(1277,85772108308513),(1283,98967321116697),(1284,1842008533156143110),(1285,3375124),(1286,7248175124),(1287,131951663906870),(1288,1585320400316006417),(1289,14610298737421724516418),(1290,175925820129311),(1291,977373482948296728),(1293,89464348029139843910148101),(1300,3837386685925652897799),(1302,2793753),(1303,2433305),(1305,1153055661200564440),(1311,22817677389),(1312,2271899778577775274351287710793772),(1314,170982246203442),(1316,1396185707164614678),(1317,1080983771162443888),(1320,53332152672278),(1321,119860593524822),(1322,3959685151),(1324,8560262140434175893637),(1325,25502253147),(1326,53332152868895),(1327,9408924972660920205478),(1329,981897982155882520),(1330,1873554075674026006),(1331,7969916788280344584325),(1337,262470492037476332790977044486),(1339,12986944728737727643665),(1340,255044968012293734397450125334),(1342,53171412006152339592386521243599503389),(1343,831929559901757939104627621921),(1344,34155733464316328267915295),(1346,193520556761119),(1347,4381498177065304712005090233475088),(1349,391843406298685460),(1351,77077249176143169047486504),(1354,11363649245956488470569),(1357,3800421132487614603289),(1362,1441182120482775072),(1367,8296300305348318085153005750108166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc44a81571119 0x22320abc8110676 0x48c44641bb90b6 0x23ec0a281bd912a) (w 0x1e640da82f902ae 0x6ec40841c380e2 0x120ddc5e7112a 0x70c0dd81c5857e)) (q (w 0x6d63cc8071036a 0x9dc40888871119 0x26c44641bb802e 0x20c444a81950922) (w 0x234434388f10bf2 0x27640dd86671266 0xa7c0fb827707a2 0x21fc00b88111122))) (q (q (w 0xb9c0e2409b838a 0x55c47d809b0377 0x26e03881b50f32 0x140abc1070ee5) (w 0x20440da8799057e 0x26c01a801700e2 0x55a04dc7990376 0x66c01a415785ce)) (q (w 0x16120dac09b002e 0xfbc4f941c386da 0x27b421183ab0d92 0xbcc04181470172) (w 0x4c423d829b0502 0x62409b81990b76 0x254411d82ae839f 0x62447786fb00de)))) (q (q (q (w 0x116c34d80cc83a3 0x1b4c2f280a3119a 0x22c3a480b50b06 0xbcc2e583e50a7a) (w 0x10340e882db05ea 0x73c531808503e6 0x1e143b281890386 0x4dc0da88c90b6e)) (q (w 0xa7c04d81990b26 0x13941308545002e 0x1e6c42d80050a1e 0x28e27880710f16) (w 0x1e0c4fd82ed0e99 0x1c43c5879b0146 0x48c3ca40a38136 0x28e3cb879b0146))) (q (q (w 0x1c43c584e7035d 0x179c29a8460816b 0x10440cd80cd806a 0x6143b280b50f2a) (w 0x5c2c9817d12f2 0x1e8c27681990136 0x10bc03d8034816b 0x26c14f81f70336)) (q (w 0x8741f2407b802e 0x179c29a8543035f 0x258432b803507de 0x29743c2807b05da) (w 0x5c3cf809b0332 0x1e5c3d180b509da 0x5d40cd40b58146 0x26c0dac3050b62))))) (q (q (q (q (w 0x10443b241cf802e 0x1e7c03d8437030a 0xfbc2b2824d0176 0x14d427685e70ac6) (w 0x73c01a833b0a1a 0x28c3d18797016a 0x27a03dc79b0136 0x5ac01a409f8316)) (q (w 0x10d403a833b0736 0x332051c4ed0136 0x13b40518873015a 0x66404d80170b26) (w 0x10c12940a380f6 0xa41e482dc8087 0x9cc10b814d028e 0x1b42e080a70116))) (q (q (w 0x27c0c5804301b6 0x2ec1fe80948087 0x10c3da817d05da 0x28c409889f04c2) (w 0x10e03d809b00e2 0x712051c30502ad 0x10c01e87b50936 0x25201ec07b002e)) (q (w 0xddc15f800505ce 0x10e03888130136 0x227a04ac1bb07c5 0x21cc21a80430676) (w 0xd40c2807b012a 0xf44098779011e 0xf604d801700e2 0xafc00282e70eb1)))) (q (q (q (w 0x204c1f7809b030a 0x251c2a9404380e2 0xcbc4e9830102be 0x1bc434788d50e5e) (w 0x118c22e86f70dda 0x7dc21787d7091e 0x98444d83ef053e 0xfbc04d84ad0176)) (q (w 0x1c44098261002e 0x22b43aa85ca811f 0x2560fd81f90a2a 0x19f4083894b11f9) (w 0x2d613b829f03ee 0x251c34a83010201 0x116c231845d0a26 0x108424389d3137e))) (q (q (w 0x2d436686f70eaa 0x1fec06180d3012a 0x226c14f81f705ce 0x5f40cd8035038a) (w 0xfbc04d8017011e 0x1ec01e80711026 0x25623d85f4811f 0x150404a80ad0069)) (q (w 0x1024208840f10e6 0x10c3bc808f113e 0xf403d809b002e 0x3dc3a181c4807b) (w 0xf43e5830302ee 0x220403d809b002e 0x10e42d81c4807b 0x1413b81a70e0d)))))) (q (q (q (q (q (w 0x26c1818177057e 0x1c4407803d00f6 0xf7c529408f802e 0x25429a830b0ad6) (w 0xd412685e70bea 0xf404d8157122e 0x23c3e38071101e 0xb9c00b827709da)) (q (w 0xc142a18034811f 0x13b404d801705f2 0x25404781c4812b 0x10c444408f80f6) (w 0x1ec038880f011e 0x58454a4043807a 0x2a1a047c2e710b6 0x34c061811f0b6e))) (q (q (w 0x6ac50b880d0172 0x12b409187fb137e 0x10c03d809b00e2 0x143c173801704ee) (w 0xafc002803d10b6 0x47409340bb80f6 0x10d403a80b90682 0x23c4f5842109e2)) (q (w 0x1a1c294877f0316 0x19bc49988cd1282 0x2ec40d8a950cce 0x1c415f800505ce) (w 0x10c01e807b0136 0x5dc3a1408f802e 0xa7c3e986f30606 0x5dc07b89de8177)))) (q (q (q (w 0x2ec42d87bf0606 0x23c0e2827705ce 0x5c038809b0086 0x2ee2a2803d00f6) (w 0x119c181816f085d 0x7dc04788ab0fa6 0x5c021809b053e 0xafc03d40cd8176)) (q (w 0xd5422d842c81b7 0x6dc01a8a5f0bea 0x233447589a310da 0xb9c195868511a2) (w 0x13b404a80db000a 0x5c021809b019a 0x203408386f6819b 0x120206dc90d090e))) (q (q (w 0xfbc4a2821d07ca 0x150c29a845b01b6 0x66403885e70bea 0x13b400b803d0136) (w 0x1ec21a82e7012a 0x36c476803481b7 0xb9c021809b002e 0x205c347819081b7)) (q (w 0x21b422681570ec6 0x3de173829f03ee 0x3dc01a80db0675 0x26c0388017095a) (w 0x71404a8043007a 0x23c3e9403d80f6 0x2ec0668177007a 0xd1c406403d8136))))) (q (q (q (q (w 0x22c18f81668087 0xa0417987f880e3 0x364096807100f7 0x4c414d807a811f) (w 0x20c140407b8b76 0xe9a038c071028e 0xcf204aca5903e6 0x2545258011001a)) (q (w 0x65c0e1808f00f6 0x1ee01a833b09e2 0x2f420d831f03a9 0x94c006836d0a76) (w 0x2562788017053e 0xd4c29d803b0835 0x13c4003836f0022 0x5403c8352800f))) (q (q (w 0x42400380950012 0x1e19d84f1007a 0x1084411818f0399 0x18bc48588cd0dee) (w 0x732004c6270c4a 0x242c375842111b6 0x1244ce86d1119a 0x32c05f8009022a)) (q (w 0xddc25681830c22 0xf400b80f109e2 0xee37b81208013 0x24012c025101d) (w 0x2600282bd007a 0x25a03cc4f10955 0x17a44de4095810a 0x24e204bc0050b1e)))) (q (q (q (w 0x15422b409b89e2 0x1a143a486250cfa 0x3c441185670db2 0x4b406c81488177) (w 0xf2c4ea87b30312 0x1e404d87150682 0x2ec1aa80270726 0x1f243bb8411027a)) (q (w 0x20441828311076a 0xaf401a80971122 0x2443f80f109e2 0x1e600b803d000a) (w 0x12ac0c482b10129 0x27543e487b31272 0x1c5402483410c02 0x9c1cd8393027a))) (q (q (w 0x2254130803d002e 0x9e15e881109e2 0x37c15880690599 0x13c4400818900f6) (w 0xda2024c33b0b9a 0x2334323872f0d42 0x1a14344868b155e 0x113c197836703c6)) (q (w 0xa7c0fb81710c02 0xf8203dc26101e2 0x1034024409582f2 0x1f243bb8027804e) (w 0xcec01e817102fe 0x105c1d68006812f 0x1e19d82bd0092 0xedc23b843b0249))))))) (q (q (q (q (q (q (w 0x5c14f81f7000e 0xcec44a88910b9a 0x1b340734007829e 0x20442788165053a) (w 0xa7c0fb8891057a 0x12601e801701e2 0x9a03dc30300f5 0x1540d640278676)) (q (w 0x1a14312867d0b3e 0xd5441185670db2 0x22441da8777004e 0xcec44a82bd1022) (w 0x5c07880950f66 0x25644464027807a 0x1b4414e88d5064a 0x224414f81f70db2))) (q (q (w 0xcec44a82bd1022 0x5c01382fb007a 0x1243aa80068137 0xf5c1aa8097053a) (w 0xbec04d84311046 0x1ecc03d87c9004e 0x22444088895012a 0x21fc07880790676)) (q (w 0xa7c0fb84ad0012 0xddc15e803d002e 0x3ac40d4007800a 0x21fa004c817101e) (w 0x48c40d4027804a 0x452024c80d1026 0x227c0c189e7145a 0x1e602f80f108ea)))) (q (q (q (w 0xbac01dc29d0075 0x21ec0c1874d02ca 0x7dc03c887310ee 0x21c203cc0f1053e) (w 0x9c0248079037a 0x1415e803d002e 0x28bc50d4079800e 0xf6c22a405580aa)) (q (w 0x1cd42228a5b0862 0x23544e888cd0c5a 0x1914321864b0c9a 0x984078829f03ee) (w 0x142c08f870080f7 0x11e14f81f7008e 0x27444668a5b0165 0x44c313862511aa))) (q (q (w 0x7bc0df8047017e 0x11e07880550a0a 0x3fc1ae846f14e5 0xf5405d84270992) (w 0x21c444688911022 0x7dc01385b10ac2 0xf4003829f000a 0x28cc2f38035057a)) (q (w 0x5c002858f00f2 0x1b6439a8368800f 0x43c3508165053a 0x3c414f81f71412) (w 0x183a013c04d04c2 0x1c2c5058a0d03be 0x98403d8047004e 0x9e078850f09ca))))) (q (q (q (q (w 0xed43bb841109dd 0x5142c182f90bb6 0x164c2f381950a6a 0x21fc07884f10fe2) (w 0xd42023c017007a 0xc343b1867d11e6 0x16c414f81f7048e 0x89c0ea404d860a)) (q (w 0x83c48e86710056 0x23542e9868513a6 0x6dc156867511a2 0x7dc25685210836) (w 0x11cc18285b1053e 0x1d8a015c35508de 0xac123804d0e62 0x16c418284270176))) (q (q (w 0x9c44a8047006a 0xddc44884ad1022 0x5c078888d09e2 0x10dc15e803d10fe) (w 0x1c002803d0212 0x1415e8024800f 0x6b2012c03d000e 0x50c33088d10b16)) (q (w 0x14cc24783b90c4a 0x1b3436c86f70842 0x17d440d88ab053a 0xdc065845b08c6) (w 0x1ec43088429006a 0x12b4078856102ca 0x60c00b829f03ee 0x9e0128007007a)))) (q (q (q (w 0x1d2431788cd0a65 0x260401d402b8eaa 0x18443eb80090056 0x7dc256818302ca) (w 0x1c0138545053e 0xaf400b803d01e2 0x1a3c1d74007800a 0x27c400380248013)) (q (w 0x7043704007807a 0xfcc2318486802f 0x9e23e8a8e804b 0xae0e381c906e5) (w 0x18bc37b87d70241 0x205201ac2fb0306 0xde312800705be 0x202440b889d109d))) (q (q (w 0x60438083128077 0x148c2a48547075e 0x235433584c30a4e 0x1b6436886d50d1e) (w 0xec427868107f2 0xc401780031452 0x2052001c809102e 0x204a001c003000e)) (q (w 0x206c003881509ae 0xdc0018114805f 0x41f981830f62 0x62a2802f01de) (w 0x201a001c3a10e71 0xc6078802f856e 0x1b41e180a1009d 0xb4409682190d5e)))))) (q (q (q (q (q (w 0x1e840428149029a 0x3842eb8a64806f 0xa4027880d033e 0xee042806d14ce) (w 0x1ef422488c30d25 0xaec406880704ee 0xf2401d84c712ba 0x20243d08375006e)) (q (w 0xe940038815102e 0x5dc3df816d076e 0x6143b6817d0f52 0x203c17387fb0516) (w 0x22dc4978580806f 0x15dc15d86d1100e 0x1c40a88171012 0x285c17387fb01a6))) (q (q (w 0x261c409403b8212 0xedc01d8036807b 0x112201bc635101e 0x1ef40ce403b8f7a) (w 0x201a023c277085e 0x1fec023804d8576 0x18d4027c2e70efa 0x20541db88171012)) (q (w 0xde01b880f000e 0x205440b8809009d 0x4201404f800e 0x4540e680570096) (w 0x233435d862f0dd6 0x1c6421986550db2 0x2fc18784631186 0x18443d885110196)))) (q (q (q (w 0x1e2c0c18a070062 0xedc40b8809006e 0x64078007102a 0x60c50388df005d) (w 0x203c21186cd0c5e 0x13c06e8004806f 0x20243fe805b0f52 0x25043a986cd0d1e)) (q (w 0x205436188cd1172 0x108c48586ed000e 0x2e401b878b101e 0x15617387fa8097) (w 0x5f43d480dd000a 0x2e401b878b0096 0x2aa000c3b70002 0x3743d489d702fa))) (q (q (w 0x1d4c45c8055000a 0x250434788cd0dda 0x108c36686c31216 0x2e400388151012) (w 0x2e401b404b901e 0x195a025c04b0f16 0xb9202bc3f90a26 0xa0a02dc9110a9e)) (q (w 0x1efc3c5812d098e 0x264a03cc1770306 0x82c496407b8b66 0x5dc4c884fb020a) (w 0x66c026409785ce 0x27c43c58027103a 0x112404b404d8efa 0x25e02a8a5101ea))))) (q (q (q (q (w 0x202404b804d0f7d 0xba026c45b102e 0x20742d882310336 0x134002845b004e) (w 0x5cc52e8966804f 0x13401387bf005f 0xba013c80f0002 0x20243df8467012e)) (q (w 0xf7404f402f902e 0xf940eb80831212 0x201c056881d063e 0x1e840b482bb142e) (w 0x1f6435784c700ce 0x5f43d4816d000e 0x1db404681830f16 0x122026c02f030a))) (q (q (w 0x1342e084070812 0xeb40468141078e 0x12c4078027005e 0x6143b6817d0f52) (w 0x272024c1830f16 0x922026c16703c2 0x20742c8854f0bce 0x81c40382cf0336)) (q (w 0x1ea400387d90576 0x153c2ad824880cf 0xe841c0408d8bca 0xca440380a50f7a) (w 0x164404682f9063a 0x274c2e489f90ae2 0x1bb43a988b9090e 0x250434386750da2)))) (q (q (q (w 0xd041f784210bfe 0x87c10c8029014e 0x15406180670412 0x13404582f3000a) (w 0x5240a3844305b6 0x202400c806d0102 0x1c40a87d9102e 0x1ea409884390eda)) (q (w 0x99200cc80f005e 0x19d42a283290742 0x285c2bb84130d0e 0x205409380a7086a) (w 0xb9c3c5876d000e 0x74c28b88c28053 0x1d440688130cfe 0x197c0a381e10052))) (q (q (w 0xf9422482090106 0x23a43de82e700aa 0x2dc403800504ea 0x110435780fd00f2) (w 0x11417c80890116 0x64263848b02c6 0x20543ec88171012 0x6143b6816d000e)) (q (w 0xb9409881830f16 0x203c017817d0f52 0x9c02580010092 0x1a1c48586488053) (w 0x61c173832b1186 0x1417c880d085e 0xa0c245895d100e 0x1abc263841d01fa)))))))) (q (q (q (q (q (q (q (w 0x202404887a10032 0x4dc2fb8131102e 0x66407802f029e 0x181c40980430365) (w 0x118c4b4880d06b6 0x20240cd842f103a 0x10e40038815102e 0x13dc17c82488087)) (q (w 0x10c40e881b0b22 0x1db415d88070336 0x4dc2fb80070032 0x116407802f029e) (w 0x19242c08023125d 0x242c46684210846 0x1c2011c6ed0dd6 0x179c002898d05ea))) (q (q (w 0xff43b6881b009e 0x1f6424786070a0e 0xbc0a781370bee 0xd6c4dc881d0d2e) (w 0x122a024c007102a 0x8c403831d0206 0x17c440e85bb0092 0x205c404835b1372)) (q (w 0xbc0988007102a 0x145c1fd86568093 0x204c1738055008e 0x1db4403858f000a) (w 0x285c00c82bb008a 0x205c40481090092 0x4dc4078007102a 0x1fb446686208033)))) (q (q (q (w 0xd42c586eb022a 0x3c43eb80650242 0x254c0c48070806b 0x206c02185e70eda) (w 0xdc503858f006a 0x3c440e81650b22 0x1f6440b88090ac2 0x1e2c0178131026e)) (q (w 0x281a021c80f0032 0x201c022c78b056e 0x4a2021c0190086 0xbe410480930056) (w 0x206c2f385df131a 0x20742c885bb006a 0xc440383b302ca 0x1141bb80cb017e))) (q (q (w 0x10c21b8037140e 0x202417280190f16 0x1c40a87d9102e 0x244200cc80f005e) (w 0x179c20284f5035e 0x59401a40438a6e 0x205c40482b7100e 0x203201aca070062)) (q (w 0xd440d8043007a 0x281c018851113f2 0x20543ec878b006e 0x15a201ac80f000e) (w 0xfbc3b680051206 0x8c2478607009e 0x16bc42e842f00ee 0x176c40683e5100e))))) (q (q (q (q (w 0x179c02189110b32 0x1f6440b88090a6e 0x4dc2fb8007102a 0x8e2c8802f029e) (w 0x141738057009d 0x8e011881b057e 0xbfc24485d30dd9 0x8c40e89f90b62)) (q (w 0x205c4048141006a 0xbc0a78007102a 0x9c0148019101e 0x25200cc0010096) (w 0x9e40780238062 0x1401386350f15 0x61c4688002804f 0x82434285710b6a))) (q (q (w 0xf943f18175100e 0x179c02d82f9063a 0x20543ec88170b22 0x17f440e4003800e) (w 0xbc40d80270006 0x1ea2001c7a9101e 0x772013c0190efa 0xc3c4618a7d0fe6)) (q (w 0x17c2017c45d08c6 0x304017807b061e 0x157a017c057019e 0x24043fe86cd08c6) (w 0x201c02b802f0846 0x205440b8809056a 0xbe002880f000e 0x1401780230f15)))) (q (q (q (w 0x1ea44eb8003004e 0x440780290032 0xe36684228003 0xe0018637027d) (w 0x1200cc8ef0009 0x163c002402381b2 0xa61798004804f 0x12017c9530009)) (q (w 0xa0400240319206 0xde1458414806b 0x1d82002c08f0009 0x143c46a8a5b13a2) (w 0x10e1708158807b 0x220a022c9f10f2d 0x143c1a24047800e 0xbec106404989ba))) (q (q (w 0x199c46889431346 0x7040628a950a32 0x220415d883d0097 0xb9c40780071106) (w 0x1552026c1c50582 0x156445e404f84a2 0x440840578a9e 0xd0c1fb83848003)) (q (w 0x17fc25185d680b7 0x19646a82e7137e 0x19e06381791515 0x9a4018865b0069) (w 0x1a1c2b8899880db 0x2782038c32b13be 0x133443740758382 0x1f240b8879880ef)))))) (q (q (q (q (q (w 0x8c0a5407992f2 0x140c01b4023825a 0x13e26f804e806f 0x131202bc5bb00ad) (w 0x13f452040818392 0x1600980048113 0x1ca045c4650215 0xb040004073834a)) (q (w 0x23e15c8000811b 0x762000c1330001 0x12c36e409183b6 0xaec0e286f505ce) (w 0x12e04680070df2 0x25604c8093906e 0x208c24783b9061d 0x1b3436c86f70842))) (q (q (w 0x184414e80bf0196 0x60c07887b102ca 0x25437a8001012f 0x1bec24b83330e2a) (w 0x1c37c80930096 0x1c451404b8dce 0x182c3a989ca8127 0x1ca04ac6cd1282)) (q (w 0x173c1d0801705f6 0x19b446885ed054e 0x5e0e082770cce 0x250c3aa80ed124d) (w 0x223a039c6670c16 0x20fc44680070326 0x26e04682bb038a 0x27621983d70861)))) (q (q (q (w 0x95c3ed858b04f1 0xc24296872c813f 0x2960d382968143 0x54008800d0095) (w 0x4624a8876801b 0x12f200ac18312c9 0x144c2e540a786c6 0x29a055c4251426)) (q (w 0x1c0c2b7828d0a4a 0x10942e585c90a26 0x1e62053c8d50bfe 0x1e411940b38136) (w 0x90404840b7829e 0x5a43c9857f007e 0x2a44df403f8206 0x22d42e540918426))) (q (q (w 0xbba054c8d50bfe 0xb8c4c240b984ee 0x1fb407288848177 0x2f614f81f70bf2) (w 0x41a060c46314ed 0x3c02540c585ce 0xa4005c0130016 0x4e00587a6801f)) (q (w 0x1182014c00b005d 0x2c018402f8016 0xd600580348063 0x1b12005c00b00d9) (w 0x181c37b86ed03e2 0x138402e825f030a 0x175c0d080a880bb 0x112446a80aa80db))))) (q (q (q (q (w 0x7bc1af83590c8a 0x31e13082e713c6 0x22e2051c0a31085 0x231419f40cb9362) (w 0x1d4c01280aa819b 0x10842ff89410dda 0x33e0be85f08157 0x162c4b986ab0bf1)) (q (w 0x23344a580b90192 0x1ca433e860b018a 0x31613b82610e6a 0x3264f381a70129) (w 0x1d842c585b502e9 0x19404840d98cc2 0x15406988d50bfe 0x12e42d986b48123))) (q (q (w 0xcdc010861f109e 0x121c3aa874f01f2 0x26fc218842d004a 0x19428786d10dda) (w 0x34c06182e704ee 0xd6c03a402180aa 0x134022402589c2 0x7c108807e808b)) (q (w 0xa5c20083f9109e 0x34449d87fd0006 0x126c422400385e2 0x4d200fc1f70006) (w 0x11400f884904ee 0x1d4c01b401f82fa 0x34421180031282 0xaec3d1400387d6)))) (q (q (q (w 0x7c02289f10006 0x56c046400382fa 0xc3dc89f10f06 0xc3be87b28007) (w 0x7e02687968007 0xde01b88f50021 0x21d2022c0071131 0xec2de40758246)) (q (w 0xfa01dc2770fe6 0x1d444c403f863a 0x14544df407f800e 0xa5c4a081b10ea6) (w 0x892068c2e70846 0x172405d85150ade 0x1b5446a866b137e 0xd0c26e82e70da2))) (q (q (w 0xa2422e83fd067e 0x17242b781ca81b7 0x1a9435188d51286 0x36c2c0802d0716) (w 0x18fc01d80d10fd6 0x118c46183a30c72 0xa241a1834908ba 0xd6c1fe8037067e)) (q (w 0x21cc1f582e709ba 0x1fc4f8801f0166 0x124046879481a3 0x1264f8807f01a2) (w 0x31437b80870169 0x2ac1a188c31292 0xb9c13b89d90892 0x1fe06980c307fa))))))) (q (q (q (q (q (q (w 0x15403f82bb1085 0x7c1f5879d10ea 0x1fe003852f006e 0x3340168033018d) (w 0x22e42c080c308ba 0xff406d80550512 0x14bc01b801f07d6 0x19d2016c07f000e)) (q (w 0x2d43f38711014e 0x70400b87bd0172 0x30c42d82e704ee 0x20ea00bc05501a6) (w 0xb43ca80170576 0x124297803700fe 0x27c41f580b3003e 0x216c44c402d800e))) (q (q (w 0xce003879d011a 0x27d2010c9ad0041 0x11240558021011a 0xb9c1bb82770f7a) (w 0x7c019805502f6 0xb44f883eb0166 0x2343cf4021811a 0x10b2010c9f10042)) (q (w 0x2ea01bc43101f6 0x1c0c4a38421139a 0x11742428957009e 0x1cac42f88b9006e) (w 0x2a0417386870da2 0x34c06184df07d6 0x32c381403780aa 0x17fc4df84250e1e)))) (q (q (q (w 0x12617388d5014e 0x1cac01b8865002d 0x15406180d30092 0x84130885b09be) (w 0xfac059801f0066 0x5e016837713e2 0x231403083f7070d 0x22e4303845d1186)) (q (w 0x1a9436886ed116e 0x2a2010c5ef0c2a 0x1c7c01080650426 0x9dc3de87eb0892) (w 0x34c06189f105ce 0x5c046810c8043 0x1c6c0368674805b 0x1cc01d82ef0fce))) (q (q (w 0xb9c13b87bd0382 0xce151805501a6 0x22437184630705 0x26fc05d84250342) (w 0x242c46a85d70c92 0x15406980c305ce 0x116c01f40378546 0x1bb454288b70fa6)) (q (w 0xcc42480370da2 0x174459877f031a 0x1b3c43d852f1372 0x219c00388a70006) (w 0x225408688891156 0x26a2001c02d002e 0x14a43f3809f00c6 0x1a1c33a86450c2a))))) (q (q (q (q (w 0x70404885f90bde 0x27c417382770f7a 0x283c01bc0d30186 0xb402a800306ee) (w 0x22ac4448895021a 0x1c00b88a710ce 0x5e22e807a8007 0x226444d835b0041)) (q (w 0xfac0018545000e 0x1fba010c9f1003e 0x145c24f88510b2e 0x1a9436885030b66) (w 0x19430681d3012a 0x154010834713ce 0x27c400f83eb05ce 0xd6c27080328043))) (q (q (w 0x151400388a9115e 0x7c05683eb0006 0x77c04a402d93e2 0x22c432481390556) (w 0x117446184850856 0x1a1c41c86750892 0x15406185f905ce 0x844ec83eb07a2)) (q (w 0xce4f8801f04ee 0x284c21085b30c45 0xcc24383f706f2 0xfac02a844906ae) (w 0x7c13b802113b2 0x230a019c6ed13e2 0x1124019842d00b6 0x844ec83eb00aa)))) (q (q (q (w 0x1a944f8801f04ee 0x1da439b40338da2 0x108422d842b0d86 0xee1bf837b090e) (w 0x19241c381e50129 0x118c4618485118a 0xcc01d842d08ba 0x1a9436886ed1072)) (q (w 0x1b419c86870cea 0x164400185e70a8a 0x17e43f582e7005a 0x112438d83d10186) (w 0x844ec83eb00aa 0x228c4f8801f04ee 0x14c4495402d800e 0xd6c27083a11172))) (q (q (w 0xb433a86d10e12 0x1c6c39180c900da 0x276417380550892 0x151413b80ad0042) (w 0x27c400f83eb0006 0x1c046879c8043 0x2343cd402d93e2 0x1c240ff403393e2)) (q (w 0x17fc22e84630a2e 0xcc1a3867f03a6 0xb9c016835b1372 0x7c1f580030a8a) (w 0x35c4fa402d93e2 0xb417380550192 0x864f880b30042 0x230c2448a7f090d)))))) (q (q (q (q (q (w 0x1784210402d8d7a 0x1e3a019c34b0a2e 0x11240478365015e 0x1bb406988b9005a) (w 0xfac03280550da2 0xcc003879d0f3e 0xc2a280210082 0x27c405989f1003e)) (q (w 0x22e4224802c8077 0x19436886ed03da 0x29426d81a70066 0x84173803b0f3e) (w 0x10400f80030a8a 0x27c41f580070f3a 0x23401dc9f10166 0x239c3a48980807f))) (q (q (w 0x11406b8277006e 0xfac2a2803f00aa 0xec001809b0042 0x28a01bc9f1003e) (w 0xec00388a90576 0x112435c802c8083 0xb626d88b903da 0x15436886ed0082)) (q (w 0x151401f81a700ca 0x26c019802107d6 0x7c01b803b0006 0xf9c017404193e2) (w 0x1dec27a84350822 0x179c00388750f9a 0x14a41a0802d0b22 0x1a1c36886ed0842)))) (q (q (q (w 0x5740328055012a 0xcc020803f034e 0x151404d803705ce 0x27c400f83eb0006) (w 0x91a001c03b0042 0x7143d240218976 0x15cc236402d8006 0xce1ad81c11006)) (q (w 0x249201bc0030131 0x5d419586850ae2 0x231201dc17d05da 0x118c22e805101e6) (w 0xa240128033067e 0x2a012c3fd09d2 0x46a005c0030312 0x2f44e987e90b16))) (q (q (w 0x1a3c31788d50c06 0x60c37b86ed003a 0x1f3c04b87cc803b 0xc2416585748067) (w 0x2fc04582eb096e 0x17f44dc88cb120a 0x60c2d884650fee 0x1bc025403f8006)) (q (w 0x214c4c0404180d2 0x704078809709fe 0x2dc4e981fc8093 0x1a3c31788d5065e) (w 0x17cc37b86ed0a4e 0x137c1308109039a 0x12fa025c1830fae 0x13fc28080111252))))) (q (q (q (q (w 0x6600180188023 0x259a013c003004d 0xc007404f8006 0xa60018028801f) (w 0x352018c0030061 0xc01a40518006 0x15600181c4806b 0x2002c0030009)) (q (w 0xc01140018006 0xe00180148047 0xd200ac02b0c21 0x3c400a402b91ca) (w 0x21fc03387b2802b 0x285401c832e80b7 0x197201cc3710fbe 0x242c37b81cd147e))) (q (q (w 0x1f7c02ec6270c5e 0x93c3ed87390d7e 0x295428d825f04ae 0x215c508812a80c3) (w 0xe431786f7039a 0x54c14c403984b6 0x1a2434685fb1226 0x17201cc2fd0072)) (q (w 0xbac02180b70d82 0x1f202ec51b0662 0x734244885707a6 0x1a1c346890b1226) (w 0x146c183803900ba 0x1a1c485813a8073 0x134088887e80bb 0xfc421404d8002)))) (q (q (q (w 0x6d4027403f908a 0x158401b803e80c7 0x1340318007009a 0x159c01082ac807f) (w 0x2cc07888d111d6 0x86182804d007e 0x224442a836b0ce1 0x18e01f888d009a)) (q (w 0x3c42d88a451491 0x196026803f0166 0x18c05081c71311 0x1b0c107806504f6) (w 0x109c18286850e92 0x1c44784930042 0x16c444680b301e2 0xfc097804d007e))) (q (q (w 0x146417580708043 0xb8417d832a807f 0x18e18082e8809b 0x1962318361019d) (w 0x1a623183f514f1 0x195c2e583b900d5 0x11c4187406b8a2e 0x18b44d8801b01c6)) (q (w 0x86c33a867b13a2 0x59401f80150c52 0xc0c0b8801581e2 0x257c4e886ec8037) (w 0x274404e834e807f 0xcd4466856711aa 0x3c419786850d0e 0xc040dc803a80db))))))))) (q (q (q (q (q (q (w 0x1543ca403b8002 0x1044020800a80df 0x412f84c08017 0x96c06087608083) (w 0x1ec40b28a1100c6 0x18b434680f10306 0x2031c62f0dee 0x141c3b08071954a)) (q (w 0x17b434686f70a0a 0x18ac316862f09ce 0x5943d880931132 0x3c454d896b0dbe) (w 0x40c180e900be 0x3a4031897480bf 0x137c02240638002 0x1c22022c00109ca))) (q (q (w 0x14c43b084cf13a2 0x8400087b100d2 0x1fcc1a6805280d3 0x10c39c872700d2) (w 0x14a408b8071009a 0x142026c001030a 0x1bfc2e784230952 0x1a1434388d11216)) (q (w 0x124c0e08081009a 0xf34011404d8002 0x1ac06c40238032 0x5c08b803b00ca) (w 0x5e000817d05da 0x2140118767001d 0x1bdc01c8008801f 0x260008a8500c2)))) (q (q (q (w 0x7f4117867302a9 0x97c294884705c2 0x84000811700b2 0x274c1ca81ee8047) (w 0x2354323842308f2 0x8c34386891216 0x3a011c05904be 0x2a007c00b0312)) (q (w 0x184c49b4039800a 0x191438485cf03de 0x6a401e87390cea 0x149c292838f0346) (w 0x143c24981c10b46 0x1d2201dc001008a 0x124c01d8701048a 0xee000850f04c2))) (q (q (w 0x136c43580490059 0x222c00388a91142 0x2402016c0010042 0xdc425403d88b6) (w 0xb60108897005a 0x1e6c44080971131 0x4003889b111a 0x176402b8418808b)) (q (w 0xbc007856d000a 0x104401881890016 0x1e143c1804d0eca 0x2cc3cf8a5d002e) (w 0x136c2c88545003e 0x13d401b81f7008a 0x9c4b484350bce 0x160008021005a))))) (q (q (q (q (w 0x5e000804901d1 0x2e0c480190015 0xac01487770106 0x6c07887c90082) (w 0x164400b889110fe 0xdc0fb804509b6 0x9c4b484350bce 0x400281c1005a)) (q (w 0x1f2418180148033 0xe200ac89100f2 0x102c007401b8312 0x6402088010eee) (w 0x21fc02d80f1002a 0x136c0e08005002e 0x10d401b81f7008a 0x4016802712d2))) (q (q (w 0x116c00d87b6800b 0x10a403380330ef6 0x11c3ce817300c6 0x1c002888f0126) (w 0x7dc0138969086a 0x16000802d006e 0x408b84db0045 0x1d2c02e87e2801f)) (q (w 0x153c17c800b0f5a 0x147400681e90162 0x1044136884d0ada 0x4c18d803c8017) (w 0xbc0058539006a 0x1f0c00787710822 0x210c3c780030012 0x2114420883f107a)))) (q (q (q (w 0x10d401b81f7000a 0x9c003896909ea 0xb42f385910a8a 0x2602a879a800b) (w 0x7c00482a300dd 0xb1a004c001000a 0x11426d8077002e 0x7dc00280090212)) (q (w 0x1e72004c001053e 0x223c43a805f00aa 0x1c14f81f70012 0xa8c41d4009800a) (w 0xdc420883d0017 0x160008009000a 0x14006c0371085 0x112002c0070012))) (q (q (w 0x2614f81f700aa 0x7c3d1879f0075 0x136c14f81f7002e 0xec44a400f8002) (w 0x154007889110fe 0x2414f81f7000a 0x4641808042801f 0x60c00e806d0762)) (q (w 0x98428780550f3a 0x223c0498047114e 0xa7c0fb8009001e 0x41bb8005000e) (w 0x2401b88408013 0x4e0888000801f 0xb843b082151335 0xfc1d8815107e6)))))) (q (q (q (w 0x21244e1804b04c2 0x124c26d81f7108a 0xdc0108001022e 0x4bc0018013009e) (w 0x240028055001e 0xe0038009001a 0x21cc44f82610049 0x414781c10022)) (q (w 0xa8c01d887a8013 0xa3c0e080110012 0x2c42040098002 0x40fb80130012) (w 0x21fc163883e8013 0x15401b80090166 0x600080050006 0x444c8075114d))) (w 0x380050006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h41 h42 h44 h46 h59 h62 h64 h92 h96 h107 h112 h114 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4015,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),Z2031,Z3331⟩,⟨⟨Z284,(R (R Z4125 u107 107) u114 114),Z284,Z284⟩,(R u121 Z1268 121),(R (R Z2430 u107 107) u112 112),Z3612⟩,⟨Z543,(R u32 Z1558 32),(R u37 (R u21 Z2719 21) 37),Z3778⟩,⟨Z795,Z1825,(R u121 Z2936 121),Z3917⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58),Z3424⟩,⟨⟨Z402,(R Z4147 u114 114),Z402,Z402⟩,Z1352,Z2557,Z3651⟩,⟨(R u92 Z605 92),(R Z1601 u96 96),Z2806,Z3820⟩,⟨Z894,(R u37 Z1879 37),(R u124 (R u92 Z3088 92) 124),Z3935⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4057 u114 114),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u101 Z2307 101),Z3505⟩,⟨(R u42 Z466 42),(R u124 (R u92 Z1440 92) 124),(R Z2618 u59 59),Z3696⟩,⟨Z701,Z1712,Z2855,Z3854⟩,⟨Z945,(R Z1931 u46 46),(R Z3155 u126 126),Z3964⟩⟩,⟨⟨⟨Z162,Z4091,Z162,Z162⟩,(R u32 Z1200 32),Z2386,Z3557⟩,⟨Z512,(R u62 (R u32 Z1504 32) 62),Z2657,Z3739⟩,⟨Z771,Z1782,Z2903,Z3885⟩,⟨Z996,(R u101 Z1987 101),Z3261,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2047,Z3337⟩,⟨⟨Z331,(R Z4129 u107 107),Z331,Z331⟩,Z1282,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3616⟩,⟨Z565,(R u32 Z1562 32),(R u101 (R u85 Z2745 85) 101),Z3786⟩,⟨Z805,(R Z1842 u44 44),(R u121 Z2943 121),Z3921⟩⟩,⟨⟨⟨Z87,(R Z4041 u112 112),Z87,Z87⟩,(R u21 Z1130 21),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3434⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,(R (R Z1364 u28 28) u59 59),(R Z2565 u58 58),Z3656⟩,⟨(R Z639 u5 5),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2814,Z3826⟩,⟨Z899,(R u101 Z1891 101),(R u124 (R u92 Z3097 92) 124),Z3943⟩⟩,⟨⟨⟨Z141,Z4061,Z141,Z141⟩,(R u85 Z1171 85),(R u101 Z2316 101),Z3512⟩,⟨Z473,(R u21 Z1456 21),Z2639,Z3712⟩,⟨Z719,(R u42 Z1727 42),Z2869,Z3873⟩,⟨Z956,(R u101 Z1936 101),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z174,Z4096,Z174,Z174⟩,Z1218,Z2390,Z3564⟩,⟨Z517,(R u32 Z1514 32),Z2666,Z3757⟩,⟨Z775,Z1788,Z2909,Z3897⟩,⟨(R Z1010 u28 28),(R u101 Z1997 101),(R (R (R Z3314 u96 96) u112 112) u126 126),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4025 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1082 21),Z2056,Z3342⟩,⟨⟨Z353,(R Z4135 u112 112),Z353,Z353⟩,(R (R Z1310 u28 28) u58 58),Z2488,Z3620⟩,⟨(R (R Z588 u28 28) u44 44),Z1572,Z2765,Z3792⟩,⟨(R u21 (R u1 Z842 1) 21),Z1851,(R u124 (R u121 Z3026 121) 124),Z3926⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3445⟩,⟨⟨(R u65 Z437 65),Z4161,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1372 92),Z2598,Z3665⟩,⟨Z648,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2830,Z3830⟩,⟨Z906,(R u101 Z1898 101),(R u62 (R u57 Z3106 57) 62),(R Z3951 u107 107)⟩⟩,⟨⟨⟨Z151,(R Z4083 u107 107),Z151,Z151⟩,Z1189,Z2325,Z3519⟩,⟨(R u42 Z478 42),(R u85 Z1481 85),Z2644,Z3718⟩,⟨Z740,Z1751,(R Z2881 u64 64),Z3877⟩,⟨Z971,(R u37 Z1959 37),(R (R Z3233 u59 59) u64 64),Z3976⟩⟩,⟨⟨⟨Z182,(R Z4105 u112 112),Z182,Z182⟩,(R Z1229 u96 96),Z2395,Z3570⟩,⟨Z522,(R u62 Z1519 62),(R u124 Z2681 124),Z3761⟩,⟨(R u32 Z783 32),(R Z1812 u107 107),(R u57 Z2925 57),Z3902⟩,⟨(R Z1015 u28 28),Z2016,Z3320,(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4029,Z35,Z35⟩,(R u85 Z1104 85),(R Z2062 u112 112),Z3378⟩,⟨⟨Z392,(R Z4141 u114 114),Z392,Z392⟩,(R (R Z1314 u28 28) u58 58),Z2547,Z3641⟩,⟨(R u92 Z594 92),Z1595,(R u62 Z2771 62),Z3810⟩,⟨(R u85 (R u65 Z868 65) 85),Z1868,(R u121 Z3038 121),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z113,Z4052,Z113,Z113⟩,(R u85 Z1157 85),Z2276,Z3491⟩,⟨Z459,(R u124 (R u92 Z1429 92) 124),Z2610,Z3689⟩,⟨Z677,(R u37 (R u1 Z1678 1) 37),Z2841,Z3835⟩,⟨Z941,(R u37 Z1906 37),(R u57 Z3118 57),Z3957⟩⟩,⟨⟨⟨Z158,(R Z4087 u114 114),Z158,Z158⟩,Z1195,(R (R (R Z2381 u106 106) u112 112) u126 126),Z3525⟩,⟨Z491,Z1496,Z2650,Z3724⟩,⟨Z765,Z1771,Z2887,Z3881⟩,⟨Z985,(R u37 Z1970 37),Z3257,Z3982⟩⟩,⟨⟨⟨Z188,Z4109,Z188,Z188⟩,(R u57 Z1242 57),Z2408,Z3577⟩,⟨Z532,Z1553,(R u124 Z2693 124),Z3769⟩,⟨(R u32 Z789 32),Z1819,(R u121 Z2932 121),(R Z3910 u114 114)⟩,⟨(R u21 Z1044 21),Z2025,Z3325,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4016,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),Z2034,Z3333⟩,⟨⟨Z287,(R Z4126 u107 107),Z287,Z287⟩,(R u121 Z1271 121),(R (R Z2433 u107 107) u112 112),Z3613⟩,⟨Z544,(R u32 Z1559 32),(R u37 (R u21 Z2720 21) 37),Z3780⟩,⟨(R u32 Z796 32),Z1830,(R u121 Z2939 121),Z3918⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58),Z3427⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,Z1353,Z2560,Z3652⟩,⟨(R u92 Z610 92),(R u32 Z1608 32),Z2811,Z3821⟩,⟨Z896,(R u37 (R Z1888 u5 5) 37),(R u124 (R u92 Z3091 92) 124),Z3936⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u101 Z2310 101),Z3508⟩,⟨(R u42 Z469 42),(R (R u92 Z1441 92) u96 96),(R Z2619 u59 59),Z3707⟩,⟨Z715,(R u42 Z1723 42),Z2856,Z3861⟩,⟨Z946,(R u101 Z1932 101),(R u62 Z3167 62),Z3965⟩⟩,⟨⟨⟨Z163,Z4092,Z163,Z163⟩,(R u32 Z1202 32),Z2387,Z3559⟩,⟨Z513,(R u62 Z1507 62),Z2659,Z3752⟩,⟨Z772,Z1784,Z2906,Z3886⟩,⟨Z999,(R u101 Z1988 101),Z3262,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1077 21),Z2049,Z3339⟩,⟨⟨Z334,(R Z4132 u107 107),Z334,Z334⟩,Z1288,(R (R Z2459 u46 46) u64 64),Z3617⟩,⟨Z566,(R u32 Z1563 32),(R u101 (R u85 Z2746 85) 101),Z3787⟩,⟨Z808,(R Z1843 u44 44),(R u121 Z2944 121),Z3922⟩⟩,⟨⟨⟨Z88,(R Z4042 u114 114),Z88,Z88⟩,(R u21 Z1131 21),Z2188,Z3436⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1365 u28 28) u59 59),(R Z2567 u58 58),Z3658⟩,⟨(R Z644 u5 5),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2823,Z3827⟩,⟨Z901,(R u101 Z1894 101),(R u124 (R u92 Z3098 92) 124),Z3944⟩⟩,⟨⟨⟨Z146,Z4064,Z146,Z146⟩,Z1180,(R u101 Z2317 101),Z3514⟩,⟨(R u42 Z474 42),(R u21 Z1458 21),Z2641,Z3713⟩,⟨Z720,(R u42 Z1729 42),Z2871,Z3874⟩,⟨Z957,(R u101 Z1938 101),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R Z3973 u114 114)⟩⟩,⟨⟨⟨Z176,Z4101,Z176,Z176⟩,Z1221,Z2391,Z3566⟩,⟨Z519,(R u62 (R u32 Z1515 32) 62),(R Z2671 u60 60),Z3758⟩,⟨Z776,Z1791,Z2910,Z3898⟩,⟨(R Z1011 u28 28),(R u101 Z2000 101),Z3317,(R Z3997 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4026 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1083 21),(R Z2058 u112 112),Z3351⟩,⟨⟨Z372,(R Z4136 u112 112),Z372,Z372⟩,(R (R Z1311 u28 28) u58 58),(R u57 Z2490 57),Z3632⟩,⟨(R (R Z589 u28 28) u44 44),Z1579,(R u62 Z2767 62),Z3794⟩,⟨(R u21 (R u1 Z847 1) 21),Z1865,(R u124 (R u121 Z3027 121) 124),Z3927⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3447⟩,⟨⟨(R u65 Z443 65),Z4164,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1393,Z2600,Z3668⟩,⟨Z651,Z1659,Z2832,Z3831⟩,⟨Z908,(R u101 Z1901 101),(R u62 (R u57 Z3111 57) 62),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z153,(R Z4084 u107 107),Z153,Z153⟩,(R u32 Z1190 32),(R (R (R Z2376 u106 106) u112 112) u126 126),Z3521⟩,⟨(R u42 Z479 42),(R u85 Z1484 85),Z2645,Z3719⟩,⟨Z743,(R (R Z1763 u106 106) u114 114),(R Z2883 u64 64),Z3878⟩,⟨Z980,(R u37 Z1960 37),(R (R Z3234 u59 59) u64 64),Z3977⟩⟩,⟨⟨⟨Z184,(R Z4106 u114 114),Z184,Z184⟩,(R Z1230 u96 96),Z2399,Z3572⟩,⟨Z528,Z1532,(R u124 Z2682 124),Z3762⟩,⟨Z784,(R Z1813 u107 107),(R u57 Z2927 57),Z3906⟩,⟨(R u92 Z1020 92),Z2019,Z3321,(R Z4001 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4030,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1105 85),(R Z2063 u112 112),Z3380⟩,⟨⟨Z395,(R Z4142 u114 114),Z395,Z395⟩,(R u92 Z1325 92),Z2551,Z3644⟩,⟨(R u92 Z597 92),Z1596,Z2776,Z3813⟩,⟨(R u85 (R u65 Z873 65) 85),Z1869,(R u121 Z3040 121),(R Z3932 u114 114)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4053,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),(R u37 Z2290 37),Z3495⟩,⟨Z460,(R u124 (R u92 Z1430 92) 124),Z2613,Z3690⟩,⟨(R Z694 u46 46),(R u101 (R u65 Z1692 65) 101),Z2849,Z3837⟩,⟨Z942,(R u37 Z1908 37),(R u121 Z3143 121),Z3960⟩⟩,⟨⟨⟨Z159,(R Z4088 u114 114),Z159,Z159⟩,(R u32 Z1196 32),Z2382,Z3545⟩,⟨Z496,Z1500,Z2651,Z3733⟩,⟨Z767,Z1773,Z2893,Z3882⟩,⟨Z989,(R u37 Z1972 37),Z3258,Z3983⟩⟩,⟨⟨⟨Z258,Z4110,Z258,Z258⟩,(R u57 Z1248 57),Z2424,Z3578⟩,⟨Z533,(R u32 Z1554 32),Z2700,Z3774⟩,⟨(R u32 Z791 32),Z1821,(R u121 Z2933 121),Z3911⟩,⟨(R u21 Z1046 21),Z2026,Z3326,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4017,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),Z2043,Z3334⟩,⟨⟨Z288,(R Z4127 u107 107),Z288,Z288⟩,(R u121 Z1277 121),Z2444,Z3614⟩,⟨Z550,(R u32 Z1560 32),(R u101 (R u85 Z2736 85) 101),Z3783⟩,⟨(R u32 Z797 32),(R Z1839 u44 44),(R u121 Z2941 121),Z3919⟩⟩,⟨⟨⟨Z61,Z4038,Z61,Z61⟩,(R u85 Z1112 85),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3432⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,Z1358,(R Z2562 u58 58),Z3653⟩,⟨(R u92 Z611 92),(R u32 Z1609 32),Z2812,Z3823⟩,⟨Z897,(R u101 Z1889 101),(R u124 (R u92 Z3094 92) 124),Z3939⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R u101 Z2311 101),Z3509⟩,⟨Z470,(R u21 Z1449 21),Z2630,Z3708⟩,⟨Z717,Z1724,Z2859,Z3866⟩,⟨Z953,(R u101 Z1933 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z3969⟩⟩,⟨⟨⟨Z164,Z4093,Z164,Z164⟩,Z1205,Z2388,Z3560⟩,⟨Z515,(R u32 Z1511 32),Z2660,Z3755⟩,⟨Z773,Z1785,Z2907,Z3895⟩,⟨Z1005,(R u101 Z1995 101),Z3263,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1078 21),Z2050,Z3340⟩,⟨⟨Z335,(R (R Z4133 u112 112) u114 114),Z335,Z335⟩,Z1294,(R (R Z2460 u44 44) u64 64),Z3618⟩,⟨Z567,Z1566,Z2753,Z3789⟩,⟨Z814,(R Z1844 u44 44),(R u121 Z2945 121),Z3923⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3437⟩,⟨⟨(R u1 Z411 1),Z4155,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1366 u28 28) u59 59),Z2594,Z3661⟩,⟨Z645,(R (R u32 Z1630 32) u64 64),Z2824,Z3828⟩,⟨Z903,(R u101 Z1895 101),(R u124 Z3099 124),Z3945⟩⟩,⟨⟨⟨Z149,Z4079,Z149,Z149⟩,Z1182,(R u101 Z2320 101),Z3515⟩,⟨(R u42 Z475 42),(R u21 Z1461 21),Z2642,Z3715⟩,⟨Z723,(R u42 Z1732 42),Z2872,Z3875⟩,⟨Z959,(R u101 Z1940 101),Z3211,Z3974⟩⟩,⟨⟨⟨Z178,Z4102,Z178,Z178⟩,Z1224,Z2392,Z3568⟩,⟨Z520,(R u62 (R u32 Z1516 32) 62),(R u124 Z2678 124),Z3759⟩,⟨Z777,Z1797,Z2911,Z3900⟩,⟨(R Z1013 u28 28),Z2009,Z3318,(R Z3998 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),(R Z2059 u112 112),Z3352⟩,⟨⟨Z383,(R Z4137 u112 112),Z383,Z383⟩,(R (R Z1312 u28 28) u58 58),Z2511,Z3635⟩,⟨(R (R Z590 u28 28) u44 44),Z1591,(R u62 Z2768 62),Z3795⟩,⟨(R u21 (R u1 Z849 1) 21),Z1866,(R u124 (R u121 Z3029 121) 124),Z3928⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R u124 Z2269 124),Z3454⟩,⟨(R u65 Z450 65),(R u92 Z1423 92),Z2604,Z3670⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1666 1) 37),Z2837,Z3832⟩,⟨(R Z931 u114 114),(R u101 (R Z1904 u69 69) 101),(R u62 (R u57 Z3112 57) 62),(R Z3953 u114 114)⟩⟩,⟨⟨⟨Z155,(R Z4085 u112 112),Z155,Z155⟩,(R u32 Z1191 32),(R (R (R Z2378 u106 106) u112 112) u126 126),Z3522⟩,⟨Z480,(R u85 Z1487 85),Z2647,Z3721⟩,⟨Z755,Z1765,(R Z2884 u64 64),Z3879⟩,⟨Z983,(R u37 Z1961 37),(R (R Z3236 u59 59) u64 64),Z3980⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,Z1235,Z2401,Z3574⟩,⟨Z530,Z1543,(R u124 Z2690 124),Z3763⟩,⟨(R u32 Z785 32),(R Z1817 u107 107),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z3908 u107 107)⟩,⟨(R u92 Z1033 92),Z2020,Z3322,(R Z4002 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4033,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),(R u121 Z2109 121),Z3412⟩,⟨⟨Z400,(R Z4143 u114 114),Z400,Z400⟩,Z1339,Z2553,Z3645⟩,⟨(R u92 Z599 92),Z1598,Z2795,Z3816⟩,⟨(R u85 (R u65 Z875 65) 85),Z1870,(R u124 (R u92 Z3085 92) 124),Z3933⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4055 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R (R Z2299 u41 41) u46 46),Z3500⟩,⟨Z462,(R u124 (R u92 Z1435 92) 124),(R Z2615 u59 59),Z3691⟩,⟨(R Z695 u46 46),(R u101 (R u65 Z1698 65) 101),Z2850,Z3840⟩,⟨Z943,(R u37 Z1909 37),(R u121 Z3144 121),Z3961⟩⟩,⟨⟨⟨Z160,Z4089,Z160,Z160⟩,(R u32 Z1197 32),Z2383,Z3546⟩,⟨Z497,(R u32 Z1501 32),Z2653,Z3735⟩,⟨Z769,Z1774,Z2894,Z3883⟩,⟨Z990,(R u101 Z1985 101),Z3259,Z3984⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4113,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u57 Z1251 57),Z2428,Z3579⟩,⟨Z538,(R u32 Z1556 32),(R u37 (R u21 Z2710 21) 37),Z3775⟩,⟨(R u32 Z793 32),Z1822,(R u121 Z2934 121),Z3913⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2028,Z3327,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2044,Z3335⟩,⟨⟨(R Z296 u69 69),(R Z4128 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1280 121),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3615⟩,⟨Z555,(R u32 Z1561 32),(R u101 (R u85 Z2742 85) 101),Z3784⟩,⟨Z804,(R Z1840 u44 44),(R u121 Z2942 121),Z3920⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4040 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58),Z3433⟩,⟨⟨Z405,Z4150,Z405,Z405⟩,(R (R Z1363 u28 28) u59 59),(R Z2563 u58 58),Z3654⟩,⟨Z613,(R u32 Z1614 32),Z2813,Z3825⟩,⟨Z898,(R u101 Z1890 101),(R u124 (R u92 Z3096 92) 124),Z3940⟩⟩,⟨⟨⟨Z139,Z4060,Z139,Z139⟩,(R u85 Z1170 85),(R u101 Z2313 101),Z3510⟩,⟨(R u42 Z472 42),(R u21 Z1452 21),Z2636,Z3710⟩,⟨Z718,(R u42 Z1726 42),Z2862,Z3868⟩,⟨Z954,(R u101 Z1934 101),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z3971 u107 107)⟩⟩,⟨⟨⟨Z172,Z4095,Z172,Z172⟩,Z1215,Z2389,Z3563⟩,⟨Z516,(R u62 (R u32 Z1513 32) 62),Z2663,Z3756⟩,⟨Z774,Z1787,Z2908,Z3896⟩,⟨Z1008,(R u101 Z1996 101),(R u124 Z3295 124),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),Z2053,Z3341⟩,⟨⟨(R Z349 u69 69),(R Z4134 u112 112),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3619⟩,⟨Z576,Z1571,(R u62 Z2764 62),Z3791⟩,⟨(R u21 (R u1 Z836 1) 21),Z1849,(R u124 (R u121 Z2976 121) 124),Z3924⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R (R Z2192 u41 41) u44 44),Z3439⟩,⟨⟨(R u65 Z434 65),Z4160,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1368 92),Z2597,Z3663⟩,⟨Z647,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2829,Z3829⟩,⟨Z904,(R u101 Z1896 101),Z3105,Z3949⟩⟩,⟨⟨⟨Z150,Z4080,Z150,Z150⟩,(R u32 Z1187 32),(R u101 Z2322 101),Z3517⟩,⟨(R u42 Z477 42),(R u85 Z1475 85),Z2643,Z3716⟩,⟨Z724,Z1735,(R Z2880 u64 64),Z3876⟩,⟨Z969,(R u101 Z1941 101),(R (R Z3232 u59 59) u64 64),Z3975⟩⟩,⟨⟨⟨Z180,(R Z4104 u107 107),Z180,Z180⟩,Z1227,Z2394,Z3569⟩,⟨Z521,(R u62 Z1518 62),Z2679,Z3760⟩,⟨(R u32 Z780 32),Z1801,(R u57 Z2923 57),Z3901⟩,⟨(R Z1014 u28 28),Z2011,Z3319,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4028,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),(R Z2061 u112 112),Z3359⟩,⟨⟨Z388,(R Z4140 u112 112),Z388,Z388⟩,(R Z1313 u58 58),(R Z2537 u114 114),Z3639⟩,⟨(R (R Z591 u28 28) u44 44),Z1592,(R u62 Z2770 62),Z3800⟩,⟨(R u85 (R u65 Z862 65) 85),Z1867,(R u121 Z3036 121),(R Z3930 u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3458⟩,⟨Z455,(R u124 (R u92 Z1424 92) 124),Z2606,Z3675⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),Z2840,Z3833⟩,⟨Z936,Z1905,(R u57 Z3117 57),Z3954⟩⟩,⟨⟨⟨Z156,(R Z4086 u112 112),Z156,Z156⟩,(R u32 Z1193 32),(R (R Z2379 u112 112) u126 126),Z3524⟩,⟨Z486,(R u85 Z1488 85),Z2648,Z3722⟩,⟨Z764,Z1770,(R Z2885 u64 64),Z3880⟩,⟨Z984,(R u37 Z1969 37),Z3240,Z3981⟩⟩,⟨⟨⟨Z186,Z4108,Z186,Z186⟩,(R u57 Z1239 57),Z2406,Z3575⟩,⟨Z531,(R (R Z1548 u96 96) u126 126),(R u124 Z2691 124),Z3764⟩,⟨(R u32 Z787 32),Z1818,(R u121 Z2931 121),(R Z3909 u112 112)⟩,⟨Z1038,Z2022,Z3323,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4034,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1107 85),(R (R Z2112 u106 106) u107 107),Z3415⟩,⟨⟨Z401,(R Z4144 u114 114),Z401,Z401⟩,Z1341,Z2554,Z3649⟩,⟨(R u92 Z601 92),Z1599,(R (R Z2804 u114 114) u126 126),Z3817⟩,⟨Z883,(R u37 Z1875 37),(R u124 (R u92 Z3087 92) 124),Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4056 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R u101 Z2304 101),Z3501⟩,⟨(R u42 Z463 42),(R u124 (R u92 Z1436 92) 124),(R Z2616 u59 59),Z3694⟩,⟨(R Z697 u46 46),(R u101 (R u65 Z1704 65) 101),Z2852,Z3841⟩,⟨Z944,(R u37 Z1911 37),(R u121 Z3150 121),Z3963⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,(R u32 Z1199 32),Z2385,Z3547⟩,⟨Z502,(R u32 Z1503 32),Z2654,Z3737⟩,⟨Z770,Z1775,Z2902,Z3884⟩,⟨Z992,(R u101 Z1986 101),Z3260,Z3985⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4124 u107 107) u112 112),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1256,(R (R Z2429 u107 107) u112 112),Z3610⟩,⟨Z539,(R u32 Z1557 32),(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨(R u32 Z794 32),Z1824,(R u121 Z2935 121),Z3914⟩,⟨(R u85 Z1060 85),Z2029,Z3328,Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
